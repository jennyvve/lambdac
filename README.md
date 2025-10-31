# Lamdac
A simple lambda calculus parser.

Using Call by Name reduction strategy.

Grammar:
<expr> := <application> | <abstraction>
<abstraction> := '\' <var> <expr>
<application> := <item> <application>
<item> := <var> | <group>
<group> := '(' <expr> ')'

