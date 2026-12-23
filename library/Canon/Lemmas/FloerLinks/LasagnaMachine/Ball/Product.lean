/-
The lasagna machine without quantum degrees: products for balls from products on separated links
(Ball, Product).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Ball.CommLaw
import Canon.Lemmas.FloerLinks.LasagnaMachine.Ball.Unit
import Canon.Lemmas.Lasagna.GlTwo.Ball.Product

/-!
# Without quantum degrees: products for balls from products on separated links

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Ball.Product`,
whose other lemmas are used as they are.

## Main definitions and results

* `SphereTheory.ballProduct`
-/

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

/-- The products for balls of a theory on the sphere and a product on separated links. -/
def SphereTheory.ballProduct {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)
    (P : SplitProduct A) : BallProduct A where
  mul {_ _ _ _} hs {_ _ _} hc := SphereTheory.ballProd B P hs hc
  one := P.one
  one_spans' := P.one_spans'
  mul_natural' {_ _ _ _} _o _ρ ho hρ {_ _ _ _} h h' S S' T hrest hpos hS hS' hT {_ _ _} hc x y :=
    SphereTheory.map_ballProd B P ho hρ h h' S S' T hrest hpos hS hS' hT hc x y
  mul_bijective' {_ _ _ _} hs c := SphereTheory.ballProd_bijective B P hs c
  one_mul' {_ _} hL {_ _} hs {_} hc C hC y := SphereTheory.ballProd_one B P hs hL hc C hC y
  mul_comm' {_ _ _ _ _ _ _} h h' h₁ h₂ hd C hC {_ _ _ _ _ _} hab hac e₁ e₂ x y z :=
    SphereTheory.ballProd_comm B P h h' h₁ h₂ hd C hC hab hac e₁ e₂ x y z
  mul_assoc' {_ _ _ _ _ _ _} h hKM h₁ h₂ hin C hC {_ _ _ _ _ _} hab hbc e₁ e₂ x y z :=
    SphereTheory.ballProd_assoc B P h hKM h₁ h₂ hin C hC hab hbc e₁ e₂ x y z

end FloerLinks.LasagnaMachine

end
