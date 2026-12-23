/-
The lasagna machine over a commutative ring: product (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Ball.Product
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Ball.CommLaw
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Ball.Unit

/-!
# Over a commutative ring: product

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Ball.Product`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SphereTheory.ballProduct`: the products for balls of a theory on the sphere and a product on
  separated links.
-/

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

/-- The products for balls of a theory on the sphere and a product on separated links. -/
def SphereTheory.ballProduct {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A)
    (P : SplitProduct A) : BallProduct A where
  mul {_ _ _ _} hs {_ _ _} hc := SphereTheory.ballProd B P hs hc
  one := P.one
  one_spans' := P.one_spans'
  mul_natural' {_ _ _ _} _o _ρ ho hρ {_ _ _ _} h h' S S' T hrest hpos hS hS' hT {_ _ _} hc x y :=
    SphereTheory.map_ballProd B P ho hρ h h' S S' T hrest hpos hS hS' hT hc x y
  mul_injective' {_ _ _ _} hs c := (SphereTheory.ballProd_kunneth B P hs c).1
  mul_surjective' {_ _ _ _} hs c := (SphereTheory.ballProd_kunneth B P hs c).2
  one_mul' {_ _} hL {_ _} hs {_} hc C hC y := SphereTheory.ballProd_one B P hs hL hc C hC y
  mul_comm' {_ _ _ _ _ _ _} h h' h₁ h₂ hd C hC {_ _ _ _ _ _} hab hac e₁ e₂ x y z :=
    SphereTheory.ballProd_comm B P h h' h₁ h₂ hd C hC hab hac e₁ e₂ x y z
  mul_assoc' {_ _ _ _ _ _ _} h hKM h₁ h₂ hin C hC {_ _ _ _ _ _} hab hbc e₁ e₂ x y z :=
    SphereTheory.ballProd_assoc B P h hKM h₁ h₂ hin C hC hab hbc e₁ e₂ x y z

end KhovanovStudies.RingMachine

end
