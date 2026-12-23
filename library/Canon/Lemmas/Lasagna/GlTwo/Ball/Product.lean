/-
Insertion of split links from a theory on the sphere and a product on separated links.
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.CommLaw
import Canon.Lemmas.Lasagna.GlTwo.Ball.Unit

/-!
# The product for balls

A link homology of space with an extension to the sphere and a product on separated links has a
product for a link and a link in a ball outside it: carry the ball to a half space and multiply.

## Main definitions

* `SphereTheory.ballProduct`.
-/

noncomputable section

namespace Lasagna.GlTwo

/-- The products for balls of a theory on the sphere and a product on separated links. -/
def SphereTheory.ballProduct {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)
    (P : SplitProduct A) : BallProduct A where
  mul {_ _ _ _} hs {_ _ _} hc := B.ballProd P hs hc
  one := P.one
  one_spans' := P.one_spans'
  mul_part' {_ _ _ _} hs {_ _ _} hc i j x y := B.ballProd_mem_part P hs hc i j x y
  mul_natural' {_ _ _ _} _o _ρ ho hρ {_ _ _ _} h h' S S' T hrest hpos hS hS' hT {_ _ _} hc x y :=
    B.map_ballProd P ho hρ h h' S S' T hrest hpos hS hS' hT hc x y
  mul_bijective' {_ _ _ _} hs c := B.ballProd_bijective P hs c
  one_mul' {_ _} hL {_ _} hs {_} hc C hC y := B.ballProd_one P hs hL hc C hC y
  mul_comm' {_ _ _ _ _ _ _} h h' h₁ h₂ hd C hC {_ _ _ _ _ _} hab hac e₁ e₂ x y z :=
    B.ballProd_comm P h h' h₁ h₂ hd C hC hab hac e₁ e₂ x y z
  mul_assoc' {_ _ _ _ _ _ _} h hKM h₁ h₂ hin C hC {_ _ _ _ _ _} hab hbc e₁ e₂ x y z :=
    B.ballProd_assoc P h hKM h₁ h₂ hin C hC hab hbc e₁ e₂ x y z

end Lasagna.GlTwo

end
