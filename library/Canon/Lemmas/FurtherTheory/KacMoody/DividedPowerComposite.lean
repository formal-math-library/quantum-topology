/-
Composites of products of divided powers.
-/
import Canon.Lemmas.Bicategory.ShiftedFormalSums
import Canon.Bicategory.ShiftedIdempotentCompletion
import Canon.Lemmas.KacMoody.CanonicalObjects
import Canon.Lemmas.KacMoody.DividedPowerClasses
import Canon.Lemmas.KacMoody.DividedPowerObject

/-!
# Composites of products of divided powers

* `FurtherTheory.comp_eq_karComp`: the composite of two images of idempotents on formal sums.
* `FurtherTheory.nonempty_iso_divPowObj_comp`: the composite of two products of divided powers in
  the Karoubi envelope of the shifted words of `KacMoody.U`.
-/

open CategoryTheory Bicategory KacMoody

universe w v u

namespace FurtherTheory

section Karoubi

attribute [local instance] FormalSums.bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]
  {a b c : LocalIdempotentCompletion (FormalSums B)}

/-- The composite of the images of two idempotents on formal sums of 1-morphisms is the image of
the product of the two matrices. -/
theorem comp_eq_karComp (P : a ⟶ b) (R : b ⟶ c) :
    P ≫ R = karComp (B := B) P R := by
  refine Idempotents.Karoubi.ext rfl ?_
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  show matCompMap P.p (𝟙 R.X) ≫ matCompMap (𝟙 P.X) R.p = matCompMap P.p R.p
  rw [← matCompMap_comp, Category.comp_id, Category.id_comp]

end Karoubi

section DividedPowers

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  [Fact (IsBubbleCompatible α h Q c)]

/-- The composite of two products of divided powers is the product of the concatenated words, with
the sum of the shifts. -/
theorem nonempty_iso_divPowObj_comp (w w' : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) (hw' : mu + QuantumGroup.Udot.wtDiv α w' = nu)
    (hww : lam + QuantumGroup.Udot.wtDiv α (w' ++ w) = nu) (s t : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    let obj : X → LocalIdempotentCompletion (FormalSums (Shifted (U k α h Q c))) :=
      fun lam => (Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c))
    let P : obj lam ⟶ obj mu := U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s
    let R : obj mu ⟶ obj nu := U.divPowObj k α h Q c C hα hQ0 hQ w' mu nu hw' t
    let PR : obj lam ⟶ obj nu := U.divPowObj k α h Q c C hα hQ0 hQ (w' ++ w) lam nu hww (s + t)
    Nonempty (P ≫ R ≅ PR) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  intro obj P R PR
  obtain ⟨i⟩ := Shifted.nonempty_karComp_idem_iso (B := U k α h Q c)
    (divHom_append w' w lam mu nu hw hw' hww)
    (show divShift C (w' ++ w) + (s + t) = divShift C w + s + (divShift C w' + t) by
      simp [divShift]; ring)
    (divIdem_append w' w lam mu nu hw hw' hww)
    (U.divIdem_comp_self k α h Q c hQ0 w lam mu hw)
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw)
    (U.divIdem_comp_self k α h Q c hQ0 w' mu nu hw')
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ w' mu nu hw')
    (U.divIdem_comp_self k α h Q c hQ0 (w' ++ w) lam nu hww)
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ (w' ++ w) lam nu hww)
  exact ⟨eqToIso (comp_eq_karComp P R) ≪≫ i⟩

end DividedPowers

end FurtherTheory
