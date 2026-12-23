/-
Scalars on the formal direct sums of shifted 1-morphisms.
-/
import Canon.Bicategory.ShiftedIdempotentCompletion
import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Canon.Lemmas.Bicategory.ShiftedMatLinear

/-!
# Scalars on formal direct sums of shifted 1-morphisms

For a graded bicategory `B` with `k`-linear categories of 1-morphisms whose homogeneous parts are
closed under scalars and whose whiskering commutes with scalars, the bicategory of formal direct
sums of shifted 1-morphisms is `k`-linear for `Shifted.formalSumsHomLinear`
(`Shifted.formalSums_bicategoryLinear`).
-/

universe w v u uk

namespace CategoryTheory.Bicategory.Shifted

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {k : Type uk} [CommRing k] [∀ a b : B, Linear k (a ⟶ b)]
  (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
    x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)

/-- The bicategory of formal direct sums of shifted 1-morphisms is `k`-linear when whiskering in
`B` commutes with scalars. -/
theorem formalSums_bicategoryLinear
    (hl : ∀ {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η : g ⟶ g'),
      f ◁ (r • η) = r • f ◁ η)
    (hr : ∀ {a b c : B} {f f' : a ⟶ b} (r : k) (η : f ⟶ f') (g : b ⟶ c),
      (r • η) ▷ g = r • η ▷ g) :
    letI := formalSumsHomLinear k B hdeg
    BicategoryLinear k (FormalSums (Shifted B)) := by
  let := homLinear hdeg
  let := formalSumsHomLinear k B hdeg
  refine ⟨LocallyPreadditive.whiskerLeft_add, fun F G G' r ψ => ?_,
    LocallyPreadditive.add_whiskerRight, fun r φ H => ?_⟩
  · refine Mat_.hom_ext _ _ fun x y => ?_
    change hcomp₂B ((𝟙 F : Mat_.Hom F F) x.1 y.1) (r • ψ x.2 y.2) =
      r • hcomp₂B ((𝟙 F : Mat_.Hom F F) x.1 y.1) (ψ x.2 y.2)
    simp only [hcomp₂B, whiskerLeft_smul hdeg hl, Linear.comp_smul]
  · refine Mat_.hom_ext _ _ fun x y => ?_
    change hcomp₂B (r • φ x.1 y.1) ((𝟙 H : Mat_.Hom H H) x.2 y.2) =
      r • hcomp₂B (φ x.1 y.1) ((𝟙 H : Mat_.Hom H H) x.2 y.2)
    simp only [hcomp₂B, smul_whiskerRight hdeg hr, Linear.smul_comp]

end CategoryTheory.Bicategory.Shifted
