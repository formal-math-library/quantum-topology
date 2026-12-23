/-
Translations of diagrams that keep degrees.
-/
import Canon.Lemmas.Bicategory.PresentedGraded
import Canon.Lemmas.FoamCategories.PresentedFunctor.CellTranslate

/-!
# Degrees of translated diagrams

If the images of the generators are homogeneous of the degrees of the generators, translation keeps
the degree of every combination of diagrams.

* `FoamCat.cellTranslate_mem_homogeneousPart`: the theorem.
-/

universe u₂ u₃ v₁ v₂ v₃ w

open PresentedBicategory

namespace FoamCat

variable {L : Type u₂} {G : Type u₃} {X' : Type v₁} {L' : Type v₂} {G' : Type v₃} {k : Type w}
  [CommRing k]

/-- **Translation keeps degrees** if it does so on the generators. -/
theorem cellTranslate_mem_homogeneousPart {act' : L' → X' → X'} {f : L → L'}
    {θ : G → X' → PreCell k L' G'} {gdeg : G → ℤ} {gdeg' : G' → ℤ}
    (hθ : ∀ g y, θ g y ∈ PreCell.homogeneousPart k gdeg' (gdeg g)) (y : X') {σ : PreCell k L G}
    {n : ℤ} (hσ : σ ∈ PreCell.homogeneousPart k gdeg n) :
    cellTranslate act' f θ y σ ∈ PreCell.homogeneousPart k gdeg' n := by
  induction hσ using Submodule.span_induction with
  | mem σ hσ =>
    obtain ⟨d, rfl, rfl⟩ := hσ
    induction d with
    | nil => simpa using one_mem_homogeneousPart
    | cons l d ih =>
      rw [List.map_cons, List.prod_cons, map_mul, cellTranslate_ι, layersDeg_cons]
      exact mul_mem_homogeneousPart (whisk_mem_homogeneousPart _ _ (hθ _ _)) ih
  | zero => simp
  | add σ τ _ _ hσ hτ => simpa using add_mem hσ hτ
  | smul c σ _ hσ => simpa using Submodule.smul_mem _ c hσ

end FoamCat
