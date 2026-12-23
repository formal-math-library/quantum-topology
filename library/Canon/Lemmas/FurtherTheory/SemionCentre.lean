/-
The semion as a central object of its own category.
-/
import Canon.Lemmas.DrinfeldCenter.Forget
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.TensorCat.TC.Bicategory
import Canon.TensorCat.TC.Vect

/-!
# The semion as a central object

The centre of the semion category contains an object of self-braiding `i` whose square is
nonzero.
-/

noncomputable section

namespace FurtherTheory.SemionCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TensorCat

/-- The semion category, as a finite tensor category over `ℂ`. -/
abbrev semion : FinTensorCat.{0, 0, 1} ℂ :=
  FinTensorCat.vecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)

/-- There is a central object of self-braiding `i` with nonzero square. -/
theorem exists_semion_square : ∃ b : DrinfeldCenter semion.carrier,
    (β_ b b).hom = Complex.I • 𝟙 (b ⊗ b) ∧
      𝟙 ((DrinfeldCenter.forget semion.carrier).obj (b ⊗ b)) ≠ 0 := by
  let V := VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)
  let g : V := VecG.single ℂ _ VecG.genTwo
  let b : DrinfeldCenter semion.carrier := (DrinfeldCenter.ofBraided V).obj g
  refine ⟨b, ?_, fun h => ?_⟩
  · apply DrinfeldCenter.hom_ext
    rw [DrinfeldCenter.forget_map_braiding_hom]
    change (β_ g g).hom = Complex.I • 𝟙 (g ⊗ g)
    apply VecG.hom_ext
    intro i j
    rw [VecG.mat_smul, Matrix.smul_apply, VecG.mat_id, Matrix.one_apply, smul_eq_mul]
    obtain ⟨⟨⟩, ⟨⟩⟩ := i
    obtain ⟨⟨⟩, ⟨⟩⟩ := j
    change VecG.mat (VecG.braidingIso _ g g).hom _ _ = _
    rw [VecG.braidingIso_hom]
    simp [g, VecG.mat_mono_apply, VecG.semion_braid, VecG.imagUnit, Equiv.prodComm]
  · change 𝟙 (g ⊗ g) = 0 at h
    have e := congrArg (fun f => VecG.mat f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) h
    rw [VecG.mat_id, VecG.mat_zero] at e
    simp at e

end FurtherTheory.SemionCentre

end
