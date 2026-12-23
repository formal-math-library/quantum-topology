/-
The semion category with a root of its anomaly.
-/
import Canon.Lemmas.TensorCat.ModularCat
import Canon.Lemmas.TensorCat.VecG.SemionGaussSum
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The semion category with a root of its anomaly

The semion category is a modular category over `ℂ` with two simple objects, whose twists are `1` and
`i`, and its anomaly is `i`.

* `FurtherTheorems.CauchyTarget.semionRooted a`: the semion with the root `a` of its anomaly.
* `FurtherTheorems.CauchyTarget.exists_semionTwist_eq_I`: its twist is `i` on a simple object.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.VecG groupCohomology

noncomputable section

namespace FurtherTheorems.CauchyTarget

/-- The semion with a square root `a` of its anomaly `i`. -/
def semionRooted {a : ℂ} (ha : a ^ 2 = Complex.I) : AnomalyRootedModularCat.{0, 0, 1} ℂ :=
  haveI := isModular_semion.1.1
  haveI := IsFusion.simple_unit ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
  { carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle semion)
    twist := twist semion
    isMultimodular := isModular_semion.isMultimodular ℂ
    root := fun _ => a
    root_sq := fun s => by
      rw [UnitFactor.anomaly, s.gaussSum_eq_gaussSumAux ℂ, s.gaussSum_eq_gaussSumAux ℂ,
        gaussSumAux_semion_div, ha] }

/-- The twist of a simple object of the semion is `1` or `i`. -/
theorem semionTwist_eq (X : VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) [Simple X] :
    (twist semion).hom.app X = 𝟙 X ∨ (twist semion).hom.app X = Complex.I • 𝟙 X := by
  have := isModular_semion.1.1
  have hX := IsLocallyFinite.bijective_algebraMap_end ℂ X
  obtain ⟨g, hg⟩ := semionClass_surjective (SimpleClass.mk X)
  have hs := twistScalar_semionClass g
  rw [hg, twistScalar_eq_of_iso ℂ (twist semion) (SimpleClass.nonempty_out_mk_iso X).some] at hs
  rw [← twistScalar_smul_id ℂ (twist semion) hX, hs]
  split_ifs
  · exact .inr rfl
  · exact .inl (one_smul _ _)

/-- The twist of the semion is `i` on a simple object. -/
theorem exists_semionTwist_eq_I {a : ℂ} (ha : a ^ 2 = Complex.I) :
    ∃ X : (semionRooted ha).carrier, Simple X ∧
      (semionRooted ha).twist.hom.app X = Complex.I • 𝟙 X := by
  have := isModular_semion.1.1
  let X := (semionClass genTwo).out
  refine ⟨X, (semionClass genTwo).simple_out, ?_⟩
  have h := twistScalar_smul_id ℂ (twist semion) (IsLocallyFinite.bijective_algebraMap_end ℂ X)
  rw [twistScalar_semionClass, if_pos rfl] at h
  exact h.symm

end FurtherTheorems.CauchyTarget

end
