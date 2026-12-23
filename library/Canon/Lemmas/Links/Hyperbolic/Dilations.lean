/-
Groups of hyperbolic isometries that contain all dilations.
-/
import Canon.Lemmas.Links.Hyperbolic.BoundaryLimit
import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# Groups with all dilations are not discrete

The dilations of the upper half-space by the factors between one and two move a point along a
compact segment. A group of isometries that contains them does not act properly discontinuously.
-/

noncomputable section

open Hyperbolic Set

namespace Published.Hyperbolic

variable {n : ℕ}

/-- A group that contains all dilations does not act properly discontinuously. -/
theorem not_properlyDiscontinuousSMul_of_forall_mem
    {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    (h : ∀ (s : ℝ) (hs : 0 < s), similarity s hs (.refl ℝ _) 0 ∈ Γ) :
    ¬ ProperlyDiscontinuousSMul Γ (HalfSpaceModel n) := by
  intro hp
  let f : Icc (1 : ℝ) 2 → HalfSpaceModel n := fun t => point 0 t.1 (one_pos.trans_le t.2.1)
  have hf : Continuous f := Continuous.subtype_mk
    (continuous_vector.comp (continuous_const.prodMk continuous_subtype_val)) _
  have hfin := (Subgroup.properlyDiscontinuousSMul_iff _).1 hp
    (isCompact_singleton (x := point 0 1 one_pos)) (isCompact_range hf)
  let g : Icc (1 : ℝ) 2 → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :=
    fun t => similarity t.1 (one_pos.trans_le t.2.1) (.refl ℝ _) 0
  have hg : ∀ t, g t (point 0 1 one_pos) = f t := fun t => ext_point
    (by rw [base_similarity, base_point, base_point, map_zero, smul_zero, add_zero])
    (by rw [height_similarity, height_point, height_point, mul_one])
  have hinj : Function.Injective g := fun t u htu => Subtype.ext (by
    have h1 := hg t
    rw [htu, hg u] at h1
    have h2 := congrArg HalfSpaceModel.height h1
    rw [height_point, height_point] at h2
    exact h2.symm)
  have : Infinite (Icc (1 : ℝ) 2) := (Icc_infinite one_lt_two).to_subtype
  refine infinite_range_of_injective hinj (hfin.subset ?_)
  rintro _ ⟨t, rfl⟩
  exact ⟨h _ _, f t, ⟨_, rfl, hg t⟩, t, rfl⟩

end Published.Hyperbolic

end
