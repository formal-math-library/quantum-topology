/-
Problems that are regular because they are onto in weighted spaces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Onto
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Bridge
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Inclusion

/-!
# Regularity in weighted spaces

The linear problem of a disc is solved in spaces of sections that decay at the punctures and may
tend to the radial vector at infinity.  If its operator is onto in the smaller spaces of sections
that decay at infinity too, with added right-hand sides that the problem takes, the problem is
regular.

## Main definition

* `KnotContact.DiscProblem.imageSpace`: the right-hand sides that a problem takes.

## Main results

* `KnotContact.DiscProblem.HasIndex.exists_isRegular`: regular problems.
-/

open Set
open ScaledHalfPlane (BorderedOperator IsWeight openTests)

noncomputable section

namespace KnotContact.DiscProblem

open Gluing (endWeight)

/-- The right-hand sides that the equation with the added unknowns takes. -/
def imageSpace (P : DiscProblem) : Submodule ℝ (ℂ → Vec) where
  carrier := {f | ∃ ξ ∈ P.sections, ∃ v : Fin P.unknowns → ℝ,
    P.operator ξ + ∑ j, v j • P.image j = f}
  zero_mem' := ⟨0, (discSectionSpace P.puncture P.frame P.radial).zero_mem, 0, by
    simp [operator, dbarOperator_zero]⟩
  add_mem' := by
    rintro _ _ ⟨ξ, hξ, v, rfl⟩ ⟨η, hη, w, rfl⟩
    refine ⟨ξ + η, (discSectionSpace P.puncture P.frame P.radial).add_mem hξ hη, v + w, ?_⟩
    simp only [operator, dbarOperator_add hξ.2.1 hη.2.1, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
    abel
  smul_mem' := by
    rintro c _ ⟨ξ, hξ, v, rfl⟩
    refine ⟨c • ξ, (discSectionSpace P.puncture P.frame P.radial).smul_mem c hξ, c • v, ?_⟩
    simp only [operator, dbarOperator_smul hξ.2.1, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add,
      Finset.smul_sum]

variable {P : DiscProblem} {X : Finset ℂ} {w w' : ℂ → ℝ} {m : ℤ} {C c : ℝ}

theorem operator_mem_imageSpace {ξ : ℂ → Vec} (hξ : ξ ∈ P.sections) :
    P.operator ξ ∈ P.imageSpace :=
  ⟨ξ, hξ, 0, by simp⟩

theorem image_mem_imageSpace (j : Fin P.unknowns) : P.image j ∈ P.imageSpace :=
  ⟨0, (discSectionSpace P.puncture P.frame P.radial).zero_mem, Pi.single j 1, by
    simp [operator, dbarOperator_zero, Pi.single_apply, ite_smul]⟩

/-- If the operator for a larger weight is onto with added right-hand sides that the problem takes,
then the problem takes all smooth right-hand sides with compact support. -/
theorem IsSolvedBy.openTests_le (S : P.IsSolvedBy X w m) (hX : P.IsMarkedBy X)
    (hw' : IsWeight X C w') (hww : ∀ z ∈ upperHalf \ X, w z ≤ c * w' z) {U Q : Type*} [Fintype U]
    {ψ : U → ℂ → Vec} (hψ : ∀ j, ψ j ∈ discTargets P.puncture ∧ ψ j ∈ P.imageSpace)
    {f : Q → ℂ →₀ (Vec →L[ℝ] ℝ)} (h : (⟨X, w', fun s => (P.frame s).range, P.potential, ψ, f⟩ :
      BorderedOperator 3 U Q).IsOnto) : openTests Vec ≤ P.imageSpace := by
  intro g hg
  obtain ⟨C, hw⟩ := S.isWeight
  obtain ⟨B, hB⟩ := S.exists_norm_potential_le
  have hgm := IsSolvedBy.memLp_openTests hX hw' hg
  obtain ⟨ξ, y, hξ⟩ := h hgm.toLp
  obtain ⟨i, j, -, -, -, hj, hij⟩ := ScaledHalfPlane.exists_inclusion hX.1 hX.1 hw' hw
    (c := max 1 c) (le_max_left _ _) (fun z hz => by
      rw [Finset.union_self] at hz
      have hs := (ScaledHalfPlane.scale_pos hX.1.1 hz.2).le
      refine ⟨(hww z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (hw'.pos z hz).le), ?_, ?_⟩ <;> exact le_mul_of_one_le_left hs (le_max_left _ _))
    fun s => (P.frame s).range
  have hb w := ScaledHalfPlane.isBoundedField_symbol (w := w) hX.1 S.continuousOn_potential hB
  have hsum : ∑ j, y j • ψ j ∈ discTargetSpace P.puncture :=
    sum_mem fun j _ => Submodule.smul_mem _ _ (hψ j).1
  obtain ⟨v, hv, hvf, -⟩ := S.exists_solution (g - ∑ j, y j • ψ j)
    ((discTargetSpace P.puncture).sub_mem (openTests_le_discTargetSpace P.puncture hg) hsum) (i ξ)
    (by
      refine (ScaledHalfPlane.ae_area_iff hX.1 hw).2 ?_
      rw [hij P.potential (hb _) (hb _) ξ]
      filter_upwards [hj (P.weightedOperator X w' ξ), (ScaledHalfPlane.ae_area_iff hX.1 hw').1 hξ,
        (ScaledHalfPlane.ae_area_iff hX.1 hw').1 hgm.coeFn_toLp,
        (ScaledHalfPlane.ae_area_iff hX.1 hw').1 (ScaledHalfPlane.ae_mem_area X w')]
        with z h1 h2 h3 hz
      rw [h1, div_self (ScaledHalfPlane.scale_pos hX.1.1 hz.2).ne', one_smul, Pi.sub_apply,
        smul_sub, ← h3, h2, Finset.sum_apply]
      simp)
  rw [eq_sub_iff_add_eq] at hvf
  exact hvf ▸ add_mem (operator_mem_imageSpace hv)
    (sum_mem fun j _ => Submodule.smul_mem _ _ (hψ j).2)

/-- **Regularity in weighted spaces.**  In the spaces of sections that decay at all ends the problem
is Fredholm, and it is regular if it is onto there with added right-hand sides that it takes. -/
theorem HasIndex.exists_isRegular (h : P.HasIndex m) (hX : P.IsMarkedBy X) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, (P.weightedOperator X (endWeight X δ δ)).IsFredholm ∧
      ∀ {U Q : Type} [Fintype U] {ψ : U → ℂ → Vec} {f : Q → ℂ →₀ (Vec →L[ℝ] ℝ)},
        (∀ j, ψ j ∈ discTargets P.puncture ∧ ψ j ∈ P.imageSpace) →
          (⟨X, endWeight X δ δ, fun s => (P.frame s).range, P.potential, ψ, f⟩ :
            BorderedOperator 3 U Q).IsOnto → P.IsRegular := by
  obtain ⟨δ₁, hδ₁, h1⟩ := h.exists_isSolvedBy hX
  obtain ⟨-, -, Φ, T, n, hΦ, hT, -⟩ := id h
  obtain ⟨δ₂, hδ₂, h2⟩ := hΦ.exists_index hX hT
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ => ⟨?_, fun {U Q} _ {ψ f} hψ ho g hg => ?_⟩⟩
  · exact (h2 δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ δ (by
      rw [two_mul, add_sub_cancel_right, abs_of_pos hδ.1]
      exact hδ.2.trans_le (min_le_right _ _)) (by linarith [hδ.1])).1
  · obtain ⟨C, hw⟩ := Gluing.isWeight_endWeight hX.1 δ δ
    obtain ⟨v, hv, g', hg', rfl⟩ := h.exists_add_openTests hg
    refine add_mem (operator_mem_imageSpace hv) ((h1 δ ⟨hδ.1,
      hδ.2.trans_le (min_le_left _ _)⟩).openTests_le (c := 1) hX hw (fun z hz => ?_) hψ ho hg')
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by nlinarith [sq_nonneg ‖z‖]) hδ.1.le)
        (Real.rpow_nonneg (ScaledHalfPlane.scale_pos hX.1.1 hz.2).le _)

end KnotContact.DiscProblem

end
