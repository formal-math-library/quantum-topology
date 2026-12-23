/-
Where the currents through the boundary of a half plane live.
-/
import Canon.Quantum.Lattice.KuboHall
import Mathlib.Analysis.Real.Sqrt

/-!
# The support of the boundary currents

A conserving term has a current through the boundary of a half plane only if its set has sites on
both sides, so all its sites are within its diameter of the boundary line.

* `FurtherTheory.abs_le_of_boundaryCurrent_ne_zero`: the bound.
-/

open Quantum.Lattice

namespace FurtherTheory

variable {d : (Fin 2 → ℤ) → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}

/-- The sets of the nonzero currents of conserving terms of diameter at most `R` lie within `R`
of the boundary line. -/
theorem abs_le_of_boundaryCurrent_ne_zero (hι : IsQuasiLocalAlgebra d ι)
    {P : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X} {Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j}} {R : ℝ}
    (hR : ∀ Z, P Z ≠ 0 → ∀ x ∈ Z, ∀ y ∈ Z,
      Real.sqrt (∑ k, ((x k - y k : ℤ) : ℝ) ^ 2) ≤ R)
    {k : Fin 2} {Z : Finset (Fin 2 → ℤ)} (hc : Commute (regionCharge hι Q Z) (ι Z (P Z)))
    (hne : boundaryCurrent hι P Q {x | 0 ≤ x k} Z ≠ 0) (x : Fin 2 → ℤ) (hx : x ∈ Z) :
    |(x k : ℝ)| ≤ R := by
  classical
  have hP : P Z ≠ 0 := fun h => hne (by simp [boundaryCurrent, h])
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ Z, 0 ≤ y k := by
    by_contra h
    push Not at h
    refine hne ?_
    have hf : ∀ i : DecidablePred fun w => w ∈ ({w | 0 ≤ w k} : Set (Fin 2 → ℤ)),
        @Finset.filter _ _ i Z = ∅ := fun i =>
      Finset.filter_eq_empty_iff.2 fun w hw hw' => not_le.2 (h w hw) hw'
    rw [boundaryCurrent, hf, regionCharge, Finset.sum_empty]
    simp
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Z, z k < 0 := by
    by_contra h
    push Not at h
    refine hne ?_
    have hf : ∀ i : DecidablePred fun w => w ∈ ({w | 0 ≤ w k} : Set (Fin 2 → ℤ)),
        @Finset.filter _ _ i Z = Z := fun i => Finset.filter_eq_self.2 h
    rw [boundaryCurrent, hf, hc.eq, sub_self, smul_zero]
  have hdist : ∀ w ∈ Z, |(x k : ℝ) - (w k : ℝ)| ≤ R := fun w hw => by
    have h1 : |((x k - w k : ℤ) : ℝ)| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ((x i - w i : ℤ) : ℝ) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ k))).trans (hR Z hP x hx w hw)
    exact_mod_cast h1
  have hy1 : (0 : ℝ) ≤ y k := by exact_mod_cast hy0
  have hz1 : (z k : ℝ) ≤ 0 := by exact_mod_cast hz0.le
  have hb := abs_le.1 (hdist y hy)
  have hc' := abs_le.1 (hdist z hz)
  exact abs_le.2 ⟨by linarith, by linarith⟩

end FurtherTheory
