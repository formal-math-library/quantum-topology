/-
Framings that are positive on given solutions.
-/
import Canon.InstantonFloer.Framing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Solutions oriented by framings

If the equations of a framing of a linear map have a positive determinant on some of its solutions,
these span all of them.  So whether it is positive on others is a matter of a determinant.

## Main results

* `FurtherTheory.exists_eq_sum_of_det_pos`: the solutions are combinations.
* `FurtherTheory.det_pos_of_eq_sum`: combinations on which the framing is positive, too.
-/

open SingularInstanton Matrix

noncomputable section

namespace FurtherTheory

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {D : U → T}
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {k : ℕ} {v w : Fin k → U}
  {b : Border U T} (hb : b.IsFraming D U0 T0 Q0)
include hb

private theorem sum_of_isFraming (hw : ∀ j, w j ∈ U0) (c : Fin k → ℝ) :
    b.Q (∑ j, c j • w j) = ∑ j, c j • b.Q (w j) := by
  have h (s : Finset (Fin k)) : b.Q (∑ j ∈ s, c j • w j) = ∑ j ∈ s, c j • b.Q (w j) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hb.2.2.2.1 0 0 U0.zero_mem
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, ← hb.2.2.2.1 _ _ (hw a)]
      exact hb.2.2.1 _ (U0.smul_mem _ (hw a)) _ (U0.sum_mem fun j _ => U0.smul_mem _ (hw j))
  exact h Finset.univ

/-- **The solutions on which a framing is positive span the solutions.** -/
theorem exists_eq_sum_of_det_pos (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hw : ∀ j, w j ∈ U0 ∧ D (w j) = 0)
    (hp : ∃ h : b.n = k, 0 < (Matrix.of fun i j : Fin k => b.Q (w j) (Fin.cast h.symm i)).det)
    {u : U} (hu : u ∈ U0) (h0 : D u = 0) : ∃ c : Fin k → ℝ, u = ∑ j, c j • w j := by
  obtain ⟨rfl, hp⟩ := hp
  set B := Matrix.of fun i j : Fin b.n => b.Q (w j) i with hB'
  have hB : IsUnit B.det := hp.ne'.isUnit
  set c := B⁻¹ *ᵥ b.Q u
  have hs : ∑ j, c j • w j ∈ U0 := U0.sum_mem fun j _ => U0.smul_mem _ (hw j).1
  refine ⟨c, sub_eq_zero.1 ?_⟩
  have h1 : D (u - ∑ j, c j • w j) = 0 := by
    let L := hD.mk' _
    have h2 : L (⟨u, hu⟩ - ∑ j, c j • ⟨w j, (hw j).1⟩) = 0 := by
      rw [map_sub, map_sum, show L ⟨u, hu⟩ = 0 from h0, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun j _ => by
        rw [map_smul, show L ⟨w j, (hw j).1⟩ = 0 from (hw j).2, smul_zero]
    rw [← h2]
    exact congrArg D (by simp)
  have h2 : b.Q (u - ∑ j, c j • w j) = 0 := by
    have h3 := hb.2.2.1 _ (U0.sub_mem hu hs) _ hs
    rw [sub_add_cancel, sum_of_isFraming hb fun j => (hw j).1] at h3
    have h4 : ∑ j, c j • b.Q (w j) = b.Q u := by
      have h5 : B *ᵥ c = b.Q u := by rw [mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec]
      rw [← h5]
      ext i
      simp [mulVec, dotProduct, hB', mul_comm]
    rwa [h4, right_eq_add] at h3
  refine congrArg Prod.fst ((hb.2.2.2.2 0 T0.zero_mem 0).unique (y₁ := (_, 0)) (y₂ := (0, 0))
    ⟨U0.sub_mem hu hs, Prod.ext ?_ ?_⟩ ⟨U0.zero_mem, Prod.ext ?_ ?_⟩)
  · simpa [Border.extend] using h1
  · simpa [Border.extend] using h2
  · simpa [Border.extend] using (hD.mk' _).map_zero
  · simpa [Border.extend] using hb.2.2.2.1 0 0 U0.zero_mem

/-- A framing that is positive on some vectors is positive on their combinations with positive
determinant. -/
theorem det_pos_of_eq_sum (hw : ∀ j, w j ∈ U0)
    (hp : ∃ h : b.n = k, 0 < (Matrix.of fun i j : Fin k => b.Q (w j) (Fin.cast h.symm i)).det)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : 0 < A.det) (hv : ∀ j, v j = ∑ i, A i j • w i) :
    ∃ h : b.n = k, 0 < (Matrix.of fun i j : Fin k => b.Q (v j) (Fin.cast h.symm i)).det := by
  obtain ⟨rfl, hp⟩ := hp
  refine ⟨rfl, ?_⟩
  have h : (Matrix.of fun i j : Fin b.n => b.Q (v j) (Fin.cast rfl i)) =
      (Matrix.of fun i j : Fin b.n => b.Q (w j) (Fin.cast rfl i)) * A := by
    ext i j
    simp [Matrix.mul_apply, hv, sum_of_isFraming hb hw, mul_comm]
  rw [h, det_mul]
  exact mul_pos hp hA

end FurtherTheory
