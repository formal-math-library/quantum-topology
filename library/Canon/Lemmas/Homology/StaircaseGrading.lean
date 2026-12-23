/-
Homogeneous staircase cycles.
-/
import Canon.Lemmas.GridConcordance.Invariance.LevelQuasiIso
import Canon.Lemmas.Homology.StaircaseCycle

/-!
# Homogeneous staircase cycles

In a graded complex whose differential lowers the degree by one and whose element `u` lowers it by
two, the components of degrees `D + 2 k` of `y k` and `D + 2 k + 1` of `x k` of a staircase cycle
form a staircase cycle, with total the component of degree `D` of the total.

## Main results

* `Homology.staircaseTotal_mem`: the degree of the total.
* `Homology.IsStaircaseCycle.exists_homogeneous`: the component of a staircase cycle.
-/

open GridConcordance

namespace Homology

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {d : M →ₗ[R] M} {u : R}
  {L L' : ℕ → Submodule R M} {n : ℕ} {y x : ℕ → M} {g : ℤ → AddSubgroup M} {D : ℤ}

/-- The powers of `u` lower the degree by twice the exponent. -/
theorem pow_smul_mem (hu : ∀ e, ∀ a ∈ g e, u • a ∈ g (e - 2)) (k : ℕ) (e : ℤ) {a : M}
    (ha : a ∈ g e) : u ^ k • a ∈ g (e - 2 * k) := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [pow_succ', mul_smul]
    convert hu _ _ ih using 2
    push_cast; ring

/-- The total of a sequence with `y k` of degree `D + 2 k` has degree `D`. -/
theorem staircaseTotal_mem (hu : ∀ e, ∀ a ∈ g e, u • a ∈ g (e - 2))
    (hy : ∀ k : ℕ, y k ∈ g (D + 2 * k)) : staircaseTotal u n y ∈ g D :=
  sum_mem fun k _ => by simpa using pow_smul_mem hu k _ (hy k)

/-- **The homogeneous component of a staircase cycle.** -/
theorem IsStaircaseCycle.exists_homogeneous (h : IsStaircaseCycle d u L L' n y x)
    (hg : iSupIndep g) (hL : ∀ k, (L k).toAddSubgroup ≤ ⨆ e, (L k).toAddSubgroup ⊓ g e)
    (hL' : ∀ k, (L' k).toAddSubgroup ≤ ⨆ e, (L' k).toAddSubgroup ⊓ g e)
    (hd : ∀ e, ∀ a ∈ g e, d a ∈ g (e - 1)) (hu : ∀ e, ∀ a ∈ g e, u • a ∈ g (e - 2)) (D : ℤ) :
    ∃ y₀ x₀, IsStaircaseCycle d u L L' n y₀ x₀ ∧ (∀ k : ℕ, y₀ k ∈ g (D + 2 * k)) ∧
      (∀ k : ℕ, x₀ k ∈ g (D + 2 * k + 1)) ∧
      staircaseTotal u n y - staircaseTotal u n y₀ ∈ otherDegrees g D := by
  classical
  have comp : ∀ (S : Submodule R M), S.toAddSubgroup ≤ (⨆ e, S.toAddSubgroup ⊓ g e) →
      ∀ (e : ℤ) (v : M) (k : ℕ), v ∈ S → (n ≤ k → v = 0) →
      ∃ w ∈ S, w ∈ g e ∧ v - w ∈ otherDegrees g e ∧ (n ≤ k → w = 0) := by
    intro S hS e v k hv hk
    by_cases hn : n ≤ k
    · exact ⟨0, zero_mem _, zero_mem _, by simp [hk hn], fun _ => rfl⟩
    · obtain ⟨w, hw, hwe, hvw⟩ := exists_mem_sub_mem_otherDegrees hS e (x := v) hv
      exact ⟨w, hw, hwe, hvw, fun h => absurd h hn⟩
  choose y₀ hy₀L hy₀g hy₀o hy₀n using fun k : ℕ =>
    comp (L k) (hL k) (D + 2 * (k : ℤ)) (y k) k (h.mem k) (h.y_eq_zero k)
  choose x₀ hx₀L hx₀g hx₀o hx₀n using fun k : ℕ =>
    comp (L' k) (hL' k) (D + 2 * (k : ℤ) + 1) (x k) k (h.mem' k) (h.x_eq_zero k)
  -- images of the other degrees
  have od : ∀ (e e' : ℤ) (v : M), e - 1 = e' → v ∈ otherDegrees g e → d v ∈ otherDegrees g e' :=
    fun e e' v he hv => by
      subst he
      exact map_mem_otherDegrees d.toAddMonoidHom (-1) hd hv
  have ou : ∀ (j : ℕ) (e e' : ℤ) (v : M), e - 2 * j = e' → v ∈ otherDegrees g e →
      u ^ j • v ∈ otherDegrees g e' := fun j e e' v he hv => by
    subst he
    exact map_mem_otherDegrees (DistribSMul.toAddMonoidHom M (u ^ j)) (-(2 * (j : ℤ)))
      (fun e a ha => pow_smul_mem hu j e ha) hv
  have ou1 : ∀ (e e' : ℤ) (v : M), e - 2 = e' → v ∈ otherDegrees g e →
      u • v ∈ otherDegrees g e' := fun e e' v he hv => by simpa using ou 1 e e' v (by simpa using he) hv
  refine ⟨y₀, x₀, ⟨hy₀L, hx₀L, fun k => ?_, ?_, fun k => ?_, hy₀n, hx₀n⟩, hy₀g, hx₀g, ?_⟩
  · refine eq_zero_of_mem_otherDegrees hg (hd _ _ (hx₀g k)) ?_
    rw [← neg_mem_iff, ← zero_sub, ← h.cycle k, ← map_sub]
    exact od _ _ _ (by ring) (hx₀o k)
  · refine sub_eq_zero.1 (eq_zero_of_mem_otherDegrees hg (e := D - 1)
      (sub_mem (by simpa using hd _ _ (hy₀g 0))
        (by convert hu _ _ (hx₀g 0) using 2; push_cast; ring)) ?_)
    have h1 := od _ (D - 1) _ (by simp) (hy₀o 0)
    have h2 := ou1 _ (D - 1) _ (by push_cast; ring) (hx₀o 0)
    rw [map_sub, h.zero] at h1
    rw [smul_sub] at h2
    convert sub_mem h2 h1 using 1
    abel
  · refine sub_eq_zero.1 (eq_zero_of_mem_otherDegrees hg (e := D + 2 * (k : ℤ) + 1)
      (sub_mem (by convert hd _ _ (hy₀g (k + 1)) using 2; push_cast; ring)
        (sub_mem (by convert hu _ _ (hx₀g (k + 1)) using 2; push_cast; ring) (hx₀g k))) ?_)
    have h1 := od _ (D + 2 * (k : ℤ) + 1) _ (by push_cast; ring) (hy₀o (k + 1))
    have h2 := ou1 _ (D + 2 * (k : ℤ) + 1) _ (by push_cast; ring) (hx₀o (k + 1))
    rw [map_sub, h.succ] at h1
    rw [smul_sub] at h2
    convert sub_mem (sub_mem h2 h1) (hx₀o k) using 1
    abel
  · rw [staircaseTotal, staircaseTotal, ← Finset.sum_sub_distrib]
    refine sum_mem fun k _ => ?_
    rw [← smul_sub]
    exact ou k _ _ _ (by ring) (hy₀o k)

end Homology
