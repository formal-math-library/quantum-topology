/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MatrixFactorization.Equivariant.Category

/-!
# Corrections raise a level of the eigenvectors of the torus

The corrections of an equivariant factorization raise a filtration by subrepresentations.  If some
element of `G × T^ℓ × T_sc` has distinct eigenvalues on a basis, then these subrepresentations are
spanned by basis vectors, and every correction maps a basis vector to a combination of others of a
higher level.

## Main results

* `FurtherNotions.MixedCorrections.exists_level`: the level.
-/

noncomputable section

open MatrixFactorization

namespace FurtherNotions.MixedCorrections

/-- A subspace that is stable under an operator with distinct eigenvalues contains each eigenvector
that occurs in one of its elements. -/
theorem mem_of_repr_ne_zero {V I : Type*} [AddCommGroup V] [Module ℂ V] [Fintype I]
    (e : Module.Basis I ℂ V) {T : V →ₗ[ℂ] V} {c : I → ℂ} (hc : Function.Injective c)
    (hT : ∀ i, T (e i) = c i • e i) {Φ : Submodule ℂ V} (hΦ : ∀ v ∈ Φ, T v ∈ Φ) {v : V}
    (hv : v ∈ Φ) {i : I} (hi : e.repr v i ≠ 0) : e i ∈ Φ := by
  classical
  have hrepr : ∀ v j, e.repr (T v) j = c j * e.repr v j := fun v j =>
    LinearMap.congr_fun (f := e.coord j ∘ₗ T) (g := c j • e.coord j) (e.ext fun k => by
      rcases eq_or_ne k j with rfl | h
      · simp [hT]
      · simp [hT, h]) v
  have key : ∀ s : Finset I, i ∉ s → ∃ w ∈ Φ, e.repr w i ≠ 0 ∧ ∀ j ∈ s, e.repr w j = 0 := by
    intro s
    induction s using Finset.induction with
    | empty => exact fun _ => ⟨v, hv, hi, by simp⟩
    | insert k s hk ih =>
      intro h
      rw [Finset.mem_insert, not_or] at h
      obtain ⟨w, hw, hwi, hws⟩ := ih h.2
      have hr : ∀ j, e.repr (T w - c k • w) j = (c j - c k) * e.repr w j := fun j => by
        simp [hrepr, sub_mul]
      refine ⟨T w - c k • w, sub_mem (hΦ w hw) (Φ.smul_mem _ hw), ?_, fun j hj => ?_⟩
      · rw [hr]
        exact mul_ne_zero (sub_ne_zero.2 (hc.ne h.1)) hwi
      · rw [hr]
        rcases Finset.mem_insert.1 hj with rfl | hj
        · simp
        · rw [hws j hj, mul_zero]
  obtain ⟨w, hw, hwi, hw0⟩ := key (Finset.univ.erase i) (Finset.notMem_erase i _)
  have hwe : w = e.repr w i • e i := e.ext_elem fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simp
    · rw [hw0 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)]
      simp [Finsupp.single_eq_of_ne hj]
  rw [hwe] at hw
  exact (Φ.smul_mem_iff hwi).1 hw

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {graded : Bool}

/-- On a basis of eigenvectors with distinct eigenvalues for an element of the group there is a
level that all corrections raise. -/
theorem exists_level (X : MixedFactorization S F graded) {I : Type*} [Fintype I]
    (e : Module.Basis I ℂ X.carrier) {h : EquivGroup G n ℓ} {c : I → ℂ}
    (hc : Function.Injective c) (he : ∀ i, X.rep h (e i) = c i • e i) :
    ∃ level : I → ℕ, ∀ T ≠ ∅, ∀ z i j, e.repr (X.diff T z (e i)) j ≠ 0 → level i < level j := by
  classical
  obtain ⟨N, Φ, h0, hN, hanti, hrep, -, hT⟩ := X.filtered
  refine ⟨fun i => Nat.findGreatest (fun k => e i ∈ Φ k) N, fun T hT' z i j hij => ?_⟩
  have hi : e i ∈ Φ (Nat.findGreatest (fun k => e i ∈ Φ k) N) :=
    Nat.findGreatest_spec (P := fun k => e i ∈ Φ k) (Nat.zero_le N) (by rw [h0]; trivial)
  have hj := mem_of_repr_ne_zero e hc he (hrep _ h) (hT T hT' z _ _ hi) hij
  refine Nat.lt_of_succ_le (Nat.le_findGreatest ?_ hj)
  by_contra hlt
  have h1 := hanti (not_le.1 hlt).le hj
  rw [hN, Submodule.mem_bot] at h1
  exact e.ne_zero j h1

end FurtherNotions.MixedCorrections
