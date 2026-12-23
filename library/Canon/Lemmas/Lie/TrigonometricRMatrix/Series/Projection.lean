import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopCayley
import Mathlib.LinearAlgebra.Projection

/-!
# The projections of a periodic grading

For a periodic grading with a nondegenerate form that pairs only opposite degrees, each degree `n`
has the other residues modulo the period as a complement, whence a projection to the degree `n`.

## Main definitions

* `LieAlgebra.gradingProj`: the projection to a degree.

## Main results

* `LieAlgebra.IsPeriodicGrading.gradingProj_apply`: its value on homogeneous vectors.
* `LieAlgebra.IsPeriodicGrading.sum_gradingProj`: the projections of one period add up to `1`.
* `LieAlgebra.IsPeriodicGrading.gradingProj_lie`: the projections of a bracket.
* `LieAlgebra.IsPeriodicGrading.form_gradingProj`: the adjoint is the opposite projection.
-/

noncomputable section

open Module Submodule

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

open Classical in
/-- The projection to the degree `n` along the degrees that are not congruent to `n` modulo `N`. -/
def gradingProj (N : ℕ) (V : ℤ → Submodule K L) (n : ℤ) : Module.End K L :=
  if h : IsCompl (V n) (⨆ (m) (_ : ¬(N : ℤ) ∣ m - n), V m) then (V n).projection _ h else 0

theorem gradingProj_mem (N : ℕ) (V : ℤ → Submodule K L) (n : ℤ) (x : L) :
    gradingProj N V n x ∈ V n := by
  rw [gradingProj]
  split
  · exact projection_apply_mem _ x
  · simp

namespace IsPeriodicGrading

variable {B : LinearMap.BilinForm K L} {N : ℕ} {V : ℤ → Submodule K L}

/-- Two linear maps that agree on every degree are equal. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module K M] (hV : IsPeriodicGrading B N V)
    {f f' : L →ₗ[K] M} (h : ∀ m, ∀ x ∈ V m, f x = f' x) : f = f' := by
  refine LinearMap.ext fun x ↦ ?_
  have hx : x ∈ ⨆ m, V m := by rw [hV.iSup_eq_top]; trivial
  induction hx using Submodule.iSup_induction' with
  | mem m u hu => exact h m u hu
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]

theorem isCompl_degree (hV : IsPeriodicGrading B N V) (hB : B.Nondegenerate) (n : ℤ) :
    IsCompl (V n) (⨆ (m) (_ : ¬(N : ℤ) ∣ m - n), V m) := by
  refine ⟨disjoint_def.mpr fun x hx hx' ↦ hV.eq_zero_of_orthogonal hB hx fun y hy ↦ ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · have h : (⨆ (m) (_ : ¬(N : ℤ) ∣ m - n), V m) ≤ LinearMap.ker (B.flip y) :=
      iSup₂_le fun m hm u hu ↦ hV.form_eq_zero (by rwa [← sub_eq_add_neg]) hu hy
    exact h hx'
  · rw [← hV.iSup_eq_top]
    refine iSup_le fun m ↦ ?_
    by_cases hm : (N : ℤ) ∣ m - n
    · exact le_sup_of_le_left (hV.eq_of_dvd hm).le
    · exact le_sup_of_le_right (le_iSup₂_of_le m hm le_rfl)

/-- The projection on a homogeneous vector. -/
theorem gradingProj_apply (hV : IsPeriodicGrading B N V) (hB : B.Nondegenerate) {m n : ℤ} {x : L}
    (hx : x ∈ V m) : gradingProj N V n x = if (N : ℤ) ∣ m - n then x else 0 := by
  rw [gradingProj, dif_pos (hV.isCompl_degree hB n)]
  split_ifs with h
  · exact projection_apply_of_mem_left _ (by rwa [← hV.eq_of_dvd h])
  · exact projection_apply_of_mem_right _ (mem_iSup_of_mem m (mem_iSup_of_mem h hx))

theorem gradingProj_apply_self (hV : IsPeriodicGrading B N V) (hB : B.Nondegenerate) {n : ℤ}
    {x : L} (hx : x ∈ V n) : gradingProj N V n x = x := by
  rw [hV.gradingProj_apply hB hx, if_pos (by simp)]

/-- The projections are periodic. -/
theorem gradingProj_eq_of_dvd (hV : IsPeriodicGrading B N V) (hB : B.Nondegenerate) {m n : ℤ}
    (h : (N : ℤ) ∣ m - n) : gradingProj N V m = gradingProj N V n := by
  refine hV.hom_ext fun k x hx ↦ ?_
  rw [hV.gradingProj_apply hB hx, hV.gradingProj_apply hB hx]
  have : (N : ℤ) ∣ k - m ↔ (N : ℤ) ∣ k - n :=
    ⟨fun h' ↦ by simpa using dvd_add h' h, fun h' ↦ by simpa using dvd_sub h' h⟩
  simp only [this]

/-- The projections of one period add up to the identity. -/
theorem sum_gradingProj (hV : IsPeriodicGrading B N V) (hB : B.Nondegenerate) :
    ∑ j ∈ Finset.range N, gradingProj N V j = 1 := by
  refine hV.hom_ext fun k x hx ↦ ?_
  have hN : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero hV.ne_zero
  have hmem : (k % N).toNat ∈ Finset.range N := by
    rw [Finset.mem_range]
    have := Int.emod_lt_of_pos k hN
    omega
  rw [LinearMap.sum_apply, Module.End.one_apply, Finset.sum_eq_single_of_mem _ hmem]
  · rw [hV.gradingProj_apply hB hx, if_pos]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg k hN.ne')]
    exact Int.dvd_self_sub_emod
  · intro j hj hne
    rw [hV.gradingProj_apply hB hx, if_neg]
    intro h
    refine hne ?_
    rw [Finset.mem_range] at hj
    have : k % N = (j : ℤ) % N := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.emod_eq_zero_of_dvd h)
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
    simp

/-- A projection of a bracket with a homogeneous vector. -/
theorem gradingProj_lie (hV : IsPeriodicGrading B N V) (hB : B.Nondegenerate) {i j : ℤ} {v : L}
    (hv : v ∈ V j) (w : L) :
    gradingProj N V i ⁅v, w⁆ = ⁅v, gradingProj N V (i - j) w⁆ := by
  refine LinearMap.congr_fun (hV.hom_ext (f := gradingProj N V i ∘ₗ ad K L v)
    (f' := ad K L v ∘ₗ gradingProj N V (i - j)) fun k u hu ↦ ?_) w
  simp only [LinearMap.comp_apply, ad_apply]
  rw [hV.gradingProj_apply hB (hV.lie_mem hv hu), hV.gradingProj_apply hB hu,
    show k - (i - j) = j + k - i by ring]
  split_ifs <;> simp

/-- The adjoint of a projection is the opposite projection. -/
theorem form_gradingProj (hV : IsPeriodicGrading B N V) (hB : B.Nondegenerate) (n : ℤ) (x y : L) :
    B (gradingProj N V n x) y = B x (gradingProj N V (-n) y) := by
  refine LinearMap.congr_fun (LinearMap.congr_fun (hV.hom_ext (f := B ∘ₗ gradingProj N V n)
    (f' := B.compl₂ (gradingProj N V (-n))) fun a u hu ↦ hV.hom_ext fun b v hv ↦ ?_) x) y
  rw [LinearMap.comp_apply, LinearMap.compl₂_apply, hV.gradingProj_apply hB hu,
    hV.gradingProj_apply hB hv]
  by_cases hab : (N : ℤ) ∣ a + b
  · have : (N : ℤ) ∣ a - n ↔ (N : ℤ) ∣ b - -n :=
      ⟨fun h ↦ by simpa [add_comm, add_left_comm, sub_eq_add_neg] using dvd_sub hab h,
        fun h ↦ by
          rw [show a - n = a + b - (b - -n) by ring]
          exact dvd_sub hab h⟩
    by_cases hb : (N : ℤ) ∣ b - -n
    · rw [if_pos (this.mpr hb), if_pos hb]
    · rw [if_neg (mt this.mp hb), if_neg hb]
      simp
  · have h0 := hV.form_eq_zero hab hu hv
    split_ifs <;> simp [h0]

end IsPeriodicGrading

end LieAlgebra
