import Canon.Lemmas.FurtherNotions.FredholmPaths.Parity

/-!
# Families of surjective operators of a Hilbert space

An operator `u` of a real Hilbert space is surjective if and only if `u u†` is invertible.  So the
surjective operators are open, and a continuous family of them has a continuous right inverse and
a continuous family of orthogonal projections to the kernels.  A family of Fredholm operators over a
compact space becomes surjective after enough shifts to the left.

## Main results

* `KTheory.isUnit_mul_adjoint_iff`: surjectivity.
* `KTheory.exists_forall_surjective_shift`: shifting a family of Fredholm operators.
-/

open Topology Set Filter ContinuousLinearMap
open FurtherNotions (seqTail consZero continuous_ringInverse)
open KTheory (RealHilbert)
open scoped InnerProductSpace

noncomputable section

namespace KTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- An operator is surjective if and only if its product with its adjoint is invertible. -/
theorem isUnit_mul_adjoint_iff {u : H →L[ℝ] H} :
    IsUnit (u * adjoint u) ↔ Function.Surjective u := by
  constructor
  · intro h y
    exact ⟨adjoint u (Ring.inverse (u * adjoint u) y), congr($(Ring.mul_inverse_cancel _ h) y)⟩
  · intro h
    obtain ⟨C, hC, hu⟩ := u.exists_preimage_norm_le h
    refine isUnit_of_forall_le_norm_inner_map _ (c := ⟨(C ^ 2)⁻¹, by positivity⟩)
      (show (0 : ℝ) < (C ^ 2)⁻¹ by positivity) fun y => ?_
    obtain ⟨x, hx, hxy⟩ := hu y
    have h1 : ‖y‖ * ‖y‖ ≤ C * ‖y‖ * ‖adjoint u y‖ := by
      calc ‖y‖ * ‖y‖ = ⟪x, adjoint u y⟫_ℝ := by
            rw [← real_inner_self_eq_norm_mul_norm, adjoint_inner_right, hx]
        _ ≤ ‖x‖ * ‖adjoint u y‖ := real_inner_le_norm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hxy (norm_nonneg _)
    have h2 : ‖y‖ ≤ C * ‖adjoint u y‖ := by
      rcases (norm_nonneg y).eq_or_lt with h0 | h0
      · rw [← h0]
        positivity
      · exact le_of_mul_le_mul_left (by linarith) h0
    have h3 : ⟪(u * adjoint u) y, y⟫_ℝ = ‖adjoint u y‖ ^ 2 := by
      rw [mul_apply_eq_comp, ← adjoint_inner_right, real_inner_self_eq_norm_sq]
    rw [h3, Real.norm_of_nonneg (by positivity)]
    show ‖y‖ ^ 2 * (C ^ 2)⁻¹ ≤ _
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← mul_pow, mul_comm]
    exact pow_le_pow_left₀ (norm_nonneg y) h2 2

/-- The orthogonal projection to the kernel of a surjective operator. -/
theorem starProjection_ker_eq {u : H →L[ℝ] H} (h : IsUnit (u * adjoint u)) :
    u.ker.starProjection = 1 - adjoint u * Ring.inverse (u * adjoint u) * u := by
  ext1 x
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ fun y hy => ?_
  · show u (x - adjoint u (Ring.inverse (u * adjoint u) (u x))) = 0
    rw [map_sub, sub_eq_zero]
    exact congr($(Ring.mul_inverse_cancel _ h) (u x)).symm
  · show ⟪y, x - (x - adjoint u (Ring.inverse (u * adjoint u) (u x)))⟫_ℝ = 0
    rw [sub_sub_cancel, adjoint_inner_right, show u y = 0 from hy, inner_zero_left]

section Family

variable {Y : Type*} [TopologicalSpace Y] {B : Y → H →L[ℝ] H}

/-- A continuous family of surjective operators has a continuous right inverse, and the orthogonal
projections to the kernels vary continuously. -/
theorem exists_continuous_rightInverse (hB : Continuous B) (h : ∀ y, Function.Surjective (B y)) :
    ∃ R : Y → H →L[ℝ] H, Continuous R ∧ (∀ y, B y * R y = 1) ∧
      (∀ y, (B y).ker.starProjection = 1 - R y * B y) ∧
        Continuous fun y => (B y).ker.starProjection := by
  have hu y := isUnit_mul_adjoint_iff.2 (h y)
  have ha : Continuous fun y => adjoint (B y) := by fun_prop
  have hi := continuous_ringInverse (hB.mul ha) hu
  have hR := ha.mul hi
  refine ⟨_, hR, fun y => ?_, fun y => starProjection_ker_eq (hu y), ?_⟩
  · exact (mul_assoc _ _ _).symm.trans (Ring.mul_inverse_cancel _ (hu y))
  · exact (continuous_const.sub (hR.mul hB)).congr fun y => (starProjection_ker_eq (hu y)).symm

end Family

/-! ### Shifts -/

/-- Shifts of square-summable sequences to the left. -/
theorem seqTail_pow_apply (n k : ℕ) (x : RealHilbert) : (seqTail ^ n) x k = x (k + n) := by
  induction n generalizing k x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih]
    exact congrArg x (by omega)

/-- The shift to the right is a right inverse of the shift to the left. -/
theorem seqTail_mul_consZero : (seqTail * consZero : RealHilbert →L[ℝ] RealHilbert) = 1 := by
  ext x k
  rfl

/-- The same for powers. -/
theorem seqTail_pow_mul_consZero_pow (n : ℕ) :
    (seqTail ^ n * consZero ^ n : RealHilbert →L[ℝ] RealHilbert) = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ, mul_assoc, ← mul_assoc (_ ^ n), ih, one_mul,
      seqTail_mul_consZero]

/-- A Fredholm operator becomes surjective after enough shifts to the left. -/
theorem exists_surjective_shift {u : RealHilbert →L[ℝ] RealHilbert} (hu : IsFredholm u) :
    ∃ n : ℕ, Function.Surjective (seqTail ^ n * u : RealHilbert →L[ℝ] RealHilbert) := by
  have := hu.finite_coker
  let L (n : ℕ) : RealHilbert →L[ℝ] RealHilbert := seqTail ^ n
  let K : ℕ →o Submodule ℝ (RealHilbert ⧸ u.range) :=
    { toFun := fun n => (L n).ker.map u.range.mkQ
      monotone' := monotone_nat_of_le_succ fun n => Submodule.map_mono fun x hx => by
        show (seqTail ^ (n + 1)) x = 0
        rw [pow_succ', mul_apply_eq_comp, show (seqTail ^ n) x = 0 from hx, map_zero] }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance K
  have hcl : IsClosed ((K n).comap u.range.mkQ : Set RealHilbert) :=
    Submodule.isClosed_mono_of_finiteDimensional_quotient hu.isClosed_range fun x hx => by
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hx]
      exact zero_mem _
  have hsingle (i : ℕ) (a : ℝ) : lp.single 2 i a ∈ (K n).comap u.range.mkQ := by
    have h1 : (lp.single 2 i a : RealHilbert) ∈ (L (i + 1)).ker := lp.ext <| funext fun k => by
      show (seqTail ^ (i + 1)) (lp.single 2 i a) k = 0
      rw [seqTail_pow_apply]
      exact lp.single_apply_ne (E := fun _ => ℝ) 2 i a (by omega)
    have h2 := K.monotone (le_max_right n (i + 1)) (Submodule.mem_map_of_mem h1)
    rwa [← hn _ (le_max_left n (i + 1))] at h2
  have hmem : ∀ x : RealHilbert, x ∈ (K n).comap u.range.mkQ := fun x =>
    hcl.mem_of_tendsto (lp.hasSum_single (by simp) x) (Eventually.of_forall fun s =>
      Submodule.sum_mem _ fun i _ => hsingle i (x i))
  refine ⟨n, fun y => ?_⟩
  obtain ⟨v, hv, hvx⟩ := hmem ((consZero ^ n) y)
  obtain ⟨x, hx⟩ := (Submodule.Quotient.eq _).1 hvx.symm
  refine ⟨x, ?_⟩
  show (seqTail ^ n) (u x) = y
  rw [show u x = (consZero ^ n) y - v from hx, map_sub, show (seqTail ^ n) v = 0 from hv, sub_zero]
  exact congr($(seqTail_pow_mul_consZero_pow n) y)

/-- More shifts do no harm. -/
theorem surjective_shift_of_le {u : RealHilbert →L[ℝ] RealHilbert} {m n : ℕ} (hmn : m ≤ n)
    (hm : Function.Surjective (seqTail ^ m * u : RealHilbert →L[ℝ] RealHilbert)) :
    Function.Surjective (seqTail ^ n * u : RealHilbert →L[ℝ] RealHilbert) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hmn
  have hk : Function.Surjective (seqTail ^ k : RealHilbert →L[ℝ] RealHilbert) := fun z =>
    ⟨_, congr($(seqTail_pow_mul_consZero_pow k) z)⟩
  rw [pow_add, mul_assoc]
  exact hk.comp hm

/-- A family of Fredholm operators over a compact space becomes surjective after enough shifts. -/
theorem exists_forall_surjective_shift {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {T : Y → RealHilbert →L[ℝ] RealHilbert} (hT : Continuous T) (h : ∀ y, IsFredholm (T y)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ y,
      Function.Surjective (seqTail ^ n * T y : RealHilbert →L[ℝ] RealHilbert) := by
  choose m hm using fun y => exists_surjective_shift (h y)
  have hopen (n : ℕ) : IsOpen {y | Function.Surjective
      (seqTail ^ n * T y : RealHilbert →L[ℝ] RealHilbert)} := by
    simp only [← isUnit_mul_adjoint_iff]
    exact Units.isOpen.preimage (by fun_prop)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ (fun y => hopen (m y)) fun y _ =>
    mem_iUnion.2 ⟨y, hm y⟩
  refine ⟨t.sup m, fun n hn y => ?_⟩
  obtain ⟨z, hz, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  exact surjective_shift_of_le ((Finset.le_sup hz).trans hn) hy

end KTheory
