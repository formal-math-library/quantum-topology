import Canon.Lemmas.FurtherTheory.KTheory.RealBundleMonoid
import Canon.Lemmas.KTheory.Fredholm.Surjections

/-!
# Kernel bundles

The kernels of a continuous family `B` of surjective Fredholm operators of `ℓ²` over a compact space
`Y` form a vector bundle.  It is given by a frame: continuous families of linear maps from `ℝⁿ` to
`ℓ²` and back which identify the kernels with the ranges of a field of orthogonal projections of
`ℝⁿ`.

## Main definitions

* `KTheory.KernelFrame`: such a frame.

## Main results

* `KTheory.exists_kernelFrame_of_surjective`: over a compact space there is one.
-/

open Topology Set Filter ContinuousLinearMap Matrix
open FurtherNotions (seqTail consZero)
open scoped InnerProductSpace

noncomputable section

namespace KTheory

/-- An identification of the kernels of the operators `B y` with the ranges of a continuous field of
orthogonal projections of `ℝⁿ`: maps `a` from `ℝⁿ` to the kernels and `b` from `ℓ²` to `ℝⁿ` such
that `a b` fixes the kernels and `b a` is symmetric. -/
structure KernelFrame {Y : Type*} [TopologicalSpace Y] (B : Y → RealHilbert →L[ℝ] RealHilbert)
    (n : Type*) [Fintype n] where
  /-- The maps to the kernels. -/
  a : C(Y, (n → ℝ) →L[ℝ] RealHilbert)
  /-- The maps back. -/
  b : C(Y, RealHilbert →L[ℝ] (n → ℝ))
  /-- The values lie in the kernels. -/
  map_a : ∀ y v, B y (a y v) = 0
  /-- The kernels are fixed. -/
  a_b : ∀ y x, B y x = 0 → a y (b y x) = x
  /-- The composites are symmetric. -/
  symm : ∀ y v w, b y (a y v) ⬝ᵥ w = v ⬝ᵥ b y (a y w)

/-- The first `n` entries of a sequence. -/
def firstEntries (n : ℕ) : RealHilbert →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 (i : ℕ)

/-- The sequence with the given first `n` entries and no others. -/
def ofFirstEntries (n : ℕ) : (Fin n → ℝ) →L[ℝ] RealHilbert :=
  ∑ i : Fin n,
    lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 2 (i : ℕ) ∘L ContinuousLinearMap.proj i

/-- A sequence with zeros put before it. -/
theorem consZero_pow_apply (n k : ℕ) (x : RealHilbert) :
    (consZero ^ n) x k = if k < n then 0 else x (k - n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    cases k with
    | zero => rfl
    | succ k =>
      refine (ih k).trans ?_
      simp

/-- Shifts to the right do not increase the norm. -/
theorem norm_consZero_pow_mul_le (n : ℕ) (u : RealHilbert →L[ℝ] RealHilbert) :
    ‖consZero ^ n * u‖ ≤ ‖u‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (LinearMap.mkContinuous_norm_le _ zero_le_one _))).trans ih

/-- The sequence with given first entries. -/
theorem ofFirstEntries_apply (n k : ℕ) (v : Fin n → ℝ) :
    ofFirstEntries n v k = if h : k < n then v ⟨k, h⟩ else 0 := by
  have h1 : ofFirstEntries n v = ∑ i : Fin n, lp.single 2 (i : ℕ) (v i) := by
    simp [ofFirstEntries]
  rw [h1, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.single_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · exact Pi.single_eq_same _ _
    · exact fun i _ hi => Pi.single_eq_of_ne (fun e => hi (Fin.ext e.symm)) _
    · simp
  · exact Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (fun e : k = i => h (e ▸ i.2)) _

/-- A sequence is made up of its first `n` entries and the others. -/
theorem ofFirstEntries_firstEntries (n : ℕ) (x : RealHilbert) :
    ofFirstEntries n (firstEntries n x) = x - (consZero ^ n) ((seqTail ^ n) x) := by
  ext k
  rw [ofFirstEntries_apply, lp.coeFn_sub, Pi.sub_apply, consZero_pow_apply, seqTail_pow_apply]
  split_ifs with h
  · exact (sub_zero _).symm
  · rw [Nat.sub_add_cancel (not_lt.1 h), sub_self]

/-- Shifting to the left does not change whether an operator is Fredholm. -/
theorem isFredholm_shift_iff {n : ℕ} {u : RealHilbert →L[ℝ] RealHilbert} :
    IsFredholm (seqTail ^ n * u : RealHilbert →L[ℝ] RealHilbert) ↔ IsFredholm u := by
  have h : (consZero ^ n : RealHilbert →L[ℝ] RealHilbert).IsQuasiInverse
      (seqTail ^ n : RealHilbert →L[ℝ] RealHilbert).toLinearMap := by
    constructor
    · refine (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange).2 ?_
      have h1 : ((consZero ^ n : RealHilbert →L[ℝ] RealHilbert).toLinearMap ∘ₗ
          (seqTail ^ n : RealHilbert →L[ℝ] RealHilbert).toLinearMap - .id) =
          -((ofFirstEntries n).toLinearMap ∘ₗ (firstEntries n).toLinearMap) := by
        ext1 x
        exact (neg_sub _ _).symm.trans (congrArg Neg.neg (ofFirstEntries_firstEntries n x).symm)
      rw [h1]
      exact (LinearMap.HasFiniteRange.of_finite_dom.comp_right _).neg
    · exact Quotient.exact (congrArg (fun u => ⟦u.toLinearMap⟧) (seqTail_pow_mul_consZero_pow n))
  constructor
  · intro hu
    obtain ⟨w, hw⟩ := hu.exists_isQuasiInverse
    exact .of_isQuasiInverse (v := w * seqTail ^ n) (LinearMap.IsQuasiInverse.of_comp_right h hw)
  · intro hu
    obtain ⟨w, hw⟩ := hu.exists_isQuasiInverse
    exact .of_isQuasiInverse (v := w * consZero ^ n) (hw.comp h)

/-- Taking entries is adjoint to making a sequence. -/
theorem inner_ofFirstEntries (n : ℕ) (v : Fin n → ℝ) (x : RealHilbert) :
    ⟪ofFirstEntries n v, x⟫_ℝ = v ⬝ᵥ firstEntries n x := by
  have h1 : ofFirstEntries n v = ∑ i : Fin n, lp.single 2 (i : ℕ) (v i) := by
    simp [ofFirstEntries]
  rw [h1, sum_inner]
  exact Finset.sum_congr rfl fun i _ => by
    rw [lp.inner_single_left]
    exact mul_comm _ _

/-- Shifted to the left again and again a sequence tends to zero. -/
theorem tendsto_seqTail_pow (x : RealHilbert) :
    Tendsto (fun n : ℕ => (seqTail ^ n) x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_sum_nat_add fun k => ‖x k‖ ^ (2 : ENNReal).toReal).sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr fun n => ?_
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ((seqTail ^ n) x)
  simp only [seqTail_pow_apply] at h1
  rw [← h1]
  simp

/-- So does a projection of finite rank. -/
theorem exists_norm_shift_mul_lt_one (K : Submodule ℝ RealHilbert) [FiniteDimensional ℝ K] :
    ∃ n : ℕ, ‖(seqTail ^ n * K.starProjection : RealHilbert →L[ℝ] RealHilbert)‖ < 1 := by
  let b := stdOrthonormalBasis ℝ K
  have h : Tendsto (fun n : ℕ => ∑ i, ‖(seqTail ^ n) (b i : RealHilbert)‖) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => (tendsto_seqTail_pow (b i)).norm
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds one_pos)).exists
  refine ⟨n, (opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun x => ?_).trans_lt hn⟩
  rw [b.starProjection_eq_sum_rankOne, mul_apply_eq_comp, _root_.sum_apply, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [InnerProductSpace.rankOne_apply, map_smul, norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
  rw [← Submodule.coe_norm, b.norm_eq_one, one_mul]

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  {B : Y → RealHilbert →L[ℝ] RealHilbert}

/-- Over a compact space the kernels of surjective Fredholm operators have a frame. -/
theorem exists_kernelFrame_of_surjective (hB : Continuous B) (h : ∀ y, Function.Surjective (B y))
    (hF : ∀ y, IsFredholm (B y)) : ∃ n : ℕ, Nonempty (KernelFrame B (Fin n)) := by
  obtain ⟨-, -, -, -, he⟩ := exists_continuous_rightInverse hB h
  set e := fun y => (B y).ker.starProjection
  have hee y : e y * e y = e y := Submodule.isIdempotentElem_starProjection _
  have hn : ∃ n : ℕ, ∀ y, ‖(seqTail ^ n * e y : RealHilbert →L[ℝ] RealHilbert)‖ < 1 := by
    have hmono (y : Y) : Antitone fun n : ℕ =>
        ‖(seqTail ^ n * e y : RealHilbert →L[ℝ] RealHilbert)‖ := antitone_nat_of_succ_le fun n => by
      rw [pow_succ', mul_assoc]
      refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
      exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    choose m hm using fun y =>
      have := (hF y).finite_ker
      exists_norm_shift_mul_lt_one (B y).ker
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => {z | ‖(seqTail ^ m y * e z :
      RealHilbert →L[ℝ] RealHilbert)‖ < 1}) (fun y => isOpen_lt (by fun_prop) continuous_const)
        fun y _ => mem_iUnion.2 ⟨y, hm y⟩
    refine ⟨t.sup m, fun y => ?_⟩
    obtain ⟨z, hz, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    exact (hmono y (Finset.le_sup hz)).trans_lt hy
  obtain ⟨n, hn⟩ := hn
  let M : RealHilbert →L[ℝ] RealHilbert := ofFirstEntries n ∘L firstEntries n
  have hM : M = 1 - consZero ^ n * seqTail ^ n :=
    ContinuousLinearMap.ext (ofFirstEntries_firstEntries n)
  let D := fun y => 1 - e y + e y * M * e y
  have hDu : ∀ y, IsUnit (D y) := fun y => by
    have h1 : D y = 1 - e y * (consZero ^ n * (seqTail ^ n * e y)) := by
      simp only [D, hM, mul_sub, sub_mul, mul_one, hee, mul_assoc]
      abel
    rw [h1]
    refine isUnit_one_sub_of_norm_lt_one (lt_of_le_of_lt ?_ (hn y))
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (Submodule.starProjection_norm_le _)).trans (norm_consZero_pow_mul_le n _))
  have hD : Continuous D := (continuous_const.sub he).add ((he.mul continuous_const).mul he)
  have hDi := FurtherNotions.continuous_ringInverse hD hDu
  have heD y : e y * M * e y = e y * D y := by
    simp only [D, mul_add, mul_sub, mul_one, ← mul_assoc, hee, sub_self, zero_add]
  refine ⟨n, ⟨{
    a := ⟨fun y => e y ∘L ofFirstEntries n, by fun_prop⟩
    b := ⟨fun y => firstEntries n ∘L e y ∘L Ring.inverse (D y), by fun_prop⟩
    map_a := fun y v => (B y).ker.starProjection_apply_mem _
    a_b := fun y x hx => ?_
    symm := fun y v w => ?_ }⟩⟩
  · refine (congr($(heD y) (Ring.inverse (D y) x))).trans ?_
    show e y ((D y * Ring.inverse (D y)) x) = x
    rw [Ring.mul_inverse_cancel _ (hDu y)]
    exact Submodule.starProjection_eq_self_iff.2 hx
  · let N := e y * Ring.inverse (D y) * e y
    have hM' : IsSelfAdjoint M := isSelfAdjoint_iff_isSymmetric.2 fun x z => by
      show ⟪ofFirstEntries n (firstEntries n x), z⟫_ℝ = ⟪x, ofFirstEntries n (firstEntries n z)⟫_ℝ
      rw [inner_ofFirstEntries, real_inner_comm, inner_ofFirstEntries, dotProduct_comm]
    have he' : IsSelfAdjoint (e y) := isSelfAdjoint_starProjection _
    have hN : IsSelfAdjoint N :=
      (((IsSelfAdjoint.one _).sub he').add (hM'.conjugate_self he')).ringInverse.conjugate_self he'
    show firstEntries n (N (ofFirstEntries n v)) ⬝ᵥ w = v ⬝ᵥ firstEntries n (N (ofFirstEntries n w))
    rw [dotProduct_comm, ← inner_ofFirstEntries, ← inner_ofFirstEntries, real_inner_comm]
    exact isSelfAdjoint_iff_isSymmetric.1 hN _ _

end KTheory
