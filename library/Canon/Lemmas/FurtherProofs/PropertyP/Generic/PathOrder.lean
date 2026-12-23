/-
Derivatives along the frame of twisted functions which come from the box of a family of paths.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathEstimate
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathSpread

/-!
# Derivatives of all orders of functions from the box

The derivatives along the frame of the twisted function that comes from a function on the box of a
family of paths are bounded by the derivatives of the function on the box.

## Main results

* `FurtherProofs.PropertyP.PathFamily.exists_orderSize_spread_le`: the estimate.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- The size of a function and of its derivatives up to the order `m`. -/
def boxSize (m : ℕ) (f : (Fin 4 → ℝ) → ℍ[ℝ]) (p : Fin 4 → ℝ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i f p‖ₑ

theorem boxSize_mono {m n : ℕ} (h : m ≤ n) (f : (Fin 4 → ℝ) → ℍ[ℝ]) (p : Fin 4 → ℝ) :
    boxSize m f p ≤ boxSize n f p :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

namespace PathFamily

variable (γ : PathFamily e G)

theorem push_mono {u v : (Fin 4 → ℝ) → ℝ≥0∞} (h : ∀ p ∈ γ.box, u p ≤ v p) (x : M) :
    γ.push u x ≤ γ.push v x := by
  by_cases hx : x ∈ γ.coord '' γ.box
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [γ.push_coord _ hp, γ.push_coord _ hp]
    exact h p hp
  · rw [γ.push_eq_zero _ hx]
    exact zero_le

theorem push_const_mul (c : ℝ≥0∞) (u : (Fin 4 → ℝ) → ℝ≥0∞) (x : M) :
    γ.push (fun p => c * u p) x = c * γ.push u x := by
  by_cases hx : x ∈ γ.coord '' γ.box
  · obtain ⟨p, hp, rfl⟩ := hx
    simp only [γ.push_coord _ hp]
  · simp only [γ.push_eq_zero _ hx, mul_zero]

/-- Derivatives along the frame in the box. -/
theorem exists_boxSize_boxDeriv_le (m : ℕ) : ∃ D : ℝ≥0, ∀ (k : Fin 4) (f : (Fin 4 → ℝ) → ℍ[ℝ]),
    γ.IsBoxFunction f → ∀ p ∈ γ.box, boxSize m (γ.boxDeriv k f) p ≤ D * boxSize (m + 1) f p := by
  have hK : IsCompact (closure γ.box) := γ.isBounded_box.isCompact_closure
  have hc := γ.contDiff_inv_matrix
  choose B hB using fun (k : Fin 4) (i : ℕ) => hK.exists_bound_of_continuousOn
    ((hc k).continuous_iteratedFDeriv (m := i) (mod_cast le_top)).continuousOn
  set T : ℝ := ∑ k : Fin 4, ∑ i ∈ Finset.range (m + 1), max (B k i) 0 with hT
  have hBT : ∀ k, ∀ i ≤ m, ∀ p ∈ γ.box,
      ‖iteratedFDeriv ℝ i (fun p => (γ.matrix p)⁻¹ k) p‖ ≤ T := fun k i hi p hp =>
    ((hB k i p (subset_closure hp)).trans (le_max_left _ _)).trans
      ((Finset.single_le_sum (f := fun i => max (B k i) 0) (fun _ _ => le_max_right _ _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans (Finset.single_le_sum
          (f := fun k => ∑ i ∈ Finset.range (m + 1), max (B k i) 0)
          (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ k)))
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  refine ⟨(∑ n ∈ Finset.range (m + 1), (2 : ℝ≥0) ^ n) * T.toNNReal, fun k f hf p hp => ?_⟩
  have h1 : ∀ n ≤ m, ‖iteratedFDeriv ℝ n (γ.boxDeriv k f) p‖ₑ ≤
      ((2 : ℝ≥0) ^ n * T.toNNReal : ℝ≥0) * boxSize (m + 1) f p := fun n hn => by
    have h2 := norm_iteratedFDeriv_clm_apply (hf.contDiff.fderiv_right (m := ∞) (by simp)) (hc k) p
      (n := n) (mod_cast le_top)
    have h3 : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fderiv ℝ f) p‖ *
        ‖iteratedFDeriv ℝ (n - i) (fun p => (γ.matrix p)⁻¹ k) p‖ ≤
          (n.choose i : ℝ) * (T * (boxSize (m + 1) f p).toReal) := fun i hi => by
      have hfin : boxSize (m + 1) f p ≠ ⊤ :=
        (ENNReal.sum_lt_top.2 fun i _ => enorm_lt_top).ne
      have h4 : ‖iteratedFDeriv ℝ i (fderiv ℝ f) p‖ ≤ (boxSize (m + 1) f p).toReal := by
        rw [norm_iteratedFDeriv_fderiv, ← toReal_enorm]
        refine ENNReal.toReal_mono hfin ?_
        exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f p‖ₑ) (fun _ _ => zero_le)
          (Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega))
      rw [mul_assoc, mul_comm T]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h4 (hBT k _ (by omega) p hp) (norm_nonneg _)
        ENNReal.toReal_nonneg) (Nat.cast_nonneg _)
    have hfin : boxSize (m + 1) f p ≠ ⊤ := (ENNReal.sum_lt_top.2 fun i _ => enorm_lt_top).ne
    have h5 := h2.trans (Finset.sum_le_sum h3)
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose] at h5
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (h5.trans_eq ?_)
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, Real.coe_toNNReal T hT0,
      Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  refine (Finset.sum_le_sum fun n hn =>
    h1 n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))).trans_eq ?_
  rw [← Finset.sum_mul, Finset.sum_mul (s := Finset.range (m + 1)) (f := fun n => (2 : ℝ≥0) ^ n),
    ENNReal.ofNNReal_finsetSum]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [Fintype G] {κ : Type*} [Fintype κ]

/-- **Derivatives of all orders** of the twisted functions that come from the box. -/
theorem exists_orderSize_spread_le (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ) (m : ℕ) :
    ∃ D : ℝ≥0, ∀ f : κ → (Fin 4 → ℝ) → ℍ[ℝ], (∀ j, γ.IsBoxFunction (f j)) → ∀ x,
      orderSize e m (fun j => γ.spread q (f j)) x ≤
        D * ∑ g : G, γ.push (fun p => ∑ j, boxSize m (f j) p) (g • x) := by
  induction m with
  | zero =>
    refine ⟨1, fun f hf x => ?_⟩
    have h1 : ∀ j, ‖γ.spread q (f j) x‖ₑ ≤ ∑ g : G, γ.push (boxSize 0 (f j)) (g • x) := fun j =>
      γ.enorm_spread_le ht (fun p hp => by
        rw [γ.push_coord _ hp, boxSize]
        simp [← ofReal_norm]) x
    rw [ENNReal.coe_one, one_mul]
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun g _ => ?_
    by_cases hx : g • x ∈ γ.coord '' γ.box
    · obtain ⟨p, hp, hpx⟩ := hx
      simp only [← hpx, γ.push_coord _ hp, le_rfl]
    · simp only [γ.push_eq_zero _ hx, Finset.sum_const_zero, le_rfl]
  | succ m ih =>
    obtain ⟨D, hD⟩ := ih
    obtain ⟨D', hD'⟩ := γ.exists_boxSize_boxDeriv_le m
    refine ⟨D * (1 + 4 * D'), fun f hf x => ?_⟩
    set S : ℝ≥0∞ := ∑ g : G, γ.push (fun p => ∑ j, boxSize (m + 1) (f j) p) (g • x) with hS
    have h1 : orderSize e m (fun j => γ.spread q (f j)) x ≤ D * S :=
      (hD f hf x).trans (mul_le_mul_right (Finset.sum_le_sum fun g _ => γ.push_mono
        (fun p _ => Finset.sum_le_sum fun j _ => boxSize_mono (Nat.le_succ m) _ _) _) _)
    have h2 : ∀ k, orderSize e m (fun j => frameDeriv e k (γ.spread q (f j))) x ≤ D * (D' * S) :=
      fun k => by
        have h3 : (fun j => frameDeriv e k (γ.spread q (f j))) =
            fun j => γ.spread q (γ.boxDeriv k (f j)) :=
          funext fun j => frameDeriv_spread ht he (hf j) k
        rw [h3]
        refine (hD _ (fun j => (hf j).boxDeriv k) x).trans (mul_le_mul_right ?_ _)
        rw [hS, Finset.mul_sum]
        refine Finset.sum_le_sum fun g _ => ?_
        rw [← γ.push_const_mul]
        refine γ.push_mono (fun p hp => ?_) _
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => hD' k (f j) (hf j) p hp
    refine (add_le_add h1 (Finset.sum_le_sum fun k _ => h2 k)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.coe_mul,
      ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_ofNat, Nat.cast_ofNat]
    ring

end PathFamily

end FurtherProofs.PropertyP
