/-
Weighted functions from the box of a family of paths.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathHolonomy

/-!
# Weighted functions from the box

A function on the box of a family of paths and three weights with compact support in the box give
three twisted functions on the manifold.  They are bounded, with all derivatives, by the function on
the box.

## Main definitions

* `FurtherProofs.PropertyP.PathFamily.term γ q w h`: the three functions.

## Main results

* `FurtherProofs.PropertyP.PathFamily.exists_orderSize_term_le`: the estimate.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- Products with a fixed smooth function of compact support. -/
theorem exists_boxSize_smul_le {w : (Fin 4 → ℝ) → ℝ} (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) (m : ℕ) : ∃ C : ℝ≥0, ∀ h : (Fin 4 → ℝ) → ℍ[ℝ], ContDiff ℝ ∞ h →
      ∀ p, boxSize m (fun p => w p • h p) p ≤ C * boxSize m h p := by
  choose B hB using fun i : ℕ => (hc.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
    (hw.continuous_iteratedFDeriv (m := i) (mod_cast le_top))
  set T : ℝ := ∑ i ∈ Finset.range (m + 1), max (B i) 0 with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hBT : ∀ i ≤ m, ∀ p, ‖iteratedFDeriv ℝ i w p‖ ≤ T := fun i hi p =>
    ((hB i p).trans (le_max_left _ _)).trans (Finset.single_le_sum (f := fun i => max (B i) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  refine ⟨(∑ n ∈ Finset.range (m + 1), (2 : ℝ≥0) ^ n) * T.toNNReal, fun h hh p => ?_⟩
  have hfin : boxSize m h p ≠ ⊤ := (ENNReal.sum_lt_top.2 fun i _ => enorm_lt_top).ne
  have h1 : ∀ n ≤ m, ‖iteratedFDeriv ℝ n (fun p => w p • h p) p‖ₑ ≤
      ((2 : ℝ≥0) ^ n * T.toNNReal : ℝ≥0) * boxSize m h p := fun n hn => by
    have h3 : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i w p‖ *
        ‖iteratedFDeriv ℝ (n - i) h p‖ ≤ (n.choose i : ℝ) * (T * (boxSize m h p).toReal) :=
      fun i hi => by
        have hi' := Finset.mem_range.1 hi
        have h4 : ‖iteratedFDeriv ℝ (n - i) h p‖ ≤ (boxSize m h p).toReal := by
          rw [← toReal_enorm]
          exact ENNReal.toReal_mono hfin (Finset.single_le_sum
            (f := fun i => ‖iteratedFDeriv ℝ i h p‖ₑ) (fun _ _ => zero_le)
            (Finset.mem_range.2 (by omega)))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hBT i (by omega) p) h4 (norm_nonneg _) hT0)
          (Nat.cast_nonneg _)
    have h5 := (norm_iteratedFDeriv_smul_le hw hh p (n := n) (mod_cast le_top)).trans
      (Finset.sum_le_sum h3)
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

namespace PathFamily

variable (γ : PathFamily e G) {w : Fin 3 → (Fin 4 → ℝ) → ℝ} {h k : (Fin 4 → ℝ) → ℍ[ℝ]}

theorem IsBoxFunction.smul {f : (Fin 4 → ℝ) → ℝ} (hf : γ.IsBoxFunction f)
    (hh : ContDiff ℝ ∞ h) : γ.IsBoxFunction fun p => f p • h p :=
  ⟨hf.contDiff.smul hh, hf.hasCompactSupport.smul_right,
    (tsupport_smul_subset_left f h).trans hf.tsupport_subset⟩

variable [Fintype G]

/-- The twisted functions which come from a function on the box and three weights. -/
def term (q : G → ℍ[ℝ]) (w : Fin 3 → (Fin 4 → ℝ) → ℝ) (h : (Fin 4 → ℝ) → ℍ[ℝ]) (i : Fin 3) :
    M → ℍ[ℝ] :=
  γ.spread q fun p => w i p • h p

theorem term_add : γ.term q w (h + k) = γ.term q w h + γ.term q w k := by
  funext i
  rw [Pi.add_apply, term, term, term, ← spread_add]
  congr 1
  funext p
  simp only [Pi.add_apply, smul_add]

theorem term_smul (r : ℝ) : γ.term q w (r • h) = r • γ.term q w h := by
  funext i
  rw [Pi.smul_apply, term, term, ← spread_smul]
  congr 1
  funext p
  simp only [Pi.smul_apply, smul_comm r]

theorem term_sub : γ.term q w (h - k) = γ.term q w h - γ.term q w k := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ k, term_add, term_smul, neg_one_smul, ← sub_eq_add_neg]

variable {γ}

/-- **The size of the functions.** -/
theorem formSize_term_le (ht : IsTwist e q) {W : ℝ≥0} (hW : ∀ i p, ‖w i p‖ₑ ≤ W) {u : M → ℝ≥0∞}
    (hu : ∀ p ∈ γ.box, ‖h p‖ₑ ≤ u (γ.coord p)) (x : M) :
    formSize (γ.term q w h) x ≤ 3 * W * ∑ g : G, u (g • x) := by
  have h1 : ∀ i, ‖γ.term q w h i x‖ₑ ≤ W * ∑ g : G, u (g • x) := fun i => by
    rw [Finset.mul_sum]
    refine γ.enorm_spread_le ht (u := fun y => W * u y) (fun p hp => ?_) x
    rw [enorm_smul]
    exact mul_le_mul' (hW i p) (hu p hp)
  refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
  simp [mul_assoc]

/-- **The functions are equivariant** up to the error of the functions on the box. -/
theorem formSize_mul_term_sub_le (ht : IsTwist e q) {W : ℝ≥0} (hW : ∀ i p, ‖w i p‖ₑ ≤ W)
    {F : M → ℍ[ℝ]} (hF : IsTwisted q F) {u : M → ℝ≥0∞}
    (hu : ∀ p ∈ γ.box, ‖F (γ.coord p) * h p - k p * F (γ.coord p)‖ₑ ≤ u (γ.coord p)) (x : M) :
    formSize (fun i y => F y * γ.term q w h i y - γ.term q w k i y * F y) x ≤
      3 * W * ∑ g : G, u (g • x) := by
  have h1 : ∀ i, ‖F x * γ.term q w h i x - γ.term q w k i x * F x‖ₑ ≤ W * ∑ g : G, u (g • x) :=
    fun i => by
      rw [Finset.mul_sum]
      refine γ.enorm_mul_spread_sub_le ht hF (u := fun y => W * u y) (fun p hp => ?_) x
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, enorm_smul]
      exact mul_le_mul' (hW i p) (hu p hp)
  refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
  simp [mul_assoc]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- **Derivatives of all orders of the functions.** -/
theorem exists_orderSize_term_le (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (hw : ∀ i, γ.IsBoxFunction (w i)) (m : ℕ) :
    ∃ D : ℝ≥0, ∀ h : (Fin 4 → ℝ) → ℍ[ℝ], ContDiff ℝ ∞ h → ∀ x,
      orderSize e m (γ.term q w h) x ≤ D * ∑ g : G, γ.push (boxSize m h) (g • x) := by
  obtain ⟨D, hD⟩ := γ.exists_orderSize_spread_le (κ := Fin 3) ht he m
  choose C hC using fun i => exists_boxSize_smul_le (hw i).contDiff (hw i).hasCompactSupport m
  refine ⟨D * ∑ i, C i, fun h hh x => (hD _ (fun i => (hw i).smul γ hh) x).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [← γ.push_const_mul, ENNReal.ofNNReal_finsetSum]
  refine γ.push_mono (fun p _ => ?_) _
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hC i h hh p

end PathFamily

end FurtherProofs.PropertyP
