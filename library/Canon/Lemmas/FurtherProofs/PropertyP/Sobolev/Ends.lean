/-
The inequality of Sobolev on framed four-manifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Exhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Compact

/-!
# The inequality of Sobolev on manifolds with cylindrical ends

On a cylindrical end the frame is invariant under translations of the time.  So the end is covered
by translates of one compact piece, and the inequality of Sobolev holds on the whole manifold.

## Main result

* `FurtherProofs.PropertyP.IsExhaustion.exists_isSobolevPiece_univ`: the inequality.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {τ : M → ℝ}

/-- **The inequality of Sobolev on a manifold with cylindrical ends**, given by an exhaustion and a
translation by one unit of time far out. -/
theorem IsExhaustion.exists_isSobolevPiece_univ (h : IsExhaustion e τ) (hE : finrank ℝ E = 4)
    (he : IsLocalFrameOn I E ∞ e univ) {σ : OpenPartialHomeomorph M M}
    (hσ : IsFrameIdentification e e σ) (hτ : ∀ x, 1 < τ x → x ∈ σ.source ∧ τ (σ x) = τ x - 1) :
    ∃ C : ℝ≥0, IsSobolevPiece I e univ C := by
  obtain ⟨C₀, hC₀⟩ := exists_isSobolevPiece_of_isCompact hE he (h.isCompact_le 3)
  -- the translates of one piece
  set T : ℕ → Set M := fun n => {x | n + 1 / 2 ≤ τ x ∧ τ x ≤ n + 5 / 2}
  have hT (n : ℕ) : IsSobolevPiece I e (T n) C₀ := by
    induction n with
    | zero =>
      refine hC₀.mono (fun x hx => ?_) le_rfl
      have h2 := hx.2
      norm_num at h2
      exact h2.trans (by norm_num)
    | succ n ih =>
      refine (ih.comp (isMeasurableFrame he) hσ).mono (fun x hx => ?_) le_rfl
      have h1 := hx.1
      have h2 := hx.2
      push_cast at h1 h2
      obtain ⟨h3, h4⟩ := hτ x (by linarith [n.cast_nonneg (α := ℝ)])
      exact ⟨h3, by rw [h4]; linarith, by rw [h4]; linarith⟩
  -- the squares of the cut-offs
  obtain ⟨B, hB⟩ := h.exists_bound
  have hb {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {D : ℝ} (h0 : ∀ t, |ψ t| ≤ 1)
      (hD : ∀ t, |deriv ψ t| ≤ D) (x : M) :
      ‖ψ (τ x)‖ₑ ^ 2 + ∑ i, ‖frameDeriv e i (fun y => ψ (τ y)) x‖ₑ ^ 2 ≤
        (1 + Fintype.card ι * (D * B).toNNReal ^ 2 : ℝ≥0) := by
    have hle {a b : ℝ} (hab : |a| ≤ b) : ‖a‖ₑ ^ 2 ≤ (b.toNNReal ^ 2 : ℝ≥0) := by
      rw [ENNReal.coe_pow]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hab
    have h1 := hle (h0 (τ x))
    rw [Real.toNNReal_one, one_pow] at h1
    rw [ENNReal.coe_add]
    refine add_le_add h1 ((Finset.sum_le_sum (g := fun _ => ((D * B).toNNReal ^ 2 : ℝ≥0∞))
      fun i _ => ?_).trans (le_of_eq ?_))
    · refine (hle ?_).trans (le_of_eq (ENNReal.coe_pow _ _))
      rw [h.frameDeriv_comp (hψ.differentiable (by simp)), abs_mul]
      exact mul_le_mul (hD _) (hB x i) (abs_nonneg _) ((abs_nonneg _).trans (hD (τ x)))
    · simp
  set f : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨D, hD⟩ := ((f.contDiff (n := (⊤ : ℕ∞))).continuous_deriv
    (by simp)).bounded_above_of_compact_support f.hasCompactSupport.deriv
  obtain ⟨D', -, hD'⟩ := exists_bound_deriv_stepCutoff
  have hf (n : ℕ) : ContDiff ℝ ∞ fun t : ℝ => f (t - n) :=
    f.contDiff.comp (contDiff_id.sub contDiff_const)
  have hf' (n : ℕ) (t : ℝ) : |deriv (fun t : ℝ => f (t - n)) t| ≤ D := by
    rw [deriv_comp_sub_const]
    exact hD _
  have h1 (t : ℝ) : |f t| ≤ 1 := by
    rw [abs_of_nonneg f.nonneg]
    exact f.le_one
  set B₁ : ℝ≥0 := 1 + Fintype.card ι * (D * B).toNNReal ^ 2
  set B₂ : ℝ≥0 := 1 + Fintype.card ι * (D' * B).toNNReal ^ 2
  refine ⟨_, IsSobolevPiece.of_cutoffs (isMeasurableFrame he) (κ := Unit ⊕ ℕ)
    (χ := Sum.elim (fun _ x => stepCutoff 1 (τ x)) fun n x => f (τ x - n))
    (T := Sum.elim (fun _ => {x | τ x ≤ 3}) T) (C := C₀) (K := B₂ + 3 * B₁)
    (Sum.rec (fun _ => (contDiff_stepCutoff 1).contMDiff.comp h.contMDiff)
      fun n => (hf n).contMDiff.comp h.contMDiff)
    (fun x _ => ?_) (fun x => ?_) (Sum.rec (fun _ => ?_) fun n => ?_) (Sum.rec (fun _ => hC₀) hT)⟩
  · rcases le_or_gt (τ x) 1 with h2 | h2
    · exact ⟨Sum.inl (), stepCutoff_eq_one h2⟩
    · refine ⟨Sum.inr ⌊τ x - 1⌋₊, f.one_of_mem_closedBall ?_⟩
      have h3 := Nat.floor_le (sub_pos.2 h2).le
      have h4 := Nat.lt_floor_add_one (τ x - 1)
      rw [mem_closedBall_iff_norm, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
  · rw [ENNReal.summable.tsum_sum ENNReal.summable, tsum_fintype, Fintype.sum_unique]
    set m := ⌊τ x⌋₊
    have h0 (n : ℕ) (hn : n ∉ Finset.Icc (m - 2) m) : f (τ x - n) = 0 := by
      refine f.zero_of_le_dist ?_
      rw [Real.dist_eq, le_abs]
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
      rcases hn with hn | hn
      · have h3 : (n : ℝ) + 3 ≤ m := by
          have h4 : n + 3 ≤ m := by omega
          exact_mod_cast h4
        have h4 : (m : ℝ) ≤ τ x := Nat.floor_le (by
          by_contra! h5
          have h6 : m = 0 := Nat.floor_of_nonpos h5.le
          omega)
        left
        change 1 ≤ τ x - n - 3 / 2
        linarith
      · have h3 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hn
        have h4 := Nat.lt_floor_add_one (τ x)
        right
        change 1 ≤ -(τ x - n - 3 / 2)
        linarith
    have h2 (n : ℕ) (hn : n ∉ Finset.Icc (m - 2) m) (i : ι) :
        frameDeriv e i (fun y => f (τ y - n)) x = 0 := by
      have h3 : deriv (fun t : ℝ => f (t - n)) (τ x) = 0 :=
        IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => (h0 n hn).trans_le f.nonneg)
      rw [h.frameDeriv_comp ((hf n).differentiable (by simp)), h3, zero_mul]
    rw [ENNReal.coe_add]
    refine add_le_add (hb (contDiff_stepCutoff 1) (fun t => abs_stepCutoff_le_one 1 t) (hD' 1) x) ?_
    rw [tsum_eq_sum (s := Finset.Icc (m - 2) m) fun n hn => by simp [h0 n hn, h2 n hn]]
    refine (Finset.sum_le_card_nsmul _ _ _ fun n _ => hb (hf n) (fun t => h1 _) (hf' n) x).trans ?_
    rw [nsmul_eq_mul, ENNReal.coe_mul]
    gcongr
    have h3 : (Finset.Icc (m - 2) m).card ≤ 3 := by
      rw [Nat.card_Icc]
      omega
    exact_mod_cast h3
  · refine inter_subset_right.trans (closure_minimal (fun x hx => ?_)
      (isClosed_le h.contMDiff.continuous continuous_const))
    by_contra h2
    have h3 : 3 < τ x := not_le.1 h2
    exact hx (stepCutoff_eq_zero (by linarith))
  · refine inter_subset_right.trans (closure_minimal (fun x hx => ?_)
      ((isClosed_le continuous_const h.contMDiff.continuous).inter
        (isClosed_le h.contMDiff.continuous continuous_const)))
    have h2 : dist (τ x - n) (3 / 2) < 1 := by
      by_contra! h2
      exact hx (f.zero_of_le_dist h2)
    rw [Real.dist_eq, abs_lt] at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

end FurtherProofs.PropertyP
