/-
Sequences of monopoles which lose nothing converge with two derivatives in square mean.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.CommonLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.SmallJets

/-!
# Sequences which lose nothing

A sequence of monopoles on a four-manifold with ends converges on compact sets.  If no trajectory is
lost at the ends, then it converges in the norm of `L²_2`, after gauge transformations.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.exists_isSecondJet_le`: the convergence.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → S.End}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M] in
/-- The derivatives of a difference. -/
private theorem orderSize_sub_le {u v : M → PairSpace} (hu : S.pairs.IsSmooth u)
    (hv : S.pairs.IsSmooth v) (m : ℕ) (p : M) :
    S.pairs.orderSize m (fun q => u q - v q) p ≤
      S.pairs.orderSize m u p + S.pairs.orderSize m v p := by
  have h : IsParallel S.pairs S.pairs (-LinearMap.id) :=
    ⟨fun _ v => map_neg (S.pairs.turn _ _) v, fun _ i v => map_neg (S.pairs.form _ i _) v⟩
  simp only [sub_eq_add_neg]
  exact (MetricBundle.orderSize_add_le m hu hv.neg p).trans
    (add_le_add le_rfl (h.orderSize_le (fun v => (norm_neg v).le) m hv p))

/-- **Sequences which lose nothing** converge in `L²_2`, after gauge transformations. -/
theorem exists_isSecondJet_le (h : IsEndSystem τ fun k => (Φ k).toMetricEnd)
    (hN : ∀ k, (Φ k).datum.IsRegular) {t₀ : ℝ} (ht₀ : 0 < t₀) {u : ℕ → M → PairSpace}
    {a : M → PairSpace} (hu : ∀ n, S.pairs.IsSmooth (u n)) (ha : S.pairs.IsSmooth a)
    (hua : S.pairs.ConvergesSmoothly univ u a)
    {z : ∀ k, ℕ → ℝ → MonopoleFloer.Field (Φ k).datum.Slice} {t : κ → Fin 1 → ℕ → ℝ}
    {w : ∀ k, Fin 1 → ℝ → MonopoleFloer.Field (Φ k).datum.Slice}
    {x : ∀ k, Fin 2 → MonopoleFloer.Field (Φ k).datum.Slice}
    (hb : ∀ k, (Φ k).IsBrokenLimit (m := 0) t₀ (fun _ => ⊤) u (z k) (t k) (w k) (x k))
    (h0 : ∀ k, (x k 1).2 ≠ 0) :
    ∃ v : ℕ → M → PairSpace, (∀ n, S.pairs.IsSmooth (v n) ∧ IsGaugeEquivalent T (u n) (v n)) ∧
      ∀ δ > 0, ∀ᶠ n in atTop, ∃ J : S.pairs.secondJets,
        S.pairs.IsSecondJet J.1 (fun p => v n p - a p) ∧ ‖J‖ ≤ δ := by
  obtain ⟨v, hv, hva, hvx, hd⟩ := exists_common_limits h hN ht₀ hu ha hua (m := fun _ => 0) hb h0
  have hx (k : κ) : IsSmoothField (x k 1) := (hb k).isSmoothField 1
  obtain ⟨u₀, R₀, hu₀, hux⟩ := S.exists_isSmooth_eq h hx
  -- the limit minus a field which is constant far out
  have hw : S.pairs.IsSmooth (a - u₀) := ha.sub hu₀
  have hua' (p : M) : Tendsto (fun n => u n p) atTop (𝓝 (a p)) :=
    ((MetricBundle.convergesSmoothly_iff isOpen_univ (fun n x _ => (hu n).isSmoothAt x)
      fun x _ => ha.isSmoothAt x).1 hua p trivial).tendsto_apply
  obtain ⟨δ₀, hδ₀, h1⟩ := exists_orderSize_le_exp h hw fun k => by
    obtain ⟨δ, hδ, h1⟩ := (hb k).exists_isAsymptotic hua' (hN k)
    exact ⟨_, δ, hδ, End.IsAsymptotic.sub_of_eq (u := u₀) (by rwa [add_sub_cancel]) (hux k)⟩
  obtain ⟨C₀, hC₀⟩ := h1 2
  -- the sequence minus this field, far out
  choose δ' hδ' hd using hd
  choose C R hCR using fun k => hd k 6
  choose A hA using fun k => (Φ k).exists_orderSize_le 2
  obtain ⟨R₁, hR₁⟩ := (finite_range R).bddAbove
  set R₂ := |R₀| + |R₁| + t₀ + 1
  have h2 : ∀ᶠ n in atTop, ∀ k, ∀ p : ℝ × (Φ k).datum.Slice, R₂ + 1 / 2 < (Φ k).sign * p.1 →
      S.pairs.orderSize 2 (v n - u₀) ((Φ k).map p) ≤
        A k * ENNReal.ofReal (C k * Real.exp (-δ' k * ((Φ k).sign * p.1 - 1 / 2 - t₀))) := by
    filter_upwards [hvx, eventually_all.2 hCR] with n hn hn' k p hp
    obtain ⟨s, hs⟩ : ∃ s, (Φ k).sign * p.1 = s + 1 / 2 := ⟨_, (sub_add_cancel _ _).symm⟩
    rw [hs] at hp ⊢
    have h3 (r : ℝ) : (Φ k).sign * ((Φ k).sign * r) = r := by
      rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]
    have h4 (r : ℝ) (hr : R₂ < r) : (Φ k).time (v n - u₀) ((Φ k).sign * r) = 0 ∧
        (Φ k).slice (v n - u₀) ((Φ k).sign * r) = (Φ k).slice (v n) ((Φ k).sign * r) - x k 1 := by
      have h5 := (Φ k).time_slice_add (v n - u₀) u₀ ((Φ k).sign * r)
      obtain ⟨h6, h7⟩ := hux k ((Φ k).sign * r) (by
        rw [h3]
        linarith [le_abs_self R₀, abs_nonneg R₁])
      obtain ⟨_, -, h8⟩ := hn k
      rw [sub_add_cancel, h6, h7, add_zero, h8.time_eq_zero _ (by
        rw [h3]
        exact max_lt (by linarith [abs_nonneg R₀, abs_nonneg R₁])
          (by linarith [abs_nonneg R₀, abs_nonneg R₁]))] at h5
      exact ⟨h5.1.symm, eq_sub_of_add_eq h5.2.symm⟩
    have h5 := hA k (v n - u₀) ((hv n).1.sub hu₀) s (by
      linarith [abs_nonneg R₀, abs_nonneg R₁]) (fun r hr => (h4 r (by linarith [hr.1])).1) p.2
    rw [← hs, h3] at h5
    refine h5.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
    have h6 := hn' k s (by
      rw [show t k (Fin.last 0) n = t₀ from (hb k).first n]
      linarith [abs_nonneg R₀, le_abs_self R₁, hR₁ (mem_range_self k)])
    rw [show t k (Fin.last 0) n = t₀ from (hb k).first n] at h6
    rw [add_sub_cancel_right]
    refine (pathNormNat_congr 6 fun r hr => ?_).trans_le h6
    filter_upwards [lt_mem_nhds (show R₂ - s < r by linarith [hr.1])] with q hq
    exact (h4 _ (by linarith)).2
  -- the bound
  have := Fintype.ofFinite κ
  have hexp {δ : ℝ} (hδ : 0 < δ) : MemLp (fun y => Real.exp (-δ * τ y)) 2 T.volume := by
    have hc : Continuous fun y => Real.exp (-δ * τ y) :=
      Real.continuous_exp.comp (continuous_const.mul h.contMDiff.continuous)
    refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
      ((h.integrable_exp (mul_pos two_pos hδ)).congr (.of_forall fun y => ?_))
    simp only [sq, ← Real.exp_add]
    ring_nf
  set b : M → ℝ := fun y => C₀ * Real.exp (-δ₀ * τ y) +
    ∑ k, A k * (|C k| * Real.exp (δ' k * (1 / 2 + t₀))) * Real.exp (-δ' k * τ y) +
      Real.exp (R₂ + 1 / 2) * Real.exp (-1 * τ y)
  have hb' : MemLp b 2 T.volume := (((hexp hδ₀).const_mul _).add (memLp_finsetSum _ fun k _ =>
    (hexp (hδ' k)).const_mul _)).add ((hexp one_pos).const_mul _)
  refine ⟨v, hv, fun δ hδ => MetricBundle.eventually_exists_isSecondJet h.isSecondExhaustion
    (fun n => (hv n).1.sub ha) hb' ?_ (fun y => ENNReal.tendsto_nhds_zero.2 fun ε hε =>
      (hva 2 {y} (subset_univ _) isCompact_singleton ε hε).mono fun n hn => hn y rfl) hδ⟩
  filter_upwards [h2, hva 2 _ (subset_univ _) (h.isCompact_le (R₂ + 1 / 2)) 1 one_pos]
    with n hn hn' y
  have hsum : 0 ≤ ∑ k, A k * (|C k| * Real.exp (δ' k * (1 / 2 + t₀))) * Real.exp (-δ' k * τ y) :=
    Finset.sum_nonneg fun k _ => by positivity
  rcases le_or_gt (τ y) (R₂ + 1 / 2) with hy | hy
  · refine (hn' y hy).trans (ENNReal.one_le_ofReal.2 ?_)
    have h3 : 1 ≤ Real.exp (R₂ + 1 / 2) * Real.exp (-1 * τ y) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    exact h3.trans (le_add_of_nonneg_left (by positivity))
  · obtain ⟨k, p, hp, hpy⟩ := h.exists_map_eq (x := y) (by
      linarith [abs_nonneg R₀, abs_nonneg R₁])
    have h3 : τ y = (Φ k).sign * p.1 := hpy ▸ h.apply_map k p hp
    have h4 := hn k p (h3 ▸ hy)
    rw [show (Φ k).map p = y from hpy, ← h3, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (A k).coe_nonneg] at h4
    have h5 := hC₀ y
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C₀.coe_nonneg] at h5
    have h6 := orderSize_sub_le ((hv n).1.sub hu₀) hw 2 y
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at h6
    have h7 : (A k : ℝ) * (C k * Real.exp (-δ' k * (τ y - 1 / 2 - t₀))) ≤
        A k * (|C k| * Real.exp (δ' k * (1 / 2 + t₀))) * Real.exp (-δ' k * τ y) := by
      rw [mul_assoc, mul_assoc |C k|, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self _) (le_of_eq ?_)
        (Real.exp_pos _).le (abs_nonneg _)) (A k).coe_nonneg
      ring_nf
    refine h6.trans ((add_le_add (h4.trans (ENNReal.ofReal_le_ofReal h7)) h5).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h8 := Finset.single_le_sum (f := fun k => (A k : ℝ) * (|C k| *
      Real.exp (δ' k * (1 / 2 + t₀))) * Real.exp (-δ' k * τ y)) (fun k _ => by positivity)
        (Finset.mem_univ k)
    have h9 : 0 ≤ Real.exp (R₂ + 1 / 2) * Real.exp (-1 * τ y) := by positivity
    linarith

end FurtherProofs.MonopoleKnot.SpincBundle
