/-
Limits on one half of longer and longer necks which lose nothing.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.AtMostOnce
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.HalfLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.LateEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CalmHalves

/-!
# Limits on one half which lose nothing

On one half of longer and longer necks let solutions be near classes.  What they lose on the outer
ends are natural numbers, and a rest on the necks.  If they have a limit without bubbles and lose no
energy on the outer ends and on the necks, they converge with no loss up to beyond the middle of the
necks.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsHalfNear.exists_nat`: the losses.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsHalfNear.tendsto_lintegral_end`: the energy on
  an outer end.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isCalmLimit_of_isClose`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsLimitBefore.isCalmLimit`: limits which lose no
  energy.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace lateTime_lt_iff)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {η κ : Type*} [Finite η] [Finite κ] {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {σ : ℝ} {ε : κ → ℝ} {Λ Φ ι : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)} {l : Filter ι}
  {z : ι → Λ × (M → FormSpace)} {t : ι → ℝ} {x : ∀ k, (N k).CriticalClass}
  {z' : Λ × (M → FormSpace)} {u : ∀ k, (Sum.elim K N k).CriticalClass} {q : κ → ℝ} {s : M → ℝ}
  {r : ι → ℝ}

namespace QuaternionBundle.Ends

/-- **The losses at the outer ends** of one half, and the rest at the necks. -/
theorem IsHalfNear.exists_nat [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem F.theory Λ Φ}
    {A : ι → M → FormSpace} {q₀ : ℝ} (h : W.IsHalfNear l A t x u q₀ q) {U : Set Λ}
    {c₀ : (∀ k, (Sum.elim K N k).CriticalClass) → ℝ}
    {c : ∀ k, (Sum.elim K N k).CriticalClass → (Sum.elim K N k).CriticalClass → ℝ}
    (hW : W.IsGrading P U c₀ c) (ξ : ∀ k, (K k).CriticalClass) : ∃ e : κ → ℕ,
      (∀ k, 4 * q k + (if 0 < ε k then c (.inr k) (u (.inr k)) (x k) else
        c (.inr k) (x k) (u (.inr k))) = e k) ∧
      4 * (q₀ + ∑ᶠ k, q k) + c₀ (Sum.rec ξ x) = 4 * q₀ + c₀ u + ∑ᶠ k, (e k : ℝ) +
        ∑ᶠ k, if 0 < σ then c (.inl k) (u (.inl k)) (ξ k) else c (.inl k) (ξ k) (u (.inl k)) := by
  have := Fintype.ofFinite η
  have := Fintype.ofFinite κ
  have h3 (k : κ) : ∃ e : ℕ, 4 * q k + (if 0 < ε k then c (.inr k) (u (.inr k)) (x k) else
      c (.inr k) (x k) (u (.inr k))) = e := (h.isBrokenAfter k).exists_nat (hW.isGrading (.inr k))
  choose e he using h3
  refine ⟨e, he, ?_⟩
  have h4 : c₀ (Sum.rec ξ x) = c₀ u + (∑ k, (if 0 < σ then c (.inl k) (u (.inl k)) (ξ k) else
      c (.inl k) (ξ k) (u (.inl k))) + ∑ k, if 0 < ε k then c (.inr k) (u (.inr k)) (x k) else
        c (.inr k) (x k) (u (.inr k))) := by
    rw [hW.eq_add u (Sum.rec ξ x), finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    rfl
  have h5 := Finset.sum_congr (rfl : (Finset.univ : Finset κ) = Finset.univ) fun k _ => he k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h5
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, h4]
  linarith

variable {P : Family F Λ} {C : Λ → (M → FormSpace) → Φ}

omit [Finite η] [Finite κ] in
/-- **Limits of solutions on compact parts**, if the solutions have little energy far out. -/
theorem isCalmLimit_of_isClose (hP : P.IsAdapted W) (hz : ∀ i, F.IsConnection (z i).2)
    (h0 : ∀ c, ∀ᶠ i in l, ∀ y, s y < r i + c → (P.problem C).equation (z i) y = 0)
    (hz' : F.IsConnection z'.2) (h0' : (P.problem C).equation z' = 0) (hu : z'.2 ∈ W.withLimits u)
    (hE : ∀ e : ℝ, 0 < e → ∃ R, ∀ c, ∀ᶠ i in l, ∫⁻ x in {x | R < W.time x ∧ s x < r i + c},
      F.endDensity W.time (z i).2 x ∂T.volume ≤ ENNReal.ofReal e)
    (hc : ∀ (τ : ℝ) {δ : ℝ≥0∞}, 0 < δ → ∀ᶠ i in l, ∃ A : M → FormSpace,
      (∀ x, W.time x < τ → A x = (z i).2 x) ∧ ∃ g ∈ F.gaugeGroup,
        T.IsClose ∅ (F.gaugeTransform g A) z'.2 δ) :
    W.IsCalmLimit l r (fun i => (z i).2) z'.2 u s where
  isConnection := hz
  isConnection_limit := hz'
  mem_withLimits := hu
  exists_isSolutionAfter k := hP.exists_isSolutionAfter hz' h0' k
  exists_equation := by
    obtain ⟨R, hR, h1⟩ := hP.exists_forall_selfDualCurvature_add
    refine ⟨R, fun c => (h0 c).mono fun i hi k τ y j hτ hs => ?_⟩
    exact h1 _ _ (hz i) k τ y hτ (hi _ hs) j
  exists_lintegral_le := hE
  isQuiet τ {δ} hδ := by
    filter_upwards [hc τ (ENNReal.coe_pos.2 hδ)] with i ⟨A, hA, g, hg, hc⟩
    have h1 (x : M) (hx : W.time x < τ) :
        F.gaugeTransform g (z i).2 x = F.gaugeTransform g A x :=
      QuaternionBundle.gaugeTransform_apply_congr g (hA x hx).symm
    refine ⟨_, rfl, g, fun x hx => ⟨hg.1.isSmoothAt x, hg.2 x, ?_⟩, fun p hp => ?_⟩
    · rw [h1 x hx]
      exact_mod_cast hc.enorm_le x (notMem_empty x)
    · refine ((eLpNorm_congr_ae ((ae_restrict_mem (measurableSet_lt
        W.isEndSystem.contMDiff.continuous.measurable measurable_const)).mono fun x hx =>
          congrArg (· - _) (h1 x hx))).trans_le
            (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans (hc.eLpNorm_le p hp)

variable (hP : P.IsAdapted W) (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s)
  (hr : Tendsto r l atTop) (hz : ∀ i, F.IsConnection (z i).2)
  (h0 : ∀ c, ∀ᶠ i in l, ∀ y, s y < r i + c → (P.problem C).equation (z i) y = 0)
include hP hs hr hz h0

/-- **Limits which lose no energy** on the outer ends and on the necks. -/
theorem IsLimitBefore.isCalmLimit (h : W.IsLimitBefore (P.problem C) l z t z' u 0)
    (hq : W.IsQuietUntil l (fun i => (z i).2) t) {b : ι → ℝ} (hb : ∀ c, ∀ᶠ i in l, r i + c ≤ b i)
    (hK : ∀ k, Tendsto (fun i => ∫⁻ y in {y | t i < W.time y ∧ W.time y ≤ b i} ∩
      (W.endAt (.inl k)).map.target, F.endDensity W.time (z i).2 y ∂T.volume) l (𝓝 0))
    (hN : ∀ k, Tendsto (fun i => ∫⁻ y in {y | t i < W.time y} ∩ (W.endAt (.inr k)).map.target,
      F.endDensity W.time (z i).2 y ∂T.volume) l (𝓝 0)) :
    W.IsCalmLimit l r (fun i => (z i).2) z'.2 u s := by
  refine isCalmLimit_of_isClose hP hz h0 h.isField.1 h.equation_eq_zero h.mem_withLimits
    (fun e he => ?_) fun τ δ hδ => ?_
  · obtain ⟨R, hR⟩ := hq.exists_lintegral_lt_le (half_pos he)
    refine ⟨R, fun c => ?_⟩
    have := Fintype.ofFinite η
    have := Fintype.ofFinite κ
    have h1 : Tendsto (fun i => ∑ k, (∫⁻ y in {y | t i < W.time y ∧ W.time y ≤ b i} ∩
        (W.endAt (.inl k)).map.target, F.endDensity W.time (z i).2 y ∂T.volume) +
      ∑ k, ∫⁻ y in {y | t i < W.time y} ∩ (W.endAt (.inr k)).map.target,
        F.endDensity W.time (z i).2 y ∂T.volume) l (𝓝 0) := by
      simpa using (tendsto_finsetSum _ fun k _ => hK k).add (tendsto_finsetSum _ fun k _ => hN k)
    filter_upwards [hR 1, h1.eventually_le_const (ENNReal.ofReal_pos.2 (half_pos he)), hb (c + 3),
      hr.eventually_gt_atTop (-c), hq.tendsto.eventually_ge_atTop 0] with i h2 h3 h4 h5 h6
    refine (lintegral_mono_set (t := {y | R < W.time y ∧ W.time y < t i + 1} ∪
      ((⋃ k, {y | t i < W.time y ∧ W.time y ≤ b i} ∩ (W.endAt (.inl k)).map.target) ∪
        ⋃ k, {y | t i < W.time y} ∩ (W.endAt (.inr k)).map.target)) fun y hy => ?_).trans ?_
    · rcases lt_or_ge (W.time y) (t i + 1) with h7 | h7
      · exact .inl ⟨hy.1, h7⟩
      obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (x := y) (by linarith)
      have h8 : t i < W.time ((W.endAt k).map p) := (lt_add_one (t i)).trans_le h7
      have h9 : W.time ((W.endAt k).map p) = Sum.elim (fun _ => σ) ε k * p.1 :=
        W.isEndSystem.apply_map k p hp
      have h10 := (W.endAt k).map.map_source hp
      refine .inr ?_
      rcases k with k | k
      · have h11 := (hs.apply_map k p hp).symm.trans_lt hy.2
        rw [lateTime_lt_iff (by linarith)] at h11
        have h12 : σ * p.1 - 1 < r i + c + 2 := h11
        exact .inl (mem_iUnion.2 ⟨k, ⟨h8, h9.trans_le (by
          show σ * p.1 ≤ b i
          linarith)⟩, h10⟩)
      · exact .inr (mem_iUnion.2 ⟨k, h8, h10⟩)
    · refine (lintegral_union_le _ _ _).trans ((add_le_add h2 ((lintegral_union_le _ _ _).trans
        ((add_le_add (lintegral_iUnion_le _ _) (lintegral_iUnion_le _ _)).trans ?_))).trans_eq
          (by rw [← ENNReal.ofReal_add (half_pos he).le (half_pos he).le, add_halves]))
      rwa [tsum_fintype, tsum_fintype]
  · filter_upwards [h.exists_isClose rfl hδ, hq.tendsto.eventually_ge_atTop τ]
      with i ⟨A, _, hA, g⟩ hτ
    exact ⟨A, fun x hx => hA x (hx.le.trans hτ), g⟩

omit [Finite η] [Finite κ] in
/-- **The energy on an outer end** which loses no charge. -/
theorem IsHalfNear.tendsto_lintegral_end {q₀ : ℝ}
    (h : W.IsHalfNear l (fun i => (z i).2) t x u q₀ q) {k : κ} (hq : q k = 0)
    (hk : ∀ δ > 0, ∀ᶠ i in l, W.IsNearAfter (z i).2 (.inr k) (x k) δ (t i)) :
    Tendsto (fun i => ∫⁻ y in {y | t i < W.time y} ∩ (W.endAt (.inr k)).map.target,
      F.endDensity W.time (z i).2 y ∂T.volume) l (𝓝 0) := by
  obtain ⟨R, hR, h1⟩ := hP.exists_forall_selfDualCurvature_add
  refine W.tendsto_lintegral_end (k := .inr k) hz h.tendsto ⟨R, ?_⟩ (fun i => h.integrableOn i k) ?_
    hk
  · filter_upwards [h0 0, hr.eventually_gt_atTop 0] with i h2 h3 τ y (hτ : R < ε k * τ) j
    exact h1 _ _ (hz i) (.inr k) τ y hτ
      (h2 _ ((hs.apply_inr k (hR.trans_lt hτ)).trans_lt (by linarith))) j
  · have h2 := (h.tendsto_end k).const_mul (Real.pi ^ 2)
    simp only [hq, mul_zero, mul_inv_cancel_left₀ (by positivity : Real.pi ^ 2 ≠ 0)] at h2
    exact h2

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
