/-
Solutions on a four-orbifold up to quiet times are near classes far out.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.InnerLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ParameterLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.PartEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.TailEnergy

/-!
# Solutions up to quiet times

Connections on a four-orbifold with cylindrical ends solve the equations of a family up to times
which tend to infinity, and far out they have little energy up to these times.  Then they are near
classes far out, and their charges converge along each ultrafilter.  This needs no assumption on the
strata of the orbifold.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_forall_isNear`: **the classes** of
  connections which solve the equations on the ends.
* `FurtherProofs.Orbifold.Family.IsAdapted.exists_isNearUntil`: those of solutions.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsNearUntil.eq_of_isLimitBefore`: they are those
  of the limit, if there is one.
-/

open scoped Topology ENNReal NNReal
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F.Ends N ε}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {ι : Type*}
  {l : Ultrafilter ι}
  {z : ι → Λ × (M → FormSpace)} {t : ι → ℝ} {l₀ : Λ} {Z : Λ → (M → FormSpace) → Φ}

omit [T2Space M] [Finite κ] [NormedSpace ℝ Λ] in
/-- **The classes far out** are the limits of the limit, and the charge is its charge, up to
bubbles. -/
theorem QuaternionBundle.Ends.IsNearUntil.eq_of_isLimitBefore {l : Filter ι} [l.NeBot]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {u u' : ∀ k, (N k).CriticalClass} {q : ℝ}
    (h : W.IsNearUntil l (fun n => (z n).2) t u q) (hN : ∀ k, (N k).term.IsRegular)
    {P : Problem F.theory Λ Φ} {z' : Λ × (M → FormSpace)} {m : ℕ}
    (hB : W.IsLimitBefore P l z t z' u' m) : u = u' ∧ q = F.charge z'.2 + m / 4 := by
  refine ⟨funext fun k => ?_, tendsto_nhds_unique h.tendsto_charge hB.tendsto_charge⟩
  obtain ⟨δ, hδ, h1⟩ := SliceDatum.exists_forall_isNear_eq (hN k)
  obtain ⟨R, hR⟩ := h.exists_isNear hδ
  obtain ⟨R', hR'⟩ := hB.exists_isNear hδ
  obtain ⟨n, h2, h3, h4⟩ := (hR.and (hR'.and (h.tendsto.eventually_ge_atTop (max R R')))).exists
  have h5 : ε k * (ε k * t n) = t n := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  exact h1 _ _ _ (h2 k _ (((le_max_left _ _).trans h4).trans_eq h5.symm) h5.le)
    (h3 k _ (((le_max_right _ _).trans h4).trans_eq h5.symm) h5.le)

omit [T2Space M] in
/-- **The classes far out** of connections which solve the equations on the ends up to quiet times.
-/
theorem QuaternionBundle.Ends.exists_forall_isNear (W : F.Ends N ε)
    (hN : ∀ k, (N k).term.IsRegular) {Q : (M → FormSpace) → M → FormSpace} {R : ℝ}
    (hQ : ∀ k, (W.toEnd k).IsSliceTermAfter Q R) {A : ι → M → FormSpace}
    (hA : ∀ n, F.IsConnection (A n)) (ht : Tendsto t l atTop)
    (hs : ∀ r, ∀ᶠ n in l, ∀ k s y, R < ε k * s → ε k * s < t n + r → ∀ i : Fin 3,
      F.selfDualCurvature (A n) i ((W.endAt k).map (s, y)) +
        (N k).term.toFun ((W.toEnd k).slice (A n) s) y i = 0)
    (hq : ∀ δ > 0, ∃ R, ∀ r, ∀ᶠ n in l, ∫⁻ x in {x | R < W.time x ∧ W.time x < t n + r},
      F.endDensity W.time (A n) x ∂T.volume ≤ ENNReal.ofReal δ) :
    ∃ u : ∀ k, (N k).CriticalClass, ∀ δ > 0, ∃ R, ∀ᶠ n in l, ∀ k r, R ≤ ε k * r → ε k * r ≤ t n →
      (N k).IsNear δ ((W.toEnd k).slice (A n) r) (u k) := by
  have hΦ := W.isEndSystem
  have (k : κ) : ConnectedSpace (W.toEnd k).toEnd.Slice :=
    inferInstanceAs (ConnectedSpace (N k).Slice)
  obtain ⟨u, A', hA'⟩ := hΦ.exists_isQuietCut (Φ := W.toEnd) (l := l) hN hQ hA ht (fun r => by
      filter_upwards [hs r, ht.eventually_gt_atTop (max R 0 + r)] with n hn hRn x hx
      obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
      have h4 : max R 0 < W.time x := by linarith
      obtain ⟨k, ⟨s, y⟩, hp, rfl⟩ := hΦ.exists_map_eq ((le_max_right R 0).trans_lt h4)
      have h2 := W.isEndSystem.apply_map k (s, y) hp
      have h5 := (le_max_left R 0).trans_lt (h4.trans_eq h2)
      refine (congrArg _ (hQ k _ (hA n) s y h5)).trans (PiLp.ext fun i => ?_)
      refine Fin.cases (add_zero 0) (fun i => ?_) i
      exact hn k s y h5 (h2.symm.trans_lt (by linarith)) i) fun r => by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (W.tendsto_lintegral_of_quiet ht hq r) (fun _ => zero_le) fun n => ?_
      exact lintegral_mono_set fun x (hx : |W.time x - t n| < r) => hx.le
  refine ⟨u, fun δ hδ => W.exists_isNear_before hN ht hA ⟨R, hs⟩ hq (fun δ hδ => ?_) hδ⟩
  filter_upwards [hA'.exists_near hδ, ht.eventually_gt_atTop 0] with n hn h0 k s hs
  obtain ⟨X, hX, g, hg, h1⟩ := hn k s hs.ge
  have h2 : (W.toEnd k).slice (A' n) s = (W.toEnd k).slice (A n) s := funext fun y =>
    PiLp.ext fun i => congrArg (fun v : FormSpace => v i.succ)
      (hA'.apply_eq ((W.time_map k (p := (s, y)) (h0.trans_eq hs.symm)).trans_le hs.le))
  exact ⟨X, hX, g, hg, h2 ▸ h1⟩

/-- **Solutions up to quiet times** are near classes far out. -/
theorem Family.IsAdapted.exists_isNearUntil (hP : P.IsAdapted W) (hN : ∀ k, (N k).term.IsRegular)
    (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀)) (hz : ∀ n, F.IsConnection (z n).2)
    (h0 : ∀ r, ∀ᶠ n in l, ∀ x, W.time x < t n + r → (P.problem Z).equation (z n) x = 0)
    (hq : W.IsQuietUntil l (fun n => (z n).2) t) :
    ∃ u q, W.IsNearUntil l (fun n => (z n).2) t u q := by
  have := Fintype.ofFinite κ
  have hτ : Continuous W.time := W.isEndSystem.contMDiff.continuous
  -- the equations of the slices
  obtain ⟨R, hR, hs⟩ := hP.exists_forall_selfDualCurvature_add
  obtain ⟨R', hR', hcore, hs'⟩ := hP.exists_isSliceTermAfter
  have h1 (r : ℝ) : ∀ᶠ n in l, ∀ k s y, R < ε k * s → ε k * s < t n + r → ∀ i : Fin 3,
      F.selfDualCurvature (z n).2 i ((W.endAt k).map (s, y)) +
        (N k).term.toFun ((W.toEnd k).slice (z n).2 s) y i = 0 := by
    filter_upwards [h0 r] with n hn k s y hs1 hs2
    refine hs _ _ (hz n) k s y hs1 (hn _ ?_)
    rwa [W.time_map k (p := (s, y)) (hR.trans_lt hs1)]
  -- the classes
  obtain ⟨u, hu⟩ := W.exists_forall_isNear (l := l) (R := max R R') hN
    (fun k A hA s y hs => hs' l₀ k A hA s y ((le_max_right _ _).trans_lt hs)) hz hq.tendsto
    (fun r => (h1 r).mono fun n hn k s y hs => hn k s y ((le_max_left _ _).trans_lt hs))
    fun δ hδ => hq.exists_lintegral_lt_le hδ
  -- the charge is bounded
  obtain ⟨S, hS⟩ := hu 1 one_pos
  set a := max (max R R' + 1) S
  have haR : max R R' < a := (lt_add_one _).trans_le (le_max_left _ _)
  have ha0 : 0 < a := (hR.trans (le_max_left R R')).trans_lt haR
  have hG (x : M) (hx : a < W.time x) : (P.metric l₀).toFun x = 1 :=
    P.metric_eq_one l₀ (hcore x (((le_max_right _ _).trans_lt haR).trans hx))
  obtain ⟨C₀, hC₀⟩ := hq.exists_lintegral_le
  obtain ⟨C₁, hC₁⟩ := Family.exists_lintegral_le (C := Z) (b := 0)
    (S := fun _ => {x | W.time x ≤ a}) ha0.le hG hl hz (by
      filter_upwards [h0 1, hq.tendsto.eventually_ge_atTop a] with n h1 h2 x hx
      rw [h1 x (by linarith), norm_zero]
      exact le_rfl) ⟨C₀, by
      filter_upwards [hC₀, hq.tendsto.eventually_ge_atTop a] with n h1 h2
      exact (lintegral_mono_set fun x hx => le_trans hx h2).trans h1⟩
  have key : ∀ᶠ n in l, |∫ x in {x | W.time x ≤ t n}, F.chargeDensity (z n).2 x ∂T.volume| ≤
      C₁ + C₀ + ∑ k, 2 * ((N k).term.bound * 1 * (N k).frame.volume.real univ) := by
    filter_upwards [h1 1, hS, hC₀, hC₁, hq.tendsto.eventually_ge_atTop a] with n h1 h2 h3 h4 h5
    have hε (k : κ) (r : ℝ) : ε k * (ε k * r) = r := by rw [← mul_assoc, W.sign_mul_self, one_mul]
    have e1 := W.energy_sub (hz n) ha0 h5 fun k s y hs hs' =>
      h1 k s y (((le_max_left _ _).trans_lt haR).trans_le hs) (by linarith)
    have e2 : (∫⁻ x in {x | a < W.time x ∧ W.time x ≤ t n}, F.endDensity W.time (z n).2 x
        ∂T.volume).toReal ≤ C₀ :=
      ENNReal.toReal_le_coe_of_le_coe ((lintegral_mono_set fun x hx => hx.2).trans h3)
    have e3 : |∫ x in {x | W.time x ≤ a}, F.chargeDensity (z n).2 x ∂T.volume| ≤ C₁ := by
      rw [← QuaternionBundle.setIntegral_chargeDensity_stretch (P.metric l₀) (hz n)
        (measurableSet_le hτ.measurable measurable_const), ← Real.norm_eq_abs]
      refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_coe_of_le_coe
        ((setLIntegral_mono' (measurableSet_le hτ.measurable measurable_const) fun x hx =>
          ?_).trans h4))
      rw [QuaternionBundle.endDensity, if_neg (by simpa using hx)]
      exact ENNReal.ofReal_le_ofReal ((F.stretch (P.metric l₀)).abs_chargeDensity_le _ x)
    have e4 (k : κ) {r : ℝ} (hr : a ≤ r) (hr' : r ≤ t n) :
        |(N k).term.function ((W.toEnd k).slice (z n).2 (ε k * r)) - (N k).value (u k)| ≤
          (N k).term.bound * 1 * (N k).frame.volume.real univ :=
      (h2 k (ε k * r) ((le_max_right _ _).trans (hr.trans_eq (hε k r).symm))
        ((hε k r).trans_le hr')).abs_function_sub_le
          ((W.toEnd k).isConnection_slice (hz n) ((ha0.trans_le hr).trans_eq (hε k r).symm))
    have e5 (k : κ) : |ε k * (N k).term.function ((W.toEnd k).slice (z n).2 (ε k * t n)) -
        ε k * (N k).term.function ((W.toEnd k).slice (z n).2 (ε k * a))| ≤
          2 * ((N k).term.bound * 1 * (N k).frame.volume.real univ) := by
      have h6 : |ε k| = 1 := by
        rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h <;> simp [h]
      rw [← mul_sub, abs_mul, h6, one_mul]
      have h7 := abs_le.1 (e4 k h5 le_rfl)
      have h8 := abs_le.1 (e4 k le_rfl h5)
      exact abs_le.2 ⟨by linarith [h7.1, h8.2], by linarith [h7.2, h8.1]⟩
    have e6 := abs_le.1 ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e5 k))
    rw [Finset.sum_sub_distrib] at e6
    rw [QuaternionBundle.Ends.energy, QuaternionBundle.Ends.energy] at e1
    have e7 := abs_le.1 e3
    have e8 := ENNReal.toReal_nonneg (a := ∫⁻ x in {x | a < W.time x ∧ W.time x ≤ t n},
      F.endDensity W.time (z n).2 x ∂T.volume)
    exact abs_le.2 ⟨by linarith [e6.1, e7.1], by linarith [e6.2, e7.2]⟩
  obtain ⟨q, -, hqc⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map fun n =>
    ∫ x in {x | W.time x ≤ t n}, F.chargeDensity (z n).2 x ∂T.volume) (key.mono fun n => abs_le.1)
  exact ⟨u, _, hq, fun hδ => hu _ hδ, Tendsto.const_mul _ hqc⟩

end FurtherProofs.Orbifold
