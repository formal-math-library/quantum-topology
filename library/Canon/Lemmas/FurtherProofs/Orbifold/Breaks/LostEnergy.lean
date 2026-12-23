/-
Solutions on a four-orbifold which lose one trajectory lose no other energy.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.AtMostOnce
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.BrokenLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ChargeBefore
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.QuietTrajectories

/-!
# The energy of solutions which lose one trajectory

On a four-orbifold with cylindrical ends let the dimension which solutions lose at the ends be one.
Then they lose one trajectory of dimension one, and no other energy.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsLimitBefore.exists_lintegral_le`: the energy
  before the times up to which the solutions converge.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsBrokenLimit.exists_isTrajectoryLimit`: the
  trajectory and the energy away from it.
-/

open scoped Topology ENNReal NNReal
open Set Filter MeasureTheory
open FurtherProofs.InstantonKnot (translate)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {ι : Type*} {l : Filter ι}

/-- Translates of connections which are calm at given times. -/
theorem SliceDatum.IsCalmAt.comp_translate {N : SliceDatum J} {A : ι → ℝ × N.Slice → FormSpace}
    {t c : ι → ℝ} {s : N.CriticalClass} (h : N.IsCalmAt l A (fun n => t n + c n) s)
    (hA : ∀ n, N.bundle.cylinder.IsConnection (A n)) :
    N.IsCalmAt l (fun n => A n ∘ translate N.Slice (t n)) c s := by
  have h1 := SliceDatum.IsCalmAt.of_translate (A := fun n => A n ∘ translate N.Slice (t n))
    (t := fun n => -t n) (c := fun n => t n + c n) (l := l) (s := s)
    (fun n => (hA n).comp_translate _) (by
      convert h using 2
      exact funext fun p => congrArg (A _) (Prod.ext (neg_add_cancel_right p.1 _) rfl))
  simpa only [neg_add_cancel_left] using h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

namespace QuaternionBundle.Ends

variable {A : ι → M → FormSpace} {t : ι → ℝ}

section Broken

variable {k : κ} {s s' : (N k).CriticalClass} {q : ℝ}

omit [J.Boundaryless] in
/-- Connections which agree far out on an end. -/
private theorem eventuallyEq {A : M → FormSpace} {D : ℝ × (N k).Slice → FormSpace}
    (h : ∀ p, 1 ≤ ε k * p.1 → D p = A ((W.endAt k).map p)) {p : ℝ × (N k).Slice}
    (hp : 1 < ε k * p.1) : D =ᶠ[𝓝 p] A ∘ (W.endAt k).map :=
  (continuousAt_const.eventually_lt (continuousAt_fst.const_mul _) hp).mono fun p hp => h p hp.le

/-- **Broken solutions are calm** at the times after which they break. -/
theorem IsBrokenAfter.exists_isCalmAt (h : W.IsBrokenAfter l A t k s s' q) :
    ∃ D : ι → ℝ × (N k).Slice → FormSpace, (∀ n, (N k).bundle.cylinder.IsConnection (D n)) ∧
      (∀ n p, 1 ≤ ε k * p.1 → D n p = A n ((W.endAt k).map p)) ∧
        (N k).IsCalmAt l D (fun n => ε k * t n) s := by
  obtain ⟨D, b, hD, -, h⟩ := h
  rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hε | hε
  · rw [if_pos (by rw [hε]; exact one_pos)] at h
    refine ⟨D, h.isConnection, hD, ?_⟩
    simpa only [hε, one_mul] using h.isCalmAt_left
  · rw [if_neg (by rw [hε]; norm_num)] at h
    refine ⟨D, h.isConnection, hD, ?_⟩
    simpa only [hε, neg_one_mul] using h.isCalmAt_right

/-- The energy in a window of an end. -/
private theorem lintegral_window_eq [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] {A : M → FormSpace} (hA : F.IsConnection A)
    {D : ℝ × (N k).Slice → FormSpace} (hD : (N k).bundle.cylinder.IsConnection D)
    (hDA : ∀ p, 1 ≤ ε k * p.1 → D p = A ((W.endAt k).map p)) {τ a b : ℝ} (ha : 1 ≤ ε k * τ + a)
    (hab : a ≤ b) :
    ∫⁻ y in {y | ε k * τ + a < W.time y ∧ W.time y ≤ ε k * τ + b} ∩ (W.endAt k).map.target,
      F.endDensity W.time A y ∂T.volume = ENNReal.ofReal
        (if 0 < ε k then ∫ r in a..b, (N k).bundle.sliceEnergy (D ∘ translate _ τ) r else
          ∫ r in (-b)..(-a), (N k).bundle.sliceEnergy (D ∘ translate _ τ) r) := by
  have h1 (c : ℝ) : ε k * (ε k * τ + c) = ε k * c + τ := by
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul, add_comm]
  rw [← W.ofReal_abs_integral_sliceEnergy hA hD (by linarith) (by linarith)
    fun p hp => eventuallyEq hDA (ha.trans_lt hp), h1, h1]
  simp only [hD.sliceEnergy_comp_translate]
  rw [← intervalIntegral.integral_comp_add_right]
  have h2 {a b : ℝ} (hab : a ≤ b) : 0 ≤ ∫ r in a..b, (N k).bundle.sliceEnergy D (r + τ) :=
    intervalIntegral.integral_nonneg hab fun _ _ => sliceEnergy_nonneg _ _
  rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hε | hε
  · rw [if_pos (by rw [hε]; exact one_pos), hε, one_mul, one_mul, abs_of_nonneg (h2 hab)]
  · rw [if_neg (by rw [hε]; norm_num), hε, neg_one_mul, neg_one_mul, intervalIntegral.integral_symm,
      abs_neg, abs_of_nonneg (h2 (neg_le_neg hab))]

/-- **Ends of dimension one**: the trajectory, and the times at which it is lost. -/
theorem IsBrokenAfter.exists_isTrajectoryLimit (h : W.IsBrokenAfter l A t k s s' q)
    {c : (N k).CriticalClass → (N k).CriticalClass → ℝ} (hc : (N k).IsGrading c)
    (h1 : 4 * q + (if 0 < ε k then c s s' else c s' s) = 1) :
    ∃ (D : ι → ℝ × (N k).Slice → FormSpace) (τ S : ι → ℝ) (B : ℝ × (N k).Slice → FormSpace),
      (∀ n, (N k).bundle.cylinder.IsConnection (D n)) ∧
      (∀ n p, 1 ≤ ε k * p.1 → D n p = A n ((W.endAt k).map p)) ∧ Tendsto S l atTop ∧
      (∀ᶠ n in l, t n ≤ ε k * τ n - S n) ∧
      (N k).IsCalmAt l (fun n => D n ∘ translate (N k).Slice (τ n)) (fun n => -S n)
        (if 0 < ε k then s else s') ∧
      (N k).IsCalmAt l (fun n => D n ∘ translate (N k).Slice (τ n)) S
        (if 0 < ε k then s' else s) ∧
      (N k).IsTrajectoryLimit l (fun n => D n ∘ translate (N k).Slice (τ n)) S
        (if 0 < ε k then s else s') (if 0 < ε k then s' else s) B 0 ∧ s ≠ s' := by
  obtain ⟨D, b, hD, -, h⟩ := h
  rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hε | hε
  · have h0 : 0 < ε k := by rw [hε]; exact one_pos
    simp only [if_pos h0] at h h1 ⊢
    obtain ⟨hs, τ, S, B, hS, h2, hB, h3⟩ := h.exists_trajectory hc h1
    refine ⟨D, τ, S, B, h.isConnection, hD, hS, ?_, ?_, h3.left.comp_translate h.isConnection, hB,
      hs⟩
    · simpa only [hε, one_mul] using h2.le
    · exact SliceDatum.IsCalmAt.comp_translate (by simpa only [sub_eq_add_neg] using h2.right)
        h.isConnection
  · have h0 : ¬0 < ε k := by rw [hε]; norm_num
    simp only [if_neg h0] at h h1 ⊢
    obtain ⟨hs, τ, S, B, hS, h2, hB, h3⟩ := h.exists_trajectory hc h1
    refine ⟨D, τ, S, B, h.isConnection, hD, hS, ?_, ?_, h3.left.comp_translate h.isConnection, hB,
      hs.symm⟩
    · filter_upwards [h3.le] with n hn
      rw [hε]
      linarith
    · exact SliceDatum.IsCalmAt.comp_translate (by simpa only [sub_eq_add_neg] using h2.right)
        h.isConnection

end Broken

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [Finite κ] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Family F Λ} {z : ι → Λ × (M → FormSpace)} {z' : Λ × (M → FormSpace)}
  {u x : ∀ k, (N k).CriticalClass} {q : κ → ℝ}

/-- **Solutions which converge before given times are quiet** up to these times if they break after
them. -/
theorem IsLimitBefore.exists_lintegral_le [∀ k, ConnectedSpace (N k).Slice]
    (hN : ∀ k, (N k).term.IsRegular) (hP : P.IsAdapted W) (hz : ∀ i, F.IsConnection (z i).2)
    (h0 : ∀ i, (P.problem fun _ _ => ()).equation (z i) = 0) (ht : Tendsto t l atTop)
    (h : W.IsLimitBefore (P.problem fun _ _ => ()) l z t z' u 0)
    (hb : ∀ k, W.IsBrokenAfter l (fun i => (z i).2) t k (u k) (x k) (q k)) {e : ℝ} (he : 0 < e) :
    ∃ R, ∀ᶠ i in l, ∫⁻ y in {y | R < W.time y ∧ W.time y ≤ t i},
      F.endDensity W.time (z i).2 y ∂T.volume ≤ ENNReal.ofReal e := by
  obtain ⟨R, hR, hs⟩ := hP.exists_forall_selfDualCurvature_add
  choose D hD hDz hDc using fun k => (hb k).exists_isCalmAt
  have hE : ∃ C : ℝ≥0, ∀ᶠ i in l, ∫⁻ y in {y | R < W.time y ∧ W.time y ≤ t i},
      F.endDensity W.time (z i).2 y ∂T.volume ≤ C := by
    obtain ⟨C, hC, h1⟩ := hP.exists_forall_lintegral_before_le z'.1
    have h2 := h.tendsto_charge
    rw [Nat.cast_zero, zero_div, add_zero] at h2
    refine ⟨(C * (F.charge z'.2 + 1 + C)).toNNReal, ?_⟩
    filter_upwards [h.tendsto_fst.eventually h1, ht.eventually_ge_atTop C,
      h2.eventually_le_const (lt_add_one _)] with i h3 h4 h5
    have h6 := (h3 _ (hz i) (fun _ => t i) (fun _ => h4) fun y _ => congrFun (h0 i) y).2
    rw [W.before_const (hC.trans h4), W.chargeBefore_const (hC.trans h4)] at h6
    exact (lintegral_mono_set fun y hy => hy.2).trans (h6.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (add_le_add_left h5 C) hC)))
  have hq : Tendsto (fun i => ∫⁻ y in {y | |W.time y - t i| ≤ 2},
      F.endDensity W.time (z i).2 y ∂T.volume) l (𝓝 0) :=
    W.tendsto_lintegral_near hz ht hD (fun k i p hp => eventuallyEq (hDz k i) hp)
      (fun k r hr => (hDc k).tendsto_energy hr) 2
  exact W.exists_lintegral_le_of_isClose hN ht h.isField.1 h.mem_withLimits
    (fun k => hP.exists_isSolutionAfter h.isField.1 h.equation_eq_zero k)
    (.of_forall fun i k σ y hσ _ j => hs _ _ (hz i) k σ y hσ (congrFun (h0 i) _) j) hE hq
    (fun δ hδ => (h.exists_isClose rfl hδ).mono fun i ⟨A, hA, h1⟩ => ⟨A, hA.1, h1⟩) he

/-- The energy after the times up to which solutions converge, if they lose charge on one end
only. -/
private theorem IsLimitBefore.tendsto_toReal_lintegral [∀ k, ConnectedSpace (N k).Slice]
    (hN : ∀ k, (N k).term.IsRegular) (hP : P.IsAdapted W) (hz : ∀ i, F.IsConnection (z i).2)
    (h0 : ∀ i, (P.problem fun _ _ => ()).equation (z i) = 0) (hzx : ∀ i, (z i).2 ∈ W.withLimits x)
    (ht : Tendsto t l atTop) {m : ℕ} (h : W.IsLimitBefore (P.problem fun _ _ => ()) l z t z' u m)
    (hq : Tendsto (fun i => F.charge (z i).2) l (𝓝 (F.charge z'.2 + m / 4 + ∑ᶠ k, q k))) {k : κ}
    (hk : ∀ j ≠ k, u j = x j ∧ q j = 0) :
    Tendsto (fun i => (∫⁻ y in {y | t i < W.time y},
      F.endDensity W.time (z i).2 y ∂T.volume).toReal) l
        (𝓝 (Real.pi ^ 2 * q k - ε k * ((N k).value (x k) - (N k).value (u k)))) := by
  cases nonempty_fintype κ
  obtain ⟨R₀, hsol⟩ := hP.exists_forall_isSolutionAfter fun _ _ => ()
  have hs (i : ι) := hsol (z i) (hz i) (h0 i)
  have h1 := W.tendsto_charge_sub_lintegral hz hzx hs (fun i => integrable_chargeDensity hN (hz i)
    (hzx i) fun j => ⟨R₀, hs i j⟩) ht (u := u) fun δ hδ => by
      obtain ⟨R, hR⟩ := h.exists_isNear hδ
      filter_upwards [hR, ht.eventually_ge_atTop R] with i h1 h2 j
      have h3 : ε j * (ε j * t i) = t i := by rw [← mul_assoc, W.sign_mul_self, one_mul]
      exact h1 j _ (h2.trans_eq h3.symm) h3.le
  have h2 := ((hq.sub h.tendsto_charge).const_mul (Real.pi ^ 2)).sub h1
  rw [add_sub_cancel_left, finsum_eq_single q k fun j h => (hk j h).2, Finset.sum_eq_single k
    (fun j _ h => by rw [(hk j h).1, sub_self, mul_zero]) fun h => (h (Finset.mem_univ k)).elim]
    at h2
  refine h2.congr fun i => ?_
  rw [mul_sub, mul_inv_cancel_left₀ (by positivity)]
  ring

/-- **Solutions which lose one trajectory lose no other energy.** -/
theorem IsBrokenLimit.exists_isTrajectoryLimit [l.NeBot] [∀ k, ConnectedSpace (N k).Slice]
    (hN : ∀ k, (N k).term.IsRegular) (hP : P.IsAdapted W) (hz : ∀ i, F.IsConnection (z i).2)
    (h0 : ∀ i, (P.problem fun _ _ => ()).equation (z i) = 0) (hzx : ∀ i, (z i).2 ∈ W.withLimits x)
    (h : W.IsBrokenLimit (P.problem fun _ _ => ()) l z x z' u 0 q)
    {c : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℝ} (hc : ∀ k, (N k).IsGrading (c k))
    {k : κ} (hk : 4 * q k + (if 0 < ε k then c k (u k) (x k) else c k (x k) (u k)) = 1)
    (hk' : ∀ j ≠ k, 4 * q j + (if 0 < ε j then c j (u j) (x j) else c j (x j) (u j)) = 0) :
    ∃ (t τ S : ι → ℝ) (D : ι → ℝ × (N k).Slice → FormSpace) (B : ℝ × (N k).Slice → FormSpace),
      Tendsto t l atTop ∧ W.IsLimitBefore (P.problem fun _ _ => ()) l z t z' u 0 ∧
      Tendsto (fun i => ε k * τ i) l atTop ∧ (∀ i, (N k).bundle.cylinder.IsConnection (D i)) ∧
      (∀ i p, 1 ≤ ε k * p.1 → D i p = (z i).2 ((W.endAt k).map p)) ∧ Tendsto S l atTop ∧
      (N k).IsTrajectoryLimit l (fun i => D i ∘ translate (N k).Slice (τ i)) S
        (if 0 < ε k then u k else x k) (if 0 < ε k then x k else u k) B 0 ∧
      4 * (N k).bundle.cylinder.charge B +
        c k (if 0 < ε k then u k else x k) (if 0 < ε k then x k else u k) = 1 ∧
      ∀ e > 0, ∃ R, ∀ᶠ i in l, ∫⁻ y in {y | R < W.time y ∧ ∀ p : ℝ × (N k).Slice,
        0 < ε k * p.1 → (W.endAt k).map p = y → R < |p.1 - τ i|},
          F.endDensity W.time (z i).2 y ∂T.volume ≤ ENNReal.ofReal e := by
  obtain ⟨t, ht, hl, hb⟩ := h.exists_isLimitBefore
  obtain ⟨D, τ, S, B, hD, hDz, hS, htS, h1, h2, hB, hux⟩ :=
    (hb k).exists_isTrajectoryLimit (hc k) hk
  obtain ⟨R₀, hsol⟩ := hP.exists_forall_isSolutionAfter fun _ _ => ()
  have hs (i : ι) := hsol (z i) (hz i) (h0 i)
  have hfin (i : ι) (Q : Set M) : ∫⁻ y in Q, F.endDensity W.time (z i).2 y ∂T.volume ≠ ⊤ :=
    ((setLIntegral_le_lintegral _ _).trans_lt
      (lintegral_endDensity_lt_top (hz i) (hzx i) fun j => ⟨R₀, hs i j⟩)).ne
  set s := if 0 < ε k then u k else x k
  set s' := if 0 < ε k then x k else u k
  have hk₁ : 4 * q k + c k s s' = 1 := by
    simp only [s, s']
    split_ifs at hk ⊢ <;> exact hk
  have hss' : s ≠ s' := by
    simp only [s, s']
    split_ifs
    exacts [hux, hux.symm]
  have hv : ε k * ((N k).value (x k) - (N k).value (u k)) = (N k).value s' - (N k).value s := by
    simp only [s, s']
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hε | hε
    · rw [if_pos (by rw [hε]; exact one_pos), if_pos (by rw [hε]; exact one_pos), hε, one_mul]
    · rw [if_neg (by rw [hε]; norm_num), if_neg (by rw [hε]; norm_num), hε, neg_one_mul, neg_sub]
  -- the other ends are calm
  have hj (j : κ) (hj : j ≠ k) : u j = x j ∧ q j = 0 :=
    let h3 := (hb j).eventually_isNearAfter ht (hc j) (hk' j hj)
    ⟨h3.1, h3.2.1⟩
  set f : ι → ℝ≥0∞ := fun i => ∫⁻ y in {y | t i < W.time y}, F.endDensity W.time (z i).2 y ∂T.volume
  have hf : Tendsto (fun i => (f i).toReal) l
      (𝓝 (Real.pi ^ 2 * q k - ((N k).value s' - (N k).value s))) := by
    rw [← hv]
    exact hl.tendsto_toReal_lintegral hN hP hz h0 hzx ht h.tendsto_charge fun j h => hj j h
  have hsw : ∀ᶠ i in l, (N k).term.IsSolutionOn (Icc (-S i) (S i))
      (D i ∘ translate (N k).Slice (τ i)) := by
    filter_upwards [htS, ht.eventually_gt_atTop (max R₀ 1)] with i h3 h4
    have h5 : (N k).term.IsSolutionOn {σ | max R₀ 1 < ε k * σ} (D i) :=
      isSolutionOn (hz i) (hD i) (fun σ hσ => one_pos.trans ((le_max_right _ _).trans_lt hσ))
        (fun σ hσ y => eventuallyEq (hDz i) ((le_max_right _ _).trans_lt hσ)) fun σ hσ y =>
          hs i k σ y ((le_max_left _ _).trans_lt hσ)
    refine (h5.comp_translate (τ i)).mono fun σ hσ => ?_
    show max R₀ 1 < ε k * (σ + τ i)
    have h6 : -S i ≤ ε k * σ := by
      rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hε | hε <;> rw [hε]
      · linarith [hσ.1]
      · linarith [hσ.2]
    linarith
  have hw := hB.tendsto_energy hS hsw
  set V : ι → Set M := fun i =>
    {y | ε k * τ i + -S i < W.time y ∧ W.time y ≤ ε k * τ i + S i} ∩ (W.endAt k).map.target
  have hV (i : ι) : MeasurableSet (V i) :=
    (W.isEndSystem.contMDiff.continuous.measurable measurableSet_Ioc).inter
      (W.endAt k).map.open_target.measurableSet
  have hfw : ∀ᶠ i in l, (f i).toReal = (∫ r in (-S i)..(S i),
      (N k).bundle.sliceEnergy (D i ∘ translate (N k).Slice (τ i)) r) +
        (∫⁻ y in {y | t i < W.time y} \ V i, F.endDensity W.time (z i).2 y ∂T.volume).toReal := by
    filter_upwards [htS, ht.eventually_ge_atTop 1, hS.eventually_ge_atTop 0] with i h3 h4 h5
    have h6 : ∫⁻ y in V i, F.endDensity W.time (z i).2 y ∂T.volume = ENNReal.ofReal
        (∫ r in (-S i)..(S i), (N k).bundle.sliceEnergy (D i ∘ translate (N k).Slice (τ i)) r) := by
      rw [lintegral_window_eq (hz i) (hD i) (hDz i) (by linarith) (by linarith), neg_neg, ite_self]
    have h7 : {y | t i < W.time y} ∩ V i = V i :=
      inter_eq_right.2 fun y hy => show t i < W.time y by linarith [hy.1.1]
    have h8 := lintegral_inter_add_sdiff (μ := T.volume) (F.endDensity W.time (z i).2)
      {y | t i < W.time y} (hV i)
    rw [h7] at h8
    simp only [f]
    rw [← h8, ENNReal.toReal_add (hfin i _) (hfin i _), h6, ENNReal.toReal_ofReal
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sliceEnergy_nonneg _ _)]
  have hq : 4 * (N k).bundle.cylinder.charge B + c k s s' = 1 := by
    obtain ⟨d, hd, hd0, -⟩ :=
      (hc k).exists_nat hB.isSolutionOn hB.exists_norm_le hB.mem_between hB.integrable
    have h3 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 fun h => hss' (hd0 h).1)
    have h4 := le_of_tendsto_of_tendsto hw hf
      (hfw.mono fun i hi => (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans_eq hi.symm)
    have h5 := le_of_mul_le_mul_left (sub_le_sub_iff_right _ |>.1 h4) (by positivity)
    linarith
  refine ⟨t, τ, S, D, B, ht, hl, ?_, hD, hDz, hS, hB, hq, fun e he => ?_⟩
  · refine tendsto_atTop_mono' l ?_ ht
    filter_upwards [htS, hS.eventually_ge_atTop 0] with i h3 h4
    linarith
  obtain ⟨R₁, hR₁⟩ := hl.exists_lintegral_le hN hP hz h0 ht hb (e := e / 4) (by positivity)
  obtain ⟨R₂, hR₂⟩ := hB.exists_integral_le (hN k) hS (fun i => (hD i).comp_translate _) hsw h1 h2
    (e := e / 4) (by positivity)
  have hr : Tendsto (fun i => (∫⁻ y in {y | t i < W.time y} \ V i,
      F.endDensity W.time (z i).2 y ∂T.volume).toReal) l (𝓝 0) := by
    have h3 := hf.sub hw
    have h4 : (N k).bundle.cylinder.charge B = q k := by linarith
    rw [h4, sub_self] at h3
    refine h3.congr' (hfw.mono fun i hi => ?_)
    rw [hi, add_sub_cancel_left]
  refine ⟨max R₁ R₂, ?_⟩
  filter_upwards [hR₁, hR₂, hr.eventually_le_const (show 0 < e / 4 by positivity), htS,
    ht.eventually_ge_atTop 1, hS.eventually_ge_atTop |R₂|] with i h3 h4 h5 h6 h7 h8
  obtain ⟨h9, h10⟩ := abs_le.1 h8
  have h11 {a b : ℝ} (ha : -S i ≤ a) (hab : a ≤ b) (h : (if 0 < ε k then ∫ r in a..b,
      (N k).bundle.sliceEnergy (D i ∘ translate _ (τ i)) r else
        ∫ r in (-b)..(-a), (N k).bundle.sliceEnergy (D i ∘ translate _ (τ i)) r) ≤ e / 4) :=
    (lintegral_window_eq (hz i) (hD i) (hDz i) (τ := τ i) (by linarith) hab).trans_le
      (ENNReal.ofReal_le_ofReal h)
  refine (lintegral_mono_set fun y hy => ?_).trans ((lintegral_union_le _ _ _).trans
    ((add_le_add ((lintegral_union_le _ _ _).trans (add_le_add h3
      ((ENNReal.le_ofReal_iff_toReal_le (hfin i _) (by positivity)).2 h5)))
    ((lintegral_union_le _ _ _).trans (add_le_add
      (h11 (a := -S i) (b := -R₂) le_rfl (by linarith) (by
        rw [neg_neg, neg_neg]
        split_ifs
        exacts [h4.1, h4.2]))
      (h11 (a := R₂) (b := S i) (by linarith) h10 (by
        split_ifs
        exacts [h4.2, h4.1]))))).trans_eq ?_))
  · rcases le_or_gt (W.time y) (t i) with h12 | h12
    · exact .inl (.inl ⟨(le_max_left _ _).trans_lt hy.1, h12⟩)
    by_cases hyV : y ∈ V i
    · obtain ⟨p, hp, rfl⟩ := (W.endAt k).map.image_source_eq_target.ge hyV.2
      replace hp := ((W.endAt k).mem_source_map p).1 hp
      have h13 := hy.2 p hp rfl
      have h14 : |W.time ((W.endAt k).map p) - ε k * τ i| = |p.1 - τ i| := by
        rw [W.time_map k hp]
        rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hε | hε <;> rw [hε]
        · rw [one_mul, one_mul]
        · rw [neg_one_mul, neg_one_mul, neg_sub_neg, abs_sub_comm]
      rw [← h14] at h13
      refine .inr ((lt_abs.1 ((le_max_right _ _).trans_lt h13)).symm.imp (fun h => ?_) fun h => ?_)
      · exact ⟨⟨hyV.1.1, by linarith⟩, hyV.2⟩
      · exact ⟨⟨by linarith, hyV.1.2⟩, hyV.2⟩
    · exact .inl (.inr ⟨h12, hyV⟩)
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
