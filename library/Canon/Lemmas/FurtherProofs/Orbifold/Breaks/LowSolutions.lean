/-
Solutions of low energy under small changes of the equation, over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.BrokenLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.TrajectoryEnergies
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Constant

/-!
# Solutions of low energy over orbifolds

The energy of solutions does not increase in limits.  So the parameters for which a family has
solutions up to a given energy form a closed set.  If there are no solutions below this energy for
some parameter, then nothing is lost by solutions whose parameters tend to it.

## Main results

* `FurtherProofs.Orbifold.Family.IsAdapted.isClosed_low`: the parameters with solutions of
  low energy.
* `FurtherProofs.Orbifold.Family.IsAdapted.exists_isClose_of_le`: limits of solutions of
  lowest energy.
* `FurtherProofs.Orbifold.Family.IsAdapted.eventually_lt_limitEnergy`: no solutions of low
  energy.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (pathForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J} [ConnectedSpace N.Slice]

/-- **Trajectories without energy** return to their class. -/
private theorem SliceDatum.eq_of_charge_le {B : ℝ × N.Slice → FormSpace} {s s' : N.CriticalClass}
    (hB : N.term.IsSolutionOn univ B) (h : B ∈ N.cylinder.between (fun _ => s) fun _ => s')
    (hi : Integrable (N.bundle.cylinder.chargeDensity B) N.frame.cylinder.volume)
    (h0 : Real.pi ^ 2 * N.bundle.cylinder.charge B ≤ N.value s' - N.value s) : s = s' := by
  have h1 := SliceDatum.tendsto_integral_sliceEnergy hB h hi
  have hn := N.bundle.sliceEnergy_nonneg B
  have h2 : Integrable (N.bundle.sliceEnergy B) :=
    integrable_of_intervalIntegral_norm_tendsto _
      (fun t => hB.isConnection.continuous_sliceEnergy.integrableOn_Ioc) tendsto_neg_atTop_atBot
        tendsto_id (h1.congr fun t => by simp only [Real.norm_of_nonneg (hn _), id])
  have h3 := tendsto_nhds_unique
    (intervalIntegral_tendsto_integral h2 tendsto_neg_atTop_atBot tendsto_id) h1
  obtain ⟨b, hb, hBb⟩ := SliceTerm.IsInstanton.exists_constant ⟨hB, h2⟩
    (le_antisymm (h3.trans_le (sub_nonpos.2 h0)) (integral_nonneg hn))
  obtain ⟨A₀, R, hA₀, hc, hR⟩ := h
  have h4 := QuaternionBundle.Ends.eq_of_mem_withLimits (A := pathForm fun _ => b)
    ⟨A₀, R, hA₀, hc.of_isGaugeEquivalent hBb, hR⟩ (SliceDatum.constant_mem_withLimits ⟨b, hb⟩)
  exact (congrFun h4 (.inl 0)).trans (congrFun h4 (.inr 0)).symm

/-- **Chains without energy** have no trajectories. -/
private theorem SliceDatum.IsChain.eq_of_charge_le {ι : Type*} {l : Filter ι}
    {A : ι → ℝ × N.Slice → FormSpace} {a b : ι → ℝ} {s s' : N.CriticalClass} {q : ℝ}
    (h : N.IsChain l A b s' a s q) (h0 : Real.pi ^ 2 * q ≤ N.value s' - N.value s) :
    s = s' ∧ q = 0 := by
  cases h with
  | calm => exact ⟨rfl, rfl⟩
  | @step a t T s u B k q _ _ hB hk hq =>
    have h1 := SliceDatum.value_sub_le hB.isSolutionOn hB.mem_between hB.integrable
    have h2 := hq.value_sub_le
    have h3 : 0 ≤ Real.pi ^ 2 * (k : ℝ) := by positivity
    rw [mul_add, mul_add] at h0
    have h4 : k = 0 := by
      have h4 : Real.pi ^ 2 * (k : ℝ) = 0 := le_antisymm (by linarith) h3
      exact_mod_cast (mul_eq_zero.1 h4).resolve_left (by positivity)
    obtain rfl := SliceDatum.eq_of_charge_le hB.isSolutionOn hB.mem_between hB.integrable
      (by linarith)
    have h5 : 0 < Real.pi ^ 2 * N.bundle.cylinder.charge B := by
      have := hk h4 rfl
      positivity
    linarith

end Slice

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J}
  [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F.Ends N ε} {Λ : Type*} [NormedAddCommGroup Λ]
  {ι : Type*}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [Fintype κ] in
/-- Ends without energy have no trajectories. -/
private theorem QuaternionBundle.Ends.IsBrokenAfter.eq_of_charge_le {l : Filter ι}
    {A : ι → M → FormSpace} {t : ι → ℝ} {k : κ} {s s' : (N k).CriticalClass} {q : ℝ}
    (h : W.IsBrokenAfter l A t k s s' q)
    (h0 : Real.pi ^ 2 * q ≤ ε k * ((N k).value s' - (N k).value s)) : s = s' ∧ q = 0 := by
  obtain ⟨B, b, -, -, h⟩ := h
  rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hk | hk
  · rw [if_pos (hk ▸ one_pos)] at h
    exact h.eq_of_charge_le (by simpa [hk] using h0)
  · rw [if_neg (by rw [hk]; norm_num)] at h
    exact (h.eq_of_charge_le (by simpa [hk] using h0)).imp_left Eq.symm

/-- **Nothing is lost without energy.** -/
private theorem QuaternionBundle.Ends.IsBrokenLimit.eq_of_le {Φ : Type*} [NormedAddCommGroup Φ]
    {P : Problem F.theory Λ Φ} {l : Filter ι} [l.NeBot] {z : ι → Λ × (M → FormSpace)}
    {x u : ∀ k, (N k).CriticalClass} {z' : Λ × (M → FormSpace)} {m : ℕ} {q : κ → ℝ}
    (h : W.IsBrokenLimit P l z x z' u m q) {e : ℝ}
    (he : ∀ᶠ n in l, W.limitEnergy x (F.charge (z n).2) ≤ e)
    (he' : e ≤ W.limitEnergy u (F.charge z'.2)) : m = 0 ∧ u = x ∧ q = 0 := by
  have h1 := (le_of_tendsto ((h.tendsto_charge.const_mul _).sub_const _) he).trans he'
  obtain ⟨t, -, -, ht⟩ := h.exists_isLimitBefore
  have h2 (k : κ) : 0 ≤ Real.pi ^ 2 * q k - ε k * ((N k).value (x k) - (N k).value (u k)) :=
    sub_nonneg.2 (ht k).value_sub_le
  have h3 : Real.pi ^ 2 * (m / 4 : ℝ) +
      ∑ k, (Real.pi ^ 2 * q k - ε k * ((N k).value (x k) - (N k).value (u k))) ≤ 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [QuaternionBundle.Ends.limitEnergy, finsum_eq_sum_of_fintype, mul_add, mul_add] at h1
    linarith
  have h4 : 0 ≤ Real.pi ^ 2 * (m / 4 : ℝ) := by positivity
  have h5 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => h2 k
  have h6 : (m : ℝ) = 0 := by
    have h6 : Real.pi ^ 2 * (m / 4 : ℝ) = 0 := by linarith
    simpa [Real.pi_ne_zero] using h6
  have h7 (k : κ) := (ht k).eq_of_charge_le (sub_nonpos.1 ((Finset.sum_eq_zero_iff_of_nonneg
    fun k _ => h2 k).1 (by linarith) k (Finset.mem_univ k)).le)
  exact ⟨by exact_mod_cast h6, funext fun k => (h7 k).1, funext fun k => (h7 k).2⟩

variable [T2Space M] [SigmaCompactSpace M] [NormedSpace ℝ Λ] {P : Family F Λ} {ν : ℕ}
  (hM : HasIndexStep ν I M) (hP : P.IsAdapted W)
  (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
  (hN : ∀ k, (N k).term.IsRegular) {e : ℝ}
include hM hP hW hN

/-- Solutions up to the energy `e` have broken limits. -/
private theorem Family.IsAdapted.exists_isBrokenLimit_of_le {l : Ultrafilter ι} {ρ : ι → ℝ}
    (hρ : Tendsto ρ l atTop) {z : ι → Λ × (M → FormSpace)} {l₀ : Λ}
    (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀)) {x : ∀ k, (N k).CriticalClass}
    (hz : ∀ n, z n ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x})
    (he : ∀ n, W.limitEnergy x (F.charge (z n).2) ≤ e) :
    ∃ B u m q, W.IsBrokenLimit (P.problem fun _ _ => ()) l z x (l₀, B) u m q := by
  obtain ⟨B, u, m, q, -, h⟩ := hP.exists_isBrokenLimit hM hW hN hρ hl (fun n => (hz n).1.isField)
    (fun n => (hz n).1.equation_eq_zero) (fun n => (hz n).2)
      ⟨(e + ∑ k, ε k * (N k).value (x k)) / (Real.pi ^ 2), fun n => by
        rw [le_div_iff₀' (by positivity)]
        exact sub_le_iff_le_add.1 (he n)⟩
  exact ⟨B, u, m, q, h⟩

/-- **The parameters with solutions up to the energy `e`** form a closed set. -/
theorem Family.IsAdapted.isClosed_low : IsClosed {l | ∃ x A, W.limitEnergy x (F.charge A) ≤ e ∧
    (l, A) ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x}} := by
  have (k : κ) : Finite (N k).CriticalClass := (N k).term.finite_criticalClass (hN k)
  refine isClosed_of_closure_subset ?_
  conv_lhs => rw [ofPred_exists, closure_iUnion_of_finite]
  refine iUnion_subset fun x l₀ hl₀ => ?_
  obtain ⟨l, hl, hl'⟩ := mem_closure_iff_seq_limit.1 hl₀
  choose A he hA using hl
  obtain ⟨B, u, m, q, h⟩ := hP.exists_isBrokenLimit_of_le hM hW hN (l := hyperfilter ℕ)
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop) (z := fun n => (l n, A n))
      (hl'.mono_left Nat.hyperfilter_le_atTop) hA he
  obtain ⟨t, -, hB, -⟩ := h.exists_isLimitBefore
  exact ⟨u, B, h.limitEnergy_le (.of_forall he), ⟨hB.isField, hB.equation_eq_zero, rfl⟩,
    hB.mem_withLimits⟩

/-- **Limits of solutions of lowest energy.**  If there are no solutions below the energy `e` for
the parameter `l₀`, then solutions up to this energy whose parameters tend to `l₀` converge. -/
theorem Family.IsAdapted.exists_isClose_of_le {l : Ultrafilter ι} {ρ : ι → ℝ}
    (hρ : Tendsto ρ l atTop) {z : ι → Λ × (M → FormSpace)} {l₀ : Λ}
    (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀)) {x : ∀ k, (N k).CriticalClass}
    (hz : ∀ n, z n ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x})
    (he : ∀ n, W.limitEnergy x (F.charge (z n).2) ≤ e)
    (h0 : ∀ u A, (l₀, A) ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits u} →
      e ≤ W.limitEnergy u (F.charge A)) :
    ∃ B, (l₀, B) ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x} ∧
      Tendsto (fun n => F.charge (z n).2) l (𝓝 (F.charge B)) ∧
        ∀ δ > 0, ∀ᶠ n in l, ∃ g ∈ F.gaugeGroup, T.IsClose ∅ (F.gaugeTransform g (z n).2) B δ := by
  obtain ⟨B, u, m, q, h⟩ := hP.exists_isBrokenLimit_of_le hM hW hN hρ hl hz he
  obtain ⟨t, -, hB, -⟩ := h.exists_isLimitBefore
  have hs : (l₀, B) ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits u} :=
    ⟨⟨hB.isField, hB.equation_eq_zero, rfl⟩, hB.mem_withLimits⟩
  obtain ⟨rfl, rfl, rfl⟩ := h.eq_of_le (.of_forall he) (h0 u B hs)
  exact ⟨B, hs, by simpa using h.tendsto_charge, fun δ hδ => h.exists_isClose rfl rfl rfl hδ⟩

omit hP in
/-- **No solutions up to the energy `e`** for nearby values of a further parameter.  For the value
`w₀` there are no solutions below this energy, and none with this energy and the limits `x`. -/
theorem Family.IsAdapted.eventually_lt_limitEnergy {Λ' : Type*} [NormedAddCommGroup Λ']
    [NormedSpace ℝ Λ'] {P : Family F (Λ × Λ')} (hP : P.IsAdapted W)
    {U : Set Λ} (hU : IsCompact U) {w₀ : Λ'} {x : ∀ k, (N k).CriticalClass}
    (h0 : ∀ l ∈ U, ∀ u A,
      ((l, w₀), A) ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits u} →
        e ≤ W.limitEnergy u (F.charge A))
    (hx : ∀ l ∈ U, ∀ A,
      ((l, w₀), A) ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x} →
        W.limitEnergy x (F.charge A) ≠ e) :
    ∀ᶠ w in 𝓝 w₀, ∀ l ∈ U, ∀ A,
      ((l, w), A) ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x} →
        e < W.limitEnergy x (F.charge A) := by
  by_contra h
  obtain ⟨w, hw, h⟩ := exists_seq_forall_of_frequently (not_eventually.1 h)
  push Not at h
  choose l hl A hA he using h
  obtain ⟨l₀, hl₀, hl'⟩ := hU.ultrafilter_le_nhds ((hyperfilter ℕ).map l)
    (tendsto_principal.2 (.of_forall hl))
  obtain ⟨B, hB, hq, -⟩ := hP.exists_isClose_of_le hM hW hN
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)
      (z := fun n => ((l n, w n), A n))
        (Tendsto.prodMk_nhds hl' (hw.mono_left Nat.hyperfilter_le_atTop)) hA he (h0 l₀ hl₀)
  exact hx l₀ hl₀ B hB ((le_of_tendsto ((hq.const_mul _).sub_const _) (.of_forall he)).antisymm
    (h0 l₀ hl₀ x B hB))

end FurtherProofs.Orbifold
