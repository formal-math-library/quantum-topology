/-
The indices of solutions on one four-orbifold up to late times on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.CalmTimes
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ChargeBefore
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.RegularFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Count.DimensionsFrom
import Canon.Lemmas.FurtherProofs.Orbifold.Count.GluedFamily

/-!
# Lower bounds of indices on one four-orbifold

Let the solutions of a family of equations on a four-orbifold with cylindrical ends have at least a
given dimension for one parameter.  For parameters which converge to this one the solutions up to
late times on the ends have a lower bound of their indices, too.  They converge on larger and larger
pieces, and on the ends they lose only trajectories and instantons, whose dimensions are not
negative.

## Main results

* `FurtherProofs.Orbifold.Family.HasDimensionsFrom.le_add`: least dimensions and charges.
* `FurtherProofs.Orbifold.Family.HasDimensionsFrom.hasIndicesFrom`: lower bounds of indices.
-/

open scoped Topology
open Set MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {ι : Type*} {l : Ultrafilter ι}

/-- **Solutions between two times** at which they are calm have an index which is not negative, for
both directions of the time. -/
private theorem SliceDatum.exists_tendsto_intervalCharge {N : SliceDatum J} [ConnectedSpace N.Slice]
    (hN : N.term.IsRegular) {c : N.CriticalClass → N.CriticalClass → ℝ} (hc : N.IsGrading c) {σ : ℝ}
    (hσ : σ * σ = 1) {D : ι → ℝ × N.Slice → FormSpace} {s t : ι → ℝ} {u u' : N.CriticalClass}
    (hD : ∀ i, N.bundle.cylinder.IsConnection (D i)) (hst : ∀ᶠ i in l, s i ≤ t i)
    (hs : N.IsCalmAt l D (fun i => σ * s i) u) (ht : N.IsCalmAt l D (fun i => σ * t i) u')
    (h : ∀ r, ∀ᶠ i in l, N.term.IsSolutionOn {τ | s i - r ≤ σ * τ ∧ σ * τ ≤ t i + r} (D i)) {C : ℝ}
    (hE : ∀ᶠ i in l, |∫ τ in (σ * s i)..(σ * t i), N.bundle.sliceEnergy (D i) τ| ≤ C) :
    ∃ q, Tendsto (fun i => if 0 < σ then N.bundle.intervalCharge (D i) (s i) (t i) else
      N.bundle.intervalCharge (D i) (-t i) (-s i)) l (𝓝 q) ∧
        0 ≤ 4 * q + if 0 < σ then c u u' else c u' u := by
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · simp only [one_mul, zero_lt_one, if_true] at *
    have h1 : N.IsSegment l D s t u u' :=
      ⟨hD, fun r => (h r).mono fun i hi => hi.mono fun τ hτ => ⟨hτ.1.le, hτ.2.le⟩, hst, hs, ht⟩
    obtain ⟨q, hq, hq'⟩ := h1.exists_isChain hN ⟨C, hE.mono fun i hi => (le_abs_self _).trans hi⟩
    obtain ⟨d, hd⟩ := hq.exists_nat hc
    exact ⟨q, hq', hd ▸ d.cast_nonneg⟩
  · simp only [neg_one_mul, show ¬(0 : ℝ) < -1 by norm_num, if_false] at *
    have h1 : N.IsSegment l D (fun i => -t i) (fun i => -s i) u' u :=
      ⟨hD, fun r => (h r).mono fun i hi => hi.mono fun τ hτ =>
        ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, hst.mono fun i => neg_le_neg, ht, hs⟩
    obtain ⟨q, hq, hq'⟩ := h1.exists_isChain hN ⟨C, hE.mono fun i hi => by
      rw [intervalIntegral.integral_symm, abs_neg] at hi
      exact (le_abs_self _).trans hi⟩
    obtain ⟨d, hd⟩ := hq.exists_nat hc
    exact ⟨q, hq', hd ▸ d.cast_nonneg⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ} {l₀ : Λ} {m : ℤ}
  {ν : ℕ}

omit [SigmaCompactSpace M] in
/-- **The least dimension of solutions** bounds their charges. -/
theorem Family.HasDimensionsFrom.le_add {U : Set Λ} [∀ k, ConnectedSpace (N k).Slice]
    (hU : P.HasDimensionsFrom W U m) (hN : ∀ k, (N k).term.IsRegular) (hP : P.IsCylindrical W)
    {c₀ : (∀ k, (N k).CriticalClass) → ℝ} (h₀ : W.HasIndices P.fixedTerm c₀)
    {z : Λ × (M → FormSpace)} (hz : z.1 ∈ U) {x : ∀ k, (N k).CriticalClass}
    (hA : F.theory.IsField z.2) (he : (P.problem fun _ _ => (0 : Unit)).equation z = 0)
    (hx : z.2 ∈ W.withLimits x) : (m : ℝ) ≤ 4 * F.charge z.2 + c₀ x + finrank ℝ Λ := by
  obtain ⟨d, hd, hd'⟩ := h₀.exists_hasDimension hN hP.isAdapted
    (F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()) (hP.isStraight z.1) hA he hx
  have h1 : m ≤ d := hU z ⟨⟨hA, he, rfl⟩, hx, hd⟩ hz
  rw [finrank_zero_of_subsingleton (M := Unit), Nat.cast_zero, sub_zero] at hd'
  rw [← hd']
  exact_mod_cast h1

/-- **The charge of solutions up to late times** has a limit if it is bounded.  With the classes on
the ends it gives an index, which is at least the least dimension of the solutions. -/
private theorem exists_tendsto_chargeBefore [Nonempty κ] (hM : HasIndexStep ν I M)
    (hN : ∀ k, (N k).IsMorse)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hP : P.IsCylindrical W) (h : P.HasDimensionsFrom W {l₀} m)
    {c₀ : (∀ k, (N k).CriticalClass) → ℝ} (h₀ : W.HasIndices P.fixedTerm c₀)
    {c : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℝ} (hc : ∀ k, (N k).IsGrading (c k))
    (hadd : ∀ x y, c₀ y = c₀ x + ∑ᶠ k, if 0 < ε k then c k (x k) (y k) else c k (y k) (x k))
    {z : ι → Λ} (hz : Tendsto z l (𝓝 l₀)) {A : ι → M → FormSpace} {t : κ → ι → ℝ}
    {u : ∀ k, (N k).CriticalClass} (ht : ∀ k, Tendsto (t k) l atTop)
    (hA : ∀ i, F.IsConnection (A i)) (h0 : ∀ r, ∀ᶠ i in l, ∀ x ∈ W.before fun k => t k i + r,
      (P.problem fun _ _ => ()).equation (z i, A i) x = 0)
    {D : ∀ k, ι → ℝ × (N k).Slice → FormSpace}
    (hD : ∀ k i, (N k).bundle.cylinder.IsConnection (D k i))
    (hDA : ∀ k i (p : ℝ × (N k).Slice), 1 ≤ ε k * p.1 → D k i =ᶠ[𝓝 p] A i ∘ (W.endAt k).map)
    (hu : ∀ k, (N k).IsCalmAt l (D k) (fun i => ε k * t k i) (u k)) {q : ℝ}
    (hq : ∀ᶠ i in l, W.chargeBefore (A i) (t · i) ≤ q) :
    ∃ q, Tendsto (fun i => W.chargeBefore (A i) (t · i)) l (𝓝 q) ∧
      (m : ℝ) ≤ 4 * q + c₀ u + finrank ℝ Λ := by
  cases nonempty_fintype κ
  have (k : κ) := (hN k).connectedSpace
  obtain ⟨R, hR, hsol⟩ := hP.isAdapted.exists_forall_selfDualCurvature_add
  obtain ⟨C, hC0, hC⟩ := hP.isAdapted.exists_forall_lintegral_before_le l₀
  have hρ : Tendsto (fun i => ⨅ k, t k i) l atTop := tendsto_atTop.2 fun b =>
    (eventually_all.2 fun k => (ht k).eventually_ge_atTop b).mono fun i hi => le_ciInf hi
  have hρt (i : ι) (k : κ) : ⨅ k, t k i ≤ t k i := ciInf_le (finite_range _).bddBelow k
  have hle {i : ι} {b : ℝ} (hb : b ≤ ⨅ k, t k i) (h0 : 0 ≤ ⨅ k, t k i) :
      {x | W.time x ≤ b} ⊆ W.before (t · i) := fun x hx =>
    before_mono (hρt i) ((W.before_const h0).ge (le_trans hx hb))
  have h0' : ∀ᶠ i in l, ∀ x ∈ W.before (t · i),
      (P.problem fun _ _ => ()).equation (z i, A i) x = 0 := by simpa only [add_zero] using h0 0
  -- the energy
  obtain ⟨E₀, hE0, hE⟩ : ∃ E₀, 0 ≤ E₀ ∧ ∀ᶠ i in l,
      ∫⁻ x in W.before (t · i), F.endDensity W.time (A i) x ∂T.volume ≤ ENNReal.ofReal E₀ := by
    refine ⟨max (C * (q + C)) 0, le_max_right _ _, ?_⟩
    filter_upwards [hz.eventually hC, hq, hρ.eventually_ge_atTop C, h0'] with i h1 h2 h3 h4
    exact (h1 (A i) (hA i) _ (fun k => h3.trans (hρt i k)) h4).2.trans
      (ENNReal.ofReal_le_ofReal (le_max_of_le_left (by gcongr)))
  -- earlier times at which the connections are quiet, and the limit before them
  obtain ⟨s, hs, hsρ, hqs⟩ := W.exists_quiet hρ hA ⟨_, by
    filter_upwards [hE, hρ.eventually_ge_atTop 0] with i h1 h2
    exact (lintegral_mono_set fun x (hx : W.time x < _) => hle le_rfl h2 hx.le).trans h1⟩
  obtain ⟨v, B, n, -, hB⟩ := hP.isAdapted.exists_isLimitBefore (C := fun _ _ => (0 : Unit))
    (z := fun i => (z i, A i)) hM hW (fun k => (hN k).isRegular) hz hs hA (fun r => by
      filter_upwards [h0', hsρ r, hρ.eventually_ge_atTop 0] with i h1 h2 h3 x hx
      exact h1 x (hle h2 h3 hx.le)) ⟨_, by
      filter_upwards [hE, hsρ 0, hρ.eventually_ge_atTop 0] with i h1 h2 h3
      exact (lintegral_mono_set (hle (by linarith) h3)).trans h1⟩ hqs
  -- the ends after these times
  have hend (k : κ) := SliceDatum.exists_tendsto_intervalCharge (hN k).isRegular (hc k)
    (W.sign_mul_self k) (hD k) ((hsρ 0).mono fun i hi => by linarith [hρt i k])
    (hB.isCalmAt hs hqs hA (hD k) (hDA k)) (hu k) (fun r => by
      filter_upwards [h0 r, hs.eventually_gt_atTop (R + 1 + r), hρ.eventually_ge_atTop (-r)]
        with i h1 h2 h3
      refine isSolutionOn (hA i) (hD k i) (fun τ hτ => by linarith [hτ.1])
        (fun τ hτ y => hDA k i (τ, y) (by linarith [hτ.1])) fun τ hτ y j =>
          hsol (z i) (A i) (hA i) k τ y (by linarith [hτ.1]) (h1 _ ?_) j
      exact (map_mem_before (fun k => by linarith [hρt i k]) (by linarith [hτ.1])).2 hτ.2)
    (C := E₀) (by
      filter_upwards [hE, hs.eventually_ge_atTop 1, hsρ 0, hρ.eventually_ge_atTop 0]
        with i h1 h2 h3 h4
      rw [← ENNReal.ofReal_le_ofReal_iff hE0, W.ofReal_abs_integral_sliceEnergy (hA i) (hD k i)
        (by linarith) (by linarith [hρt i k]) fun p hp => hDA k i p (by linarith)]
      exact (lintegral_mono_set fun x hx => (mem_before_iff_of_mem_target
        (fun k => h4.trans (hρt i k)) hx.2).2 hx.1.2).trans h1)
  choose e he he' using hend
  refine ⟨F.charge B + n / 4 + ∑ k, e k,
    (hB.tendsto_charge.add (tendsto_finsetSum _ fun k _ => he k)).congr' ?_, ?_⟩
  · filter_upwards [hs.eventually_ge_atTop 1, hsρ 0] with i h1 h2
    rw [W.chargeBefore_eq_add (t := fun _ => s i) (hA i) (fun k => hD k i) (fun k => hDA k i)
      (fun _ => h1) fun k => by linarith [hρt i k], W.chargeBefore_const (by linarith)]
  · have h1 := h.le_add (fun k => (hN k).isRegular) hP h₀ (z := (l₀, B)) rfl hB.isField
      hB.equation_eq_zero hB.mem_withLimits
    have h2 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => he' k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
    have h3 := hadd v u
    rw [finsum_eq_sum_of_fintype] at h3
    have h4 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith

/-- **One piece.**  The least dimension of the solutions on a four-orbifold for one parameter gives
lower bounds of indices for parameters which converge to this one. -/
theorem Family.HasDimensionsFrom.hasIndicesFrom (hM : HasIndexStep ν I M)
    (hN : ∀ k, (N k).IsMorse)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hP : P.IsCylindrical W) (h : P.HasDimensionsFrom W {l₀} m) {z : ι → Λ}
    (hz : Tendsto z l (𝓝 l₀)) {p : ι → Family F Unit} (hp : ∀ i, (p i).AgreesAt () P (z i))
    (hp' : ∀ i, (p i).fixedTerm = P.fixedTerm) :
    HasIndicesFrom (l : Filter ι) (fun _ => W) p (m - finrank ℝ Λ) := by
  cases nonempty_fintype κ
  have (k : κ) := (hN k).connectedSpace
  have hN' (k : κ) := (hN k).isRegular
  have he (i : ι) (A : M → FormSpace) : ((p i).problem fun _ _ => ()).equation ((), A) =
      (P.problem fun _ _ => ()).equation (z i, A) := funext fun x =>
    congrArg₂ (· + ·) (congrArg (F.theory.equation · A x) (hp i).1)
      (congrArg (fun f : (M → FormSpace) → M → FormSpace => f A x) (hp i).2)
  refine ⟨?_, .of_forall fun δ => ⟨_, fun _ => le_rfl⟩, fun {A t u} hA hq c hc δ hδ => ?_⟩
  · obtain ⟨C, hC0, hC⟩ := hP.isAdapted.exists_forall_lintegral_before_le l₀
    refine ⟨C, hC0, (hz.eventually hC).mono fun i hi A hA t ht h0 => ?_⟩
    rw [he] at h0
    exact (hi A hA t ht h0).imp_right (lintegral_mono_set inter_subset_left).trans
  -- the numbers are those of the family
  obtain ⟨c₀, c', h₀, hc', hca, hadd⟩ := W.exists_hasIndices hN' hP.isAdapted
    fun k => (N k).isAdapted_family Unit
  obtain ⟨δ', hδ'⟩ := (eventually_all.2 fun k => (N k).eventually_hasGap).exists
  have hcu (i : ι) : c i u = c₀ u := by
    have h1 := hc i
    rw [hp'] at h1
    rw [h1.eq_innerPart_add hN' hP.isAdapted hδ', h₀.eq_innerPart_add hN' hP.isAdapted hδ']
  suffices h1 : ∃ q, Tendsto (fun i => W.chargeBefore (A i) (t · i)) l (𝓝 q) ∧
      (m : ℝ) ≤ 4 * q + c₀ u + finrank ℝ Λ by
    obtain ⟨q, hq, hm⟩ := h1
    filter_upwards [(hq.const_mul 4).eventually_const_lt (sub_lt_self (4 * q) hδ)] with i hi
    rw [hcu]
    linarith
  have hAi := hA.isConnection
  rcases isEmpty_or_nonempty M with h1 | h1
  · obtain ⟨i⟩ := l.nonempty_of_neBot
    refine ⟨F.charge (A i), tendsto_const_nhds.congr fun j => by
      simp [charge, chargeBefore, Measure.eq_zero_of_isEmpty], ?_⟩
    exact h.le_add hN' hP h₀ (z := (l₀, A i)) rfl ⟨hAi i, 0, isEmptyElim⟩ (funext isEmptyElim)
      ⟨A i, 0, hAi i, .of_isNear (.refl _ _), fun k => (Quotient.exists_rep (u k)).imp fun B hB =>
        ⟨hB, fun τ y _ => isEmptyElim ((W.endAt k).map (τ, y))⟩⟩
  · obtain ⟨y, -, hy⟩ := hW univ (isClopenOnStrata isClopen_univ) univ_nonempty
    obtain ⟨k, -⟩ := mem_iUnion.1 (W.isEndSystem.iUnion_target.ge hy)
    have : Nonempty κ := ⟨k⟩
    choose D hD hDA hu using hA.isCalmAt
    exact exists_tendsto_chargeBefore hM hN hW hP h h₀
      (fun k => (hN k).isGrading (hc' k) (hca k)) hadd hz hA.tendsto hAi
        (fun r => by simpa only [he] using hA.equation_eq_zero r) hD hDA hu hq.choose_spec

end FurtherProofs.Orbifold
