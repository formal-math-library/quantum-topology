/-
Solutions on manifolds with long necks which lose no energy on the necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Asymptotic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmUntil
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.PatchedHalves

/-!
# Solutions which lose nothing on long necks

On manifolds with longer and longer necks let solutions converge on compact parts of both halves,
with little energy far out on the ends and up to beyond the middle of the necks.  Then they are near
to connections which are glued from the two limits.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsCalmLimit`: convergence on one half, with
  no loss up to every fixed distance beyond the middle of the neck.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsCalmLimit.eventually_isQuiet`: one half is
  near to its limit up to beyond the middle of the neck.
* `FurtherProofs.InstantonKnot.LongNeck.exists_areMatched`: they are near to glued connections.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η' κ : Type*} [Finite η'] [Finite κ]
  {K : η' → SliceDatum J} {N : κ → SliceDatum J} {ε : κ → ℝ} {ι : Type*} {l : Filter ι} {r : ι → ℝ}

section Half

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {σ : ℝ} {W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
  {s : M → ℝ} {A : ι → M → FormSpace} {B : M → FormSpace}
  {x : ∀ k, (Sum.elim K N k).CriticalClass}

variable (W l r A B x) in
/-- On one half of longer and longer necks the connections `A i` converge to the solution `B` with
the limits `x`.  They solve the equations of the ends, with little energy far out, before the time
`r i + c` of the neck, for each `c`. -/
structure QuaternionBundle.Ends.IsCalmLimit (s : M → ℝ) : Prop where
  isConnection (i : ι) : F.IsConnection (A i)
  isConnection_limit : F.IsConnection B
  mem_withLimits : B ∈ W.withLimits x
  exists_isSolutionAfter (k : η' ⊕ κ) : ∃ R, (W.toEnd k).IsSolutionAfter B R
  exists_equation : ∃ R, ∀ c, ∀ᶠ i in l, ∀ k t y (j : Fin 3), R < Sum.elim (fun _ => σ) ε k * t →
    s ((W.endAt k).map (t, y)) < r i + c → F.selfDualCurvature (A i) j ((W.endAt k).map (t, y)) +
      (Sum.elim K N k).term.toFun ((W.toEnd k).slice (A i) t) y j = 0
  exists_lintegral_le (e : ℝ) : 0 < e → ∃ R, ∀ c, ∀ᶠ i in l,
    ∫⁻ x in {x | R < W.time x ∧ s x < r i + c}, F.endDensity W.time (A i) x ∂T.volume ≤
      ENNReal.ofReal e
  isQuiet (t : ℝ) {δ : ℝ≥0} : 0 < δ → ∀ᶠ i in l, F.IsQuiet {B} (A i) {x | W.time x < t} δ

/-- **Connections on one half of longer and longer necks** are near to their limit up to beyond the
middle of the necks if they have little energy far out. -/
theorem QuaternionBundle.Ends.IsCalmLimit.eventually_isQuiet
    [∀ k, ConnectedSpace (Sum.elim K N k).Slice] (h : W.IsCalmLimit l r A B x s)
    (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s)
    (hN : ∀ k, (Sum.elim K N k).term.IsRegular) (hr : Tendsto r l atTop) (c : ℝ) {δ : ℝ≥0}
    (hδ : 0 < δ) : ∀ᶠ i in l, F.IsQuiet {B} (A i) {x | s x < r i + c} δ := by
  obtain ⟨hA, hB, hx, hBs, h0, hE, hcore⟩ := h
  have hτ := W.isEndSystem.contMDiff.continuous.measurable
  obtain ⟨e, he, h⟩ := W.exists_isQuiet_until hN inferInstance
  obtain ⟨e', he', hee'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 he
  obtain ⟨R₀, hR₀⟩ := h0
  obtain ⟨R₁, hR₁⟩ := hE e' (by exact_mod_cast he')
  choose R₂ hR₂ using hBs
  obtain ⟨R₃, hR₃⟩ := (finite_range R₂).bddAbove
  -- the energy of the limit
  have h1 : ∀ᶠ b in atTop, ∫⁻ x in {x | b < W.time x}, F.endDensity W.time B x ∂T.volume ≤ e := by
    have hm (b : ℝ) : MeasurableSet {x | b < W.time x} := measurableSet_lt measurable_const hτ
    have h1 := tendsto_measure_iInter_atTop (s := fun b : ℝ => {x | b < W.time x})
      (μ := T.volume.withDensity (F.endDensity W.time B)) (fun b => (hm b).nullMeasurableSet)
      (fun b b' hb x hx => hb.trans_lt hx) ⟨0, ((measure_mono (subset_univ _)).trans_lt (by
        rw [withDensity_apply _ .univ, Measure.restrict_univ]
        exact QuaternionBundle.Ends.lintegral_endDensity_lt_top hB hx fun k => ⟨_, hR₂ k⟩)).ne⟩
    have h2 : ⋂ b : ℝ, {x | b < W.time x} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => lt_irrefl (W.time x) (mem_iInter.1 hx (W.time x))
    rw [h2, measure_empty] at h1
    filter_upwards [h1.eventually_le_const he] with b hb
    rwa [Function.comp_apply, withDensity_apply _ (hm b)] at hb
  obtain ⟨a, ⟨ha, ha₀, ha₁, ha₃⟩, haB⟩ := (((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_ge_atTop R₀).and ((eventually_ge_atTop R₁).and (eventually_ge_atTop R₃)))).and
      h1).exists
  obtain ⟨L, η, hL, hη, h⟩ := h a δ ha hδ
  set c' := |c| + L + 4
  filter_upwards [hcore L hη, hR₀ (c' + L + 1), hR₁ (c' + L + 1), hr.eventually_gt_atTop |c|]
    with i hcore h0 hE hri
  have hc := abs_nonneg c
  set b : η' ⊕ κ → EReal := Sum.elim (fun _ => ((r i + c' : ℝ) : EReal)) fun _ => ⊤
  have hb (k : η' ⊕ κ) {p : ℝ × (Sum.elim K N k).Slice} (hp : 0 < Sum.elim (fun _ => σ) ε k * p.1)
      (h : ((Sum.elim (fun _ => σ) ε k * p.1 : ℝ) : EReal) ≤ b k + L) :
      s ((W.endAt k).map p) < r i + (c' + L + 1) := by
    rcases k with k | k
    · have h1 : σ * p.1 ≤ r i + c' + L := EReal.coe_le_coe_iff.1 h
      exact (hs.apply_inl_le (by linarith) k hp (h1.trans (by linarith))).trans_lt
        (by linarith : r i + c' + L < _)
    · rw [hs.apply_inr k hp]
      linarith
  refine (h (A i) B b (hA i) hB (fun k => ?_) (fun k => ⟨fun t y j ht ht' => ?_, ?_⟩)
    (fun k => ⟨fun t y j ht _ => ?_, ?_⟩) hcore).mono (fun x hx => ?_) le_rfl
  · rcases k with k | k
    · exact EReal.coe_le_coe (by linarith [abs_nonneg c])
    · exact le_top
  · exact h0 k t y j (ha₀.trans_lt ht) (hb k (ha.trans_lt ht) ht')
  · refine ((lintegral_mono_set fun x hx => ?_).trans hE).trans (by simpa using hee'.le)
    obtain ⟨p, hp, rfl⟩ := (W.endAt k).map.image_source_eq_target ▸ hx.1
    have h1 := ((W.endAt k).mem_source_map p).1 hp
    have h2 : W.time ((W.endAt k).map p) = _ := W.isEndSystem.apply_map k p hp
    exact ⟨ha₁.trans_lt hx.2.1, hb k h1 ((EReal.coe_le_coe h2.ge).trans hx.2.2)⟩
  · exact hR₂ k t y ((hR₃ ⟨k, rfl⟩).trans_lt (ha₃.trans_lt ht)) j
  · exact (lintegral_mono_set fun x hx => hx.2.1).trans haB
  · rcases lt_or_ge (W.time x) L with h1 | h1
    · exact .inl h1
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hL.trans_le h1)
    refine .inr (mem_iUnion.2 ⟨k, (W.endAt k).map.map_source hp, ?_⟩)
    rcases k with k | k
    · have h2 : W.time ((W.endAt (.inl k)).map p) = σ * p.1 := W.isEndSystem.apply_map (.inl k) p hp
      have h3 := (hs.apply_map k p hp).symm.trans_lt hx
      rw [PropertyP.lateTime_lt_iff (by linarith [neg_abs_le c])] at h3
      refine EReal.coe_lt_coe (h2.trans_lt ?_)
      have h4 : σ * p.1 - 1 < r i + c + 2 := h3
      linarith [le_abs_self c]
    · exact EReal.coe_lt_top _

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] [Finite η']
  [Finite κ] [BoundarylessManifold I M] [T2Space M] in
/-- Transforms of the models, and connections which agree. -/
private theorem isQuiet_gaugeTransform {A A' : M → FormSpace} {g : M → ℍ[ℝ]} {S : Set M} {δ : ℝ≥0}
    (h : F.IsQuiet {B} A S δ) (hS : MeasurableSet S) (hg : g ∈ F.gaugeGroup)
    (hA : ∀ x ∈ S, A' x = A x) : F.IsQuiet {F.gaugeTransform g B} A' S δ := by
  obtain ⟨_, rfl, u, hu, hu'⟩ := h
  have h1 (x : M) (hx : x ∈ S) : F.gaugeTransform u A' x = F.gaugeTransform u A x :=
    QuaternionBundle.gaugeTransform_apply_congr u (hA x hx)
  exact ⟨_, rfl, u * g, QuaternionBundle.isNear_gaugeTransform_mul hS hg
    (fun x hx => by rw [h1 x hx]; exact hu x hx) fun p hp =>
      (eLpNorm_congr_ae ((ae_restrict_mem hS).mono fun x hx => congrArg (· - _) (h1 x hx))).trans_le
        (hu' p hp)⟩

end Half

section Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {a : L → FormSpace} {b : R → FormSpace}
  {κ' : Type*} [Finite κ'] {N' : κ' → SliceDatum J} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}

/-- **Solutions which lose nothing** on longer and longer necks are near to connections glued from a
pair of solutions with the same limits. -/
theorem LongNeck.exists_areMatched [∀ k, ConnectedSpace (Sum.elim K N k).Slice]
    [∀ k, ConnectedSpace (Sum.elim K N' k).Slice] {l : Ultrafilter ι} (hr : Tendsto r l atTop)
    (hX : ∀ i, (X i).JoinsEnds (F i) W' W'') (hab : W'.CanBeJoined W'' a b)
    (hN : ∀ k, (Sum.elim K N k).term.IsRegular) (hN' : ∀ k, (Sum.elim K N' k).term.IsRegular)
    {A : ∀ i, M i → FormSpace} (hA : ∀ i, (F i).IsConnection (A i)) {B : ι → L → FormSpace}
    {B' : ι → R → FormSpace} (hB : ∀ i x, s x < r i + 1 → B i =ᶠ[𝓝 x] A i ∘ (X i).left)
    (hB' : ∀ i x, s' x < r i + 1 → B' i =ᶠ[𝓝 x] A i ∘ (X i).right)
    {x : ∀ k, (Sum.elim K N k).CriticalClass} {y : ∀ k, (Sum.elim K N' k).CriticalClass}
    (hxy : ∀ k, x (.inl k) = y (.inl k)) (ha : W'.IsCalmLimit l r B a x s)
    (hb : W''.IsCalmLimit l r B' b y s') :
    ∃ a₁ b₁, F'.IsGaugeEquivalent a a₁ ∧ F''.IsGaugeEquivalent b b₁ ∧ W'.AreMatched W'' a₁ b₁ ∧
      ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l, ∃ u ∈ (F i).gaugeGroup,
        (T i).IsClose univ ((F i).gaugeTransform u (A i)) ((X i).glue a₁ b₁) δ := by
  obtain ⟨g, hg, C, hCx, hC⟩ := W'.exists_isAsymptotic hN ha.isConnection_limit ha.mem_withLimits
    ha.exists_isSolutionAfter
  obtain ⟨h, hh, C', hCy, hC'⟩ := W''.exists_isAsymptotic hN' hb.isConnection_limit
    hb.mem_withLimits hb.exists_isSolutionAfter
  have hK (k : η') : ConnectedSpace (K k).Slice :=
    ‹∀ k, ConnectedSpace (Sum.elim K N k).Slice› (.inl k)
  obtain ⟨i₀⟩ := l.neBot.nonempty
  obtain ⟨p, hp, hpA⟩ := LongNeck.exists_isClose_glue hr hX
    (hab.of_isGaugeEquivalent ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩)
    (ha.isConnection_limit.gaugeTransform hg) (hb.isConnection_limit.gaugeTransform hh) hC hC'
    (fun k => Quotient.exact ((hCx (.inl k)).trans ((hxy k).trans (hCy (.inl k)).symm)))
    fun k => (hN' (.inl k)).exists_hasGap (C' (.inl k)).2
  have h1 := hpA A hA (fun δ hδ => (ha.eventually_isQuiet (hX i₀).isEndTime_left hN hr 1 hδ).mono
    fun i hi => isQuiet_gaugeTransform hi (measurableSet_lt
      (X i).isNeckTime_left.contMDiff.continuous.measurable measurable_const) hg fun x hx =>
        (hB i x hx).eq_of_nhds.symm) fun δ hδ =>
    (hb.eventually_isQuiet (hX i₀).isEndTime_right hN' hr 1 hδ).mono fun i hi =>
      isQuiet_gaugeTransform hi (measurableSet_lt
        (X i).isNeckTime_right.contMDiff.continuous.measurable measurable_const) hh fun x hx =>
          (hB' i x hx).eq_of_nhds.symm
  -- one choice of the signs
  obtain ⟨ς, hς⟩ : ∃ ς, ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l, ∃ u ∈ (F i).gaugeGroup,
      (T i).IsClose univ ((F i).gaugeTransform u (A i)) ((X i).glue (p ς).1 (p ς).2) δ := by
    by_contra! h2
    choose δ hδ h2 using h2
    obtain ⟨δ₀, h3, h0⟩ := ((eventually_all.2 fun ς => nhdsWithin_le_nhds
      (eventually_le_nhds (hδ ς))).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0)))).exists
    obtain ⟨i, ⟨ς, u, hu, h4⟩, h5⟩ := ((h1 δ₀ h0).and (eventually_all.2 h2)).exists
    exact h5 ς u hu (h4.mono subset_rfl (ENNReal.coe_le_coe.2 (h3 ς)))
  exact ⟨_, _, .trans ⟨g, hg, rfl⟩ (hp ς).1, .trans ⟨h, hh, rfl⟩ (hp ς).2.1, (hp ς).2.2, hς⟩

end Neck

end FurtherProofs.InstantonKnot
