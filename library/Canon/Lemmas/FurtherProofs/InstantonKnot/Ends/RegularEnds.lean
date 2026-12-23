/-
Ends whose slices have a regular perturbation satisfy what compactness needs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.EndModels
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.QuietEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.RoughTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.ClassGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.EndGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Inequality

/-!
# Regular ends are quiet

The perturbations of the Chern-Simons function on the slices of the ends of a four-manifold are
regular.  Then the ends satisfy the facts which the compactness of the solutions of the perturbed
equation of anti-self-duality uses.  The models are the connections which are constant on the ends,
one for each choice of classes of critical connections.

## Main definitions

* `FurtherProofs.InstantonKnot.HasEndModels Φ 𝓑`: the set `𝓑` consists of such models.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_hasQuietEnds`: the facts about the ends.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {τ : M → ℝ}
  {Φ : κ → F.End J} {A A' B : M → FormSpace} {R : ℝ} {x : ∀ k, (Φ k).term.CriticalClass}

/-- The set `𝓑` consists of connections which are constant on the ends, and contains one for each
choice of their classes there. -/
structure HasEndModels (Φ : κ → F.End J) (𝓑 : Set (M → FormSpace)) : Prop where
  exists_mem (x : ∀ k, (Φ k).term.CriticalClass) : ∃ B ∈ 𝓑, IsEndModel Φ x B
  exists_eq {B : M → FormSpace} : B ∈ 𝓑 → ∃ x, IsEndModel Φ x B

omit [J.Boundaryless] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] in
/-- Connections which are constant on the ends are bounded. -/
theorem IsEndModel.exists_norm_le (hB : IsEndModel Φ x B)
    (hΦ : IsEndSystem τ fun k => (Φ k).toEnd) (hBc : F.IsConnection B) : ∃ K, ∀ y, ‖B y‖ ≤ K := by
  choose D hD using fun k => (isCompact_range (x k).out.2.1.1.continuous_norm).bddAbove
  obtain ⟨D', hD'⟩ := Finite.exists_le D
  obtain ⟨K, hK⟩ := (hΦ.isCompact_le 1).exists_bound_of_continuousOn
    hBc.1.continuous_norm.continuousOn
  refine ⟨max K D', fun y => ?_⟩
  rcases le_or_gt (τ y) 1 with hy | hy
  · exact ((norm_norm _).symm.trans_le (hK y hy)).trans (le_max_left _ _)
  · obtain ⟨k, p, hp, rfl⟩ := hΦ.exists_map_eq (one_pos.trans hy)
    rw [hB k p.1 p.2 (hΦ.apply_map k p hp ▸ hy), norm_liftForm]
    exact ((hD k ⟨p.2, rfl⟩).trans (hD' k)).trans (le_max_right _ _)

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] in
/-- Terms which only depend on the slices at gauge transforms. -/
theorem QuaternionBundle.End.IsSliceTermAfter.toFun_gaugeTransform {e : F.End J}
    {Q : (M → FormSpace) → M → FormSpace} (hQ : e.IsSliceTermAfter Q R) (hA : F.IsConnection A)
    (hA' : F.IsConnection A') {u : M → ℍ[ℝ]} {p : ℝ × e.toEnd.Slice}
    (hR : R < e.toEnd.sign * p.1) (h0 : 0 < e.toEnd.sign * p.1)
    (hu : ∀ y, (F.IsSmoothAt u (e.toEnd.map (p.1, y)) ∧ ‖u (e.toEnd.map (p.1, y))‖ = 1) ∧
      A' (e.toEnd.map (p.1, y)) = F.gaugeTransform u A (e.toEnd.map (p.1, y))) (i : Fin 4) :
    Q A' (e.toEnd.map p) i =
      (u (e.toEnd.map p))⁻¹ * Q A (e.toEnd.map p) i * u (e.toEnd.map p) := by
  obtain ⟨hg, hgA⟩ := e.slice_gaugeTransform_of_forall h0 fun y => (hu y).1
  have h1 : e.slice A' p.1 = e.slice (F.gaugeTransform u A) p.1 := funext fun y =>
    PiLp.ext fun i => congrArg (fun v : FormSpace => v i.succ) (hu y).2
  rw [hQ A' hA' p.1 p.2 hR, hQ A hA p.1 p.2 hR, h1, hgA]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [liftForm]
  · exact e.term.toFun_gaugeTransform (e.isConnection_slice hA h0) hg p.2 i

omit [J.Boundaryless] [I.Boundaryless] [T2Space M] [Finite κ] in
/-- **Perturbations at connections which agree before a late time** agree there. -/
theorem Perturbation.exists_toFun_eq_of_le (P : Perturbation F)
    (hΦ : IsEndSystem τ fun k => (Φ k).toEnd) (hP : ∀ k, (Φ k).IsSliceTermAfter P.toFun R) :
    ∃ S : ℝ, ∀ (A A' : M → FormSpace) (c : ℝ), F.IsConnection A → F.IsConnection A' → S ≤ c →
      (∀ y, τ y < c → A' y = A y) → ∀ y, τ y < c → P.toFun A' y = P.toFun A y := by
  obtain ⟨L, hL, hPL⟩ := P.exists_isCompact (hΦ.isCompact_le (max R 0))
  obtain ⟨S, hS⟩ := (hL.image hΦ.contMDiff.continuous).bddAbove
  refine ⟨S + 1, fun A A' c hA hA' hSc h y hy => ?_⟩
  rcases le_or_gt (τ y) (max R 0) with hyR | hyR
  · have h1 : P.majorant.toFun (fun z => ‖A' z - A z‖ₑ) y = P.majorant.toFun (fun _ => 0) y :=
      hPL _ _ (fun z hz => by
        rw [h z (by linarith [hS (mem_image_of_mem τ hz)]), sub_self, enorm_zero]) hyR
    have h2 : P.majorant.toFun (fun _ => 0) y = 0 := by
      simpa using congrFun (P.majorant.smul 0 (f := fun _ => 0) measurable_const) y
    have h3 := Perturbation.enorm_toFun_sub_le (P := P) hA' hA y
    rwa [h1, h2, nonpos_iff_eq_zero, enorm_eq_zero, sub_eq_zero] at h3
  · obtain ⟨hR, h0⟩ := max_lt_iff.1 hyR
    obtain ⟨k, p, hp, rfl⟩ := hΦ.exists_map_eq h0
    rw [hΦ.apply_map k p hp] at hR h0 hy
    have h1 : (Φ k).slice A' p.1 = (Φ k).slice A p.1 := funext fun z => PiLp.ext fun i =>
      congrArg (fun v : FormSpace => v i.succ) (h _ ((hΦ.apply_map k (p.1, z)
        (((Φ k).toEnd.mem_source_map _).2 h0)).trans_lt hy))
    rw [hP k A' hA' p.1 p.2 hR, hP k A hA p.1 p.2 hR, h1]

omit [J.Boundaryless] [T2Space M] [Finite κ] in
/-- The energy which is cut off on the ends, if the new connection is nearly a solution without
energy from the time `c` on, and is one from the time `c + 1` on. -/
private theorem isCut_of_norm_le (P : Perturbation F) (hΦ : IsEndSystem τ fun k => (Φ k).toEnd)
    {V : ℝ≥0} (hV : ∀ a b : ℝ, T.volume {x | 0 < τ x ∧ τ x ∈ Icc a b} ≤ V * ENNReal.ofReal (b - a))
    {c : ℝ} {θ : ℝ≥0} (hc : 0 < c) (hθ : θ ≤ 1) (hA : F.IsConnection A) (hA' : F.IsConnection A')
    (h0 : ∀ y, τ y < c → A' y = A y) (hP : ∀ y, τ y < c → P.toFun A' y = P.toFun A y)
    (h1 : ∀ y, c ≤ τ y → ‖P.equation A' y‖ ≤ θ ∧ ∀ i, ‖F.curvature A' 0 i y‖ ≤ θ)
    (h2 : ∀ y, c + 1 < τ y → P.equation A' y = 0 ∧ ∀ i, F.curvature A' 0 i y = 0) :
    F.IsCut (F.endDensity τ) P.equation A A' {y | c ≤ τ y} (3 * θ * (1 + V)) := by
  have hτ := hΦ.contMDiff.continuous
  have hZ : IsClosed {y | c ≤ τ y} := isClosed_le continuous_const hτ
  set S : Set M := {y | 0 < τ y ∧ τ y ∈ Icc c (c + 1)}
  have hS : MeasurableSet S := (isOpen_lt continuous_const hτ).measurableSet.inter
    (hτ.measurable measurableSet_Icc)
  have hSV : T.volume S ≤ V := (hV c (c + 1)).trans_eq (by simp)
  have hmem {y : M} (hy : c ≤ τ y) (hy' : τ y ≤ c + 1) : y ∈ S := ⟨hc.trans_le hy, hy, hy'⟩
  refine ⟨hA', hZ, ⟨1, fun x hx => ⟨⟨isSmooth_one.isSmoothAt x, norm_one⟩, ?_⟩⟩, ?_,
    fun p hp U => ?_⟩
  · rw [gaugeTransform_one, h0 x (not_le.1 hx)]
  · refine (setLIntegral_mono' (g := S.indicator fun _ => (3 * θ : ℝ≥0∞)) hZ.measurableSet
      fun y hy => ?_).trans ((setLIntegral_le_lintegral _ _).trans ?_)
    · have hy0 : 0 < τ y := hc.trans_le hy
      rw [endDensity, if_pos hy0]
      rcases le_or_gt (τ y) (c + 1) with hyc | hyc
      · rw [indicator_of_mem (hmem hy hyc)]
        refine ENNReal.ofReal_le_of_le_toReal ?_
        refine (Finset.sum_le_sum (g := fun _ => (θ : ℝ)) fun i _ => ?_).trans_eq (by simp)
        have h3 := (h1 y hy).2 i.succ
        have h4 : (θ : ℝ) ≤ 1 := hθ
        nlinarith [norm_nonneg (F.curvature A' 0 i.succ y)]
      · simp [(h2 y hyc).2]
    · rw [lintegral_indicator_const hS]
      exact mul_le_mul' le_rfl (hSV.trans le_add_self)
  · have hf : StronglyMeasurable (P.equation A) :=
      (isSmooth_selfDualCurvature hA.1).stronglyMeasurable.add (P.isSmooth hA).stronglyMeasurable
    have hp1 : 1 ≤ p ∧ p ≠ ⊤ := by
      rcases hp with rfl | rfl
      · exact ⟨one_le_two, ENNReal.ofNat_ne_top⟩
      · refine ⟨?_, (ENNReal.div_lt_top ENNReal.ofNat_ne_top (by norm_num)).ne⟩
        rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
        norm_num
    refine (PropertyP.eLpNorm_restrict_le_add hp1.1 hZ.measurableSet hf.aestronglyMeasurable
      (g := S.indicator fun _ => (θ : ℝ≥0∞)) (aestronglyMeasurable_const.indicator hS)
      (fun y => ?_) U).trans (add_le_add le_rfl ?_)
    · rcases lt_or_ge (τ y) c with hy | hy
      · have h3 : P.equation A' y = P.equation A y := by
          have h4 : A' =ᶠ[𝓝 y] A := by
            filter_upwards [(isOpen_lt hτ continuous_const).mem_nhds hy] with z hz using h0 z hz
          refine congrArg₂ (· + ·) ?_ (hP y hy)
          simp only [selfDualForm, selfDualCurvature, curvature_congr h4]
        rw [h3, indicator_of_mem (not_le.2 hy)]
        exact le_self_add
      · refine le_add_left ?_
        rcases le_or_gt (τ y) (c + 1) with hyc | hyc
        · rw [indicator_of_mem (hmem hy hyc)]
          exact enorm_le_coe.2 (h1 y hy).1
        · simp [(h2 y hyc).1]
    · rw [eLpNorm_indicator_const hS (zero_lt_one.trans_le hp1.1).ne' hp1.2, enorm_eq_self]
      have h3 : 1 ≤ p.toReal := (ENNReal.toReal_mono hp1.2 hp1.1).trans_eq' ENNReal.toReal_one.symm
      refine mul_le_mul' (le_mul_of_one_le_left zero_le (by norm_num)) ?_
      exact (ENNReal.rpow_le_rpow (hSV.trans le_add_self) (by positivity)).trans
        ((ENNReal.rpow_le_rpow_of_exponent_le le_self_add ((div_le_one (by linarith)).2
          h3)).trans_eq (ENNReal.rpow_one _))

omit [T2Space M] in
/-- **Solutions are cut off** where they have little energy. -/
private theorem exists_isCut [∀ k, ConnectedSpace (Φ k).toEnd.Slice]
    (hΦ : IsEndSystem τ fun k => (Φ k).toEnd) (hS : ∀ k, (Φ k).term.IsRegular) (P : Perturbation F)
    (hP : ∀ k, (Φ k).IsSliceTermAfter P.toFun R) {𝓑 : Set (M → FormSpace)}
    (h𝓑 : HasEndModels Φ 𝓑) : ∃ ε : ℝ≥0, 0 < ε ∧ ∃ r : ℝ≥0 → ℝ, ∀ η : ℝ≥0, 0 < η →
      ∀ Q : Perturbation F, (∀ k, (Φ k).IsSliceTermAfter Q.toFun R) →
      ∀ (A : M → FormSpace) (t c : ℝ), F.IsConnection A → 0 ≤ t → t + r η ≤ c →
      (∀ x, t < τ x → τ x < c + r η → Q.equation A x = 0) →
      ∫⁻ x in {x | t < τ x ∧ τ x < c + r η}, F.endDensity τ A x ∂T.volume ≤ ε →
      ∃ A' : M → FormSpace, F.IsCut (F.endDensity τ) P.equation A A' {x | c ≤ τ x} η ∧
        (∀ δ, η ≤ δ → F.IsQuiet 𝓑 A' {x | t + r δ < τ x} δ) ∧
        ∃ R, ∀ x, R < τ x → P.equation A' x = 0 := by
  obtain ⟨ε, hε, r, hr, h⟩ := hΦ.exists_endCut hS
  obtain ⟨V, hV⟩ := hΦ.exists_volume_Icc_le
  obtain ⟨S, hPS⟩ := P.exists_toFun_eq_of_le hΦ hP
  set θ : ℝ≥0 → ℝ≥0 := fun η => min η 1 / (3 * (1 + V))
  have hθ0 {η : ℝ≥0} (hη : 0 < η) : 0 < θ η := by positivity
  have hθ {η δ : ℝ≥0} (h : η ≤ δ) : θ η ≤ θ δ := by
    show min η 1 / _ ≤ min δ 1 / _
    gcongr
  have hθη (η : ℝ≥0) : 3 * θ η * (1 + V) = min η 1 := by
    show 3 * (min η 1 / (3 * (1 + V))) * (1 + V) = _
    field_simp
  have hθ1 (η : ℝ≥0) : θ η ≤ min η 1 := by
    rw [← hθη, mul_right_comm]
    exact le_mul_of_one_le_left zero_le (one_le_mul (by norm_num) le_self_add)
  refine ⟨ε, hε, fun η => r (θ η) + |R| + |S|, fun η hη Q hQ A t c hA ht htc hs hE => ?_⟩
  have hR := le_abs_self R
  have hR0 := abs_nonneg R
  have hS' := le_abs_self S
  have hS0 := abs_nonneg S
  have hr' := hr (θ η)
  obtain ⟨A', x, hA', hA'A, hA'x, hn, hq⟩ := h (θ η) (hθ0 hη) Q.toFun A (t + |R|) c hA
    (fun k B hB s y hs => hQ k B hB s y (by linarith)) (by linarith) (by linarith)
    (fun y hy hy' => hs y (by linarith) (by linarith)) (by
      refine (lintegral_mono_set fun y hy => ?_).trans hE
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hPQ (y : M) (hy : c ≤ τ y) : P.equation A' y = Q.equation A' y := by
    obtain ⟨k, p, hp, rfl⟩ := hΦ.exists_map_eq (x := y) (by linarith)
    rw [hΦ.apply_map k p hp] at hy
    exact congrArg (selfDualForm (F.selfDualCurvature A') ((Φ k).toEnd.map p) + ·)
      ((hP k A' hA' p.1 p.2 (by linarith)).trans (hQ k A' hA' p.1 p.2 (by linarith)).symm)
  have hA'0 (y : M) (hy : c + 1 < τ y) :
      P.equation A' y = 0 ∧ ∀ i, F.curvature A' 0 i y = 0 := by
    obtain ⟨k, p, hp, rfl⟩ := hΦ.exists_map_eq (x := y) (by linarith)
    rw [hΦ.apply_map k p hp] at hy
    exact (hA'x k).equation_eq_zero (hP k) hA' hy (by linarith) (by linarith)
  refine ⟨A', ?_, fun δ hδ => ?_, c + 1, fun y hy => (hA'0 y hy).1⟩
  · refine (isCut_of_norm_le P hΦ hV (by linarith) ((hθ1 η).trans (min_le_right _ _)) hA hA'
      (fun y hy => hA'A y hy.le) (hPS A A' c hA hA' (by linarith) fun y hy => hA'A y hy.le)
      (fun y hy => ?_) hA'0).mono ?_
    · rw [hPQ y hy]
      exact hn y hy
    · exact_mod_cast (hθη η).trans_le (min_le_left _ _)
  · obtain ⟨B, hB𝓑, hB⟩ := h𝓑.exists_mem x
    have h1 : F.IsQuiet {B} A' {y | t + (r (θ δ) + |R| + |S|) < τ y} δ :=
      (hq (θ δ) B (hθ hδ) hB).mono (fun y hy => (by linarith :
        t + |R| + r (θ δ) ≤ t + (r (θ δ) + |R| + |S|)).trans_lt hy)
          ((hθ1 δ).trans (min_le_left _ _))
    obtain ⟨_, rfl, h1⟩ := h1
    exact ⟨_, hB𝓑, h1⟩

/-- **Ends with regular slices satisfy the facts which compactness uses.**  The models are the
connections which are constant on the ends. -/
theorem IsEndSystem.exists_hasQuietEnds [∀ k, ConnectedSpace (Φ k).toEnd.Slice]
    (hΦ : IsEndSystem τ fun k => (Φ k).toEnd) (hS : ∀ k, (Φ k).term.IsRegular)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < τ x) :
    ∃ 𝓑, HasEndModels Φ 𝓑 ∧ ∀ (P : Perturbation F) (R : ℝ),
      (∀ k, (Φ k).IsSliceTermAfter P.toFun R) →
        P.HasQuietEnds {Q | ∀ k, (Φ k).IsSliceTermAfter Q.toFun R} τ 𝓑 := by
  have (k : κ) : Finite (Φ k).term.CriticalClass := (Φ k).term.finite_criticalClass (hS k)
  have : SigmaCompactSpace M := ⟨⟨fun m => {x | τ x ≤ m}, fun m => hΦ.isCompact_le m,
    eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_ge (τ x))⟩⟩
  choose B hBc hB using fun x => exists_isEndModel hΦ x
  have h𝓑 : HasEndModels Φ (range B) := ⟨fun x => ⟨B x, mem_range_self x, hB x⟩,
    fun {_} ⟨x, hx⟩ => ⟨x, hx ▸ hB x⟩⟩
  refine ⟨range B, h𝓑, fun P R hP => ?_⟩
  refine {
    finite := finite_range B
    isConnection := forall_mem_range.2 hBc
    exists_norm_le := forall_mem_range.2 fun x => (hB x).exists_norm_le hΦ (hBc x)
    exists_toFun_eq := fun S => ⟨max S (max R 0), fun Q hQ A A' u hA hA' hu y hy i => ?_⟩
    exists_toFun_eq_of_isQuiet := ⟨1, one_pos, max R 0, fun Q hQ A t hA ht _ y hy => ?_⟩
    exists_isQuiet := ?_
    exists_isCut := exists_isCut hΦ hS P hP h𝓑
    exists_hasGap := ?_
    exists_bounded := ⟨1, one_pos, fun A t hA hq => ?_⟩
    tendsto_zero := fun A a hA hK hR ha _ ha4 h hc => P.tendsto_cocompact hΦ
      (fun k => (Φ k).isIdentification) hA hK hR ha ha4 h hc }
  · obtain ⟨hyS, hy'⟩ := max_lt_iff.1 hy
    obtain ⟨hyR, hy0⟩ := max_lt_iff.1 hy'
    obtain ⟨k, p, hp, rfl⟩ := hΦ.exists_map_eq hy0
    rw [hΦ.apply_map k p hp] at hyS hyR hy0
    exact (hQ k).toFun_gaugeTransform hA hA' hyR hy0 (fun z => hu _ (hyS.trans_eq
      (hΦ.apply_map k (p.1, z) (((Φ k).toEnd.mem_source_map _).2 hy0)).symm)) i
  · obtain ⟨ht0, ht1⟩ := max_le_iff.1 ht
    obtain ⟨k, p, hp, rfl⟩ := hΦ.exists_map_eq (x := y) (by linarith [le_max_right R 0])
    rw [hΦ.apply_map k p hp] at hy
    have hyR : R < (Φ k).toEnd.sign * p.1 := by linarith [le_max_right R 0]
    rw [hQ k A hA p.1 p.2 hyR, hP k A hA p.1 p.2 hyR]
  · obtain ⟨ε, hε, h⟩ := hΦ.exists_isQuiet_of_calm hS
    refine ⟨ε, hε, fun δ hδ => ?_⟩
    obtain ⟨r, hr, h⟩ := h δ hδ
    refine ⟨r + max R 0, fun Q hQ A t hA ht hs hE => ?_⟩
    have hR := le_max_left R 0
    have hR0 := le_max_right R 0
    obtain ⟨x, hx⟩ := h Q.toFun A (t - r) hA (fun k B hB s y hs => hQ k B hB s y (by linarith))
      (by linarith) (fun y hy => hs y (by linarith)) (by
        refine (lintegral_mono_set fun y hy => ?_).trans hE
        exact (by linarith : t - (r + max R 0) ≤ t - r).trans_lt hy)
    obtain ⟨_, rfl, h1⟩ := hx (B x) (hB x)
    rw [sub_add_cancel] at h1
    exact ⟨_, mem_range_self x, h1⟩
  · obtain ⟨δ, hδ, h⟩ := hΦ.exists_hasGap_of_near (F := F) (F' := fun k => (Φ k).bundle)
      (fun t U hU hne => hΦ.exists_lt hU (hM U hU hne) t) (fun k => (Φ k).isIdentification)
      (𝓧 := fun k => range fun c : (Φ k).term.CriticalClass => c.out.1) (fun k => finite_range _)
      (fun k => forall_mem_range.2 fun c => ⟨c.out.2.1, fun φ hφ =>
        (hS k).eq_zero_of_covForm c.out.2 hφ⟩)
    refine ⟨δ, hδ, fun t => ?_⟩
    obtain ⟨C, hC⟩ := h (max t 1)
    refine ⟨C, fun A hA hq => hC A hA fun k s hs => ?_⟩
    obtain ⟨_, ⟨x, rfl⟩, hq⟩ := hq
    obtain ⟨hst, hs1⟩ := max_lt_iff.1 hs
    obtain ⟨g, hg, hgx⟩ := (hB x).exists_near ⟨_, rfl, hq⟩ hs1 fun y => hst.trans_eq
      (hΦ.apply_map k (s, y) (((Φ k).toEnd.mem_source_map _).2 (one_pos.trans hs1))).symm
    exact ⟨_, mem_range_self (x k), g, hg, hgx⟩
  · obtain ⟨_, ⟨x, rfl⟩, w, hw, -⟩ := hq
    obtain ⟨K, hK⟩ := (hB x).exists_norm_le hΦ (hBc x)
    exact exists_norm_gaugeTransform_le_of_far hΦ hA fun y hy => ⟨⟨(hw y hy).1, (hw y hy).2.1⟩,
      (norm_le_norm_sub_add _ _).trans (add_le_add (hw y hy).2.2 (hK y))⟩

end FurtherProofs.InstantonKnot
