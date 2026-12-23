/-
Solutions over a quotient by an involution from solutions over the manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Gap
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.ExistsLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.CoverFlow
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.CommonLimit
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.InvariantClass
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.MovedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.TwistedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.GlobalQuotient

/-!
# Descent to quotients by an involution

A four-orbifold with ends is the quotient of a manifold by an involution.  A solution over the
manifold is gauge equivalent to one over the quotient, if its limits come from the quotient and the
involution carries it to an equivalent one.  One of the limits may be given.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.isRegular_of_onCover`: regular slices.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTwisted.exists_comp_proj_eq`: connections over the
  quotient from twisted sections.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsBelow.exists_isGaugeEquivalent_comp_proj`: the
  descent of solutions.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Slice

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : SliceDatum J}

theorem SliceDatum.connectedSpace_slice (N : SliceDatum J) [ConnectedSpace (Cover J N.Slice)] :
    ConnectedSpace N.Slice :=
  (isOpenQuotientMap_proj J N.Slice).surjective.connectedSpace continuous_proj

variable [J.Boundaryless] [CompactSpace (Cover J N.Slice)] (hN : N.term = 0)
include hN

/-- A slice without a perturbation is regular if the manifold over it is. -/
theorem SliceDatum.isRegular_of_onCover (hN' : N.onCover.term.IsRegular) : N.term.IsRegular := by
  intro B hB u hu
  have h1 (S : SliceTerm N.bundle) (hS : S = 0) (hB : N.bundle.IsConnection B) :
      S.hessian hB u = N.bundle.hessian hB.1 u := by
    subst hS
    exact DFunLike.ext _ _ fun x => add_zero _
  have h2 : (0 : InstantonKnot.SliceTerm N.bundle.onCover).hessian
      (QuaternionBundle.isConnection_comp_proj_iff.2 hB.1)
        (SmoothSection.pull N.bundle.imaginaryPairs u) = 0 := by
    refine Eq.trans ?_ ((QuaternionBundle.pull_hessian hB.1.1 u).symm.trans ?_)
    · exact DFunLike.ext _ _ fun x => add_zero _
    · rw [(h1 _ hN hB.1).symm.trans hu]
      exact map_zero (SmoothSection.pull N.bundle.imaginaryPairs)
  have h3 := hN' _ ((SliceDatum.isCritical_comp_proj_iff hN).2 hB) _ h2
  refine DFunLike.ext _ _ fun x => ?_
  rw [← proj_lift (I := J) x]
  exact DFunLike.congr_fun h3 _

end Slice

section Near

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {s : Finset (Move I M)}
  {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- Connections of one class are so over the manifold, if the orbifold is a global quotient. -/
theorem QuaternionBundle.InClass.comp_proj (h : F.InClass A B)
    (hs : IsUniformized (univ : Set (Cover I M)) s) :
    F.onCover.InClass (A ∘ proj) (B ∘ proj) := by
  obtain ⟨u, hu, hn⟩ := h
  refine ⟨u ∘ proj, QuaternionBundle.comp_proj_mem_gaugeGroup hu, ?_⟩
  rw [← QuaternionBundle.gaugeTransform_comp_proj hu.1]
  have h1 := hs.increasesAtMost_proj T
  exact ⟨(hn.memLp_two.of_measure_le_smul ENNReal.coe_ne_top h1.map_le).comp_of_map
    h1.measurable.aemeasurable, hn.exists_norm_le.imp fun C hC y => hC (proj y)⟩

variable {m : Move I M} (hs : OrbifoldSpace.IsInvolution s m) {u G : Cover I M → ℍ[ℝ]}
  {D : Cover I M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
include hs

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The involution carries gauge transformations to gauge transformations. -/
theorem OrbifoldSpace.IsInvolution.along_mem_gaugeGroup (hu : u ∈ F.onCover.gaugeGroup) :
    F.along m u ∈ F.onCover.gaugeGroup :=
  ⟨InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => F.isSmoothAt_along (hu.1.isSmoothAt _)
    (hs.source_eq ▸ mem_univ y), fun y => by
      simp only [MetricBundle.along, LinearIsometryEquiv.norm_map, hu.2]⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **Connections over the quotient from twisted sections.** -/
theorem QuaternionBundle.IsTwisted.exists_comp_proj_eq (hG : F.IsTwisted m u univ G)
    (hG' : ∀ y, ‖G y‖ = 1) (hu : u ∈ F.onCover.gaugeGroup) (hD : F.onCover.IsConnection D)
    (huD : F.onCover.gaugeTransform u D = F.forms.along m D) :
    ∃ B, F.IsConnection B ∧ B ∘ proj = F.onCover.gaugeTransform G D := by
  have h1 : G ∈ F.onCover.gaugeGroup :=
    ⟨InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => hG.isSmoothAt (mem_univ _), hG'⟩
  have h2 {y : Cover I M} (hy : y ∈ regular) : IsMatched m y := ⟨hs.source_eq ▸ mem_univ y, .inl hy⟩
  have h3 := hs.along_mem_gaugeGroup h1
  have h4 : G = u * F.along m G := h1.1.eq_of_dense (mul_mem hu h3).1 dense_regular fun y hy => by
    rw [Pi.mul_apply, F.along_eq (h2 hy)]
    exact hG.eq_mul (mem_univ _) hy
  have h5 {y : Cover I M} (hy : y ∈ regular) :
      F.onCover.gaugeTransform G D (move m y) = F.onCover.gaugeTransform G D y := by
    rw [← QuaternionBundle.gaugeTransform_along_eq (h2 hy) (h1.1.isDiffAt _)
      (F.forms.along_eq (h2 hy)), ← huD,
      ← InstantonKnot.QuaternionBundle.gaugeTransform_mul hu h3, ← h4]
  obtain ⟨B, hB, hBD⟩ := F.forms.exists_isSmooth_of_dense dense_regular (hD.gaugeTransform h1).1
    fun y hy z hz => by
      rcases hs.eq_or_eq_move hz with rfl | rfl
      exacts [rfl, (h5 hy).symm]
  exact ⟨B, isConnection_comp_proj_iff.1 (hBD ▸ hD.gaugeTransform h1), hBD⟩

end Near

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  [∀ k, CompactSpace (Cover J (N k).Slice)] {ε : κ → ℝ} {W : F.Ends N ε}
  {W' : F.onCover.Ends (fun k => (N k).onCover) ε} {s : Finset (Move I M)} {m : Move I M}
  {B : M → FormSpace}

namespace QuaternionBundle.Ends.IsBelow

variable (h : W.IsBelow W') (hN : ∀ k, (N k).term = 0)
include h hN

/-- The limits over the manifold. -/
theorem comp_proj_mem_withLimits (hs : IsUniformized (univ : Set (Cover I M)) s)
    {x : ∀ k, (N k).CriticalClass} (hB : B ∈ W.withLimits x) :
    B ∘ proj ∈ W'.withLimits fun k => SliceDatum.coverClass (hN k) (x k) := by
  obtain ⟨A, R, hA, hn, hc⟩ := hB
  refine ⟨A ∘ proj, max R 0, isConnection_comp_proj_iff.2 hA, hn.comp_proj hs, fun k => ?_⟩
  obtain ⟨b, hb, hAb⟩ : ∃ b : {b // (N k).term.IsCritical b}, (⟦b⟧ : (N k).CriticalClass) = x k ∧
    ∀ t (y : (N k).Slice), R < ε k * t → A ((W.endAt k).map (t, y)) = liftForm (b.1 y) := hc k
  refine ⟨(⟨b.1 ∘ proj, (SliceDatum.isCritical_comp_proj_iff (hN k)).2 b.2⟩ :
    {b // (N k).onCover.term.IsCritical b}), congrArg (SliceDatum.coverClass (hN k)) hb,
      fun t y ht => ?_⟩
  obtain ⟨hR, h0⟩ := max_lt_iff.1 ht
  exact (congrArg A (h.proj_map k (p := (t, y)) h0)).trans (hAb t _ hR)

omit [J.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The equation of the ends over the manifold. -/
theorem isSolutionAfter_iff (hB : F.IsConnection B) {k : κ} {R : ℝ} (hR : 0 ≤ R) :
    (W'.toEnd k).IsSolutionAfter (B ∘ proj) R ↔ (W.toEnd k).IsSolutionAfter B R := by
  have h1 (t : ℝ) (p : Cover J (N k).Slice) (ht : R < ε k * t) (i : Fin 3) :
      F.onCover.selfDualCurvature (B ∘ proj) i ((W'.endAt k).map (t, p)) + 0 =
        F.selfDualCurvature B i ((W.endAt k).map (t, proj p)) +
          (N k).term.toFun ((W.toEnd k).slice B t) (proj p) i := by
    rw [← h.proj_map k (p := (t, p)) (hR.trans_lt ht), ← selfDualCurvature_proj (hB.1.isDiffAt _),
      hN k]
    rfl
  refine ⟨fun h2 t y ht i => ?_, fun h2 t p ht i => (h1 t p ht i).trans (h2 t _ ht i)⟩
  obtain ⟨p, rfl⟩ := (isOpenQuotientMap_proj J (N k).Slice).surjective y
  exact (h1 t p ht i).symm.trans (h2 t p ht i)

variable [T2Space M] [Finite κ] [∀ k, ConnectedSpace (Cover J (N k).Slice)]

/-- **Connections over the quotient** from twisted sections have limits. -/
private theorem exists_mem_withLimits (hs : OrbifoldSpace.IsInvolution s m) {u G : Cover I M → ℍ[ℝ]}
    (hG : F.IsTwisted m u univ G) (hG' : ∀ y, ‖G y‖ = 1) (hu : u ∈ F.onCover.gaugeGroup)
    (hN' : ∀ k, (N k).onCover.term.IsRegular) {A : Cover I M → FormSpace}
    (hA : F.onCover.IsConnection A) {x : ∀ k, (N k).CriticalClass}
    (hx : A ∈ W'.withLimits fun k => SliceDatum.coverClass (hN k) (x k))
    (hAs : ∀ k, ∃ R, (W'.toEnd k).IsSolutionAfter A R)
    (huA : F.onCover.gaugeTransform u A = F.forms.along m A) :
    ∃ B, F.IsConnection B ∧ B ∘ proj = F.onCover.gaugeTransform G A ∧
      (∀ k, ∃ R, (W.toEnd k).IsSolutionAfter B R) ∧ ∃ y, B ∈ W.withLimits y ∧
        ∀ k, SliceDatum.coverClass (hN k) (x k) = SliceDatum.coverClass (hN k) (y k) := by
  obtain ⟨B, hB, hBA⟩ := hG.exists_comp_proj_eq hs hG' hu hA huA
  have hG1 : G ∈ F.onCover.gaugeGroup :=
    ⟨InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => hG.isSmoothAt (mem_univ _), hG'⟩
  have hB' := isConnection_comp_proj_iff.2 hB
  have hBx : B ∘ proj ∈ W'.withLimits fun k => SliceDatum.coverClass (hN k) (x k) := by
    obtain ⟨A₀, R, hA₀, hn, hc⟩ := hx
    exact ⟨A₀, R, hA₀, hn.of_isGaugeEquivalent ⟨G, hG1, hBA.symm⟩, hc⟩
  have hBs (k : κ) : ∃ R ≥ 0, (W'.toEnd k).IsSolutionAfter (B ∘ proj) R := by
    obtain ⟨R, hR⟩ := hAs k
    refine ⟨max R 0, le_max_right _ _, ?_⟩
    rw [hBA]
    exact InstantonKnot.QuaternionBundle.End.IsSolutionAfter.gaugeTransform
      (fun t y ht => hR t y ((le_max_left _ _).trans_lt ht)) (le_max_right _ _) hA hG1
  have hBs' (k : κ) : ∃ R, (W.toEnd k).IsSolutionAfter B R :=
    (hBs k).imp fun R hR => (h.isSolutionAfter_iff hN hB hR.1).1 hR.2
  -- the energy
  have h1 (y : Cover I M) : F.onCover.endDensity W'.time (B ∘ proj) y =
      F.endDensity W.time B (proj y) := by
    simp only [endDensity, InstantonKnot.QuaternionBundle.endDensity, h.time_proj,
      curvature_proj (hB.1.isDiffAt _), energyDensity_proj (hB.1.isDiffAt _)]
  have h2 : ∫⁻ y, F.onCover.endDensity W'.time (B ∘ proj) y ∂T.cover.volume < ⊤ :=
    InstantonKnot.QuaternionBundle.Ends.lintegral_endDensity_lt_top hB' hBx
      fun k => (hBs k).imp fun _ => And.right
  have h3 : ∫⁻ x, F.endDensity W.time B x ∂T.volume < ⊤ := by
    have h3 := T.increasesAtMost_lift
    have h4 := InstantonKnot.QuaternionBundle.measurable_endDensity hB'
      W'.isEndSystem.contMDiff.continuous.measurable
    refine lt_of_le_of_lt ?_ h2
    refine (lintegral_congr fun x => ?_).trans_le ((lintegral_map h4 h3.measurable).symm.trans_le
      ((lintegral_mono' h3.map_le le_rfl).trans_eq ?_))
    · rw [h1, proj_lift]
    · rw [ENNReal.coe_one, one_smul]
  have (k : κ) := (N k).connectedSpace_slice
  obtain ⟨y, hy⟩ := W.exists_mem_withLimits
    (fun k => SliceDatum.isRegular_of_onCover (hN k) (hN' k)) hB hBs' h3.ne
  refine ⟨B, hB, hBA, hBs', y, hy, fun k => ?_⟩
  exact congrFun (InstantonKnot.QuaternionBundle.Ends.eq_of_mem_withLimits hBx
    (h.comp_proj_mem_withLimits hN hs.isUniformized hy)) k

variable [PreconnectedSpace (Cover I M)]

/-- **Invariant classes come from the quotient.**  If the involution carries a solution over the
manifold to a gauge equivalent one, and its limits come from the quotient, then it is equivalent to
a bounded connection over the quotient, with a given limit at one end. -/
theorem exists_isGaugeEquivalent_comp_proj (hs : OrbifoldSpace.IsInvolution s m)
    (hF : F.IsMoving m) {s' : ∀ k, Finset (Move J (N k).Slice)} {m' : ∀ k, Move J (N k).Slice}
    (hs' : ∀ k, OrbifoldSpace.IsInvolution (s' k) (m' k))
    (hS : ∀ x, ∃ C : Set M, IsPreconnected C ∧ x ∈ C ∧ (∃ y ∈ C, 0 < W.time y) ∧
      ∀ y ∈ C, y ∈ singularSet I M ↔ x ∈ singularSet I M)
    (hN' : ∀ k, (N k).onCover.term.IsRegular) {A : Cover I M → FormSpace}
    (hA : F.onCover.IsConnection A) {x : ∀ k, (N k).CriticalClass}
    (hx : A ∈ W'.withLimits fun k => SliceDatum.coverClass (hN k) (x k))
    (hAs : ∀ k, ∃ R, (W'.toEnd k).IsSolutionAfter A R)
    (hm : F.onCover.IsGaugeEquivalent A (F.forms.along m A)) (k : κ) :
    ∃ B, F.theory.IsField B ∧ F.onCover.IsGaugeEquivalent A (B ∘ proj) ∧
      ∃ y, B ∈ W.withLimits y ∧ y k = x k := by
  obtain ⟨u, hu, huA⟩ := hm
  have hr (k : κ) := SliceDatum.isRegular_of_onCover (hN k) (hN' k)
  have key {B : M → FormSpace} (hB : F.IsConnection B)
      (hBA : F.onCover.IsGaugeEquivalent A (B ∘ proj))
      (hBs : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter B R) {y} (hy : B ∈ W.withLimits y)
      (hyk : y k = x k) : ∃ B, F.theory.IsField B ∧ F.onCover.IsGaugeEquivalent A (B ∘ proj) ∧
        ∃ y, B ∈ W.withLimits y ∧ y k = x k := by
    have (k : κ) := (N k).connectedSpace_slice
    obtain ⟨g, hg, hgB⟩ := exists_orderSize_le hr hB hy hBs
    obtain ⟨K, hK⟩ := hgB 0
    refine ⟨F.gaugeTransform g B, ⟨hB.gaugeTransform hg, K, fun x => ?_⟩,
      hBA.trans (IsGaugeEquivalent.comp_proj ⟨g, hg, rfl⟩), y, ?_, hyk⟩
    · exact enorm_le_coe.1 ((F.forms.enorm_le_orderSize 0 _ x).trans (hK x))
    · obtain ⟨A₀, R, hA₀, hn, hc⟩ := hy
      exact ⟨A₀, R, hA₀, hn.of_isGaugeEquivalent ⟨g, hg, rfl⟩, hc⟩
  have : Nonempty κ := ⟨k⟩
  have h1 {y : Cover I M} (hy : y ∈ regular) : u y * u (move m y) = 1 :=
    h.mul_move_eq_one hs hN hN' hA hx hAs hu huA hy
  have hu' : -u ∈ F.onCover.gaugeGroup := InstantonKnot.QuaternionBundle.neg_mem_gaugeGroup hu
  have huA' : F.onCover.gaugeTransform (-u) A = F.forms.along m A :=
    (funext fun y =>
      InstantonKnot.QuaternionBundle.gaugeTransform_neg (hu.1.isDiffAt y) A).trans huA
  obtain ⟨G, hG, hG1⟩ := h.exists_isTwisted hs hF hs' hS hu fun y hy => h1 hy
  obtain ⟨G', hG', hG1'⟩ := h.exists_isTwisted hs hF hs' hS hu' fun y hy => by
    rw [Pi.neg_apply, Pi.neg_apply, neg_mul_neg, h1 hy]
  obtain ⟨B, hB, hBA, hBs, y, hy, hyx⟩ := exists_mem_withLimits h hN hs hG hG1 hu hN' hA hx hAs huA
  obtain ⟨B', hB', hBA', hBs', y', hy', hyx'⟩ :=
    exists_mem_withLimits h hN hs hG' hG1' hu' hN' hA hx hAs huA'
  have hi (k : κ) (b) (hb : (N k).term.IsCritical b) :
      (N k).bundle.onCover.IsIrreducible (b ∘ proj) := by
    obtain ⟨C, hC⟩ := (hN' k).exists_hasGap ((SliceDatum.isCritical_comp_proj_iff (hN k)).2 hb)
    exact InstantonKnot.QuaternionBundle.HasGap.isIrreducible (F := (N k).onCover.bundle) hC
  by_contra hc
  have hg {G : Cover I M → ℍ[ℝ]} {v} (hG : F.IsTwisted m v univ G) (hG1 : ∀ y, ‖G y‖ = 1) :
      G ∈ F.onCover.gaugeGroup :=
    ⟨InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => hG.isSmoothAt (mem_univ _), hG1⟩
  have hB1 : F.onCover.IsGaugeEquivalent A (B ∘ proj) := ⟨G, hg hG hG1, hBA.symm⟩
  have hB1' : F.onCover.IsGaugeEquivalent A (B' ∘ proj) := ⟨G', hg hG' hG1', hBA'.symm⟩
  have hyy' : y k = y' k := ((SliceDatum.eq_or_of_coverClass_eq (hN k) (hs' k) (hi k) (hyx k)
    (hyx' k)).resolve_left fun h => hc (key hB hB1 hBs hy h.symm)).resolve_left
      fun h => hc (key hB' hB1' hBs' hy' h.symm)
  -- then both signs of the gauge transformation are possible
  obtain ⟨w, hw, hwB⟩ := h.isGaugeEquivalent hs.isUniformized hr hB hy hBs hB' hy' hBs' hyy' (hi k)
    (hB1.symm.trans hB1')
  have hw' := comp_proj_mem_gaugeGroup hw
  have hG1' := hg hG' hG1'
  have hG1 := hg hG hG1
  have hz := mul_mem (mul_mem hG1 hw') (InstantonKnot.QuaternionBundle.inv_mem_gaugeGroup hG1')
  have h0 := InstantonKnot.QuaternionBundle.ne_zero_of_mem_gaugeGroup hG1'
  have h2 : F.onCover.gaugeTransform (G * (w ∘ proj) * fun y => (G' y)⁻¹) A = A := by
    rw [InstantonKnot.QuaternionBundle.gaugeTransform_mul (mul_mem hG1 hw')
      (InstantonKnot.QuaternionBundle.inv_mem_gaugeGroup hG1'),
      InstantonKnot.QuaternionBundle.gaugeTransform_mul hG1 hw', ← hBA,
      ← gaugeTransform_comp_proj hw.1, hwB, hBA',
      ← InstantonKnot.QuaternionBundle.gaugeTransform_mul hG1'
        (InstantonKnot.QuaternionBundle.inv_mem_gaugeGroup hG1'),
      show (G' * fun y => (G' y)⁻¹) = 1 from funext fun y => mul_inv_cancel₀ (h0 y),
      InstantonKnot.QuaternionBundle.gaugeTransform_one]
  have (k : κ) : ConnectedSpace (N k).onCover.Slice :=
    inferInstanceAs (ConnectedSpace (Cover J (N k).Slice))
  have h3 := (W'.isIrreducible hN' hA hx hAs).eq_one_or_eq_neg_one hA hz h2
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, c ≠ 0 ∧ ∀ y, G y * w (proj y) = c • G' y := by
    rcases h3 with h3 | h3
    · exact ⟨1, one_ne_zero, fun y => by
        rw [one_smul]
        exact (mul_inv_eq_one₀ (h0 y)).1 (congrFun h3 y)⟩
    · refine ⟨-1, neg_ne_zero.2 one_ne_zero, fun y => ?_⟩
      have h4 : G y * w (proj y) * (G' y)⁻¹ = -1 := congrFun h3 y
      rw [mul_inv_eq_iff_eq_mul₀ (h0 y)] at h4
      rw [h4, neg_smul, one_smul, neg_one_mul]
  obtain ⟨p⟩ : Nonempty (Cover J (N k).Slice) := inferInstance
  have : Nonempty (Cover I M) := ⟨(W'.endAt k).map (0, p)⟩
  obtain ⟨z, hz⟩ := (dense_regular (I := I) (X := M)).nonempty
  have h4 := hc z
  rw [hG.eq_mul (mem_univ _) hz, mul_assoc, ← hs.proj_move z, hc, mul_smul_comm] at h4
  have h5 := hG'.eq_mul (mem_univ _) hz
  rw [Pi.neg_apply, neg_mul, smul_right_injective _ hc0 h4, eq_neg_iff_add_eq_zero, ← two_smul ℝ,
    smul_eq_zero] at h5
  exact h0 z (h5.resolve_left two_ne_zero)

end QuaternionBundle.Ends.IsBelow

end FurtherProofs.Orbifold
