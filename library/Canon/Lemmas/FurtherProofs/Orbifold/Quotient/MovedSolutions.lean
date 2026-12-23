/-
Solutions over quotients by an involution, and the solutions to which the involution carries them.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.CurvatureSection
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Average
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Quotient
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Classes
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.MovedEnds

/-!
# Moved solutions

An orbifold is the quotient of a manifold by an involution.  The involution carries connections on
the manifold to connections.  It keeps the charge, the equation of an orbifold, and the limits which
come from the orbifold.

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.IsInvolution.charge_along`: the charge.
* `FurtherProofs.Orbifold.OrbifoldSpace.IsInvolution.isSolution_along`: solutions.
* `FurtherProofs.Orbifold.OrbifoldSpace.IsInvolution.along_mem_withLimits`: limits.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs

/-- Smooth one-forms which are imaginary on a dense set are connections. -/
theorem InstantonKnot.QuaternionBundle.isConnection_of_dense {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {n : ℕ} {T : InstantonKnot.MetricFrame I M n}
    {F : InstantonKnot.QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.forms.IsSmooth A) {D : Set M} (hD : Dense D) (h : ∀ y ∈ D, ∀ i, (A y i).re = 0) :
    F.IsConnection A := by
  have h1 := isConnection_toForm (isParallel_imaginaryPart.isSmooth hA)
  rwa [← hA.eq_of_dense h1.1 hD fun y hy => (toForm_imaginaryPart (h y hy)).symm] at h1

namespace Orbifold

open OrbifoldSpace InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {s : Finset (Move I M)} {m : Move I M}

namespace OrbifoldSpace.IsInvolution

theorem isMatched (hs : IsInvolution s m) {y : Cover I M} (hy : y ∈ regular) : IsMatched m y :=
  ⟨hs.source_eq ▸ mem_univ y, .inl hy⟩

variable [I.Boundaryless] (hs : IsInvolution s m)
include hs

section

variable {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A : Cover I M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The involution carries connections to connections. -/
theorem isConnection_along (hA : F.onCover.IsConnection A) :
    F.onCover.IsConnection (F.forms.along m A) := by
  refine isConnection_of_dense (InstantonKnot.MetricBundle.isSmooth_iff.2 fun y =>
    F.forms.isSmoothAt_along (hA.1.isSmoothAt _) (hs.source_eq ▸ mem_univ y)) dense_regular
      fun y hy i => ?_
  rw [F.forms.along_eq (hs.isMatched hy)]
  exact hA.2 _ i

theorem measurableEmbedding : MeasurableEmbedding (move m : Cover I M → Cover I M) :=
  (MeasurableEquiv.ofInvolutive _ hs.move_move (continuousOn_univ.1
    (hs.source_eq ▸ (move m).continuousOn)).measurable).measurableEmbedding

/-- **The involution preserves the volume.** -/
theorem measurePreserving [MeasurableSpace E] [BorelSpace E] :
    MeasurePreserving (move m) T.cover.volume T.cover.volume := by
  have hu (y : Cover I M) : y ∈ (move m).source := hs.source_eq ▸ mem_univ y
  have hr : ∀ᵐ y ∂T.cover.volume, y ∈ (regular : Set (Cover I M)) :=
    (measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular).mono fun y hy => not_not.1 hy
  have h1 := (T.isIdentification_move m).map_restrict
  have h2 (y : Cover I M) (hy : y ∈ regular) :
      y ∈ ((move m).restrOpen regular isOpen_regular).target := by
    have h2 := (move m).left_inv (hu (move m y))
    rw [hs.move_move] at h2
    refine ⟨hs.move_move y ▸ (move m).map_source (hu _), ?_⟩
    show (move m).symm y ∈ regular
    rw [h2]
    exact (move_mem_regular_iff m (hu y)).2 hy
  rw [Measure.restrict_eq_self_of_ae_mem (s := ((move m).restrOpen regular isOpen_regular).source)
    (hr.mono fun y hy => ⟨hu y, hy⟩), Measure.restrict_eq_self_of_ae_mem (hr.mono h2)] at h1
  exact ⟨hs.measurableEmbedding.measurable, h1⟩

end

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : Cover I M → FormSpace}

private theorem chargeDensity_along (hA : F.onCover.IsConnection A) {y : Cover I M}
    (hy : y ∈ regular) :
    F.onCover.chargeDensity (F.forms.along m A) y = F.onCover.chargeDensity A (move m y) := by
  have h1 : F.forms.along m A =ᶠ[𝓝 y] A ∘ move m :=
    (isOpen_regular.eventually_mem hy).mono fun z hz => F.forms.along_eq (hs.isMatched hz)
  rw [chargeDensity_congr h1]
  exact chargeDensity_comp (F := F.onCover) (F' := F.onCover)
    (j := (move m).restrOpen regular isOpen_regular) (F.toMetricBundle.isIdentification_move m)
    (show y ∈ (move m).source ∩ regular from ⟨hs.source_eq ▸ mem_univ y, hy⟩) (hA.1.isDiffAt _)

variable [MeasurableSpace E] [BorelSpace E]

/-- **The involution preserves the charge.** -/
theorem charge_along (hA : F.onCover.IsConnection A) :
    F.onCover.charge (F.forms.along m A) = F.onCover.charge A := by
  have hr : ∀ᵐ y ∂T.cover.volume, y ∈ (regular : Set (Cover I M)) :=
    (measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular).mono fun y hy => not_not.1 hy
  refine congrArg ((2 * Real.pi ^ 2)⁻¹ * ·) ?_
  exact (integral_congr_ae (hr.mono fun y hy => hs.chargeDensity_along hA hy)).trans
    ((hs.measurePreserving (T := T)).integral_comp hs.measurableEmbedding _)

/-- **The involution carries solutions to solutions.** -/
theorem isSolution_along [MeasurableSpace M] [BorelSpace M] {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {P : Family F Λ} {Q : InstantonKnot.Family F.onCover Λ}
    (h : (P.problem fun _ _ => ()).IsBelow (Q.problem fun _ _ => ()) s) {l : Λ}
    (hA : (Q.problem fun _ _ => ()).IsSolution (l, A)) :
    (Q.problem fun _ _ => ()).IsSolution (l, F.forms.along m A) := by
  have hB := hs.isConnection_along hA.isField.1
  have hAB (y : Cover I M) (hy : y ∈ regular) : F.forms.along m A y = A (move m y) :=
    F.forms.along_eq (hs.isMatched hy)
  refine ⟨⟨hB, hA.isField.2.imp fun C hC y => ?_⟩, ?_, rfl⟩
  · refine le_trans (le_of_eq ?_) (hC (move m y))
    show ‖F.forms.along m A y‖ = _
    rw [MetricBundle.along, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  have h1 : F.onCover.values.IsSmooth (Q.term l (F.forms.along m A)) :=
    InstantonKnot.Family.isSmooth_term hB
  have h2 : (F.onCover.stretch (Q.metric l)).values.IsSmooth
      ((Q.problem fun _ _ => ()).equation (l, F.forms.along m A)) :=
    ((F.onCover.stretch (Q.metric l)).isSmooth_selfDualCurvature
      ((F.onCover.isConnection_components (Q.metric l)).2 hB).1).add h1
  refine h2.eq_of_dense InstantonKnot.MetricBundle.isSmooth_zero dense_regular fun y hy => ?_
  refine Eq.trans ?_ (congrFun hA.equation_eq_zero (move m y))
  refine congrArg₂ (· + ·) ?_ (h.term_move _ hs.mem hA.isField.1 hB hAB y hy)
  have h3 := QuaternionBundle.equation_move (hs.source_eq ▸ mem_univ y) hy (P.metric l)
    hA.isField.1.1 hAB
  rwa [← show Q.metric l = (P.metric l).cover from h.metric_eq l] at h3

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J}
  [∀ k, CompactSpace (Cover J (N k).Slice)] {ε : κ → ℝ} {W : F.Ends N ε}
  {W' : F.onCover.Ends (fun k => (N k).onCover) ε}

/-- **The involution preserves limits** which come from the quotient. -/
theorem along_mem_withLimits (h : W.IsBelow W') (hN : ∀ k, (N k).term = 0)
    (hA : F.onCover.IsConnection A) {x : ∀ k, (N k).CriticalClass}
    (hx : A ∈ W'.withLimits fun k => SliceDatum.coverClass (hN k) (x k)) :
    F.forms.along m A ∈ W'.withLimits fun k => SliceDatum.coverClass (hN k) (x k) := by
  obtain ⟨A₀, R, hA₀, ⟨u, hu, hn⟩, hc⟩ := hx
  -- a connection on the orbifold which is constant far out
  choose b hb using fun k => Quotient.exists_rep (x k)
  obtain ⟨β, hβ, hβb⟩ := exists_isConnection_eq (Φ := W.toEnd) W.isEndSystem (b := fun k => (b k).1)
    fun k => (b k).2.1
  have hβ' (k : κ) (t : ℝ) (y : (N k).Slice) (ht : 1 < ε k * t) :
      β ((W.endAt k).map (t, y)) = liftForm ((b k).1 y) := hβb k t y ht
  have hB (k : κ) :
      (W'.toEnd k).IsConstantAfter (β ∘ proj) (SliceDatum.coverClass (hN k) (x k)) 1 :=
    ⟨⟨(b k).1 ∘ proj, _⟩, congrArg (SliceDatum.coverClass (hN k)) (hb k), fun t y ht =>
      (congrArg β (h.proj_map k (p := (t, y)) (one_pos.trans ht))).trans (hβ' k t (proj y) ht)⟩
  have hβs := (QuaternionBundle.isConnection_comp_proj_iff.2 hβ).1
  -- far out the connection is near it in some gauge
  obtain ⟨v, K, hv, hK, hvK⟩ := W'.isEndSystem.exists_gaugeTransform_eq (Φ := W'.toEnd) hc hB
  have hτ := W'.isEndSystem.contMDiff.continuous
  obtain ⟨t, ht⟩ := (hK.image hτ).bddAbove
  have htK (y : Cover I M) (hy : t < W'.time y) : y ∉ K := fun hyK =>
    (ht (mem_image_of_mem _ hyK)).not_gt hy
  obtain ⟨C, hC⟩ := hn.exists_norm_le
  set w : Cover I M → ℍ[ℝ] := u * v
  have hw : F.onCover.IsSmooth w := isSmooth_mul hu.1 hv
  have key (y : Cover I M) (hy : t < W'.time y) :
      ‖F.onCover.gaugeTransform w A y - β (proj y)‖ = ‖F.onCover.gaugeTransform u A y - A₀ y‖ := by
    rw [gaugeTransform_mul_apply (hu.1.isDiffAt y) (hv.isDiffAt y) (ne_zero_of_mem_gaugeGroup hu y),
      ← norm_gaugeTransform_sub_gaugeTransform (F := F.onCover) (hvK y (htK y hy)).1,
      (hvK y (htK y hy)).2]
    rfl
  -- so is the moved connection in the moved gauge
  have htm (y : Cover I M) : W'.time (move m y) = W'.time y := by
    rw [← h.time_proj, hs.proj_move, h.time_proj]
  have hwm : F.onCover.IsSmooth (F.along m w) := InstantonKnot.MetricBundle.isSmooth_iff.2 fun y =>
    F.isSmoothAt_along (hw.isSmoothAt _) (hs.source_eq ▸ mem_univ y)
  have hwm1 (y : Cover I M) (hy : t < W'.time y) : ‖F.along m w y‖ = 1 := by
    rw [QuaternionBundle.norm_along]
    show ‖u (move m y) * v (move m y)‖ = 1
    rw [norm_mul, hu.2, (hvK _ (htK _ ((htm y).symm ▸ hy))).1, one_mul]
  have hAm := hs.isConnection_along hA
  have hm (y : Cover I M) (hy : t < W'.time y) (hr : y ∈ regular) :
      ‖F.onCover.gaugeTransform (F.along m w) (F.forms.along m A) y - β (proj y)‖ =
        ‖F.onCover.gaugeTransform u A (move m y) - A₀ (move m y)‖ := by
    rw [QuaternionBundle.gaugeTransform_along_eq (hs.isMatched hr) (hw.isDiffAt _)
      (F.forms.along_eq (hs.isMatched hr)), ← hs.proj_move y, key _ ((htm y).symm ▸ hy)]
  refine InstantonKnot.mem_withLimits_of_far (Φ := W'.toEnd) (B := β ∘ proj) (R := 1) (t := t)
    (C := C) (w := F.along m w) W'.isEndSystem hAm hB
    (fun y hy => ⟨⟨hwm.isSmoothAt y, hwm1 y hy⟩, ?_⟩) ?_
  · have : (𝓝[(regular : Set (Cover I M))] y).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (dense_regular y)
    have ho : ∀ᶠ z in 𝓝 y, t < W'.time z := (isOpen_lt continuous_const hτ).mem_nhds hy
    have h1 := (hAm.isSmoothAt_gaugeTransform (x := y) (u := F.along m w)
      (ho.mono fun z hz => ⟨hwm.isSmoothAt z, hwm1 z hz⟩)).1
    have h2 := InstantonKnot.MetricBundle.continuousAt_norm_sub h1 (hβs.isSmoothAt y)
    refine le_of_tendsto (h2.mono_left (nhdsWithin_le_nhds (s := regular))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ho] with z hz hz'
    exact (hm z hz' hz).trans_le (hC _)
  · have hr : ∀ᵐ y ∂T.cover.volume, y ∈ (regular : Set (Cover I M)) :=
      (measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular).mono fun y hy => not_not.1 hy
    refine ((hn.memLp_two.comp_measurePreserving hs.measurePreserving).restrict _).of_le
      ((stronglyMeasurable_gaugeTransform hwm hAm.1.stronglyMeasurable).sub
        hβs.stronglyMeasurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hr,
      ae_restrict_mem (isOpen_lt continuous_const hτ).measurableSet] with y hy hy'
    exact (hm y hy' hy).le

end OrbifoldSpace.IsInvolution

end Orbifold

end FurtherProofs
