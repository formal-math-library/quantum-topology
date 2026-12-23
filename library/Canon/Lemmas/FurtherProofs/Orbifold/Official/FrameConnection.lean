/-
The connection of a bundle over the orbifold of a bifold in smooth frames of the charts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormAlong
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ChartFrames

/-!
# Connections in smooth frames of charts

The connection of a bundle over the orbifold of a bifold is read in the gauges along changes of
charts to the manifold over the bifold.  At the free points the potentials in two gauges or frames
differ by the law of connections.  So in a smooth frame of a chart the connection is a one-form,
which is smooth also at the singular points, and these forms are a connection of the bifold bundle
of such frames.

## Main definitions

* `FurtherProofs.Orbifold.Official.IsPotentialChange h y a a'`: the law of connections.
* `FurtherProofs.Orbifold.Official.IsGaugeAt F i y G a`: potentials in gauges.
* `FurtherProofs.Orbifold.Official.IsFramePotential F i V y b`: potentials in frames.

## Main results

* `FurtherProofs.Orbifold.Official.IsGaugeAt.isPotentialChange`: changes of gauges.
* `FurtherProofs.Orbifold.Official.IsChartFrame.exists_form`: the one-form in a smooth frame.
* `FurtherProofs.Orbifold.Official.exists_isConnection_of_isChartFrame`: the connection.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel GaugeAnalysis
open GaugeAnalysis.BifoldConnection (contDiff_star dense_setOf_isFree)
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame
open FurtherProofs.InstantonKnot.Official (imTurn imTurn_trans isRotation_imTurn)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Change

variable {n : ℕ} {h h' : Coord n → End3} {y : Coord n} {a a' a'' : Coord n →L[ℝ] End3}

/-- The potentials `a` and `a'` of a connection at the point `y` belong to two frames, the second
one being `h` times the first one. -/
structure IsPotentialChange (h : Coord n → End3) (y : Coord n) (a a' : Coord n →L[ℝ] End3) :
    Prop where
  differentiableAt : DifferentiableAt ℝ h y
  mul_eq (v : Coord n) : a' v * h y = h y * a v - fderiv ℝ h y v

namespace IsPotentialChange

theorem congr (H : IsPotentialChange h y a a') (hh : h' =ᶠ[𝓝 y] h) :
    IsPotentialChange h' y a a' where
  differentiableAt := H.differentiableAt.congr_of_eventuallyEq hh
  mul_eq v := by rw [hh.fderiv_eq, hh.eq_of_nhds, H.mul_eq]

theorem trans (H : IsPotentialChange h y a a') (H' : IsPotentialChange h' y a' a'') :
    IsPotentialChange (h' * h) y a a'' where
  differentiableAt := H'.differentiableAt.mul H.differentiableAt
  mul_eq v := by
    rw [(H'.differentiableAt.hasFDerivAt.mul' H.differentiableAt.hasFDerivAt).fderiv]
    show a'' v * (h' y * h y) = h' y * h y * a v - (h' y * fderiv ℝ h y v + fderiv ℝ h' y v * h y)
    rw [← mul_assoc, H'.mul_eq, sub_mul, mul_assoc, H.mul_eq, mul_sub, mul_assoc]
    abel

/-- Along a map. -/
theorem comp {ψ : Coord n → Coord n} (H : IsPotentialChange h (ψ y) a a')
    (hψ : DifferentiableAt ℝ ψ y) :
    IsPotentialChange (h ∘ ψ) y (a ∘L fderiv ℝ ψ y) (a' ∘L fderiv ℝ ψ y) where
  differentiableAt := H.differentiableAt.comp y hψ
  mul_eq v := by
    rw [fderiv_comp y H.differentiableAt hψ]
    exact H.mul_eq _

variable (H : IsPotentialChange h y a a') (hh : ∀ᶠ z in 𝓝 y, IsRotation (h z))
include H hh

theorem symm : IsPotentialChange (fun z => star (h z)) y a' a := by
  have h1 := hh.self_of_nhds
  have hd : DifferentiableAt ℝ (fun z => star (h z)) y :=
    (contDiff_star.contDiffAt.differentiableAt (by simp)).comp y H.differentiableAt
  refine ⟨hd, fun v => ?_⟩
  have h2 : (fun z => star (h z) * h z) =ᶠ[𝓝 y] fun _ => 1 := hh.mono fun z hz => hz.1
  have h3 : star (h y) * fderiv ℝ h y v + fderiv ℝ (fun z => star (h z)) y v * h y = 0 := by
    have := congrArg (fun L : Coord n →L[ℝ] End3 => L v)
      ((hd.hasFDerivAt.mul' H.differentiableAt.hasFDerivAt).fderiv.symm.trans h2.fderiv_eq)
    simpa using this
  have h4 : a v * star (h y) * h y =
      (star (h y) * a' v - fderiv ℝ (fun z => star (h z)) y v) * h y := by
    rw [sub_mul, mul_assoc, h1.1, mul_one, mul_assoc, H.mul_eq, mul_sub, ← mul_assoc, h1.1, one_mul,
      sub_sub, h3, sub_zero]
  have h5 := congrArg (· * star (h y)) h4
  simpa only [mul_assoc, mul_star_of_isRotation h1, mul_one] using h5

/-- Both potentials have values in the skew matrices. -/
theorem star_eq {v : Coord n} (ha : star (a v) = -a v) : star (a' v) = -a' v := by
  have h1 := congrArg (starL' ℝ : End3 ≃L[ℝ] End3) (H.mul_eq v)
  have h2 : fderiv ℝ (fun z => star (h z)) y v = star (fderiv ℝ h y v) :=
    congrArg (fun L : Coord n →L[ℝ] End3 => L v)
      ((starL' ℝ : End3 ≃L[ℝ] End3).comp_fderiv (f := h))
  rw [map_sub] at h1
  change star (a' v * h y) = star (h y * a v) - star (fderiv ℝ h y v) at h1
  rw [star_mul, star_mul, ha, ← h2, neg_mul_end3, (H.symm hh).mul_eq v, neg_sub,
    sub_sub_cancel_left, ← mul_neg_end3] at h1
  have h3 := congrArg (h y * ·) h1
  simpa only [← mul_assoc, mul_star_of_isRotation hh.self_of_nhds, one_mul] using h3

end IsPotentialChange

/-- The potential in the frame which is turned by `h`. -/
private def turnedForm (h : Coord n → End3) (a : Coord n → Coord n →L[ℝ] End3) (y : Coord n) :
    Coord n →L[ℝ] End3 :=
  (ContinuousLinearMap.compL ℝ _ _ _).flip (star (h y)) ∘L
    (ContinuousLinearMap.compL ℝ _ _ _ (h y) ∘L a y - fderiv ℝ h y)

private theorem isPotentialChange_turnedForm (a : Coord n → Coord n →L[ℝ] End3)
    (hh : DifferentiableAt ℝ h y) (hr : IsRotation (h y)) :
    IsPotentialChange h y (a y) (turnedForm h a y) where
  differentiableAt := hh
  mul_eq v := by
    show (h y * a y v - fderiv ℝ h y v) * star (h y) * h y = _
    rw [mul_assoc, hr.1, mul_one]

private theorem contDiffOn_turnedForm {a : Coord n → Coord n →L[ℝ] End3} {O : Set (Coord n)}
    (hO : IsOpen O) (hh : ContDiffOn ℝ ∞ h O) (ha : ContDiffOn ℝ ∞ a O) :
    ContDiffOn ℝ ∞ (turnedForm h a) O :=
  contDiffOn_clm_apply.2 fun v => ((hh.mul (ha.clm_apply contDiffOn_const)).sub
    ((hh.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const)).mul
      (contDiff_star.comp_contDiffOn hh)

end Change

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
  {T : MetricFrame 𝓘(ℝ, Coord n) (Bifold A) n} (F : QuaternionBundle T)

/-- The form `a` is the connection of the bundle at the point `y` in the gauge `k` along the map
`q` to the manifold over the bifold. -/
def IsPotential (k : T.cover.Index) (q : Coord n → Over A) (y : Coord n)
    (a : Coord n →L[ℝ] End3) : Prop :=
  ∀ (v : Coord n) (c : Fin n → ℝ), mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) q y v =
    ∑ j, c j • T.cover.frame j (q y) → a v = skewOf (∑ j, c j • F.onCover.potential k j (q y))

/-- At the point `y` of the chart `i` the potential `a` of the connection belongs to the gauge `G`,
which is read along a change of charts. -/
def IsGaugeAt (i : A.Index) (y : Coord n) (G : Coord n → End3) (a : Coord n →L[ℝ] End3) : Prop :=
  ∃ (j : charts A) (U : Set (Coord n)) (ψ : Coord n → Coord n) (k : T.cover.Index),
    A.IsLift i j U ψ ∧ y ∈ U ∧ Over.mk j (ψ y) ∈ T.cover.source k ∧ gaugeAlong F k j ψ = G ∧
      IsPotential F k (fun z => Over.mk j (ψ z)) y a

/-- At the point `y` of the chart `i` the potential `b` of the connection belongs to the frame
`V`. -/
def IsFramePotential (i : A.Index) (V : Coord n → End3) (y : Coord n) (b : Coord n →L[ℝ] End3) :
    Prop :=
  ∀ G a, IsGaugeAt F i y G a → IsPotentialChange (fun z => V z * star (G z)) y a b

variable {F} {k : T.cover.Index} {q : Coord n → Over A}

private theorem exists_isPotential {O : Set (Coord n)} (hO : IsOpen O)
    (hq : ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ q O) (hk : MapsTo q O (T.cover.source k)) :
    ∃ a : Coord n → Coord n →L[ℝ] End3, ContDiffOn ℝ ∞ a O ∧
      ∀ y ∈ O, IsPotential F k q y (a y) := by
  classical
  rcases O.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, contDiffOn_const, fun y hy => hy.elim⟩
  let p (z : Coord n) : T.cover.piece k :=
    if hz : q z ∈ T.cover.source k then ⟨q z, hz⟩ else ⟨q x, hk hx⟩
  have hp {z : Coord n} (hz : z ∈ O) : (p z : Over A) = q z :=
    congrArg Subtype.val (dif_pos (hk hz))
  have he {z : Coord n} (hz : z ∈ O) : (fun y => (p y : Over A)) =ᶠ[𝓝 z] q := by
    filter_upwards [hO.mem_nhds hz] with y hy using hp hy
  have hps {z : Coord n} (hz : z ∈ O) : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ p z :=
    (ContMDiffAt.subtypeVal_comp_iff _ _ _).1
      ((hq.contMDiffAt (hO.mem_nhds hz)).congr_of_eventuallyEq (he hz))
  refine ⟨fun z => skewOf ∘L F.onCover.along p z, contDiffOn_const.clm_comp
    (F.onCover.contDiffOn_along hO fun z hz => (hps hz).contMDiffWithinAt), fun z hz v c hc => ?_⟩
  have h1 : mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) (fun y => (p y : Over A)) z v =
      ∑ j, c j • T.cover.frame j (p z) := by
    refine (congrArg (fun L : Coord n →L[ℝ] Coord n => L v) (he hz).mfderiv_eq).trans (hc.trans ?_)
    rw [hp hz]
  rw [← hp hz]
  exact congrArg skewOf (F.onCover.along_apply ((hps hz).mdifferentiableAt (by simp)) h1)

variable {i : A.Index} {y : Coord n} {G G' : Coord n → End3} {a a' : Coord n →L[ℝ] End3}

namespace IsGaugeAt

theorem isRotation (h : IsGaugeAt F i y G a) (z : Coord n) : IsRotation (G z) := by
  obtain ⟨j, U, ψ, k, -, -, -, rfl, -⟩ := h
  exact isRotation_gaugeAlong F k j ψ z

theorem star_eq (h : IsGaugeAt F i y G a) (v : Coord n) : star (a v) = -a v := by
  obtain ⟨j, U, ψ, k, -, -, -, rfl, ha⟩ := h
  rw [ha v _ (T.cover.sum_coeff_smul _ _).symm, star_skewOf]

/-- **Changes of charts.** -/
theorem comp {j : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n} (hψ : A.IsLift i j U ψ)
    (hy : y ∈ U) (h : IsGaugeAt F j (ψ y) G a) :
    IsGaugeAt F i y (G ∘ ψ) (a ∘L fderiv ℝ ψ y) := by
  obtain ⟨l, V, φ, k, hφ, hyV, hk, rfl, ha⟩ := h
  refine ⟨l, U ∩ ψ ⁻¹' V, φ ∘ ψ, k, isLift_comp hψ hφ, ⟨hy, hyV⟩, hk, rfl, fun v c hc => ?_⟩
  have h1 := mfderiv_comp y ((((Over.contMDiffOn_mk l).comp hφ.2.2.2.1.contMDiffOn
    hφ.2.2.1).contMDiffAt (hφ.1.mem_nhds hyV)).mdifferentiableAt (by simp))
      ((hψ.2.2.2.1.contDiffAt (hψ.1.mem_nhds hy)).differentiableAt (by simp)).mdifferentiableAt
  rw [mfderiv_eq_fderiv] at h1
  exact ha _ c ((congrArg (fun L : Coord n →L[ℝ] Coord n => L v) h1).symm.trans hc)

/-- **Changes of gauges** at a free point. -/
theorem isPotentialChange (h : IsGaugeAt F i y G a) (h' : IsGaugeAt F i y G' a')
    (hf : IsFree (A.axes i) y) : IsPotentialChange (fun z => G' z * star (G z)) y a a' := by
  obtain ⟨j, U, ψ, k, hψ, hyU, hk, rfl, ha⟩ := h
  obtain ⟨j', U', ψ', k', hψ', hyU', hk', rfl, ha'⟩ := h'
  obtain ⟨e, he, hy, -, hea⟩ := exists_isChartOver hψ hyU
  obtain ⟨e', he', hy', -, hea'⟩ := exists_isChartOver hψ' hyU'
  simp only [gaugeAlong, ← hea, ← hea'] at hk hk' ha ha' ⊢
  obtain ⟨φ, hφ, hφe⟩ := he.exists_isMove he'
  have hI := (F.toMetricBundle.isIdentificationOn_of_isMove hφ).isIdentification
  obtain ⟨h1, h2⟩ := hφe hy hy'
  have h3 : e y ∈ (φ.restrOpen regular isOpen_regular).source :=
    ⟨h1, he.mem_regular hy (hψ.2.1 hyU) hf⟩
  have hφe' : φ ∘ e =ᶠ[𝓝 y] e' := by
    filter_upwards [e.open_source.mem_nhds hy, e'.open_source.mem_nhds hy'] with z hz hz'
      using (hφe hz hz').2
  -- the change of gauges
  set t := F.cover.transition F.cover (φ.restrOpen regular isOpen_regular) k' k
  let L : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) →L[ℝ] End3 :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3)) ℍ[ℝ] (EuclideanSpace ℝ (Fin 3))
      vecPartCLM).comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3)) ℍ[ℝ] ℍ[ℝ]).flip imQuaternionCLM)
  have h4 : (fun z => imTurn (F.cover.turn k' (e' z)) * star (imTurn (F.cover.turn k (e z))))
      =ᶠ[𝓝 y] fun z => L (t (e z)) := by
    filter_upwards [hφe'] with z hz
    have h5 : F.cover.turn k' (e' z) = (F.cover.turn k (e z)).trans
        ((F.cover.turn k (e z)).symm.trans (F.cover.turn k' (φ (e z)))) := by
      rw [← hz]
      exact LinearIsometryEquiv.ext fun p => by simp
    rw [h5, imTurn_trans (F.turn_mul k _), mul_assoc,
      mul_star_of_isRotation (isRotation_imTurn (F.turn_mul k _)), mul_one]
    rfl
  have hed : MDifferentiableAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) e y :=
    (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have htd : MDifferentiableAt 𝓘(ℝ, Coord n) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) t (e y) :=
    (hI.contMDiffAt_transition h3 (h2.symm ▸ hk') hk).mdifferentiableAt (by simp)
  have hte : DifferentiableAt ℝ (fun z => t (e z)) y := (htd.comp y hed).differentiableAt
  refine IsPotentialChange.congr ⟨L.differentiableAt.comp y hte, fun v => ?_⟩ h4
  -- the tangent vector has the same coefficients in both frames
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ, mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) e y v =
      ∑ j, c j • T.cover.frame j (e y) := ⟨_, (T.cover.sum_coeff_smul _ _).symm⟩
  have hc' : mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) e' y v = ∑ j, c j • T.cover.frame j (e' y) := by
    have h5 := mfderiv_comp y ((hφ.contMDiffOn.contMDiffAt
      (φ.open_source.mem_nhds h1)).mdifferentiableAt (by simp)) hed
    rw [hφe'.mfderiv_eq] at h5
    refine (congrArg (fun L : Coord n →L[ℝ] Coord n => L v) h5).trans ?_
    refine (congrArg (mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) φ (e y)) hc).trans ?_
    rw [map_sum, ← h2]
    exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans
      (congrArg (c j • ·) (hI.mfderiv_frame j (e y) h3))
  have hD : fderiv ℝ (fun z => t (e z)) y v =
      ∑ j, c j • Manifold.frameDeriv T.cover.frame j t (e y) := by
    have h5 := mfderiv_comp y htd hed
    rw [mfderiv_eq_fderiv] at h5
    refine (congrArg (fun L : Coord n →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L v) h5).trans ?_
    refine (congrArg (mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) t (e y)) hc).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have hl (Q : Fin n → ℍ[ℝ]) (p : ℍ[ℝ]) : ⁅∑ j, c j • Q j, p⁆ = ∑ j, c j • ⁅Q j, p⁆ := by
    simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      smul_sub, Finset.sum_sub_distrib]
  have h5 (p : ℍ[ℝ]) : ⁅∑ j, c j • F.onCover.potential k' j (e' y), t (e y) p⁆ =
      t (e y) ⁅∑ j, c j • F.onCover.potential k j (e y), p⁆ -
        fderiv ℝ (fun z => t (e z)) y v p := by
    rw [hD, eq_sub_iff_add_eq', hl, hl, map_sum, sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_apply, ← smul_add, ← F.onCover.form_apply, ← F.onCover.form_apply, ← h2]
    exact congrArg (c j • ·) (hI.transition_form j p h3 (h2.symm ▸ hk') hk).symm
  rw [ha v c hc, ha' v c hc', (L.hasFDerivAt.comp y hte.hasFDerivAt).fderiv]
  refine ContinuousLinearMap.ext fun w => ?_
  have h6 : (t (e y) (imQuaternion w)).re = 0 := by
    refine (F.onCover.re_turn k' (φ (e y)) _).trans ?_
    rw [← F.onCover.re_turn k (e y)]
    exact (congrArg QuaternionAlgebra.re ((F.cover.turn k (e y)).apply_symm_apply _)).trans
      (im_re w)
  show vecPartCLM ⁅∑ j, c j • F.onCover.potential k' j (e' y),
      imQuaternion (vecPart (t (e y) (imQuaternion w)))⁆ =
    vecPartCLM (t (e y) (imQuaternion (skewOf _ w))) - vecPartCLM _
  rw [imQuaternion_vecPart h6, imQuaternion_skewOf, h5, map_sub]
  rfl

end IsGaugeAt

/-- Near each point of a chart there is a gauge with a smooth potential. -/
theorem exists_isGaugeAt (F : QuaternionBundle T) {x : Coord n} (hx : x ∈ A.domain i) :
    ∃ (O : Set (Coord n)) (G : Coord n → End3) (a : Coord n → Coord n →L[ℝ] End3), IsOpen O ∧
      x ∈ O ∧ O ⊆ A.domain i ∧ ContDiffOn ℝ ∞ a O ∧ ∀ y ∈ O, IsGaugeAt F i y G (a y) := by
  obtain ⟨e, he, hxe, -, hl, hea⟩ := exists_chosenChart hx
  obtain ⟨k, hk⟩ : ∃ k, e x ∈ T.cover.source k := ⟨_, T.cover.mem_source_index _⟩
  have hO := e.isOpen_inter_preimage (T.cover.isOpen_source k)
  obtain ⟨a, ha, ha'⟩ := exists_isPotential (F := F) hO (he.contMDiffOn.mono inter_subset_left)
    fun y hy => hy.2
  exact ⟨_, gaugeAlong F k (chosen i x).index (toChosen i x), a, hO, ⟨hxe, hk⟩,
    inter_subset_left.trans hl.2.1, ha,
    fun y hy => ⟨_, _, _, k, hl, hy.1, hea y ▸ hy.2, rfl, funext hea ▸ ha' y hy⟩⟩

variable {V : Coord n → End3}

/-- The potential in a frame is unique. -/
theorem IsFramePotential.eq {b b' : Coord n →L[ℝ] End3} (hV : ∀ z, IsRotation (V z))
    (hy : y ∈ A.domain i) (h : IsFramePotential F i V y b) (h' : IsFramePotential F i V y b') :
    b = b' := by
  obtain ⟨O, G, a, -, hyO, -, -, hG⟩ := exists_isGaugeAt F hy
  have h1 := isRotation_mul (hV y) (isRotation_star ((hG y hyO).isRotation y))
  refine ContinuousLinearMap.ext fun v => ?_
  have h2 := congrArg (· * star (V y * star (G y)))
    (((h _ _ (hG y hyO)).mul_eq v).trans ((h' _ _ (hG y hyO)).mul_eq v).symm)
  simpa only [mul_assoc, mul_star_of_isRotation h1, mul_one] using h2

namespace IsChartFrame

variable (hV : IsChartFrame F i V)
include hV

private theorem exists_isFramePotential {x : Coord n} (hx : x ∈ A.domain i) :
    ∃ (O : Set (Coord n)) (b : Coord n → Coord n →L[ℝ] End3), IsOpen O ∧ x ∈ O ∧ O ⊆ A.domain i ∧
      ContDiffOn ℝ ∞ b O ∧ (∀ y ∈ O, ∀ v, star (b y v) = -b y v) ∧
        ∀ y ∈ O, IsFree (A.axes i) y → IsFramePotential F i V y (b y) := by
  obtain ⟨O, G, a, hO, hxO, hOd, ha, hG⟩ := exists_isGaugeAt F hx
  obtain ⟨c, hc, hc', he⟩ := exists_smoothFactor (hG x hxO).isRotation hV.isRotation
    (dense_setOf_isFree (A.axes i)) hO fun y hy => by
      obtain ⟨j, U, ψ, k, hψ, hyU, hk, rfl, -⟩ := hG y hy
      exact hV.isSmoothChange hψ hyU hk
  have h1 {y} (hy : y ∈ O) : IsPotentialChange c y (a y) (turnedForm c a y) :=
    isPotentialChange_turnedForm a ((hc.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp))
      (hc' y)
  refine ⟨O, turnedForm c a, hO, hxO, hOd, contDiffOn_turnedForm hO hc ha, fun y hy v =>
    (h1 hy).star_eq (.of_forall hc') ((hG y hy).star_eq v), fun y hy hf G' a' h => ?_⟩
  refine ((h.isPotentialChange (hG y hy) hf).trans (h1 hy)).congr ?_
  filter_upwards [hO.mem_nhds hy, (isOpen_setOf_isFree (A.axes i)).mem_nhds hf] with z hz hzf
  rw [Pi.mul_apply, ← mul_assoc, he z ⟨hz, hzf⟩]

/-- **The connection in a smooth frame** of a chart is a smooth one-form, also at the singular
points. -/
theorem exists_form : ∃ b : Coord n → Coord n →L[ℝ] End3, ContDiffOn ℝ ∞ b (A.domain i) ∧
    (∀ x ∉ A.domain i, b x = 0) ∧ (∀ x v, star (b x v) = -b x v) ∧
      ∀ x ∈ A.domain i, IsFree (A.axes i) x → IsFramePotential F i V x (b x) := by
  classical
  choose! O b hO hxO hOd hb hs hf using fun x hx => hV.exists_isFramePotential (x := x) hx
  have h1 {x y} (hx : x ∈ A.domain i) (hy : y ∈ O x) : b y y = b x y := by
    have hyd := hOd x hx hy
    exact eqOn_of_isFree (T := A.axes i) ((hO y hyd).inter (hO x hx))
      ((hb y hyd).continuousOn.mono inter_subset_left)
      ((hb x hx).continuousOn.mono inter_subset_right) (fun z hz hzf => (hf y hyd z hz.1 hzf).eq
        hV.isRotation (hOd x hx hz.2) (hf x hx z hz.2 hzf)) ⟨hxO y hyd, hy⟩
  refine ⟨fun x => if x ∈ A.domain i then b x x else 0, fun x hx => ?_, fun x hx => if_neg hx,
    fun x v => ?_, fun x hx hxf => ?_⟩
  · refine (((hb x hx).contDiffAt ((hO x hx).mem_nhds (hxO x hx))).congr_of_eventuallyEq
      ?_).contDiffWithinAt
    filter_upwards [(hO x hx).mem_nhds (hxO x hx)] with y hy
    rw [if_pos (hOd x hx hy), h1 hx hy]
  · beta_reduce
    split_ifs with hx
    exacts [hs x hx x (hxO x hx) v, (star_zero End3).trans neg_zero.symm]
  · beta_reduce
    rw [if_pos hx]
    exact hf x hx x (hxO x hx) hxf

end IsChartFrame

/-- **The connection** in smooth frames of all charts. -/
theorem exists_isConnection_of_isChartFrame {W : FrameZeroForm A}
    (hW : ∀ i, IsChartFrame F i (W i)) {P : BifoldBundle A}
    (hP : P.transition = fun i j x y => W j y * star (W i x)) : ∃ B, P.IsConnection B := by
  choose b hb hb0 hs hf using fun i => (hW i).exists_form
  refine ⟨fun i x μ => b i x (EuclideanSpace.single μ 1),
    fun i μ => (hb i).clm_apply contDiffOn_const, fun i x hx => funext fun μ =>
      congrArg (fun L : Coord n →L[ℝ] End3 => L _) (hb0 i x hx), fun i x μ => hs i x _,
    fun i j U ψ hψ r hr hrf μ => ?_⟩
  have hd := hψ.2.2.1 hr
  obtain ⟨O, G, a, -, hrO, -, -, hG⟩ := exists_isGaugeAt F hd
  have hG := hG _ hrO
  have h1 := (hf j _ hd ((isFree_iff_of_isLift hψ hr).2 hrf) _ _ hG).comp
    ((hψ.2.2.2.1.contDiffAt (hψ.1.mem_nhds hr)).differentiableAt (by simp))
  have h2 := ((hf i r (hψ.2.1 hr) hrf _ _ (hG.comp hψ hr)).symm (.of_forall fun z =>
    isRotation_mul ((hW i).isRotation z) (isRotation_star (hG.isRotation _)))).trans h1
  have h3 : ((fun z => W j z * star (G z)) ∘ ψ) * (fun z => star (W i z * star ((G ∘ ψ) z))) =
      fun t => P.transition i j t (ψ t) := by
    funext t
    simp only [hP, Pi.mul_apply, Function.comp_apply, star_mul, star_star]
    rw [mul_assoc, ← mul_assoc (star (G (ψ t))), (hG.isRotation (ψ t)).1, one_mul]
  rw [h3] at h2
  refine Eq.trans (congrArg (· * _) ?_) (h2.mul_eq (EuclideanSpace.single μ 1))
  show _ = b j (ψ r) (fderiv ℝ ψ r (EuclideanSpace.single μ 1))
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (fderiv ℝ ψ r _), map_sum]
  exact Finset.sum_congr rfl fun ν _ => by rw [map_smul, EuclideanSpace.basisFun_apply]; rfl

end FurtherProofs.Orbifold.Official
