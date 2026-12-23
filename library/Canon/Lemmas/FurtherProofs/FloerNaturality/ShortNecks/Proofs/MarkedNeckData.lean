/-
Data of a model with the complex structure of another torus.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.PulledMetric
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NeckData
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TorusMarking
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelMultiDiagram

/-!
# Data of a marked model

The surface of a model is marked by a diffeomorphism of the torus that carries the coordinate
circles to two other circles.  Then the stabilised diagram, read on the marked surface, is a pair of
families of a model of a multi-diagram.  Its data, carried back, are data of a short neck when their
metric is the uniform one.

## Main results

* `FurtherProofs.FloerNaturality.exists_markedNeckData`: data of the multi-diagram are data of the
  marked model.
* `FurtherProofs.FloerNaturality.exists_markedNeckMetric`: the metric.
-/

open Set Metric Filter Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open NeckTriangles

section Data

variable {n : ℕ} {D : MultiDiagram n} {i j : Fin n} {hij : i ≠ j} (N : NeckPlace (D.pair i j hij))
  {c : BoundaryCoordinates D.Surface 1} {l : ℝ} (hs : IsShrunkCoordinate c N.coord l)
  {δ : Fin n → Circle → AngleTorus} {hδ : IsTorusSystem δ} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)}
  {φ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
  (hφ : ∀ y ∈ (torusCoordinates.coord 0).source, φ y = y)

include hdis in
/-- The marking carries the circles of the model to those of the multi-diagram. -/
theorem range_markedDiagram_torusMarking {γ : Circle → AngleTorus}
    (hγ : ∀ t, γ t ∉ (torusCoordinates.coord 0).source) (k : Fin n)
    (h : φ '' range γ = range (δ k)) (m : Fin (D.d + 1)) :
    range (extendTorusDiffeomorph hφ hc ∘
      (Fin.snoc (fun m => oldMap c ∘ D.curve k m) (newMap c ∘ γ) :
        Fin (D.d + 1) → Circle → ModelSurface c) m) =
      range ((modelMultiDiagram D c hc hdis hδ).curve k m) := by
  refine Fin.lastCases ?_ (fun m => ?_) m
  · simp only [modelMultiDiagram, Fin.snoc_last]
    rw [range_comp (newMap c), ← h, ← range_comp, ← range_comp]
    refine congrArg range (funext fun t => extendTorusDiffeomorph_newMap hφ hc ?_)
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates (hγ t)
  · simp only [modelMultiDiagram, Fin.snoc_castSucc]
    refine congrArg range (funext fun t => extendTorusDiffeomorph_oldMap hφ hc ?_)
    rw [oldMap_source]
    exact notMem_small_disc c ((curve_notMem_coord_source hdis).1 k m t)

/-- **Data of a marked model.**  The data of the multi-diagram, with any invariant metric, are data
of the model on the marked surface. -/
theorem exists_markedNeckData (Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis hδ))
    (hφl : φ '' range torusLower = range (δ i)) (hφu : φ '' range torusUpper = range (δ j))
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p} (hg : IsInvariantI g) :
    ∃ A : AnalyticData (markedDiagram (N.model hs) (torusMarking hs.target hφ)),
      A.nearDiagonal = Δ'.nearDiagonal ∧ A.metric = g := by
  set A₀ := Δ'.pairData i j hij
  set M := markedDiagram (N.model hs) (torusMarking hs.target hφ)
  have hl : (range ∘ M.lower) = range ∘ ((modelMultiDiagram D c hc hdis hδ).pair i j hij).lower :=
    funext fun m => range_markedDiagram_torusMarking (hδ := hδ) (hc := hc) (hdis := hdis) hφ
      (fun t => (mk_notMem_torusCoord_source t).1) i hφl m
  have hu : (range ∘ M.upper) = range ∘ ((modelMultiDiagram D c hc hdis hδ).pair i j hij).upper :=
    funext fun m => range_markedDiagram_torusMarking (hδ := hδ) (hc := hc) (hdis := hdis) hφ
      (fun t => (mk_notMem_torusCoord_source t).2) j hφu m
  have hw : M.w = ((modelMultiDiagram D c hc hdis hδ).pair i j hij).w :=
    funext fun m => extendTorusDiffeomorph_oldMap hφ hs.target (by
      rw [oldMap_source]
      exact notMem_small_disc c ((curve_notMem_coord_source hdis).2 m))
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := A₀.isData
  exact ⟨{
    marked := A₀.marked
    nearDiagonal := A₀.nearDiagonal
    metric := g
    isData := by
      rw [hl, hu]
      exact ⟨h1, h2, h3, h4, h5, h6, hg⟩
    meetsEveryRegion := by
      rw [hl, hu]
      exact A₀.meetsEveryRegion
    disjoint_closure := by
      rw [hl, hu]
      exact A₀.disjoint_closure
    w_mem := fun m => by
      rw [hw]
      exact A₀.w_mem m }, rfl, rfl⟩

end Data

/-- The determinant of the derivative of an orientation preserving diffeomorphism of the torus is
bounded below. -/
theorem exists_le_det_mfderiv {φ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
    (h : ∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ y : ℂ →L[ℝ] ℂ).det) :
    ∃ m > 0, ∀ y, m ≤ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ y : ℂ →L[ℝ] ℂ).det := by
  set f : ℂ → AngleTorus := φ ∘ centredProj with hf
  have hdet : ∀ z, areaJacobian AngleTorus.flatMetric f z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (centredProj z) : ℂ →L[ℝ] ℂ).det := fun z => by
    have h1 : derivAt f z = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (centredProj z) : ℂ →L[ℝ] ℂ) :=
      ((φ.mdifferentiable (by simp) _).hasMFDerivAt.comp z (hasMFDerivAt_centredProj z)).mfderiv
    rw [areaJacobian_eq_inner_mul_det AngleTorus.flatMetric_mul_I, h1]
    have h2 : metricAt AngleTorus.flatMetric (f z) 1 1 = 1 :=
      (AngleTorus.flatMetric_inner _ _ _).trans (by simp)
    rw [h2, one_mul]
    rfl
  have hc : ContinuousOn (areaJacobian AngleTorus.flatMetric f) (closedBall 0 7) :=
    (continuousOn_areaJacobian AngleTorus.flatMetric_mul_I isOpen_univ
      (φ.contMDiff.comp contMDiff_centredProj).contMDiffOn).mono (subset_univ _)
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall (0 : ℂ) 7).exists_isMinOn
    (nonempty_closedBall.2 (by norm_num)) hc
  refine ⟨_, (hdet z₀).symm ▸ h _, fun y => ?_⟩
  have hy : ‖centredLift y‖ ≤ 7 := by
    have h1 : |(centredLift y).re| ≤ Real.pi := by
      rw [centredLift, AngleTorus.chart_apply]
      simpa [AngleTorus.angleChart_apply] using Complex.abs_arg_le_pi _
    have h2 : |(centredLift y).im| ≤ Real.pi := by
      rw [centredLift, AngleTorus.chart_apply]
      simpa [AngleTorus.angleChart_apply] using Complex.abs_arg_le_pi _
    linarith [Complex.norm_le_abs_re_add_abs_im (centredLift y), Real.pi_lt_d2]
  have := hz₀ (mem_closedBall_zero_iff.2 hy)
  rwa [mem_ofPred_eq, hdet (centredLift y), centredProj_centredLift] at this

variable {D : PointedDiagram}

/-- The marking of a model by a diffeomorphism of the torus, in the coordinate of the torus. -/
theorem extendTorusDiffeomorph_innerChart {c c₀ : BoundaryCoordinates D.Surface 1} {l : ℝ}
    (hs : IsShrunkCoordinate c c₀ l) {φ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
    (hφ : ∀ y ∈ (torusCoordinates.coord 0).source, φ y = y)
    {e : OpenPartialHomeomorph AngleTorus (ModelSurface c)}
    (hes : e.source = {y | l / 4 < ‖centredLift y‖}) (het : e.target = innerSide c c₀ 1)
    (hen : EqOn e (newMap c) (newMap c).source) (hl : 8 * l ≤ 1) {y : AngleTorus}
    (hy : y ∈ e.source) :
    φ y ∈ e.source ∧ extendTorusDiffeomorph hφ hs.target (e y) = e (φ y) := by
  have hns : ∀ z, z ∈ (newMap c).source ↔ 1 / 4 < 4 * ‖centredLift z‖ := fun z => by
    rw [newMap_source c hs.target, mem_compl_iff, mem_torusDisc_iff (by norm_num), not_le]
  have hsub : (newMap c).source ⊆ e.source := fun z hz => by
    have := (hns z).1 hz
    rw [hes]
    show l / 4 < _
    linarith
  by_cases hn : y ∈ (newMap c).source
  · have hφy : φ y ∈ (newMap c).source :=
      FloerTheory.AbsoluteGrading.mapsTo_newMap_source hs.target φ.injective hφ hn
    exact ⟨hsub hφy, by rw [hen hn, hen hφy, extendTorusDiffeomorph_newMap hφ hs.target hn]⟩
  · rw [hφ y ((mem_torusCoordinates_source y).2 (by rw [hns] at hn; linarith))]
    refine ⟨hy, ?_⟩
    rcases (het ▸ e.map_source hy : e y ∈ innerSide c c₀ 1) with h | ⟨x, hx, hxy⟩
    · have hz := (newMap c).map_target h
      refine absurd hz ?_
      rwa [e.injOn (hsub hz) hy ((hen hz).trans ((newMap c).right_inv h))]
    · rw [← hxy, extendTorusDiffeomorph_oldMap hφ hs.target hx.1]

/-- **The metric of a marked neck.**  There are invariant metrics with uniform constants on the
surfaces of the models, the old one outside the neck and flat on the torus, so that data with these
metrics on the marked surfaces come from data of short necks. -/
theorem exists_markedNeckMetric (N : NeckPlace D) (A : AnalyticData D)
    {φ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
    (hφ : ∀ y ∈ (torusCoordinates.coord 0).source, φ y = y) :
    ∃ K : ℝ≥0, ∀ (l : ℝ) (c : BoundaryCoordinates D.Surface 1)
      (hs : IsShrunkCoordinate c N.coord l), 64 * l ≤ 1 →
      ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
          fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p,
        IsInvariantI g ∧
        (∀ x ∈ (oldMap c).source, oldMap c x ∉ innerSide c N.coord (2 * √l) → ∀ v w : ℂ,
          g.inner (oldMap c x) (Stab.planeDeriv (oldMap c) x v)
            (Stab.planeDeriv (oldMap c) x w) = A.metric.inner x v w) ∧
        (∀ y ∈ (newMap c).source, ∀ v w : ℂ,
          g.inner (newMap c y) (Stab.planeDeriv (newMap c) y v)
            (Stab.planeDeriv (newMap c) y w) = AngleTorus.flatMetric.inner y v w) ∧
        ∀ A' : AnalyticData (markedDiagram (N.model hs) (torusMarking hs.target hφ)),
          A'.metric = g → IsNeckData N hs A K (pulledData _ A') := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨m, hm, hdet⟩ := exists_le_det_mfderiv (det_mfderiv_pos_of_fixed hφ)
  obtain ⟨K, hK⟩ := exists_neckMetric N.target A.isInvariantI_metric (gT := AngleTorus.flatMetric)
    AngleTorus.flatMetric_mul_I (κ := 1) fun y v => by
      rw [NNReal.coe_one, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      exact (AngleTorus.flatForm_apply v v).ge
  lift m to ℝ≥0 using hm.le
  refine ⟨K + K / m, fun l c hs hl => ?_⟩
  obtain ⟨e, hes, het, he, he', hen, hed⟩ := hs.exists_innerChart (by linarith [hs.pos])
  obtain ⟨g, hg, hold, hnew, hle, harea⟩ := hK l c hs hl e hes het he he' hed
  have hsub : (newMap c).source ⊆ e.source := fun y hy => by
    rw [newMap_source c hs.target, mem_compl_iff, mem_torusDisc_iff (by norm_num)] at hy
    rw [hes]
    show l / 4 < _
    linarith
  have hmd : ∀ y ∈ e.source, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e y := fun y hy =>
    (he.mdifferentiableOn (by simp)).mdifferentiableAt (e.open_source.mem_nhds hy)
  refine ⟨g, hg, hold, fun y hy v w => ?_, ?_⟩
  · have hev : e =ᶠ[𝓝 y] newMap c := hen.eventuallyEq_of_mem ((newMap c).open_source.mem_nhds hy)
    have h1 := hnew y (hsub hy) (hen hy ▸ Or.inl ((newMap c).map_source hy)) v w
    have h2 : ∀ p : ModelSurface c, p = newMap c y → ∀ L : ℂ →L[ℝ] ℂ,
        L = Stab.planeDeriv (newMap c) y → metricAt g (newMap c y) (Stab.planeDeriv (newMap c) y v)
          (Stab.planeDeriv (newMap c) y w) = metricAt g p (L v) (L w) := by
      rintro _ rfl _ rfl
      rfl
    exact (h2 _ (hen hy) _ hev.mfderiv_eq).trans h1
  rintro A' rfl
  refine ⟨hasAreaBound_pulledData _ _ (harea.mono le_self_add), fun x hx hxo v w => ?_,
    fun f hfs hfn hfd y hy v => ?_⟩
  · have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (oldMap c) x :=
      ((contMDiffOn_oldMap c).1.mdifferentiableOn (by simp)).mdifferentiableAt
        ((oldMap c).open_source.mem_nhds hx)
    have h2 := inner_pulledData_of_eventuallyEq (D := N.model hs) (torusMarking hs.target hφ) A'
      (φ := id) (e := oldMap c) (e' := oldMap c) h1 h1 mdifferentiableAt_id
      (eventually_of_mem ((oldMap c).open_source.mem_nhds hx) fun z hz =>
        extendTorusDiffeomorph_oldMap hφ hs.target hz) v w
    refine h2.trans (Eq.trans ?_ (hold x hx hxo v w))
    rw [mfderiv_id]
    exact (congrArg (· * _) LinearMap.det_id).trans (one_mul _)
  · have heq : EqOn f e {y | l / 4 < ‖centredLift y‖} := eqOn_innerChart hs hfn hen hfd hed
    have hev : f =ᶠ[𝓝 y] e := heq.eventuallyEq_of_mem (hfs ▸ f.open_source.mem_nhds hy)
    have hy' : y ∈ e.source := hes ▸ hfs ▸ hy
    have hφy := (extendTorusDiffeomorph_innerChart hs hφ hes het hen (by linarith) hy').1
    have h1 := inner_pulledData_of_eventuallyEq (D := N.model hs) (torusMarking hs.target hφ) A'
      (φ := φ) (e := f) (e' := e) ((hmd y hy').congr_of_eventuallyEq hev) (hmd _ hφy)
      (φ.mdifferentiable (by simp) y) (by
        filter_upwards [hev, e.open_source.mem_nhds hy'] with z hz hze
        show extendTorusDiffeomorph hφ hs.target (f z) = _
        rw [hz]
        exact (extendTorusDiffeomorph_innerChart hs hφ hes het hen (by linarith) hze).2) v v
    refine le_trans ?_ (congrArg (((K + K / m : ℝ≥0) : ℝ) * ·) h1).ge
    have h2 := hle (φ y) hφy v
    set G := A'.metric.inner (e (φ y)) (Stab.planeDeriv e (φ y) v) (Stab.planeDeriv e (φ y) v)
    have hG : 0 ≤ G := (mul_nonneg (inner_one_pos _).le (Complex.normSq_nonneg _)).trans_eq
      (inner_self_eq hg _ _).symm
    have h3 : (m : ℝ) * G ≤ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ y : ℂ →L[ℝ] ℂ).det * G :=
      mul_le_mul_of_nonneg_right (hdet y) hG
    calc ‖v‖ ^ 2 ≤ K * G := h2
      _ = K / m * (m * G) := by field_simp
      _ ≤ ((K + K / m : ℝ≥0) : ℝ) * (m * G) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        push_cast
        exact le_add_of_nonneg_left K.2
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

end FurtherProofs.FloerNaturality

end
