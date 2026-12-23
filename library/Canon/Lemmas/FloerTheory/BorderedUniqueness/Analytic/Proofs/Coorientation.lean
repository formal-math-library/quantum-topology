/-
Coorientation of a collared surface from one local sign.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.Orientation.BoundaryFixed
import Canon.Lemmas.Topology.OrientationPreservingProd
import Canon.Lemmas.Topology.PlanarLocalDegree

/-!
# Coorientation from a sign

A collar of the punctured surface of a diagram, a local diffeomorphism at the surface, is read in
the charts of the surface times the line.  Its local sign there is the same at all charts, as
changes of charts are holomorphic and the punctured surface is connected.  If it is one, the
surface is cooriented by the positive side of the collar.

## Main results

* `FloerTheory.BorderedUniqueness.isCooriented_of_hasLocalSign`: coorientation from one sign, in
  any positive parameter of the surface.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module Function BorderedFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Space as the plane times the line. -/
def planeTimesLine : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (⟨v 0, v 1⟩, v 2)
      map_add' := fun v w => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      map_smul' := fun c v => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      invFun := fun z => !₂[z.1.re, z.1.im, z.2]
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun z => Prod.ext (Complex.ext (by simp) (by simp)) (by simp) }

theorem planeTimesLine_apply (v : EuclideanSpace ℝ (Fin 3)) :
    planeTimesLine v = (⟨v 0, v 1⟩, v 2) := rfl

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {Y : Type*}
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y}

/-- The collar read in a parameter of the surface. -/
private def readIn (C : H.Surface × ℝ → Y) (σ : ℂ → H.Surface) (v : E3) : Y :=
  C (σ (planeTimesLine v).1, (planeTimesLine v).2)

omit [T2Space Y] in
/-- A positive change of the parameter keeps the sign. -/
private theorem sign_of_change {C : H.Surface × ℝ → Y} {σ σ' : ℂ → H.Surface} {F : ℂ → ℂ} {ζ : ℂ}
    {s : ℤ} (hF : IsOrientationPreservingAt F ζ) (he : ∀ᶠ z in 𝓝 ζ, σ (F z) = σ' z)
    (h : o.HasLocalSign (readIn C σ) (planeTimesLine.symm (F ζ, (0 : ℝ))) s) :
    o.HasLocalSign (readIn C σ') (planeTimesLine.symm (ζ, (0 : ℝ))) s := by
  have hg := (hF.prodMap_id (0 : ℝ)).conj planeTimesLine.symm
  refine ((show o.HasLocalSign (readIn C σ) ((planeTimesLine.symm ∘ Prod.map F id ∘
      planeTimesLine.symm.symm) (planeTimesLine.symm (ζ, (0 : ℝ)))) s by
    simpa using h).comp_isOrientationPreservingAt hg).congr ?_
  have hz : ∀ᶠ v in 𝓝 (planeTimesLine.symm (ζ, (0 : ℝ))), σ (F (planeTimesLine v).1) =
      σ' (planeTimesLine v).1 :=
    ((continuous_fst.comp planeTimesLine.continuous).tendsto' _ ζ (by simp)).eventually he
  filter_upwards [hz] with v hv
  simp [readIn, hv]

omit [T2Space Y] in
/-- **Coorientation from one sign.**  A collar `C` of the punctured surface, a local
diffeomorphism at the surface and nonnegative in `B`, has local sign one in some positive
parameter `σ`.  Then the surface is cooriented by `B`. -/
theorem isCooriented_of_hasLocalSign {e : H.Surface → Y} {B : Set Y} {C : H.Surface × ℝ → Y}
    (hC : ContinuousOn C ({H.puncture}ᶜ ×ˢ univ)) (hCi : InjOn C ({H.puncture}ᶜ ×ˢ univ))
    (hCd : ∀ x, x ≠ H.puncture →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡∂ 3) ∞ C (x, 0))
    (hC0 : ∀ x, x ≠ H.puncture → C (x, 0) = e x)
    (hCB : ∀ x, x ≠ H.puncture → ∀ t : ℝ, 0 ≤ t → C (x, t) ∈ B)
    (hpre : IsPreconnected ({H.puncture}ᶜ : Set H.Surface))
    {σ : ℂ → H.Surface} {V : Set ℂ} {ζ₀ : ℂ} (hV : IsOpen V) (hζ₀ : ζ₀ ∈ V)
    (hσc : ContinuousOn σ V) (hσi : InjOn σ V) (hσX : ∀ z ∈ V, σ z ≠ H.puncture)
    (hσ : IsOrientationPreservingAt (fun z => chartAt ℂ (σ ζ₀) (σ z)) ζ₀)
    (hsign : o.HasLocalSign
      (fun v => C (σ (planeTimesLine v).1, (planeTimesLine v).2))
      (planeTimesLine.symm (ζ₀, (0 : ℝ))) 1) :
    H.IsCooriented o e B := by
  classical
  set X : Set H.Surface := {H.puncture}ᶜ
  have hX : IsOpen X := isOpen_compl_singleton
  -- the charts
  let U : H.Surface → Set E3 := fun x => planeTimesLine ⁻¹'
    (((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' X) ×ˢ univ)
  have hU : ∀ x, IsOpen (U x) := fun x => ((((chartAt ℂ x).continuousOn_symm.isOpen_inter_preimage
    (chartAt ℂ x).open_target hX)).prod isOpen_univ).preimage planeTimesLine.continuous
  have hcU : ∀ x, ContinuousOn (readIn C (chartAt ℂ x).symm) (U x) := fun x => by
    refine hC.comp ?_ fun v hv => ⟨hv.1.2, trivial⟩
    exact (((chartAt ℂ x).continuousOn_symm.comp
      (continuous_fst.comp planeTimesLine.continuous).continuousOn fun v hv => hv.1.1).prodMk
      (continuous_snd.comp planeTimesLine.continuous).continuousOn)
  have hiU : ∀ x, InjOn (readIn C (chartAt ℂ x).symm) (U x) := fun x v hv w hw h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1
      (hCi (mk_mem_prod hv.1.2 trivial) (mk_mem_prod hw.1.2 trivial) h)
    exact planeTimesLine.injective (Prod.ext ((chartAt ℂ x).symm.injOn hv.1.1 hw.1.1 h1) h2)
  have hmem : ∀ x, x ∈ X → planeTimesLine.symm (chartAt ℂ x x, (0 : ℝ)) ∈ U x := fun x hx => by
    rw [show U = _ from rfl, mem_preimage, planeTimesLine.apply_symm_apply]
    refine ⟨⟨(chartAt ℂ x).map_source (mem_chart_source ℂ x), ?_⟩, trivial⟩
    show (chartAt ℂ x).symm (chartAt ℂ x x) ∈ X
    rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
  -- changes of charts preserve orientation
  have hhol : ∀ {x y : H.Surface}, y ∈ (chartAt ℂ x).source → IsOrientationPreservingAt
      (chartAt ℂ x ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) := fun {x y} hy => by
    set T := (chartAt ℂ y).symm.trans (chartAt ℂ x)
    have hys : chartAt ℂ y y ∈ T.source := by
      refine ⟨(chartAt ℂ y).map_source (mem_chart_source ℂ y), ?_⟩
      rwa [mem_preimage, OpenPartialHomeomorph.symm_symm, show (chartAt ℂ y).symm
        (chartAt ℂ y y) = y from (chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
    have hyt : T (chartAt ℂ y y) ∈ T.target := T.map_source hys
    obtain ⟨h1, h2⟩ := (contDiffGroupoid ω 𝓘(ℂ)).compatible (chart_mem_atlas ℂ y)
      (chart_mem_atlas ℂ x)
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      range_id, comp_id, id_comp, preimage_id, inter_univ] at h1 h2
    have d1 : HasDerivAt T (deriv T (chartAt ℂ y y)) (chartAt ℂ y y) :=
      (((h1 _ hys).contDiffAt (T.open_source.mem_nhds hys)).differentiableAt
        (by simp)).hasDerivAt
    have d2 : HasDerivAt T.symm (deriv T.symm (T (chartAt ℂ y y))) (T (chartAt ℂ y y)) :=
      (((h2 _ hyt).contDiffAt (T.open_target.mem_nhds hyt)).differentiableAt
        (by simp)).hasDerivAt
    have hne : deriv T (chartAt ℂ y y) ≠ 0 := fun h0 => by
      have hid : HasDerivAt (T.symm ∘ T) 1 (chartAt ℂ y y) :=
        (hasDerivAt_id _).congr_of_eventuallyEq
          (eventually_of_mem (T.open_source.mem_nhds hys) fun z hz => T.left_inv hz)
      have := (d2.comp _ d1).unique hid
      rw [h0, mul_zero] at this
      exact zero_ne_one this
    exact Complex.isOrientationPreservingAt_of_hasDerivAt d1 hne
      (eventually_of_mem (T.open_source.mem_nhds hys) fun z hz => T.continuousAt hz)
  -- the sign at a point
  let P : H.Surface → ℤ → Prop := fun x s =>
    o.HasLocalSign (readIn C (chartAt ℂ x).symm) (planeTimesLine.symm (chartAt ℂ x x, (0 : ℝ))) s
  have hex : ∀ x ∈ X, ∃ s, P x s := fun x hx =>
    Manifold.Orientation.exists_hasLocalSign (by norm_num) o (hU x) (hcU x) (hiU x) (hmem x hx)
  have hloc : ∀ x ∈ X, ∀ s, P x s → ∀ᶠ y in 𝓝 x, P y s := by
    intro x hx s hs
    have h1 : ∀ᶠ y in 𝓝 x, o.HasLocalSign (readIn C (chartAt ℂ x).symm)
        (planeTimesLine.symm (chartAt ℂ x y, (0 : ℝ))) s := by
      have hq : Tendsto (fun y => planeTimesLine.symm (chartAt ℂ x y, (0 : ℝ))) (𝓝 x)
          (𝓝 (planeTimesLine.symm (chartAt ℂ x x, (0 : ℝ)))) :=
        (planeTimesLine.symm.continuous.tendsto _).comp
          (((chartAt ℂ x).continuousAt (mem_chart_source ℂ x)).prodMk_nhds tendsto_const_nhds)
      exact hq.eventually (hs.eventually (hU x) (hcU x) (hiU x) (hmem x hx))
    filter_upwards [h1, (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy hyx
    refine sign_of_change (hhol hyx) ?_ (by
      simpa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)] using hy)
    have hc := ((chartAt ℂ y).continuousAt_symm ((chartAt ℂ y).map_source (mem_chart_source ℂ y)))
    rw [ContinuousAt, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)] at hc
    filter_upwards [hc.eventually ((chartAt ℂ x).open_source.mem_nhds hyx)] with z hz
    exact (chartAt ℂ x).left_inv hz
  set x₁ := σ ζ₀
  have hx₁ : P x₁ 1 := by
    obtain ⟨s, hs⟩ := hex x₁ (hσX ζ₀ hζ₀)
    have hs' : o.HasLocalSign (readIn C σ) (planeTimesLine.symm (ζ₀, (0 : ℝ))) s :=
      sign_of_change hσ (((hσc.continuousAt (hV.mem_nhds hζ₀)).eventually
        ((chartAt ℂ x₁).open_source.mem_nhds (mem_chart_source ℂ x₁))).mono fun z hz =>
          (chartAt ℂ x₁).left_inv hz) hs
    set W := planeTimesLine ⁻¹' (V ×ˢ (univ : Set ℝ))
    have hW : IsOpen W := (hV.prod isOpen_univ).preimage planeTimesLine.continuous
    have hWc : ContinuousOn (readIn C σ) W := by
      refine hC.comp ?_ fun v hv => ⟨hσX _ hv.1, trivial⟩
      exact ((hσc.comp (continuous_fst.comp planeTimesLine.continuous).continuousOn fun v hv =>
        hv.1).prodMk (continuous_snd.comp planeTimesLine.continuous).continuousOn)
    have hWi : InjOn (readIn C σ) W := fun v hv w hw h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1
        (hCi (mk_mem_prod (hσX _ hv.1) trivial) (mk_mem_prod (hσX _ hw.1) trivial) h)
      exact planeTimesLine.injective (Prod.ext (hσi hv.1 hw.1 h1) h2)
    rwa [hs'.unique hW hWc hWi (by
      show planeTimesLine (planeTimesLine.symm (ζ₀, (0 : ℝ))) ∈ V ×ˢ (univ : Set ℝ)
      rw [planeTimesLine.apply_symm_apply]; exact ⟨hζ₀, trivial⟩) hsign] at hs
  have hP : ∀ x ∈ X, P x 1 := fun x hx => by
    obtain ⟨s, hs⟩ := hex x hx
    have hopen : ∀ u : ℤ, IsOpen {y | y ∈ X ∧ P y u} := fun u => isOpen_iff_mem_nhds.2
      fun y hy => inter_mem (hX.mem_nhds hy.1) (hloc y hy.1 u hy.2)
    by_contra hne
    have hs1 : s = -1 := hs.eq_one_or_neg_one.resolve_left fun h => hne (h ▸ hs)
    subst hs1
    obtain ⟨y, hyX, ⟨-, h1⟩, -, h2⟩ := hpre _ _ (hopen 1) (hopen (-1)) (fun y hy => by
      obtain ⟨u, hu⟩ := hex y hy
      rcases hu.eq_one_or_neg_one with rfl | rfl
      exacts [Or.inl ⟨hy, hu⟩, Or.inr ⟨hy, hu⟩]) ⟨x₁, hσX ζ₀ hζ₀, hσX ζ₀ hζ₀, hx₁⟩ ⟨x, hx, hx, hs⟩
    exact absurd (h1.unique (hU y) (hcU y) (hiU y) (hmem y hyX) h2) (by norm_num)
  intro x hx
  obtain ⟨A, hA, hop⟩ := hP x hx
  replace hA := (hA.resolve_right fun h => absurd h.1 (by norm_num)).2
  set v₀ := planeTimesLine.symm (chartAt ℂ x x, (0 : ℝ))
  have hf0 : readIn C (chartAt ℂ x).symm v₀ = e x := by
    show C ((chartAt ℂ x).symm (planeTimesLine v₀).1, (planeTimesLine v₀).2) = e x
    rw [planeTimesLine.apply_symm_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x), hC0 x hx]
  rw [hf0] at hA hop
  let D : ℂ × ℝ →L[ℝ] E3 := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡∂ 3) C (x, (0 : ℝ))
  have hchart : chartAt ℝ (0 : ℝ) = OpenPartialHomeomorph.refl ℝ := chartAt_self_eq
  have hwr : writtenInExtChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡∂ 3) (x, (0 : ℝ)) C =
      fun w => extChartAt (𝓡∂ 3) (e x) (C ((chartAt ℂ x).symm w.1, w.2)) := by
    funext w
    simp [writtenInExtChartAt, hC0 x hx, hchart]
    rfl
  have hpt : extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (x, (0 : ℝ)) (x, 0) = (chartAt ℂ x x, (0 : ℝ)) := by
    simp [hchart]
  have hDW : HasFDerivAt (fun w => extChartAt (𝓡∂ 3) (e x) (C ((chartAt ℂ x).symm w.1, w.2))) D
      (chartAt ℂ x x, (0 : ℝ)) := by
    rw [← hwr, ← hpt]
    exact ((hCd x hx).mdifferentiableAt (by simp)).hasMFDerivAt.2.hasFDerivAt
      (Filter.univ_mem' fun w => by simp)
  have hDb : Function.Bijective D := by
    have := ((hCd x hx).mfderivToContinuousLinearEquiv (by simp)).bijective
    rwa [← ContinuousLinearEquiv.coe_coe,
      IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hCd x hx) (by simp)] at this
  -- the differential of the collar is positive
  set L : E3 →L[ℝ] E3 := D.comp (planeTimesLine : E3 →L[ℝ] ℂ × ℝ)
  have hLb : Function.Bijective L := hDb.comp planeTimesLine.bijective
  let A' : E3 ≃L[ℝ] E3 := A.toContinuousLinearEquiv
  have hF : HasFDerivAt
      (fun v => A.symm (extChartAt (𝓡∂ 3) (e x) (readIn C (chartAt ℂ x).symm v)))
      ((A'.symm : E3 →L[ℝ] E3).comp L) v₀ := by
    have h0 : planeTimesLine v₀ = (chartAt ℂ x x, (0 : ℝ)) := planeTimesLine.apply_symm_apply _
    have h1 := (h0 ▸ hDW).comp v₀ (planeTimesLine : E3 →L[ℝ] ℂ × ℝ).hasFDerivAt
    exact (A'.symm : E3 →L[ℝ] E3).hasFDerivAt.comp v₀ h1
  let Le : E3 ≃ₗ[ℝ] E3 := LinearEquiv.ofBijective (L : E3 →ₗ[ℝ] E3) hLb
  have hdet : 0 < LinearMap.det (Le.trans A.symm).toLinearMap := by
    refine ((Le.trans A.symm).isUnit_det'.ne_zero).lt_or_gt.resolve_left fun h => ?_
    exact not_isOrientationPreservingAt_of_hasFDerivAt hF h hop
  let std : _root_.Orientation ℝ E3 (Fin (finrank ℝ E3)) :=
    (Manifold.Orientation.euclidean 3).toFun (0 : E3)
  have hLo : _root_.Orientation.map (Fin (finrank ℝ E3)) Le std = o.toFun (e x) := by
    have hLe : Le = (Le.trans A.symm).trans A := LinearEquiv.ext fun v => by simp
    rw [hLe, Manifold.Orientation.map_trans_apply,
      (_root_.Orientation.map_eq_iff_det_pos std _ (Fintype.card_fin _)).2 hdet]
    exact hA
  let b₀ : Basis (Fin (finrank ℝ E3)) ℝ E3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  let b : Basis (Fin (finrank ℝ E3)) ℝ E3 := b₀.map Le
  have hb : ∀ i : Fin 3, b (i.cast finrank_euclideanSpace_fin.symm) =
      D (planeTimesLine (EuclideanSpace.single i 1)) := fun i => by
    simp [b, b₀, Le, L, EuclideanSpace.basisFun_apply]
  -- the curve and the differentials
  have hline : HasFDerivAt (fun t : ℝ => (chartAt ℂ x x, t))
      (ContinuousLinearMap.inr ℝ ℂ ℝ) 0 := hasFDerivAt_prodMk_right _ _
  have hplane : HasFDerivAt (fun z : ℂ => (z, (0 : ℝ)))
      (ContinuousLinearMap.inl ℝ ℂ ℝ) (chartAt ℂ x x) := hasFDerivAt_prodMk_left _ _
  have hγd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 3) (fun t : ℝ => C (x, t)) 0 :=
    ((hCd x hx).mdifferentiableAt (by simp)).comp (0 : ℝ)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hed : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3) e x := by
    have h : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun y => C (y, (0 : ℝ))) x :=
      ((hCd x hx).mdifferentiableAt (by simp)).comp x
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    exact h.congr_of_eventuallyEq ((eventually_of_mem (hX.mem_nhds hx) fun y hy => (hC0 y hy).symm))
  have hγ : (mfderiv 𝓘(ℝ) (𝓡∂ 3) (fun t : ℝ => C (x, t)) 0 (1 : ℝ) : E3) = D (0, 1) := by
    have h := hγd.hasMFDerivAt.2.hasFDerivAt (Filter.univ_mem' fun w => by simp)
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] at h
    have h' : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ) (𝓡∂ 3) (0 : ℝ) fun t : ℝ => C (x, t))
        (D.comp (ContinuousLinearMap.inr ℝ ℂ ℝ)) 0 := by
      refine (hDW.comp (0 : ℝ) hline).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp [writtenInExtChartAt, hC0 x hx, hchart]
    exact (congrArg (fun φ : ℝ →L[ℝ] E3 => φ 1) (h'.unique h).symm).trans (by simp)
  have he : ∀ w : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x w : E3) = D (w, 0) := by
    intro w
    have h := hed.hasMFDerivAt.2.hasFDerivAt (Filter.univ_mem' fun w => by simp)
    have h' : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, ℂ) (𝓡∂ 3) x e)
        (D.comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) (extChartAt 𝓘(ℝ, ℂ) x x) := by
      have hx' : extChartAt 𝓘(ℝ, ℂ) x x = chartAt ℂ x x := by simp
      rw [hx']
      refine (hDW.comp (f := fun z : ℂ => (z, (0 : ℝ))) _ hplane).congr_of_eventuallyEq ?_
      filter_upwards [((chartAt ℂ x).continuousOn_symm.isOpen_inter_preimage
        (chartAt ℂ x).open_target hX).mem_nhds ⟨(chartAt ℂ x).map_source (mem_chart_source ℂ x),
          show (chartAt ℂ x).symm (chartAt ℂ x x) ∈ X by
            rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]⟩] with z hz
      simp [writtenInExtChartAt, hC0 _ hz.2]
    exact (congrArg (fun φ : ℂ →L[ℝ] E3 => φ w) (h'.unique h).symm).trans (by simp)
  refine ⟨fun t => C (x, t), b, hC0 x hx, eventually_nhdsWithin_of_forall fun t ht =>
    hCB x hx t (le_of_lt ht), hγd, ?_, ?_, ?_, ?_⟩
  · refine (hb 2).trans ((congrArg D ?_).trans hγ.symm)
    simp [planeTimesLine_apply, Complex.ext_iff]
  · refine (hb 0).trans ((congrArg D ?_).trans (he 1).symm)
    simp [planeTimesLine_apply, Complex.ext_iff]
  · refine (hb 1).trans ((congrArg D ?_).trans (he Complex.I).symm)
    simp [planeTimesLine_apply, Complex.ext_iff]
  · show b.orientation = _
    rw [Basis.orientation_map, show b₀.orientation = std from Basis.orientation_reindex _ _]
    exact hLo

end FloerTheory.BorderedUniqueness

end
