/-
The cokernel of the equation of a curve inside vanishes along a component.
-/
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Cokernel
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Bumps
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Charts

/-!
# The cokernel along a component of a curve inside

Functionals on the test maps of charts that cover the interior of a component, that annihilate
Cauchy–Riemann operators and all the derivatives of the equation in the directions of
perturbation, vanish: by bumps at an injective point near a puncture of the component, and then by
continuation.  The derivatives may be read in the fibre by any continuous fields of maps onto it,
so that the theorem also serves equations that are the image of that of the curve.

## Main results

* `BorderedFloer.Isotopy.IsInsideCurve.exists_bump_fields_chart`: bumps among the derivatives.
* `BorderedFloer.Isotopy.IsInsideCurve.eq_zero_of_directions`: the functionals vanish.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis StripCover
open BorderedFloer.Strips BorderedFloer.Strips.IsSimpleCurve
open Complex (I)

noncomputable section

namespace BorderedFloer.Isotopy.IsInsideCurve

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {V C : Set H.Surface} {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
  {Pm Pp : Set X} {u : X → H.Surface} {v : X → ℂ}
  (h : IsInsideCurve (S := H.Surface) J Pm Pp C u v) (hJ : J ∈ H.structuresSplitOver V)
include h hJ

/-- **Bumps among the derivatives.** At an injective point at which the derivative in the
coordinate is not zero, every vector is the centre of a field whose bumps, as near as wished,
are the derivatives of the equation in directions that change it at no other point of the
curve. -/
theorem exists_bump_fields_chart (c : StripChart v)
    {b : OpenPartialHomeomorph H.Surface ℂ}
    (hb : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b b.source)
    (hb' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b.symm b.target) {z₀ : ℂ}
    (hz₀ : z₀ ∈ c.region ∩ openStrip) (hub : u (c.invFun z₀) ∈ b.source)
    (hC : u (c.invFun z₀) ∉ C) (hV : u (c.invFun z₀) ∉ closure V)
    (hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ c.invFun) z₀ (1 : ℂ) ≠ 0)
    (hinj : ∀ p ∉ Pm ∪ Pp, u p = u (c.invFun z₀) → (v p).re = (v (c.invFun z₀)).re →
      p = c.invFun z₀) (v₀ : ℂ) :
    ∃ w : ℂ → ℂ, ContinuousAt w z₀ ∧ w z₀ = v₀ ∧ ∀ W ∈ 𝓝 z₀,
      ∃ (Y : DirectionOf H V) (β : ℂ → ℝ), (∀ z, 0 ≤ β z) ∧ 0 < β z₀ ∧
        Continuous (fun z => β z • w z) ∧ HasCompactSupport (fun z => β z • w z) ∧
        tsupport (fun z => β z • w z) ⊆ W ∧
        (∀ p ∉ Pm ∪ Pp, p ∉ c.invFun '' W → Y.1 (v p).re (u p) = 0) ∧
        ∀ z ∈ c.region ∩ openStrip, β z • w z =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b (u (c.invFun z))
            (Y.1 (v (c.invFun z)).re (u (c.invFun z)) (J (v (c.invFun z)).re (u (c.invFun z))
                (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ c.invFun) z I)) -
              J (v (c.invFun z)).re (u (c.invFun z)) (Y.1 (v (c.invFun z)).re (u (c.invFun z))
                (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ c.invFun) z I))) : ℂ) := by
  have : IsManifold 𝓘(ℝ, ℂ) 1 H.Surface := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set π := c.invFun
  set g := u ∘ π
  set a := g z₀
  set φ := extChartAt 𝓘(ℝ, ℂ) a
  have hcv := h.isSurfaceCurveOn_stripChart c
  have hgm : ∀ z ∈ c.region ∩ openStrip, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z := fun z hz =>
    (hcv.smooth z hz).contMDiffAt (hcv.isOpen.mem_nhds hz)
  set Ω₀ := (c.region ∩ openStrip) ∩ g ⁻¹' ((chartAt ℂ a).source ∩ b.source)
  have hΩ₀ : IsOpen Ω₀ := hcv.smooth.continuousOn.isOpen_inter_preimage c.isOpen_inner.1
    ((chartAt ℂ a).open_source.inter b.open_source)
  have hz₀Ω : z₀ ∈ Ω₀ := ⟨hz₀, mem_chart_source ℂ a, hub⟩
  have hφs : ∀ z ∈ Ω₀, g z ∈ φ.source := fun z hz => by
    rw [extChartAt_source]; exact hz.2.1
  -- the derivative in the chart at the value and the change to `b`
  set G : ℂ → ℂ := fun z => fderiv ℝ (φ ∘ g) z I
  have hφg : ∀ z ∈ Ω₀, ContDiffAt ℝ ∞ (φ ∘ g) z := fun z hz =>
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' hz.2.1).comp z (hgm z hz.1))
  have hG : ContinuousOn G Ω₀ := fun z hz =>
    (((hφg z hz).continuousAt_fderiv (by simp)).clm_apply continuousAt_const).continuousWithinAt
  have hGeq : ∀ z ∈ Ω₀, G z = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (g z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z I) := fun z hz => by
    show fderiv ℝ (φ ∘ g) z I = _
    rw [← mfderiv_eq_fderiv, mfderiv_comp z (mdifferentiableAt_extChartAt hz.2.1)
      ((hgm z hz.1).mdifferentiableAt (by simp))]
    rfl
  have hback : ∀ z ∈ Ω₀, ∀ X, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ (g z))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (g z) X) : ℂ) = X := fun z hz X => by
    have hB := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, ℂ)) (hφs z hz)
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hB
    exact ContinuousLinearMap.ext_iff.1 hB X
  set T : ℂ → ℂ →L[ℝ] ℂ := fun z => fderiv ℝ (b ∘ φ.symm) (φ (g z))
  have hbs : ∀ z ∈ Ω₀, ContDiffAt ℝ ∞ (b ∘ φ.symm) (φ (g z)) := fun z hz => by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _ ?_
      ((contMDiffOn_extChartAt_symm a).contMDiffAt
        ((isOpen_extChartAt_target a).mem_nhds (φ.map_source (hφs z hz)))))
    rw [φ.left_inv (hφs z hz)]
    exact hb.contMDiffAt (b.open_source.mem_nhds hz.2.2)
  have hTeq : ∀ z ∈ Ω₀, ∀ X, T z (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (g z) X) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b (g z) X := fun z hz X => by
    show fderiv ℝ (b ∘ φ.symm) (φ (g z)) _ = _
    have hbd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b (φ.symm (φ (g z))) := by
      rw [φ.left_inv (hφs z hz)]
      exact (hb.contMDiffAt (b.open_source.mem_nhds hz.2.2)).mdifferentiableAt (by simp)
    rw [← mfderiv_eq_fderiv, mfderiv_comp _ hbd (((contMDiffOn_extChartAt_symm a).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds (φ.map_source (hφs z hz)))).mdifferentiableAt
        (n := ∞) (by simp))]
    have hmove : ∀ p, p = g z → (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b p X : ℂ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b (g z) X := by
      rintro p rfl; rfl
    exact (congrArg (fun w : ℂ => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b (φ.symm (φ (g z))) w : ℂ))
      (hback z hz X)).trans (hmove _ (φ.left_inv (hφs z hz)))
  have hTc : ContinuousOn T Ω₀ := fun z hz =>
    (ContinuousAt.comp (f := fun z => φ (g z)) ((hbs z hz).continuousAt_fderiv (by simp))
      (hφg z hz).continuousAt).continuousWithinAt
  have hbd : b.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
    ⟨hb.mdifferentiableOn (by simp), hb'.mdifferentiableOn (by simp)⟩
  obtain ⟨X₀, hX₀⟩ := hbd.mfderiv_surjective hub (v₀ : ℂ)
  have hG₀ : G z₀ ≠ 0 := fun h0 => by
    rw [hGeq z₀ hz₀Ω] at h0
    have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z₀ I : ℂ) = 0 :=
      ((hback z₀ hz₀Ω _).symm.trans (congrArg (fun w : ℂ =>
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ (g z₀)) w : ℂ)) h0)).trans (map_zero _)
    set L : ℂ →L[ℝ] ℂ := J (v (π z₀)).re (g z₀)
    have hsq : ∀ X : ℂ, L (L X) = -X := fun X =>
      hcv.path.1 _ (Ioo_subset_Icc_self (hcv.strip z₀ hz₀)) (g z₀) X
    have he : L (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z₀ (1 : ℂ) : ℂ) = 0 :=
      (hcv.equation z₀ hz₀).symm.trans h1
    exact hd (neg_eq_zero.1 ((hsq _).symm.trans ((congrArg L he).trans (map_zero L))))
  have hint : π z₀ ∈ (𝓡∂ 2).interior X := by
    rw [← (𝓡∂ 2).compl_boundary]
    exact fun hbd => (c.symm_mem_boundary_iff (c.isOpen_inner.2 hz₀)).1 hbd hz₀.2
  obtain ⟨w, hwc, hw₀, hW⟩ := h.exists_bump_fields hJ (q := π z₀) hC hV hinj hΩ₀ hz₀Ω rfl
    ((c.continuousOn_invFun.mono c.isOpen_inner.2).mono inter_subset_left)
    (c.symm.injOn.mono fun z hz => c.isOpen_inner.2 hz.1)
    (fun z hz hP => (c.symm_mem_boundary_iff (c.isOpen_inner.2 hz.1)).1
      (h.isStripMap.subset_boundary hP) hz.1.2)
    (map_nhds_invFun c hz₀) (hcv.strip z₀ hz₀) hG hG₀
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (g z₀) X₀)
  refine ⟨fun z => T z (w z), (hTc.continuousAt (hΩ₀.mem_nhds hz₀Ω)).clm_apply hwc,
    (congrArg (T z₀) hw₀).trans ((hTeq z₀ hz₀Ω X₀).trans hX₀), fun W hW' => ?_⟩
  obtain ⟨Y, β, hβ0, hβ1, hfc, hfs, hfW, hoff, heq⟩ := hW _ (inter_mem hW' (hΩ₀.mem_nhds hz₀Ω))
  have hlin : (fun z => β z • T z (w z)) = fun z => T z (β z • w z) := funext fun z =>
    (map_smul _ _ _).symm
  have hsupp : tsupport (fun z => β z • T z (w z)) ⊆ tsupport fun z => β z • w z := by
    rw [hlin]
    exact closure_mono fun z hz h0 => hz (by simp [h0])
  refine ⟨Y, β, hβ0, hβ1 ▸ one_pos, ?_, hfs.mono' ((subset_tsupport _).trans hsupp),
    hsupp.trans (hfW.trans inter_subset_left),
    fun p hp hpW => hoff p hp fun hh => hpW (image_mono inter_subset_left hh), fun z hz => ?_⟩
  · refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ Ω₀
    · rw [hlin]
      exact (hTc.continuousAt (hΩ₀.mem_nhds hz)).clm_apply hfc.continuousAt
    · refine continuousAt_const.congr (f := fun _ => (0 : ℂ)) ?_
      filter_upwards [(isClosed_tsupport (fun z => β z • T z (w z))).isOpen_compl.mem_nhds
        fun h' => hz (hfW (hsupp h')).2] with y hy
      exact (image_eq_zero_of_notMem_tsupport (f := fun z => β z • T z (w z)) hy).symm
  by_cases hzW : z ∈ W ∩ Ω₀
  · have hz' := hzW.2
    rw [congrFun hlin z, heq z hz' hz'.2.1 (Ioo_subset_Icc_self (hcv.strip z hz))]
    have key : ∀ (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (X : ℂ),
        coefficients K a ((v (π z)).re, φ (g z)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (g z) X) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (g z) (K (v (π z)).re (g z) X) := fun K X => by
      have hmove : ∀ p, p = g z →
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p (K (v (π z)).re p X) : ℂ) =
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (g z) (K (v (π z)).re (g z) X) := by
        rintro p rfl; rfl
      exact (congrArg (fun w : ℂ => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm (φ (g z)))
        (K (v (π z)).re (φ.symm (φ (g z))) w) : ℂ)) (hback z hz' X)).trans
        (hmove _ (φ.left_inv (hφs z hz')))
    show T z (coefficients Y.1 a _ (coefficients J a _ (G z)) -
      coefficients J a _ (coefficients Y.1 a _ (G z))) = _
    rw [hGeq z hz']
    refine (congrArg (T z) ((congrArg₂ (· - ·) ((congrArg _ (key J _)).trans (key Y.1 _))
      ((congrArg _ (key Y.1 _)).trans (key J _))).trans (map_sub _ _ _).symm)).trans (hTeq z hz' _)
  · have hY : Y.1 (v (π z)).re (u (π z)) = 0 := by
      refine hoff _ (fun hP => (c.symm_mem_boundary_iff (c.isOpen_inner.2 hz)).1
        (h.isStripMap.subset_boundary hP) hz.2) ?_
      rintro ⟨z', hz', he⟩
      exact hzW (c.symm.injOn (c.isOpen_inner.2 hz'.2.1) (c.isOpen_inner.2 hz) he ▸ hz')
    rw [image_eq_zero_of_notMem_tsupport (f := fun z => β z • T z (w z))
      fun hh => hzW (hfW (hsupp hh))]
    rw [hY]
    exact (map_zero _).symm.trans (congrArg _ (by simp))

/-- **The cokernel vanishes along a component.** Charts `c i` on open sets `Ω i` of the open strip
cover the interior of the component of a puncture near which the surface projection is not
constant.  Functionals on the test maps of the charts annihilate Cauchy–Riemann operators, have the
same zeros at corresponding points and kill every derivative of the equation in a direction of
perturbation that changes it in one chart only, read in the fibre by maps `Φ i` of the tangent
spaces onto it that are continuous in the charts of the surface.  Then all vanish. -/
theorem eq_zero_of_directions (hPm : InjOn u Pm)
    (hdouble : {q : X × X | q.1 ≠ q.2 ∧ q.1 ∈ (𝓡∂ 2).interior X ∧ q.2 ∈ (𝓡∂ 2).interior X ∧
      u q.1 = u q.2 ∧ v q.1 = v q.2}.Finite)
    (hCc : IsClosed C) (hVC : closure V ⊆ C) {q₀ : X} (hq₀ : q₀ ∈ Pm)
    (hq₀C : u q₀ ∉ closure (interior C)) (hne : ¬∀ᶠ p in 𝓝 q₀, u p = u q₀) {ι : Type*}
    (c : ι → StripChart v) {Ω : ι → Set ℂ}
    (hΩ : ∀ i, IsOpen (Ω i)) (hΩc : ∀ i, Ω i ⊆ (c i).region ∩ openStrip)
    (hΩC : ∀ i, MapsTo (c i).invFun (Ω i) (connectedComponent q₀))
    (hcov : connectedComponent q₀ ∩ (𝓡∂ 2).interior X ⊆ ⋃ i, (c i).invFun '' Ω i)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : ι → ℂ → ℂ →L[ℝ] F}
    (hΦ : ∀ i, ∀ b ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface, ContinuousOn (fun z =>
      (Φ i z).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b.symm (b (u ((c i).invFun z))) : ℂ →L[ℝ] ℂ))
        (Ω i ∩ (u ∘ (c i).invFun) ⁻¹' b.source))
    (hΦs : ∀ i, ∀ z ∈ Ω i, Function.Surjective (Φ i z))
    {a B : ι → ℂ → F →L[ℝ] F} (ha : ∀ i, ContDiffOn ℝ 1 (a i) (Ω i))
    (ha2 : ∀ i, ∀ z ∈ Ω i, ∀ w, a i z (a i z w) = -w) (hB : ∀ i, ContinuousOn (B i) (Ω i))
    {p : ℝ≥0} (hp : 2 ≤ p) {M : ι → ℝ} (hM : ∀ i, 0 ≤ M i)
    {l : ∀ i, continuousTests F (Ω i) →ₗ[ℝ] ℝ}
    (hl : ∀ i f, |l i f| ≤ M i * (eLpNorm (f : ℂ → F) p volume).toReal)
    (hker : ∀ i, ∀ ξ : ℂ → F, ContDiff ℝ 1 ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω i →
      ∀ f : continuousTests F (Ω i), (∀ z, (f : ℂ → F) z =
        fderiv ℝ ξ z 1 + a i z (fderiv ℝ ξ z I) + B i z (ξ z)) → l i f = 0)
    (hcompat : ∀ i j, ∀ z ∈ Ω i, ∀ z' ∈ Ω j, (c i).invFun z = (c j).invFun z' →
      VanishesNear (l j) z' → VanishesNear (l i) z)
    (hdir : ∀ i, ∀ Y : DirectionOf H V, ∀ f : continuousTests F (Ω i),
      (∀ q ∉ Pm ∪ Pp, q ∉ (c i).invFun '' Ω i → Y.1 (v q).re (u q) = 0) →
      (∀ z ∈ Ω i, (f : ℂ → F) z = Φ i z
        (Y.1 (v ((c i).invFun z)).re (u ((c i).invFun z))
            (J (v ((c i).invFun z)).re (u ((c i).invFun z))
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ (c i).invFun) z I)) -
          J (v ((c i).invFun z)).re (u ((c i).invFun z))
            (Y.1 (v ((c i).invFun z)).re (u ((c i).invFun z))
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ (c i).invFun) z I)) : ℂ)) → l i f = 0)
    (i : ι) : l i = 0 := by
  obtain ⟨j, z, hz, hgood⟩ := h.exists_injective_chart_point hPm hdouble hCc hq₀ hq₀C
    hne c hΩ hΩc hcov
  refine eq_zero_of_chartFamily
    (BorderedRiemannSurface.isPreconnected_connectedComponent_inter_interior q₀) hΩ
    (fun i z hz => map_nhds_invFun (c i) (hΩc i hz)) (fun i z hz => ⟨hΩC i hz, ?_⟩) hcov ha ha2 hB
    hp hM hl hker hcompat ⟨j, z, hz, ?_⟩ i
  · rw [← (𝓡∂ 2).compl_boundary]
    exact fun hbd => ((c i).symm_mem_boundary_iff ((c i).isOpen_inner.2 (hΩc i hz))).1 hbd
      (hΩc i hz).2
  refine vanishesNear_of_bumps (hΩ j) (ha j) (ha2 j) (hB j) hp (hM j) (hl j) (hker j)
    (inter_mem hgood ((hΩ j).mem_nhds hz)) hz fun z' ⟨⟨hz'C, hz'd, hz'i⟩, hz'Ω⟩ v₀ => ?_
  -- the chart of the surface at the value
  let b := chartAt ℂ (u ((c j).invFun z'))
  have hba : b ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
    IsManifold.chart_mem_maximalAtlas _
  have hb := contMDiffOn_of_mem_maximalAtlas hba
  have hb' := contMDiffOn_symm_of_mem_maximalAtlas hba
  have hbd : b.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
    ⟨hb.mdifferentiableOn (by simp), hb'.mdifferentiableOn (by simp)⟩
  have hbz : u ((c j).invFun z') ∈ b.source := mem_chart_source ℂ _
  let Ψ : ℂ → ℂ →L[ℝ] F := fun z =>
    (Φ j z).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b.symm (b (u ((c j).invFun z))) : ℂ →L[ℝ] ℂ)
  let O := Ω j ∩ (u ∘ (c j).invFun) ⁻¹' b.source
  have hO : IsOpen O :=
    ((h.isSurfaceCurveOn_stripChart (c j)).smooth.continuousOn.mono (hΩc j)).isOpen_inter_preimage
      (hΩ j) b.open_source
  have hz'O : z' ∈ O := ⟨hz'Ω, hbz⟩
  have hΨ : ∀ y ∈ O, ∀ X : ℂ, Ψ y (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b (u ((c j).invFun y)) X : ℂ) =
      Φ j y X := fun y hy X =>
    congrArg (Φ j y) (DFunLike.congr_fun (hbd.symm_comp_deriv hy.2) X)
  obtain ⟨v₁, hv₁⟩ := hΦs j z' hz'Ω v₀
  obtain ⟨w, hwc, hw₀, hW⟩ := h.exists_bump_fields_chart hJ (c j) hb hb' (hΩc j hz'Ω) hbz hz'C
    (fun hz'V => hz'C (hVC hz'V)) hz'd hz'i
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b (u ((c j).invFun z')) v₁)
  refine ⟨fun y => Ψ y (w y), ((hΦ j b hba).continuousAt (hO.mem_nhds hz'O)).clm_apply hwc,
    (congrArg (Ψ z') hw₀).trans ((hΨ z' hz'O v₁).trans hv₁), fun W hW' => ?_⟩
  obtain ⟨Y, β, h0, h1, h2, h3, h4, hoff, heq⟩ := hW _ (inter_mem hW' (hO.mem_nhds hz'O))
  have hlin : (fun y => β y • Ψ y (w y)) = fun y => Ψ y (β y • w y) :=
    funext fun y => (map_smul _ _ _).symm
  have hsupp : tsupport (fun y => β y • Ψ y (w y)) ⊆ tsupport fun y => β y • w y := by
    rw [hlin]
    exact closure_mono fun y hy hy0 => hy (by simp [hy0])
  refine ⟨β, h0, h1, ?_, h3.mono' ((subset_tsupport _).trans hsupp),
    hsupp.trans (h4.trans inter_subset_left), fun f hf => hdir j Y f
      (fun q hq hqΩ => hoff q hq fun hh => hqΩ (image_mono (fun _ hy => hy.2.1) hh))
      fun y hy => ?_⟩
  · refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ O
    · rw [hlin]
      exact ((hΦ j b hba).continuousAt (hO.mem_nhds hy)).clm_apply h2.continuousAt
    · refine continuousAt_const.congr (f := fun _ => (0 : F)) ?_
      filter_upwards [(isClosed_tsupport (fun y => β y • Ψ y (w y))).isOpen_compl.mem_nhds
        fun h' => hy (h4 (hsupp h')).2] with y' hy'
      exact (image_eq_zero_of_notMem_tsupport (f := fun y => β y • Ψ y (w y)) hy').symm
  by_cases hyO : y ∈ O
  · rw [hf, hlin]
    exact (congrArg (Ψ y) (heq y (hΩc j hy))).trans (hΨ y hyO _)
  · have hY : Y.1 (v ((c j).invFun y)).re (u ((c j).invFun y)) = 0 := by
      refine hoff _ (fun hP => ((c j).symm_mem_boundary_iff ((c j).isOpen_inner.2 (hΩc j hy))).1
        (h.isStripMap.subset_boundary hP) (hΩc j hy).2) ?_
      rintro ⟨y', hy', he⟩
      exact hyO ((c j).symm.injOn ((c j).isOpen_inner.2 (hΩc j hy'.2.1))
        ((c j).isOpen_inner.2 (hΩc j hy)) he ▸ hy'.2)
    have h5 : β y • Ψ y (w y) = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun y => β y • Ψ y (w y)) fun hh => hyO (h4 (hsupp hh)).2
    let L : ℂ →L[ℝ] ℂ := J (v ((c j).invFun y)).re (u ((c j).invFun y))
    let X₀ : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ (c j).invFun) y I
    rw [hf, hY]
    refine h5.trans ((map_zero (Φ j y)).symm.trans (congrArg (Φ j y) ?_))
    show (0 : ℂ) = (0 : ℂ →L[ℝ] ℂ) (L X₀) - L ((0 : ℂ →L[ℝ] ℂ) X₀)
    simp

end BorderedFloer.Isotopy.IsInsideCurve
