/-
Charts of an oriented atlas of a three-manifold adapted to a regular fibre of a map to the circle.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.Irreducible.Frames
import Canon.Lemmas.Manifold.LevelSurfaceComplex
import Canon.Manifold.Period

/-!
# A regular fibre as a Riemann surface

Let `θ` be a smooth map from a three-manifold to the unit circle whose angular form does not
vanish over `1`.  Near the fibre over `1` the imaginary part of `θ` and two linear coordinates of a
chart of an oriented atlas without singular points are coordinates of the manifold, and positively
oriented ones give the fibre the structure of a Riemann surface.

## Main definitions

* `GaugeAnalysis.LevelChart`: coordinates with the imaginary part of `θ` first.

## Main results

* `GaugeAnalysis.exists_levelChart`: they exist near each point of the fibre.
* `GaugeAnalysis.exists_riemannSurface_fibre`: the fibre is a Riemann surface.
-/

noncomputable section

namespace GaugeAnalysis

open scoped Manifold ContDiff Topology
open Set Filter Module InstantonWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {θ : M → ℂ}

/-- The standard basis of the coordinate space. -/
abbrev coordBasis : Basis (Fin 3) ℝ (Coord 3) := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

/-- The chart `i` on an open set on which it is injective, as a homeomorphism. -/
def chartHomeo (A : BifoldAtlas 3 I M (∅ : Set M)) (i : A.Index) {W : Set (Coord 3)}
    (hW : IsOpen W) (hsub : W ⊆ A.domain i) (hinj : InjOn (A.chart i) W) :
    OpenPartialHomeomorph (Coord 3) M :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv (A.chart i) W)
    ((A.continuousOn_chart i).mono hsub)
    (fun U hU => by
      have h := A.isOpen_image i (Subtype.val '' U) (hW.isOpenMap_subtype_val U hU)
        ((Subtype.coe_image_subset W U).trans hsub)
      rw [← image_comp] at h
      exact h) hW

/-- Its values. -/
theorem chartHomeo_apply {i : A.Index} {W : Set (Coord 3)} (hW : IsOpen W)
    (hsub : W ⊆ A.domain i) (hinj : InjOn (A.chart i) W) :
    ⇑(chartHomeo A i hW hsub hinj) = A.chart i ∧ (chartHomeo A i hW hsub hinj).source = W :=
  ⟨rfl, rfl⟩

/-- Coordinates on the manifold with the imaginary part of `θ` first and two linear coordinates of
a chart after it, positively oriented. -/
structure LevelChart (A : BifoldAtlas 3 I M (∅ : Set M)) (θ : M → ℂ) where
  /-- The chart. -/
  index : A.Index
  /-- The two linear coordinates. -/
  plane : Coord 3 →L[ℝ] ℂ
  /-- A part of the chart on which it is a homeomorphism. -/
  param : OpenPartialHomeomorph (Coord 3) M
  /-- It is the chart. -/
  param_eq : ∀ x ∈ param.source, param x = A.chart index x
  /-- It lies in the domain. -/
  source_subset : param.source ⊆ A.domain index
  /-- The coordinates in the chart. -/
  map : OpenPartialHomeomorph (Coord 3) (ℝ × ℂ)
  /-- They live on that part. -/
  map_source : map.source ⊆ param.source
  /-- Their values. -/
  map_eq : ∀ x ∈ map.source, map x = ((θ (A.chart index x)).im, plane x)
  /-- There the real part of `θ` is positive. -/
  re_pos : ∀ x ∈ map.source, 0 < (θ (A.chart index x)).re
  /-- The inverse is smooth. -/
  contDiffOn_symm : ContDiffOn ℝ ∞ map.symm map.target
  /-- The coordinates are smooth. -/
  contDiffOn_fst : ContDiffOn ℝ ∞ (fun x => (θ (A.chart index x)).im) map.source
  /-- They are positive. -/
  det_pos : ∀ x ∈ map.source,
    0 < Manifold.planeDet coordBasis
      ((fderiv ℝ (fun x => (θ (A.chart index x)).im) x).prod plane)

namespace LevelChart

variable (Ψ : LevelChart A θ)

/-- The coordinates on the manifold. -/
def coord : OpenPartialHomeomorph M (ℝ × ℂ) := Ψ.param.symm.trans Ψ.map

/-- The parametrisation of the source. -/
theorem mem_coord_source {m : M} (hm : m ∈ Ψ.coord.source) :
    Ψ.param.symm m ∈ Ψ.map.source ∧ A.chart Ψ.index (Ψ.param.symm m) = m := by
  refine ⟨hm.2, ?_⟩
  have h : Ψ.param.symm m ∈ Ψ.map.source := hm.2
  rw [← Ψ.param_eq _ (Ψ.map_source h)]
  exact Ψ.param.right_inv hm.1

/-- The first coordinate. -/
theorem coord_fst {m : M} (hm : m ∈ Ψ.coord.source) : (Ψ.coord m).1 = (θ m).im := by
  obtain ⟨h1, h2⟩ := Ψ.mem_coord_source hm
  show (Ψ.map (Ψ.param.symm m)).1 = _
  rw [Ψ.map_eq _ h1, h2]

/-- The second coordinate. -/
theorem coord_snd {m : M} (hm : m ∈ Ψ.coord.source) :
    (Ψ.coord m).2 = Ψ.plane (Ψ.param.symm m) := by
  show (Ψ.map (Ψ.param.symm m)).2 = _
  rw [Ψ.map_eq _ (Ψ.mem_coord_source hm).1]

/-- The fibre is the plane `0 × ℂ` of the coordinates. -/
theorem coord_fst_eq_zero_iff (hθ : ∀ m, ‖θ m‖ = 1) {m : M} (hm : m ∈ Ψ.coord.source) :
    (Ψ.coord m).1 = 0 ↔ θ m = 1 := by
  rw [Ψ.coord_fst hm]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  obtain ⟨h1, h2⟩ := Ψ.mem_coord_source hm
  have hre := Ψ.re_pos _ h1
  rw [h2] at hre
  have hn := hθ m
  rw [Complex.norm_def, Complex.normSq_apply, h, mul_zero, add_zero,
    Real.sqrt_mul_self hre.le] at hn
  exact Complex.ext (by simpa using hn) (by simpa using h)

/-- The coordinates of the inverse. -/
theorem fst_coord_symm (hθ : ∀ m, ‖θ m‖ = 1) {p : ℝ × ℂ} (hp : p ∈ Ψ.coord.target) :
    θ (Ψ.coord.symm p) = 1 ↔ p.1 = 0 := by
  rw [← Ψ.coord_fst_eq_zero_iff hθ (Ψ.coord.map_target hp), Ψ.coord.right_inv hp]

open scoped Classical in
/-- The chart of the fibre. -/
def surfaceChart (hθ : ∀ m, ‖θ m‖ = 1) (base : {m // θ m = 1}) :
    OpenPartialHomeomorph {m // θ m = 1} ℂ where
  toFun q := (Ψ.coord q.1).2
  invFun z := if h : ((0 : ℝ), z) ∈ Ψ.coord.target then
    ⟨Ψ.coord.symm (0, z), (Ψ.fst_coord_symm hθ h).2 rfl⟩ else base
  source := {q | q.1 ∈ Ψ.coord.source}
  target := {z | ((0 : ℝ), z) ∈ Ψ.coord.target}
  map_source' q hq := by
    have h := Ψ.coord.map_source hq
    rwa [← Prod.eta (Ψ.coord q.1), (Ψ.coord_fst_eq_zero_iff hθ hq).2 q.2] at h
  map_target' z hz := by
    simp only [mem_ofPred_eq, dif_pos (show ((0 : ℝ), z) ∈ Ψ.coord.target from hz)]
    exact Ψ.coord.map_target hz
  left_inv' q hq := by
    have e : ((0 : ℝ), (Ψ.coord q.1).2) = Ψ.coord q.1 :=
      Prod.ext ((Ψ.coord_fst_eq_zero_iff hθ hq).2 q.2).symm rfl
    have h : ((0 : ℝ), (Ψ.coord q.1).2) ∈ Ψ.coord.target := e ▸ Ψ.coord.map_source hq
    simp only [dif_pos h]
    exact Subtype.ext ((congrArg Ψ.coord.symm e).trans (Ψ.coord.left_inv hq))
  right_inv' z hz := by
    simp only [dif_pos (show ((0 : ℝ), z) ∈ Ψ.coord.target from hz)]
    exact congrArg Prod.snd (Ψ.coord.right_inv hz)
  open_source := Ψ.coord.open_source.preimage continuous_subtype_val
  open_target := Ψ.coord.open_target.preimage (Continuous.prodMk_right 0)
  continuousOn_toFun := continuous_snd.comp_continuousOn
    (Ψ.coord.continuousOn.comp continuous_subtype_val.continuousOn fun q hq => hq)
  continuousOn_invFun := by
    refine (Topology.IsInducing.continuousOn_iff (g := Subtype.val) ⟨rfl⟩).2 ?_
    refine (Ψ.coord.continuousOn_symm.comp (Continuous.prodMk_right (0 : ℝ)).continuousOn
      fun z hz => hz).congr fun z hz => ?_
    simp [dif_pos (show ((0 : ℝ), z) ∈ Ψ.coord.target from hz)]

open scoped Classical in
/-- The inverse of the chart of the fibre. -/
theorem surfaceChart_symm_val (hθ : ∀ m, ‖θ m‖ = 1) {base : {m // θ m = 1}} {z : ℂ}
    (hz : z ∈ (Ψ.surfaceChart hθ base).target) :
    ((Ψ.surfaceChart hθ base).symm z).1 = Ψ.coord.symm (0, z) :=
  show Subtype.val (if h : ((0 : ℝ), z) ∈ Ψ.coord.target then
    (⟨_, (Ψ.fst_coord_symm hθ h).2 rfl⟩ : {m // θ m = 1}) else base) = _ by
    rw [dif_pos (show ((0 : ℝ), z) ∈ Ψ.coord.target from hz)]

/-- The differential of the first coordinate of another chart, carried by a change of charts. -/
theorem planeDet_mul_jacobian {T T' : Coord 3 →L[ℝ] ℝ × ℂ} {D : Coord 3 →L[ℝ] Coord 3}
    {K : ℝ × ℂ →L[ℝ] ℝ × ℂ} (hK : ∀ v, K (T v) = T' (D v)) (hfst : ∀ q, (K q).1 = q.1) :
    ((K (0, 1)).2.re * (K (0, Complex.I)).2.im - (K (0, 1)).2.im * (K (0, Complex.I)).2.re) *
      Manifold.planeDet coordBasis T = Manifold.planeDet coordBasis T' * D.det := by
  set e : (ℝ × ℂ) ≃ₗ[ℝ] Coord 3 := Manifold.planeTriple.trans coordBasis.equivFun.symm with he
  have h1 : Manifold.planeDet coordBasis T' * D.det =
      LinearMap.det (e.toLinearMap ∘ₗ (T' : Coord 3 →ₗ[ℝ] ℝ × ℂ) ∘ₗ (D : Coord 3 →ₗ[ℝ] Coord 3)) := by
    rw [Manifold.planeDet, ContinuousLinearMap.det, ← LinearMap.det_comp]
    rfl
  have h2 : e.toLinearMap ∘ₗ (T' : Coord 3 →ₗ[ℝ] ℝ × ℂ) ∘ₗ (D : Coord 3 →ₗ[ℝ] Coord 3) =
      (e.toLinearMap ∘ₗ (K : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) ∘ₗ e.symm.toLinearMap) ∘ₗ
        (e.toLinearMap ∘ₗ (T : Coord 3 →ₗ[ℝ] ℝ × ℂ)) := by
    refine LinearMap.ext fun v => ?_
    simp [hK v]
  rw [h1, h2, LinearMap.det_comp, Manifold.planeDet]
  congr 1
  rw [show (e.toLinearMap ∘ₗ (K : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) ∘ₗ e.symm.toLinearMap) =
    coordBasis.equivFun.symm.toLinearMap ∘ₗ (Manifold.planeTriple.toLinearMap ∘ₗ
      (K : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) ∘ₗ Manifold.planeTriple.symm.toLinearMap) ∘ₗ
        coordBasis.equivFun.symm.symm.toLinearMap from rfl, LinearMap.det_conj,
    ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  have hI : (⟨0, 1⟩ : ℂ) = Complex.I := rfl
  have h1' : (⟨1, 0⟩ : ℂ) = 1 := rfl
  have h0 : (⟨0, 0⟩ : ℂ) = 0 := rfl
  simp [LinearMap.toMatrix'_apply, Manifold.planeTriple, hfst, hI, h1', h0]
  ring

/-- A change between the charts of the fibre is smooth with positive Jacobian. -/
theorem contDiffAt_surfaceChange (Φ : LevelChart A θ) (hA : A.IsOriented)
    (hθ : ∀ m, ‖θ m‖ = 1) {base base' : {m // θ m = 1}} {z : ℂ}
    (hz : z ∈ ((Ψ.surfaceChart hθ base).symm.trans (Φ.surfaceChart hθ base')).source) :
    ContDiffAt ℝ ∞ (Φ.surfaceChart hθ base' ∘ (Ψ.surfaceChart hθ base).symm) z ∧
      0 < (fderiv ℝ (Φ.surfaceChart hθ base' ∘ (Ψ.surfaceChart hθ base).symm) z).det := by
  obtain ⟨hzt, hzs⟩ := hz
  have hzt' : ((0 : ℝ), z) ∈ Ψ.coord.target := hzt
  set m := Ψ.coord.symm (0, z) with hm
  have hmval : ((Ψ.surfaceChart hθ base).symm z).1 = m := Ψ.surfaceChart_symm_val hθ hzt
  have hmΦ : m ∈ Φ.coord.source := hmval ▸ hzs
  obtain ⟨hxΨ, hex⟩ := Ψ.mem_coord_source (Ψ.coord.map_target hzt')
  obtain ⟨hxΦ, hey⟩ := Φ.mem_coord_source hmΦ
  set x := Ψ.param.symm m with hx
  set y := Φ.param.symm m with hy
  have hxd := Ψ.source_subset (Ψ.map_source hxΨ)
  have hyd := Φ.source_subset (Φ.map_source hxΦ)
  obtain ⟨U, ψ, hU, hxU, hUi, hψx, hψj, hψ, hch⟩ :=
    A.exists_lift Ψ.index Φ.index x hxd y hyd (hex.trans hey.symm)
  have hψat : ContDiffAt ℝ ∞ ψ x := hψ.contDiffAt (hU.mem_nhds hxU)
  have hsymm0 : Ψ.map.symm (0, z) = x := by
    have h1 : Ψ.coord m = (0, z) := Ψ.coord.right_inv hzt'
    have h2 : Ψ.map x = (0, z) := h1
    rw [← h2, Ψ.map.left_inv hxΨ]
  set G : ℝ × ℂ → ℝ × ℂ := fun q =>
    ((θ (A.chart Φ.index (ψ (Ψ.map.symm q)))).im, Φ.plane (ψ (Ψ.map.symm q))) with hG
  have htgt : ((0 : ℝ), z) ∈ Ψ.map.target := by
    rw [← show Ψ.map x = (0, z) from Ψ.coord.right_inv hzt']
    exact Ψ.map.map_source hxΨ
  have hsymm : ContDiffAt ℝ ∞ Ψ.map.symm (0, z) :=
    Ψ.contDiffOn_symm.contDiffAt (Ψ.map.open_target.mem_nhds htgt)
  have hF : ContDiffAt ℝ ∞ (fun x => ((θ (A.chart Φ.index x)).im, Φ.plane x)) (ψ x) := by
    rw [hψx]
    exact (Φ.contDiffOn_fst.contDiffAt (Φ.map.open_source.mem_nhds hxΦ)).prodMk
      Φ.plane.contDiff.contDiffAt
  have hGc : ContDiffAt ℝ ∞ G (0, z) := by
    have h1 : ContDiffAt ℝ ∞ (ψ ∘ Ψ.map.symm) (0, z) :=
      ContDiffAt.comp _ (hsymm0 ▸ hψat) hsymm
    exact ContDiffAt.comp (g := fun x => ((θ (A.chart Φ.index x)).im, Φ.plane x)) _
      (by simpa [hsymm0] using hF) h1
  -- near `(0, z)` the first coordinate is unchanged
  have hU' : ∀ᶠ q in 𝓝 ((0 : ℝ), z),
      q ∈ Ψ.map.target ∧ Ψ.map.symm q ∈ U ∧ ψ (Ψ.map.symm q) ∈ Φ.map.source := by
    refine (Ψ.map.open_target.eventually_mem htgt).and ((hsymm.continuousAt.eventually
      (hU.eventually_mem (hsymm0.symm ▸ hxU))).and ?_)
    have h1 : ContinuousAt (ψ ∘ Ψ.map.symm) (0, z) :=
      ContinuousAt.comp (hsymm0.symm ▸ hψat.continuousAt) hsymm.continuousAt
    exact h1.eventually (Φ.map.open_source.eventually_mem (by
      show ψ (Ψ.map.symm (0, z)) ∈ _
      rw [hsymm0, hψx]
      exact hxΦ))
  have hfst : (fun q => (G q).1) =ᶠ[𝓝 ((0 : ℝ), z)] fun q => q.1 := by
    filter_upwards [hU'] with q hq
    show (θ (A.chart Φ.index (ψ (Ψ.map.symm q)))).im = q.1
    rw [hch _ hq.2.1]
    have h := congrArg Prod.fst (Ψ.map.right_inv hq.1)
    rwa [Ψ.map_eq _ (Ψ.map.map_target hq.1)] at h
  have hloc : Φ.surfaceChart hθ base' ∘ (Ψ.surfaceChart hθ base).symm =ᶠ[𝓝 z]
      fun z' => (G (0, z')).2 := by
    filter_upwards [(Ψ.surfaceChart hθ base).open_target.mem_nhds hzt,
      (Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually hU'] with z' hz' hq
    show (Φ.coord ((Ψ.surfaceChart hθ base).symm z').1).2 = _
    rw [Ψ.surfaceChart_symm_val hθ hz']
    have hm' : Ψ.coord.symm (0, z') = A.chart Φ.index (ψ (Ψ.map.symm (0, z'))) := by
      rw [hch _ hq.2.1]
      exact Ψ.param_eq _ (Ψ.map_source (Ψ.map.map_target hq.1))
    have hΦs : Φ.param (ψ (Ψ.map.symm (0, z'))) = Ψ.coord.symm (0, z') := by
      rw [hm', Φ.param_eq _ (Φ.map_source hq.2.2)]
    show (Φ.map (Φ.param.symm (Ψ.coord.symm (0, z')))).2 = _
    rw [← hΦs, Φ.param.left_inv (Φ.map_source hq.2.2), Φ.map_eq _ hq.2.2]
  have hcomp : ContDiffAt ℝ ∞ (fun z' => (G (0, z')).2) z :=
    (hGc.comp z (contDiff_prodMk_right (0 : ℝ)).contDiffAt).snd
  refine ⟨hcomp.congr_of_eventuallyEq hloc, ?_⟩
  rw [hloc.fderiv_eq]
  -- the differential of `G`
  set K : ℝ × ℂ →L[ℝ] ℝ × ℂ := fderiv ℝ G (0, z) with hK
  have hKd : HasFDerivAt G K (0, z) := (hGc.differentiableAt (by simp)).hasFDerivAt
  have hK1 : ∀ q, (K q).1 = q.1 := fun q => by
    have h1 := (hKd.fst.congr_of_eventuallyEq hfst.symm).unique
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := ((0 : ℝ), z)))
    exact ContinuousLinearMap.ext_iff.1 h1 q
  have hd : fderiv ℝ (fun z' => (G (0, z')).2) z =
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp K).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) :=
    ((hKd.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) z)).snd).fderiv
  set S := fderiv ℝ (fun z' => (G (0, z')).2) z
  have hdetS : S.det = (S 1).re * (S Complex.I).im - (S 1).im * (S Complex.I).re := by
    show LinearMap.det (S : ℂ →ₗ[ℝ] ℂ) = _
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI]
    ring
  rw [hdetS, hd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.coe_snd']
  -- the chain rule in the chart of `Ψ`
  set T := (fderiv ℝ (fun x => (θ (A.chart Ψ.index x)).im) x).prod Ψ.plane
  set T' := (fderiv ℝ (fun x => (θ (A.chart Φ.index x)).im) y).prod Φ.plane
  have hTd : HasFDerivAt (fun x => ((θ (A.chart Ψ.index x)).im, Ψ.plane x)) T x :=
    ((Ψ.contDiffOn_fst.contDiffAt (Ψ.map.open_source.mem_nhds hxΨ)).differentiableAt
      (by simp)).hasFDerivAt.prodMk Ψ.plane.hasFDerivAt
  have hT'd : HasFDerivAt (fun x => ((θ (A.chart Φ.index x)).im, Φ.plane x)) T' (ψ x) := by
    rw [hψx]
    exact ((Φ.contDiffOn_fst.contDiffAt (Φ.map.open_source.mem_nhds hxΦ)).differentiableAt
      (by simp)).hasFDerivAt.prodMk Φ.plane.hasFDerivAt
  have hval : ((θ (A.chart Ψ.index x)).im, Ψ.plane x) = ((0 : ℝ), z) := by
    rw [← Ψ.map_eq _ hxΨ]
    exact Ψ.coord.right_inv hzt'
  have hchain : ∀ v, K (T v) = T' (fderiv ℝ ψ x v) := by
    intro v
    have hKd' : HasFDerivAt G K ((θ (A.chart Ψ.index x)).im, Ψ.plane x) := by rw [hval]; exact hKd
    have h1 := hKd'.comp x hTd
    have h2 := hT'd.comp x (hψat.differentiableAt (by simp)).hasFDerivAt
    have he : G ∘ (fun x => ((θ (A.chart Ψ.index x)).im, Ψ.plane x)) =ᶠ[𝓝 x]
        (fun x => ((θ (A.chart Φ.index x)).im, Φ.plane x)) ∘ ψ := by
      filter_upwards [Ψ.map.open_source.mem_nhds hxΨ] with x' hx'
      simp only [Function.comp_apply, ← Ψ.map_eq _ hx', hG, Ψ.map.left_inv hx']
    exact ContinuousLinearMap.ext_iff.1 ((h1.congr_of_eventuallyEq he.symm).unique h2) v
  have key := planeDet_mul_jacobian hchain hK1
  have hpos : 0 < Manifold.planeDet coordBasis T' * (fderiv ℝ ψ x).det := by
    refine mul_pos (Φ.det_pos _ hxΦ) ?_
    have h := hA Ψ.index Φ.index U ψ ⟨hU, hUi, hψj, hψ, hch⟩ x hxU
    have e : (fderiv ℝ ψ x).det = (jacobian ψ x).det := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix coordBasis]
      congr 1
    rwa [e]
  rw [← key] at hpos
  exact pos_of_mul_pos_left hpos (Ψ.det_pos _ hxΨ).le

end LevelChart

/-- Near each point of a regular fibre there are such coordinates. -/
theorem exists_levelChart (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ)
    (hreg : ∀ m, θ m = 1 → Manifold.angularForm I θ m ≠ 0) {p : M} (hp : θ p = 1) :
    ∃ Ψ : LevelChart A θ, p ∈ Ψ.coord.source := by
  obtain ⟨i, x, hx, hxp⟩ := A.exists_chart p
  have hfree : ∀ {y}, y ∈ A.domain i → IsFree (A.axes i) y := fun {y} hy =>
    not_not.1 fun h => (A.chart_mem_iff i y hy).2 h
  obtain ⟨W₀, hW₀, hinj₀⟩ := Marking.exists_injOn_chart (A := A) ⟨hx, hfree hx⟩
  set f : Coord 3 → ℝ := fun y => (θ (A.chart i y)).im with hf
  have hθc : ∀ y ∈ A.domain i,
      ContMDiffAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, ℂ) ∞ (θ ∘ A.chart i) y := fun y hy =>
    (hθ (A.chart i y)).comp y (A.contMDiffAt_chart i y hy (hfree hy))
  have hfs : ContDiffOn ℝ ∞ f (A.domain i) := fun y hy =>
    (Complex.imCLM.contDiff.contDiffAt.comp y (hθc y hy).contDiffAt).contDiffWithinAt
  have hD : fderiv ℝ f x ≠ 0 := by
    intro h0
    refine hreg p hp (ContinuousAlternatingMap.ext fun v => ?_)
    obtain ⟨u, hu⟩ := (A.bijective_mfderiv i x hx (hfree hx)).2
      (show TangentSpace I (A.chart i x) from (v 0 : E))
    have hθd : MDifferentiableAt I 𝓘(ℝ, ℂ) θ (A.chart i x) :=
      (hθ _).mdifferentiableAt (by simp)
    have hcd : MDifferentiableAt 𝓘(ℝ, Coord 3) I (A.chart i) x :=
      (A.contMDiffAt_chart i x hx (hfree hx)).mdifferentiableAt (by simp)
    have h1 : fderiv ℝ f x u =
        ((show E →L[ℝ] ℂ from mfderiv I 𝓘(ℝ, ℂ) θ (A.chart i x)) (v 0)).im := by
      have hd : DifferentiableAt ℝ (θ ∘ A.chart i) x :=
        ((hθc x hx).contDiffAt).differentiableAt (by simp)
      rw [show f = Complex.imCLM ∘ (θ ∘ A.chart i) from rfl,
        fderiv_comp x Complex.imCLM.differentiableAt hd, ContinuousLinearMap.fderiv,
        ← mfderiv_eq_fderiv, mfderiv_comp x hθd hcd]
      exact congrArg (fun t => ((show E →L[ℝ] ℂ from mfderiv I 𝓘(ℝ, ℂ) θ (A.chart i x)) t).im) hu
    rw [h0, hxp] at h1
    show (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ p) *
      (show E →L[ℝ] ℂ from mfderiv I 𝓘(ℝ, ℂ) θ p) (v 0)).im = 0
    rw [hp, map_one, one_mul]
    refine mul_eq_zero_of_right _ h1.symm
  obtain ⟨L, hL⟩ := Manifold.exists_planeDet_pos coordBasis hD
  set F : Coord 3 → ℝ × ℂ := fun y => (f y, L y) with hF
  have hFs : ContDiffOn ℝ ∞ F (A.domain i) := hfs.prodMk L.contDiff.contDiffOn
  have hFd : ∀ y ∈ A.domain i, fderiv ℝ F y = (fderiv ℝ f y).prod L := fun y hy =>
    (((hfs.contDiffAt ((A.isOpen_domain i).mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt.prodMk L.hasFDerivAt).fderiv
  have hFx : ContDiffAt ℝ ∞ F x := hFs.contDiffAt ((A.isOpen_domain i).mem_nhds hx)
  obtain ⟨T, hT⟩ := Manifold.exists_equiv_of_planeDet_ne_zero coordBasis hL.ne'
  have hd : HasFDerivAt F (T : Coord 3 →L[ℝ] ℝ × ℂ) x := by
    rw [hT, ← hFd x hx]
    exact (hFx.differentiableAt (by simp)).hasFDerivAt
  set Φ₀ := hFx.toOpenPartialHomeomorph F hd (by simp)
  set V : Set (Coord 3) := interior W₀ ∩ (A.domain i ∩ {y | 0 < (θ (A.chart i y)).re ∧
    0 < Manifold.planeDet coordBasis (fderiv ℝ F y)}) with hVdef
  have hV : IsOpen V := by
    have e : V = interior W₀ ∩ ((A.domain i ∩ (fun y => (θ (A.chart i y)).re) ⁻¹' Ioi 0) ∩
        (A.domain i ∩ (fun y => Manifold.planeDet coordBasis (fderiv ℝ F y)) ⁻¹' Ioi 0)) := by
      ext y
      simp [hVdef]
      tauto
    rw [e]
    refine isOpen_interior.inter (IsOpen.inter ?_ ?_)
    · exact (Complex.continuous_re.comp_continuousOn (hθ.continuous.comp_continuousOn
        (A.continuousOn_chart i))).isOpen_inter_preimage (A.isOpen_domain i) isOpen_Ioi
    · exact ((Manifold.continuous_planeDet coordBasis).comp_continuousOn
        (hFs.continuousOn_fderiv_of_isOpen (A.isOpen_domain i) (by simp))).isOpen_inter_preimage
          (A.isOpen_domain i) isOpen_Ioi
  have hxV : x ∈ V := ⟨mem_interior_iff_mem_nhds.2 hW₀, hx, by simp [hxp, hp],
    by rw [hFd x hx]; exact hL⟩
  have hVi : InjOn (A.chart i) V := hinj₀.mono (show V ⊆ W₀ ∩ A.domain i from fun y hy => ⟨interior_subset hy.1, hy.2.1⟩)
  set e := chartHomeo A i hV (fun y hy => hy.2.1) hVi
  set Φ := Φ₀.restrOpen V hV
  have hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target := by
    intro q hq
    have hy : Φ.symm q ∈ Φ.source := Φ.map_target hq
    obtain ⟨T', hT'⟩ :=
      Manifold.exists_equiv_of_planeDet_ne_zero coordBasis hy.2.2.2.2.ne'
    refine (Φ.contDiffAt_symm hq (f₀' := T') ?_ ?_).contDiffWithinAt
    · rw [hT']
      exact ((hFs.contDiffAt ((A.isOpen_domain i).mem_nhds hy.2.2.1)).differentiableAt
        (by simp)).hasFDerivAt
    · exact hFs.contDiffAt ((A.isOpen_domain i).mem_nhds hy.2.2.1)
  refine ⟨⟨i, L, e, fun y _ => rfl, fun y hy => hy.2.1, Φ, fun y hy => hy.2,
    fun y _ => rfl, fun y hy => hy.2.2.2.1, hΦs, hfs.mono fun y hy => hy.2.2.1,
    fun y hy => ?_⟩, ?_⟩
  · rw [← hFd y hy.2.2.1]
    exact hy.2.2.2.2
  · have he : x ∈ e.source := hxV
    refine ⟨?_, ?_⟩
    · rw [← hxp]
      exact e.map_source he
    · show e.symm p ∈ Φ.source
      rw [← hxp, show A.chart i x = e x from rfl, e.left_inv he]
      exact ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hFx hd (by simp), hxV⟩

/-- **A regular fibre of a map to the circle is a Riemann surface.** -/
theorem exists_riemannSurface_fibre [T2Space M] [CompactSpace M] (hA : A.IsOriented)
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ m, ‖θ m‖ = 1)
    (hreg : ∀ m, θ m = 1 → Manifold.angularForm I θ m ≠ 0) :
    ∃ _ : ChartedSpace ℂ {m // θ m = 1}, RiemannSurface {m // θ m = 1} := by
  choose Ψ hΨ using fun q : {m // θ m = 1} => exists_levelChart (A := A) hθ hreg q.2
  have : CompactSpace {m // θ m = 1} :=
    isCompact_iff_compactSpace.1 (isClosed_eq hθ.continuous continuous_const).isCompact
  have hchange := fun p q : {m // θ m = 1} => fun z =>
    (Ψ p).contDiffAt_surfaceChange (base := p) (base' := q) (z := z) (Ψ q) hA hθ1
  obtain ⟨cs, hR, -⟩ := Manifold.exists_riemannSurface_of_positiveCharts
    (fun q => (Ψ q).surfaceChart hθ1 q) hΨ
    (fun p q z hz => (hchange p q z hz).1.contDiffWithinAt) fun p q z hz => (hchange p q z hz).2
  exact ⟨cs, hR⟩

end GaugeAnalysis
