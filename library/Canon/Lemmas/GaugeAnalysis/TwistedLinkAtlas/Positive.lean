/-
Positive parametrisations of an oriented three-manifold.
-/
import Canon.InstantonFloer.Webs.Bifold
import Canon.Manifold.ChartFrame
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Lemmas.Manifold.Integral.Frame
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Positive parametrisations

The sign of a parametrisation of an oriented three-manifold is that of the image of the standard
frame.  A change of parameters multiplies it by the sign of its determinant, so the sign is
locally constant where the derivative is bijective, and near each point some chart or its
composite with a reflection is positive.

## Main results

* `GaugeAnalysis.TwistedLinkAtlas.sign_comp`: changes of parameters.
* `GaugeAnalysis.TwistedLinkAtlas.exists_isPosChart`: positive charts through any chart.
* `GaugeAnalysis.TwistedLinkAtlas.IsPosChart.det_change_pos`: their changes preserve orientation.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module InstantonWeb

noncomputable section

namespace GaugeAnalysis.TwistedLinkAtlas

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord 3) Y] [IsManifold (𝓡 3) ∞ Y]
  (o : Manifold.Orientation (𝓡 3) Y)

/-- The standard basis, indexed by the rank of three-space. -/
def stdBasis : Basis (Fin (finrank ℝ (Coord 3))) ℝ (Coord 3) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin).symm

theorem stdBasis_apply (k : Fin (finrank ℝ (Coord 3))) :
    stdBasis k = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ) := by
  simp [stdBasis]

/-- The sign of the image of the standard frame by the map `g` at `r`. -/
def sgnAt (g : Coord 3 → Y) (r : Coord 3) : ℝ :=
  Manifold.frameSign (o.toFun (g r)) fun k => mfderiv (𝓡 3) (𝓡 3) g r (stdBasis k)

theorem sgnAt_eq (g : Coord 3 → Y) (r : Coord 3) : sgnAt o g r = 1 ∨ sgnAt o g r = -1 := by
  unfold sgnAt Manifold.frameSign
  split_ifs <;> simp

/-- A change of parameters multiplies the sign by that of its determinant. -/
theorem sign_comp {g g' : Coord 3 → Y} {ψ : Coord 3 → Coord 3} {r : Coord 3}
    (e : g' =ᶠ[𝓝 r] g ∘ ψ) (hg : MDifferentiableAt (𝓡 3) (𝓡 3) g (ψ r))
    (hbij : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) g (ψ r))) (hψ : DifferentiableAt ℝ ψ r)
    (hd : (fderiv ℝ ψ r).det ≠ 0) :
    sgnAt o g' r = SignType.sign (fderiv ℝ ψ r).det * sgnAt o g (ψ r) := by
  let L : Coord 3 →ₗ[ℝ] TangentSpace (𝓡 3) (g (ψ r)) :=
    { toFun := fun v => mfderiv (𝓡 3) (𝓡 3) g (ψ r) v
      map_add' := map_add _
      map_smul' := map_smul _ }
  let D : Coord 3 ≃ₗ[ℝ] TangentSpace (𝓡 3) (g (ψ r)) := LinearEquiv.ofBijective L hbij
  have h' : sgnAt o g' r = Manifold.frameSign (o.toFun (g (ψ r)))
      (⇑D ∘ (⇑(fderiv ℝ ψ r : Coord 3 →ₗ[ℝ] Coord 3) ∘ ⇑stdBasis)) := by
    unfold sgnAt
    rw [e.mfderiv_eq, mfderiv_comp r hg hψ.mdifferentiableAt, mfderiv_eq_fderiv,
      show g' r = g (ψ r) from e.self_of_nhds]
    rfl
  have key : ∀ v : Fin (finrank ℝ (Coord 3)) → Coord 3,
      Manifold.frameSign (o.toFun (g (ψ r))) (⇑D ∘ v) =
        Manifold.frameSign (_root_.Orientation.map _ D.symm (o.toFun (g (ψ r)))) v := fun v => by
    conv_lhs => rw [← Manifold.frameSign_map D.symm]
    congr 1
    funext k
    simp
  rw [h', key, Manifold.frameSign_comp_basis _ _ _ hd, ← key]
  rfl

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivative of a local parametrisation of the manifold is bijective. -/
theorem bijective_mfderiv_symm {φ : OpenPartialHomeomorph Y (Coord 3)}
    (h : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source)
    (h' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target) {r : Coord 3} (hr : r ∈ φ.target) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) φ.symm r) :=
  (OpenPartialHomeomorph.MDifferentiable.symm
    ⟨h.mdifferentiableOn (by simp), h'.mdifferentiableOn (by simp)⟩).mfderiv_bijective hr

/-- The determinant of a bijective endomorphism is not zero. -/
theorem det_ne_zero_of_bijective {L : Coord 3 →L[ℝ] Coord 3} (h : Function.Bijective L) :
    L.det ≠ 0 :=
  (LinearEquiv.ofBijective (L : Coord 3 →ₗ[ℝ] Coord 3) h).isUnit_det'.ne_zero

/-- Near a point the sign of a parametrisation is constant. -/
theorem eventually_sgnAt_eq {g : Coord 3 → Y} {U : Set (Coord 3)} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g U)
    (hbij : ∀ r ∈ U, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) g r)) {r : Coord 3} (hr : r ∈ U) :
    ∀ᶠ q in 𝓝 r, sgnAt o g q = sgnAt o g r := by
  set c := chartAt (Coord 3) (g r) with hc
  have hcs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ c c.source := contMDiffOn_chart
  have hct : ContMDiffOn (𝓡 3) (𝓡 3) ∞ c.symm c.target := contMDiffOn_chart_symm
  let ψ : Coord 3 → Coord 3 := c ∘ g
  let V := U ∩ g ⁻¹' c.source
  have hV : IsOpen V := hg.continuousOn.isOpen_inter_preimage hU c.open_source
  have hrV : r ∈ V := ⟨hr, mem_chart_source _ _⟩
  have hψ : ContDiffOn ℝ ∞ ψ V :=
    contMDiffOn_iff_contDiffOn.1 (hcs.comp (hg.mono inter_subset_left) fun q hq => hq.2)
  have hdet : ∀ q ∈ V, (fderiv ℝ ψ q).det ≠ 0 := fun q hq => by
    refine det_ne_zero_of_bijective ?_
    have h1 := mfderiv_comp (g := c) q ((hcs.mdifferentiableOn (by simp)).mdifferentiableAt
      (c.open_source.mem_nhds hq.2)) ((hg.mdifferentiableOn (by simp)).mdifferentiableAt
        (hU.mem_nhds hq.1))
    rw [← mfderiv_eq_fderiv]
    rw [h1]
    exact ((show c.MDifferentiable (𝓡 3) (𝓡 3) from
      ⟨hcs.mdifferentiableOn (by simp), hct.mdifferentiableOn (by simp)⟩).mfderiv_bijective
        hq.2).comp (hbij q hq.1)
  have hsgn : ∀ q ∈ V, sgnAt o g q =
      SignType.sign (fderiv ℝ ψ q).det * sgnAt o c.symm (ψ q) := fun q hq => by
    refine sign_comp o ?_ ((hct.mdifferentiableOn (by simp)).mdifferentiableAt
      (c.open_target.mem_nhds (c.map_source hq.2))) (bijective_mfderiv_symm hcs hct
        (c.map_source hq.2)) ((hψ.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hq))
      (hdet q hq)
    filter_upwards [hV.mem_nhds hq] with p hp
    exact (c.left_inv hp.2).symm
  -- in the chart the frame is that of the chart in another basis
  let T : Coord 3 →ₗ[ℝ] Coord 3 :=
    ((finBasis ℝ (Coord 3)).equiv stdBasis (Equiv.refl _)).toLinearMap
  have hT : LinearMap.det T ≠ 0 := (LinearEquiv.isUnit_det' _).ne_zero
  have hTb : ∀ k, stdBasis k = T (finBasis ℝ (Coord 3) k) := fun k => by simp [T]
  have hchart : ∀ y ∈ c.source, sgnAt o c.symm (c y) =
      Manifold.frameSign (o.toFun y) fun k =>
        tangentCoordChange (𝓡 3) (g r) y y (stdBasis k) := fun y hy => by
    have h1 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3) hy
    simp only [extChartAt, modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h1
    unfold sgnAt
    rw [c.left_inv hy]
    congr 1
    funext k
    have h1' : (mfderiv (𝓡 3) (𝓡 3) c.symm (c y) : Coord 3 →L[ℝ] Coord 3) =
        tangentCoordChange (𝓡 3) (g r) y y := h1
    exact DFunLike.congr_fun h1' (stdBasis k)
  have hevc : ∀ᶠ y in 𝓝 (g r), sgnAt o c.symm (c y) = sgnAt o c.symm (c (g r)) := by
    have hlin : ∀ y ∈ c.source, sgnAt o c.symm (c y) =
        SignType.sign (LinearMap.det T) *
          Manifold.frameSign (o.toFun y) (Manifold.chartFrame (𝓡 3) (g r) y) := fun y hy => by
      rw [hchart y hy]
      let A : Coord 3 ≃ₗ[ℝ] TangentSpace (𝓡 3) y :=
        LinearEquiv.ofBijective (tangentCoordChange (𝓡 3) (g r) y y).toLinearMap
          (by
            have h1 := bijective_mfderiv_symm hcs hct (c.map_source hy)
            have h2 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3) hy
            simp only [extChartAt, modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h2
            rw [← h2]
            exact h1)
      have key : ∀ v : Fin (finrank ℝ (Coord 3)) → Coord 3,
          Manifold.frameSign (o.toFun y) (⇑A ∘ v) =
            Manifold.frameSign (_root_.Orientation.map _ A.symm (o.toFun y)) v := fun v => by
        conv_lhs => rw [← Manifold.frameSign_map A.symm]
        congr 1
        funext k
        simp
      show Manifold.frameSign (o.toFun y) (⇑A ∘ ⇑stdBasis) = _
      rw [show ⇑stdBasis = ⇑T ∘ ⇑(finBasis ℝ (Coord 3)) from funext hTb, key,
        Manifold.frameSign_comp_basis _ _ _ hT, ← key]
      rfl
    filter_upwards [Manifold.frameSign_chartFrame_eventuallyEq (𝓡 3) o
      (mem_extChartAt_source (g r)), c.open_source.mem_nhds (mem_chart_source _ _)] with y h1 h2
    rw [hlin y h2, hlin _ (mem_chart_source _ _), h1]
  have hd0 : ∀ᶠ q in 𝓝 r, SignType.sign (fderiv ℝ ψ q).det =
      SignType.sign (fderiv ℝ ψ r).det := by
    have hcont : ContinuousAt (fun q => (fderiv ℝ ψ q).det) r :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        ((hψ.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt (hV.mem_nhds hrV))
    rcases lt_or_gt_of_ne (hdet r hrV) with hneg | hpos
    · filter_upwards [hcont.eventually_lt continuousAt_const hneg] with q hq
      rw [sign_neg hq, sign_neg hneg]
    · filter_upwards [continuousAt_const.eventually_lt hcont hpos] with q hq
      rw [sign_pos hq, sign_pos hpos]
  filter_upwards [hd0, hV.mem_nhds hrV, (hg.continuousOn.continuousAt (hU.mem_nhds hr)).eventually
    hevc] with q h1 h2 h3
  rw [hsgn q h2, hsgn r hrV, h1]
  exact congrArg _ h3

/-- A positive chart: smooth both ways, carrying the standard orientation to that of the
manifold. -/
structure IsPosChart (φ : OpenPartialHomeomorph Y (Coord 3)) : Prop where
  /-- It is smooth. -/
  smooth : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source
  /-- So is its inverse. -/
  smooth_symm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target
  /-- It is positive. -/
  pos : ∀ r ∈ φ.target, sgnAt o φ.symm r = 1

variable {o}

theorem IsPosChart.restr {φ : OpenPartialHomeomorph Y (Coord 3)} (h : IsPosChart o φ) {s : Set Y}
    (hs : IsOpen s) : IsPosChart o (φ.restrOpen s hs) :=
  ⟨h.smooth.mono fun _ hy => hy.1, h.smooth_symm.mono fun _ hr => hr.1, fun r hr => h.pos r hr.1⟩

/-- The change between two positive charts has positive determinant. -/
theorem IsPosChart.det_change_pos {φ φ' : OpenPartialHomeomorph Y (Coord 3)}
    (h : IsPosChart o φ) (h' : IsPosChart o φ') {r : Coord 3} (hr : r ∈ φ.target)
    (hr' : φ.symm r ∈ φ'.source) : 0 < (fderiv ℝ (φ' ∘ φ.symm) r).det := by
  have hO : IsOpen (φ.target ∩ φ.symm ⁻¹' φ'.source) :=
    φ.isOpen_inter_preimage_symm φ'.open_source
  have hT : ContDiffOn ℝ ∞ (φ' ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' φ'.source) :=
    contMDiffOn_iff_contDiffOn.1
      (h'.smooth.comp (h.smooth_symm.mono inter_subset_left) fun q hq => hq.2)
  have hd := (hT.differentiableOn (by simp)).differentiableAt (hO.mem_nhds ⟨hr, hr'⟩)
  have hne : (fderiv ℝ (φ' ∘ φ.symm) r).det ≠ 0 := by
    refine det_ne_zero_of_bijective ?_
    have h1 := mfderiv_comp (g := φ') r ((h'.smooth.mdifferentiableOn (by simp)).mdifferentiableAt
      (φ'.open_source.mem_nhds hr')) ((h.smooth_symm.mdifferentiableOn (by simp)).mdifferentiableAt
        (φ.open_target.mem_nhds hr))
    rw [← mfderiv_eq_fderiv, h1]
    exact ((show φ'.MDifferentiable (𝓡 3) (𝓡 3) from ⟨h'.smooth.mdifferentiableOn (by simp),
      h'.smooth_symm.mdifferentiableOn (by simp)⟩).mfderiv_bijective hr').comp
        (bijective_mfderiv_symm h.smooth h.smooth_symm hr)
  have hs := sign_comp o (g := φ'.symm) (g' := φ.symm) (ψ := φ' ∘ φ.symm) (r := r)
    (by
      filter_upwards [hO.mem_nhds ⟨hr, hr'⟩] with q hq
      exact (φ'.left_inv hq.2).symm)
    ((h'.smooth_symm.mdifferentiableOn (by simp)).mdifferentiableAt
      (φ'.open_target.mem_nhds (φ'.map_source hr')))
    (bijective_mfderiv_symm h'.smooth h'.smooth_symm (φ'.map_source hr')) hd hne
  rw [h.pos r hr, Function.comp_apply, h'.pos _ (φ'.map_source hr'), mul_one] at hs
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [sign_neg hneg] at hs
    norm_num at hs
  · exact hpos

/-- The change of sign of one coordinate. -/
def flipCoord (k : Fin 3) (u : ℤˣ) : Coord 3 ≃L[ℝ] Coord 3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := signAct (Pi.mulSingle k u)
      map_add' := fun x y => by ext a; simp [signAct, mul_add]
      map_smul' := fun c x => by ext a; simp [signAct]; ring
      invFun := signAct (Pi.mulSingle k u)
      left_inv := fun x => by
        ext a
        rcases Int.units_eq_one_or u with rfl | rfl <;> by_cases ha : a = k <;> simp [signAct, ha]
      right_inv := fun x => by
        ext a
        rcases Int.units_eq_one_or u with rfl | rfl <;> by_cases ha : a = k <;> simp [signAct, ha] }

theorem det_flipCoord (k : Fin 3) (u : ℤˣ) :
    (flipCoord k u : Coord 3 →L[ℝ] Coord 3).det = (u : ℤ) := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  fin_cases k <;> simp [flipCoord, signAct, LinearMap.toMatrix_apply]

/-- Through each point of a chart there is a positive chart, equal to it or to it after the change
of sign of the coordinate `k`. -/
theorem exists_isPosChart {φ : OpenPartialHomeomorph Y (Coord 3)}
    (hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source)
    (ht : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target) {p : Y} (hp : p ∈ φ.source) (k : Fin 3) :
    ∃ φ' : OpenPartialHomeomorph Y (Coord 3), IsPosChart o φ' ∧ p ∈ φ'.source ∧
      φ'.source ⊆ φ.source ∧
      ∃ u : ℤˣ, ∀ q ∈ φ'.source, φ' q = signAct (Pi.mulSingle k u) (φ q) := by
  obtain ⟨u, hu⟩ : ∃ u : ℤˣ, sgnAt o φ.symm (φ p) = ((u : ℤ) : ℝ) := by
    rcases sgnAt_eq o φ.symm (φ p) with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  let F := flipCoord k u
  let φ₁ := φ.trans F.toHomeomorph.toOpenPartialHomeomorph
  have hs₁ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ₁ φ₁.source :=
    F.contDiff.contMDiff.comp_contMDiffOn (hs.mono fun _ hy => hy.1)
  have ht₁ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ₁.symm φ₁.target :=
    ht.comp F.symm.contDiff.contMDiff.contMDiffOn fun r hr => hr.2
  have hp₁ : p ∈ φ₁.source := ⟨hp, mem_univ _⟩
  have hsym : F.symm (φ₁ p) = φ p := F.symm_apply_apply _
  have hpos : sgnAt o φ₁.symm (φ₁ p) = 1 := by
    have h1 := sign_comp o (g := φ.symm) (g' := φ₁.symm) (ψ := F.symm) (r := φ₁ p)
      (Eventually.of_forall fun _ => rfl)
      (by
        rw [hsym]
        exact (ht.mdifferentiableOn (by simp)).mdifferentiableAt
          (φ.open_target.mem_nhds (φ.map_source hp)))
      (by rw [hsym]; exact bijective_mfderiv_symm hs ht (φ.map_source hp))
      F.symm.differentiableAt
      (by rw [F.symm.fderiv]; exact det_ne_zero_of_bijective F.symm.bijective)
    rw [h1, hsym, hu, F.symm.fderiv]
    have hdet : (F.symm : Coord 3 →L[ℝ] Coord 3).det = ((u : ℤ) : ℝ) := by
      rw [show (F.symm : Coord 3 →L[ℝ] Coord 3) = (F : Coord 3 →L[ℝ] Coord 3) from
        ContinuousLinearMap.ext fun _ => rfl]
      exact det_flipCoord k u
    rw [hdet]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [sign_neg]
  obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1
    (eventually_sgnAt_eq o φ₁.open_target ht₁
      (fun r hr => bijective_mfderiv_symm hs₁ ht₁ hr) (φ₁.map_source hp₁))
  have hW := φ₁.isOpen_inter_preimage hVo
  refine ⟨φ₁.restrOpen _ hW, ⟨hs₁.mono fun _ hy => hy.1, ht₁.mono fun _ hr => hr.1, ?_⟩,
    ⟨hp₁, hp₁, hpV⟩, fun _ hy => hy.1.1, u, fun q _ => rfl⟩
  intro r hr
  show sgnAt o φ₁.symm r = 1
  rw [← hpos]
  refine hV r ?_
  have h2 : φ₁ (φ₁.symm r) ∈ V := hr.2.2
  rwa [φ₁.right_inv hr.1] at h2

end GaugeAnalysis.TwistedLinkAtlas

end
