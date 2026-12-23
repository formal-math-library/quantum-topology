/-
Positively oriented parametrisations of a surface by the plane.
-/
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.SignDet
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Positively oriented parametrisations of a surface

A map of the plane into an oriented surface is positive at a point when it carries the standard
orientation of the plane to that of the surface.  Read in positive coordinates this is the sign of
a determinant.

## Main definitions and results

* `FurtherTheory.ColouredRelExists.stdPlane`: the standard orientation of the plane.
* `FurtherTheory.ColouredRelExists.area`: the determinant of a map of the plane by columns.
* `FurtherTheory.ColouredRelExists.exists_positiveChart`: positive coordinates at a point.
* `FurtherTheory.ColouredRelExists.preservesAt_iff_area_pos`: the criterion.
* `FurtherTheory.ColouredRelExists.preservesAt_affine`: affine changes of the parameters.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace FurtherTheory.ColouredRelExists

/-- The standard orientation of the plane. -/
def stdPlane : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
    ((Basis.finTwoProd ℝ).reindex (finCongr (by simp))).orientation

/-- The determinant of a linear map of the plane, by columns. -/
def area (D : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ :=
  (D (1, 0)).1 * (D (0, 1)).2 - (D (1, 0)).2 * (D (0, 1)).1

/-- The area is the determinant. -/
theorem det_eq_area (D : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = area D := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [area, LinearMap.toMatrix_apply]
  ring

/-- A map of the plane to itself preserves the standard orientation exactly where its area is
positive. -/
theorem preservesAt_plane_iff {g : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ} :
    stdPlane.PreservesAt stdPlane g q ↔ 0 < area (fderiv ℝ g q) := by
  refine ⟨fun h => ?_, fun h => Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl
    rfl mfderiv_eq_fderiv (by rwa [det_eq_area])⟩
  rw [Manifold.Orientation.preservesAt_iff_carriesOrientation, mfderiv_eq_fderiv] at h
  let ω₀ : _root_.Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ))) := stdPlane.toFun q
  have h1 := (Manifold.carriesOrientation_iff_sign_det ω₀ ω₀ ω₀ (fderiv ℝ g q)).1 h
  rw [if_pos rfl, one_mul] at h1
  rw [← det_eq_area]
  exact sign_eq_one_iff.1 h1.symm

/-- A plane map of negative area reverses the standard orientation. -/
theorem preservesAt_plane_neg {g : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ}
    (h : area (fderiv ℝ g q) < 0) : stdPlane.PreservesAt (-stdPlane) g q :=
  Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl mfderiv_eq_fderiv
    (by rwa [det_eq_area])

/-- A translated diagonal change of the parameters has its determinant for area. -/
theorem hasFDerivAt_affine (a₀ a₁ b₀ b₁ : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => ((a₀ + a₁ * p.1, b₀ + b₁ * p.2) : ℝ × ℝ))
      ((a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b₁ • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
  ((hasFDerivAt_fst.const_mul a₁).const_add a₀).prodMk
    ((hasFDerivAt_snd.const_mul b₁).const_add b₀)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F)

/-- A positive map followed by an affine change of the parameters of the same sign. -/
theorem preservesAt_affine {Φ : ℝ × ℝ → F} {a₀ a₁ b₀ b₁ : ℝ} {q : ℝ × ℝ}
    (h : stdPlane.PreservesAt o Φ (a₀ + a₁ * q.1, b₀ + b₁ * q.2))
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ (a₀ + a₁ * q.1, b₀ + b₁ * q.2))
    (hab : 0 < a₁ * b₁) :
    stdPlane.PreservesAt o (fun p => Φ (a₀ + a₁ * p.1, b₀ + b₁ * p.2)) q := by
  have hd := hasFDerivAt_affine a₀ a₁ b₀ b₁ q
  refine Manifold.Orientation.PreservesAt.comp
    (f := fun p : ℝ × ℝ => ((a₀ + a₁ * p.1, b₀ + b₁ * p.2) : ℝ × ℝ)) h ?_ hΦ
    hd.differentiableAt.mdifferentiableAt
  rw [preservesAt_plane_iff, hd.fderiv]
  simpa [area] using hab

/-- A map reversing the orientation is turned positive by an affine change of the parameters of
negative sign. -/
theorem preservesAt_affine_neg {Φ : ℝ × ℝ → F} {a₀ a₁ b₀ b₁ : ℝ} {q : ℝ × ℝ}
    (h : stdPlane.PreservesAt (-o) Φ (a₀ + a₁ * q.1, b₀ + b₁ * q.2))
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ (a₀ + a₁ * q.1, b₀ + b₁ * q.2))
    (hab : a₁ * b₁ < 0) :
    stdPlane.PreservesAt o (fun p => Φ (a₀ + a₁ * p.1, b₀ + b₁ * p.2)) q := by
  have hd := hasFDerivAt_affine a₀ a₁ b₀ b₁ q
  have h' : (-stdPlane).PreservesAt o Φ (a₀ + a₁ * q.1, b₀ + b₁ * q.2) := by
    rw [← Manifold.Orientation.preservesAt_neg_neg_iff]
    convert h using 2
    exact Manifold.Orientation.ext fun x => neg_neg (stdPlane.toFun x)
  refine Manifold.Orientation.PreservesAt.comp
    (f := fun p : ℝ × ℝ => ((a₀ + a₁ * p.1, b₀ + b₁ * p.2) : ℝ × ℝ)) h' ?_ hΦ
    hd.differentiableAt.mdifferentiableAt
  refine preservesAt_plane_neg ?_
  rw [hd.fderiv]
  simpa [area] using hab

omit [IsManifold (𝓡 2) ∞ F] in
/-- A bijective differential for an injective one between planes. -/
theorem bijective_of_injective_mfderiv {Φ : ℝ × ℝ → F} {q : ℝ × ℝ}
    (h : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ q)) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ q) := by
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ q
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
    (by simp)).1 h⟩

/-- A positive map has injective differential. -/
theorem injective_of_preservesAt {Φ : ℝ × ℝ → F} {q : ℝ × ℝ}
    (h : stdPlane.PreservesAt o Φ q) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ q) := by
  obtain ⟨A, hA, -⟩ := h
  intro v w hvw
  exact A.injective (((hA v).trans hvw).trans (hA w).symm)

/-- **Positive coordinates.**  At each point there are coordinates whose inverse is positive on a
convex target. -/
theorem exists_positiveChart (p : F) :
    ∃ ψ : OpenPartialHomeomorph F (ℝ × ℝ), p ∈ ψ.source ∧
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ψ.symm ψ.target ∧
      ∀ z ∈ ψ.target, stdPlane.PreservesAt o ψ.symm z := by
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans
      ((LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv)
  set c := (chartAt (EuclideanSpace ℝ (Fin 2)) p).transHomeomorph L.toHomeomorph
  have hpc : p ∈ c.source := mem_chart_source _ p
  have hc : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ c c.source :=
    L.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_chart (x := p))
  have hc' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ c.symm c.target :=
    (contMDiffOn_chart_symm (x := p)).comp L.symm.contDiff.contMDiff.contMDiffOn fun z hz => hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (c.open_target.mem_nhds (c.map_source hpc))
  set c₁ := (c.symm.restrOpen (Metric.ball (c p) r) Metric.isOpen_ball).symm
  have hp1 : p ∈ c₁.source := by
    have h1 : c.symm (c p) = p := c.left_inv hpc
    exact ⟨hpc, show c p ∈ Metric.ball (c p) r from Metric.mem_ball_self hr⟩
  have hc1 : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ c₁ c₁.source := hc.mono fun x hx => hx.1
  have hc1' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ c₁.symm c₁.target := hc'.mono fun z hz => hz.1
  have ht : c₁.target = Metric.ball (c p) r := by
    ext z
    exact ⟨fun hz => hz.2, fun hz => ⟨hball hz, hz⟩⟩
  have hbij : ∀ z ∈ c₁.target,
      Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) c₁.symm z) := fun z hz => by
    refine bijective_of_injective_mfderiv ?_
    have hsm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) c₁.symm z :=
      (hc1'.contMDiffAt (c₁.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
    have hm : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) c₁ (c₁.symm z) :=
      (hc1.contMDiffAt (c₁.open_source.mem_nhds (c₁.map_target hz))).mdifferentiableAt (by simp)
    have heq : (c₁ ∘ c₁.symm) =ᶠ[𝓝 z] id := by
      filter_upwards [c₁.open_target.mem_nhds hz] with w hw using c₁.right_inv hw
    have h1 := mfderiv_comp z hm hsm
    rw [heq.mfderiv_eq, mfderiv_id] at h1
    refine fun v w hvw => ?_
    have h2 := DFunLike.congr_fun h1 v
    have h3 := DFunLike.congr_fun h1 w
    simp only [ContinuousLinearMap.comp_apply] at h2 h3
    exact h2.trans ((congrArg _ hvw).trans h3.symm)
  have hpre : IsPreconnected c₁.target := ht ▸ (convex_ball _ _).isPreconnected
  have hC1 : ∀ z ∈ c₁.target, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 c₁.symm z := fun z hz =>
    (hc1'.contMDiffAt (c₁.open_target.mem_nhds hz)).of_le (by simp)
  rcases Manifold.Orientation.preservesAt_or_neg stdPlane o (hbij _ (c₁.map_source hp1)) with
    hpos | hneg
  · exact ⟨c₁, hp1, hc1, hc1', fun z hz =>
      hpos.of_isPreconnected hpre hC1 hbij (c₁.map_source hp1) hz⟩
  · let R : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
      (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
    refine ⟨c₁.transHomeomorph R.toHomeomorph, hp1, R.contDiff.contMDiff.comp_contMDiffOn hc1,
      hc1'.comp R.symm.contDiff.contMDiff.contMDiffOn fun z hz => hz, fun z hz => ?_⟩
    have hz' : R.symm z ∈ c₁.target := hz
    have hkey := hneg.of_isPreconnected hpre hC1 hbij (c₁.map_source hp1) hz'
    have h := preservesAt_affine_neg o (a₀ := 0) (a₁ := 1) (b₀ := 0) (b₁ := -1) (q := z)
      (Φ := c₁.symm)
      (by rw [show ((0 + 1 * z.1, 0 + -1 * z.2) : ℝ × ℝ) = R.symm z by simp [R]]; exact hkey)
      (by rw [show ((0 + 1 * z.1, 0 + -1 * z.2) : ℝ × ℝ) = R.symm z by simp [R]]
          exact ((hC1 _ hz').mdifferentiableAt one_ne_zero)) (by norm_num)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    show c₁.symm _ = c₁.symm (R.symm w)
    congr 1
    simp [R]

/-- Read in positive coordinates, a map is positive exactly where its area is. -/
theorem preservesAt_iff_area_pos {ψ : OpenPartialHomeomorph F (ℝ × ℝ)}
    (hψ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ ψ ψ.source)
    (hψ' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ψ.symm ψ.target)
    (hpos : ∀ z ∈ ψ.target, stdPlane.PreservesAt o ψ.symm z) {Φ : ℝ × ℝ → F} {q : ℝ × ℝ}
    (hq : Φ q ∈ ψ.source) (hΦ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ q) :
    stdPlane.PreservesAt o Φ q ↔ 0 < area (fderiv ℝ (ψ ∘ Φ) q) := by
  have hψd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ψ (Φ q) :=
    (hψ.contMDiffAt (ψ.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hψ'd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ.symm (ψ (Φ q)) :=
    (hψ'.contMDiffAt (ψ.open_target.mem_nhds (ψ.map_source hq))).mdifferentiableAt (by simp)
  have hsymm : stdPlane.PreservesAt o ψ.symm (ψ (Φ q)) := hpos _ (ψ.map_source hq)
  rw [← preservesAt_plane_iff]
  constructor
  · intro h
    have hid : stdPlane.PreservesAt stdPlane (ψ ∘ ψ.symm) (ψ (Φ q)) :=
      (stdPlane.preservesAt_id _).congr_of_eventuallyEq (by
        filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hq)] with w hw
        exact (ψ.right_inv hw).symm)
    have hψo := hsymm.of_comp_right hid (by rw [ψ.left_inv hq]; exact hψd) hψ'd
    rw [ψ.left_inv hq] at hψo
    exact hψo.comp h hψd hΦ
  · intro h
    refine (Manifold.Orientation.PreservesAt.comp (f := ψ ∘ Φ) hsymm h hψ'd
      (hψd.comp q hΦ)).congr_of_eventuallyEq ?_
    filter_upwards [hΦ.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hq)] with w hw
    exact ψ.left_inv hw

end FurtherTheory.ColouredRelExists
