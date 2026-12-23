/-
The triangulation of the flat torus by two triangles is smooth.
-/
import Canon.Lemmas.Links2.PuncturedTriangulation.FlatTorus
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Published2.ManifoldOrientation.Induced
import Canon.Surface.IdealTriangulation.Smooth

/-!
# The two triangles of the flat torus are smooth

## Main results

* `Links2.PuncturedTriangulation.isSmooth_flatTorus`: the triangulation of the torus `ℝ² / ℤ²` by
  the two halves of the unit square is smooth for the standard orientation.
-/

open Manifold Surface
open scoped Manifold ContDiff Topology

namespace Links2.PuncturedTriangulation

/-- In the plane of its parameters, each triangle is an affine map that preserves orientation. -/
theorem isPosAffine_trianglePoint (f : Fin 2) :
    IsPosAffine fun p => trianglePoint f (planeToTriangle p) := by
  fin_cases f
  · refine ⟨!![1, 1; 0, 1], !₂[-1, 0], by simp [Matrix.det_fin_two_of], fun p => ?_⟩
    ext i
    fin_cases i <;>
      simp [trianglePoint, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, planeToTriangle]
    ring
  · refine ⟨!![-1, -1; 0, -1], !₂[1, 0], by simp [Matrix.det_fin_two_of], fun p => ?_⟩
    ext i
    fin_cases i <;>
      simp [trianglePoint, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, planeToTriangle]
    ring

/-- A map of the plane into an open subset of the torus that is, near a point, covered by an affine
map of the plane preserving orientation, sends the standard basis to a positive one. -/
theorem exists_basis_of_eventuallyEq {U : TopologicalSpace.Opens (FlatTorus 2)}
    {g : EuclideanSpace ℝ (Fin 2) → U} {Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hΦ : IsPosAffine Φ) {p : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ᶠ q in 𝓝 p, (g q : FlatTorus 2) = FlatTorus.proj (Φ q)) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ g p ∧
      ∃ b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) (g p)),
        (∀ i, b i = mfderiv (𝓡 2) (𝓡 2) g p (EuclideanSpace.single i (1 : ℝ))) ∧
        (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation =
          planeOrientation := by
  have hs : ContMDiffAt (𝓡 2) (𝓡 2) ∞ g p := by
    have h0 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun q => FlatTorus.proj (Φ q)) p :=
      ((FlatTorus.contMDiff_proj ∞).comp (hΦ.contDiff ∞).contMDiff) p
    exact contMDiffWithinAt_opens_iff.2 (h0.congr_of_eventuallyEq h)
  obtain ⟨L, hL, hd⟩ := hΦ.hasFDerivAt
  have hmd : mfderiv (𝓡 2) (𝓡 2) g p = L := by
    have h1 := mfderiv_comp p
      ((contMDiff_subtype_val (n := 1) (I := 𝓡 2) (U := U)).mdifferentiableAt one_ne_zero)
      (hs.mdifferentiableAt (by simp))
    have h2 : mfderiv (𝓡 2) (𝓡 2) (Subtype.val ∘ g) p =
        mfderiv (𝓡 2) (𝓡 2) (FlatTorus.proj ∘ Φ) p := Filter.EventuallyEq.mfderiv_eq h
    have h3 := mfderiv_comp p ((FlatTorus.contMDiff_proj 1 (Φ p)).mdifferentiableAt one_ne_zero)
      (hd p).differentiableAt.mdifferentiableAt
    rw [h2, h3, mfderiv_opens_subtype_val, FlatTorus.mfderiv_proj, mfderiv_eq_fderiv,
      (hd p).fderiv] at h1
    exact h1.symm
  refine ⟨hs, ?_⟩
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.equivOfDetNeZero
      (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hL.ne'
  let b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map A
  have h1 : ∀ i, b i = L (EuclideanSpace.single i 1) := by
    intro i
    rw [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  have hb : b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
      = ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).map A := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    simp [b]
  have h2 : (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation
      = planeOrientation := by
    rw [hb, Module.Basis.orientation_map]
    exact (_root_.Orientation.map_eq_iff_det_pos planeOrientation A (by simp)).2 hL
  exact ⟨b, fun i => (h1 i).trans (DFunLike.congr_fun hmd.symm _), h2⟩

/-- Without its vertex, the triangulation of the torus `ℝ² / ℤ²` by the two halves of the unit
square is smooth for the standard orientation. -/
theorem isSmooth_flatTorus :
    IdealTriangulation.IsSmooth (𝓡 2)
      (S := (⟨{0}ᶜ, flatTorus.isClosed_punctures.isOpen_compl⟩ :
        TopologicalSpace.Opens (FlatTorus 2)))
      (Published2.ManifoldOrientation.restrict (FlatTorus.orientation 2) _)
      flatTorus.toIdealTriangulation := by
  classical
  refine ⟨finrank_euclideanSpace_fin, fun f => ?_⟩
  let U : TopologicalSpace.Opens (FlatTorus 2) :=
    ⟨{0}ᶜ, flatTorus.isClosed_punctures.isOpen_compl⟩
  let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p => trianglePoint f (planeToTriangle p)
  have hΦ : IsPosAffine Φ := isPosAffine_trianglePoint f
  have hmem : ∀ p ∈ planeToTriangle ⁻¹' idealTriangle, FlatTorus.proj (Φ p) ∈ U := fun p hp =>
    (flatTorus.toIdealTriangulation.faceMap f ⟨planeToTriangle p, hp⟩).2
  have hp₀ : planeToTriangle !₂[1 / 3, 1 / 3] ∈ idealTriangle :=
    planeToTriangle_mem_of_pos fun i => by fin_cases i <;> simp [planeToTriangle]; norm_num
  let g : EuclideanSpace ℝ (Fin 2) → U := fun p =>
    if h : FlatTorus.proj (Φ p) ∈ U then ⟨_, h⟩ else ⟨_, hmem _ hp₀⟩
  have hg : ∀ p ∈ planeToTriangle ⁻¹' idealTriangle,
      ∀ᶠ q in 𝓝 p, (g q : FlatTorus 2) = FlatTorus.proj (Φ q) := fun p hp => by
    have hc : Continuous fun q => FlatTorus.proj (Φ q) :=
      FlatTorus.continuous_proj.comp (hΦ.contDiff ∞).continuous
    filter_upwards [(U.2.preimage hc).mem_nhds (hmem p hp)] with q hq
    exact congrArg Subtype.val (dif_pos hq)
  refine ⟨g, fun p hp => Subtype.ext (hg p hp).self_of_nhds, fun p hp =>
    (exists_basis_of_eventuallyEq hΦ (hg p hp)).1.contMDiffWithinAt, fun p hp => ?_⟩
  obtain ⟨hs, b, hb, ho⟩ := exists_basis_of_eventuallyEq hΦ (hg p hp)
  refine ⟨b, fun i => ?_, ?_⟩
  · rw [mfderivWithin_eq_mfderiv
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp))
      (hs.mdifferentiableAt (by simp))]
    exact hb i
  · have h : Published2.ManifoldOrientation.restrict (FlatTorus.orientation 2) U =
        (FlatTorus.orientation 2).restrictOpens U :=
      (Manifold.Orientation.eq_comap_of_preserves _ _
        ((FlatTorus.orientation 2).restrictOpens_preserves U)).symm
    refine ho.trans (Eq.trans ?_ (congrArg (fun o => o.toFun (g p)) h).symm)
    exact Module.Basis.orientation_reindex _ _

end Links2.PuncturedTriangulation
