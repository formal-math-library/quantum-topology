import Canon.Bridge.Proofs.MullerSkein.Triangulation
import Canon.Lemmas.QuantumTrace.Naturality.Triangle
import Canon.Lemmas.Surface.IdealRealization.ClosedFaces
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.FaceEdges
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.FaceRotation
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Factor

/-!
# The triangles of a cut surface and the faces of its triangulation

A marked surface cut into ideal triangles along the edges of a triangulation has one triangle for
each face. All of them are diffeomorphic to one ideal triangle, so that the projections of the cut
surface are the characteristic maps of the faces.

## Main results

* `Published.Links.TriangularDecomposition.exists_diffeomorph_pieces`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Published.Links.TriangularDecomposition

open Canon (MarkedSurface SurfaceGluing IdealTriangulation)

variable {S : MarkedSurface} {G : SurfaceGluing S} {Tr : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin Tr.numEdges}
  {F E : Type*} {Δ : Surface.IdealTriangulation S.punctured F E}
  {D : Type*} [TopologicalSpace D] {τ : Surface.IdealTriangulation D Unit (Fin 3)}
  {χ : F → D → S.punctured}

/-- The triangles of a cut surface lie over the faces of its triangulation. -/
theorem exists_lift_faces (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible Tr Tp π)
    (eF : Fin Tr.numFaces ≃ F) (hface : ∀ f, Tr.face f = Δ.markedFace (eF f))
    (hχ : Δ.IsFaceMapFamily τ χ) :
    ∃ (K : F ≃ Fin G.numPieces) (d : ∀ f, D → (G.piece (K f)).punctured),
      ∀ f, Continuous (d f) ∧ Injective (d f) ∧ ∀ x, G.proj (K f) (d f x) = χ f x := by
  obtain ⟨K, ψ, E, hK⟩ := SurfaceGluing.exists_pieces_over_faces htri hG
  set e₀ := (Surface.IdealTriangulation.isHomeomorph_faceMap_unit τ).homeomorph (τ.faceMap ())
  have he₀ : ∀ x, Surface.planeToTriangle (Surface.triangleToPlane (e₀.symm x).1) =
      (e₀.symm x).1 := fun x => Surface.planeToTriangle_triangleToPlane (e₀.symm x).2
  have hmem : ∀ x, Surface.triangleToPlane (e₀.symm x).1 ∈ Canon.truncatedTriangle := fun x => by
    have h : Surface.planeToTriangle (Surface.triangleToPlane (e₀.symm x).1) ∈
      Surface.idealTriangle := (he₀ x).symm ▸ (e₀.symm x).2
    refine ⟨Surface.mem_stdTriangle_of_mem h, ?_⟩
    rintro ⟨k, hk⟩
    exact Surface.IdealTriangulation.stdTriangleVertex_notMem k (hk ▸ h)
  refine ⟨eF.symm.trans K, fun f x => ψ (eF.symm f) (Surface.triangleToPlane (e₀.symm x).1),
    fun f => ⟨?_, fun x y hxy => ?_, fun x => Subtype.ext ?_⟩⟩
  · exact (hK _).1.comp_continuous
      (Surface.continuous_triangleToPlane.comp (continuous_subtype_val.comp e₀.symm.continuous))
      hmem
  · have h := SurfaceGluing.injOn_lift_face (hK (eF.symm f)).2.1 (E (eF.symm f)).injective
      (fun m => ((hK (eF.symm f)).2.2.1 m).2) (hmem x) (hmem y) hxy
    refine e₀.symm.injective (Subtype.ext ?_)
    rw [← he₀ x, ← he₀ y, h]
  · refine ((hK (eF.symm f)).2.1 _ (hmem x)).trans ?_
    have h : Surface.planeToTriangle (Surface.triangleToPlane (e₀.symm x).1) ∈
      Surface.idealTriangle := (he₀ x).symm ▸ (e₀.symm x).2
    rw [hface, eF.apply_symm_apply, Δ.markedFace_of_mem f h, ← hχ f]
    congr 2
    refine (congrArg (τ.faceMap ()) (Subtype.ext (he₀ x))).trans (e₀.apply_symm_apply x)

variable [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]

/-- A continuous map between surfaces that covers smooth maps of surfaces preserving the
orientations is smooth and preserves the orientations. -/
theorem contMDiff_and_preserves_of_comp {X Y Z : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] [IsManifold (𝓡∂ 2) ∞ Y] [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace 2) Z] [IsManifold (𝓡∂ 2) ∞ Z]
    {oX : Manifold.Orientation (𝓡∂ 2) X} {oY : Manifold.Orientation (𝓡∂ 2) Y}
    {oZ : Manifold.Orientation (𝓡∂ 2) Z} {p : X → Z} {q : Y → Z} {d : X → Y}
    (hp : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ p) (hq : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ q)
    (hpo : oX.Preserves oZ p) (hqo : oY.Preserves oZ q) (hd : Continuous d)
    (h : ∀ x, q (d x) = p x) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ d ∧ oX.Preserves oY d := by
  obtain rfl : q ∘ d = p := funext h
  have hs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ d := contMDiffOn_univ.1
    (Skein.contMDiffOn_of_comp hq (Skein.injective_mfderiv_of_preserves hqo) hd.continuousOn
      hp.contMDiffOn)
  exact ⟨hs, fun x => .of_comp_left (g := q) (hqo (d x)) (hpo x)
    (hq.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))⟩

/-- **The triangles of a cut surface are the faces of its triangulation.** They are diffeomorphic
to one triangle, so that the projections are the characteristic maps of the faces. -/
theorem exists_diffeomorph_pieces (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible Tr Tp π) (eF : Fin Tr.numFaces ≃ F)
    (hface : ∀ f, Tr.face f = Δ.markedFace (eF f)) {o₀ : Manifold.Orientation (𝓡∂ 2) D}
    (hΔ : Δ.IsSmooth (𝓡∂ 2) (.ofOther S.puncturedOrientation)) (hτ : τ.IsSmooth (𝓡∂ 2) o₀)
    (hχ : Δ.IsFaceMapFamily τ χ) :
    ∃ (K : F ≃ Fin G.numPieces) (d : ∀ f, D → (G.piece (K f)).punctured)
      (e : ∀ f, (G.piece (K f)).punctured → D), ∀ f,
      Skein.IsMarkedEmbedding o₀ (.ofOther (G.piece (K f)).puncturedOrientation)
        ((𝓡∂ 2).boundary D) ((𝓡∂ 2).boundary _) (d f) ∧
      Skein.IsMarkedEmbedding (.ofOther (G.piece (K f)).puncturedOrientation) o₀
        ((𝓡∂ 2).boundary _) ((𝓡∂ 2).boundary D) (e f) ∧
      (∀ x, e f (d f x) = x) ∧ (∀ y, d f (e f y) = y) ∧ ∀ x, G.proj (K f) (d f x) = χ f x := by
  obtain ⟨K, d, hd⟩ := exists_lift_faces htri hG eF hface hχ
  have hp : ∀ f, IsProperMap (d f) := fun f => by
    set e₀ := (Surface.IdealTriangulation.isHomeomorph_faceMap_unit τ).homeomorph (τ.faceMap ())
    refine isProperMap_of_comp_of_t2 (hd f).1 (G.proj_contMDiff (K f)).continuous ?_
    rw [show G.proj (K f) ∘ d f = Δ.faceMap f ∘ e₀.symm from funext fun x => by
      rw [comp_apply, (hd f).2.2, comp_apply, ← hχ f]
      exact congrArg (χ f) (e₀.apply_symm_apply x).symm]
    exact (isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨Δ.continuous_faceMap f,
      Δ.isClosedMap_faceMap f, fun y => (Δ.finite_preimage_faceMap f y).isCompact⟩).comp
      e₀.symm.isProperMap
  have hsurj : ∀ f, Surjective (d f) := fun f => range_eq_univ.1 <| eq_univ_of_forall fun y => by
    refine (hp f).isClosedMap.isClosed_range.closure_subset_iff.2 (fun z hz => ?_)
      (Canon.mem_closure_interior (J := 𝓡∂ 2) y)
    obtain ⟨⟨g, x⟩, hx⟩ := hχ.isQuotientMap.surjective (G.proj (K f) z)
    obtain ⟨h1, h2⟩ := Sigma.mk.inj (SurfaceGluing.eq_of_proj_eq (x := ⟨K f, z⟩)
      (y := ⟨K g, d g x⟩) (((hd g).2.2 x).trans hx).symm (G.proj_mem_offCut_of_isInteriorPoint hz))
    obtain rfl := K.injective h1
    exact ⟨x, (eq_of_heq h2).symm⟩
  let e f := (Equiv.ofBijective (d f) ⟨(hd f).2.1, hsurj f⟩).toHomeomorphOfContinuousClosed
    (hd f).1 (hp f).isClosedMap
  refine ⟨K, d, fun f => (e f).symm, fun f => ?_⟩
  have hχs := hχ.contMDiff hτ hΔ f
  have hχo := hχ.preserves hτ hΔ f
  have hpo := (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 (G.proj_orientation (K f))
  have h2 : ∀ y, d f ((e f).symm y) = y := (e f).apply_symm_apply
  obtain ⟨hs, ho⟩ := contMDiff_and_preserves_of_comp hχs (G.proj_contMDiff (K f)) hχo hpo
    (hd f).1 (hd f).2.2
  obtain ⟨hs', ho'⟩ := contMDiff_and_preserves_of_comp (G.proj_contMDiff (K f)) hχs hpo hχo
    (e f).symm.continuous fun y => by rw [← (hd f).2.2, h2]
  exact ⟨.of_inverse (e f).symm_apply_apply h2 hs hs' ho ho',
    .of_inverse h2 (e f).symm_apply_apply hs' hs ho' ho, (e f).symm_apply_apply, h2, (hd f).2.2⟩

end Published.Links.TriangularDecomposition
