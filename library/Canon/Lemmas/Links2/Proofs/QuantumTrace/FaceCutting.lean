/-
The surface of a triangulation, cut into its faces by the official characteristic maps.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.QuantumTrace.CrossTransverse
import Canon.Lemmas.Surface.TriangleDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceGluing

/-!
# Cutting a triangulated surface into official faces

Let an ideal triangulation of the proofs and a smooth official one have the same edges and the same
sides. The official characteristic maps of the faces, read on the disc with three marked points, cut
the surface along its interior edges in the sense of the proofs.

## Main definitions

* `Published2.Links.FaceCutting.gluing`: the surface as glued from these triangles.

## Main results

* `Published2.Links.FaceCutting.isCompatible_gluing`: the triangulations of the pieces assemble to
  the given one.
-/

open Set Canon Canon.SmoothDisc
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FaceCutting

variable {M : MarkedSurface} (T : Canon.IdealTriangulation M)
  {lam : Surface.IdealTriangulation M.punctured (Fin T.numFaces) (Fin T.numEdges)}
  {τ : Surface.IdealTriangulation (discSurface trianglePoints).punctured Unit (Fin 3)}
  {χ : Fin T.numFaces → (discSurface trianglePoints).punctured → M.punctured}

section Fibre

variable {T}

/-- Two points of the triangles over one point are equal, or they lie over an interior edge. -/
theorem eq_or_exists_interior (hs : lam.side = T.side) (hχ : lam.IsFaceMapFamily τ χ)
    {f g : Fin T.numFaces} {x y : (discSurface trianglePoints).punctured} (h : χ f x = χ g y) :
    (f = g ∧ x = y) ∨ ∃ i, (T.edge i).IsInterior ∧ χ f x ∈ lam.edgeSet i := by
  obtain ⟨x, rfl⟩ := (Surface.IdealTriangulation.isHomeomorph_faceMap_unit τ).surjective x
  obtain ⟨y, rfl⟩ := (Surface.IdealTriangulation.isHomeomorph_faceMap_unit τ).surjective y
  rw [hχ, hχ] at h
  rcases lam.faceMap_eq_faceMap_iff.1 h with ⟨rfl, rfl⟩ | ⟨k, l, hne, hkl, hk, -⟩
  · exact .inl ⟨rfl, rfl⟩
  · refine .inr ⟨lam.side f k,
      (T.edge _).isInterior_or_isBoundary.resolve_right fun hb => hne ?_, ?_⟩
    · obtain ⟨r, hr⟩ := Set.ncard_eq_one.1 (T.ncard_boundary _ hb)
      rw [← hs] at hr
      exact (hr.subset (show (f, k) ∈ _ from rfl)).trans
        (hr.subset (show (g, l) ∈ _ from hkl.symm)).symm
    · rw [hχ]
      exact lam.faceMap_mem_edgeSet hk

/-- The characteristic map of a face is injective on each side of the triangle. -/
theorem injOn_edgeSet (hχ : lam.IsFaceMapFamily τ χ) (f : Fin T.numFaces) (k : Fin 3) :
    InjOn (χ f) (τ.edgeSet (τ.side () k)) := by
  intro x hx y hy h
  obtain ⟨x, rfl⟩ := (Surface.IdealTriangulation.isHomeomorph_faceMap_unit τ).surjective x
  obtain ⟨y, rfl⟩ := (Surface.IdealTriangulation.isHomeomorph_faceMap_unit τ).surjective y
  obtain ⟨j, hj, hxj⟩ := τ.faceMap_mem_edgeSet_iff.1 hx
  obtain ⟨j', hj', hyj⟩ := τ.faceMap_mem_edgeSet_iff.1 hy
  obtain rfl := Surface.IdealTriangulation.side_unit_injective τ hj
  obtain rfl := Surface.IdealTriangulation.side_unit_injective τ hj'
  rw [hχ, hχ] at h
  rcases lam.faceMap_eq_faceMap_iff.1 h with ⟨-, rfl⟩ | ⟨k, l, hne, -, hk, hl, -⟩
  · rfl
  · exact (hne (congrArg (f, ·) ((Surface.side_unique x.2 hk hxj).trans
      (Surface.side_unique y.2 hyj hl)))).elim

/-- A point of the triangle over an edge lies on a side over this edge. -/
theorem exists_mem_edgeSet (hχ : lam.IsFaceMapFamily τ χ) {f : Fin T.numFaces}
    {x : (discSurface trianglePoints).punctured} {i : Fin T.numEdges}
    (h : χ f x ∈ lam.edgeSet i) : ∃ k, lam.side f k = i ∧ x ∈ τ.edgeSet (τ.side () k) := by
  obtain ⟨x, rfl⟩ := (Surface.IdealTriangulation.isHomeomorph_faceMap_unit τ).surjective x
  rw [hχ] at h
  obtain ⟨k, hk, hx⟩ := lam.faceMap_mem_edgeSet_iff.1 h
  exact ⟨k, hk, τ.faceMap_mem_edgeSet hx⟩

/-- Over a point of an interior edge lie exactly two points of the triangles. -/
theorem ncard_fibre (hs : lam.side = T.side) (hχ : lam.IsFaceMapFamily τ χ) {i : Fin T.numEdges}
    (hi : (T.edge i).IsInterior) {y : M.punctured} (hy : y ∈ lam.edgeSet i) :
    {x : (_ : Fin T.numFaces) × (discSurface trianglePoints).punctured | χ x.1 x.2 = y}.ncard =
      2 := by
  rw [← T.ncard_interior i hi, ← hs, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  have hx : ∀ p : {p : Fin T.numFaces × Fin 3 | lam.side p.1 p.2 = i},
      ∃ x ∈ τ.edgeSet (τ.side () p.1.2), χ p.1.1 x = y := fun p =>
    (hχ.image_edgeSet p.1.1 p.1.2).superset (p.2.symm ▸ hy)
  choose x hx hxy using hx
  refine (Nat.card_congr (Equiv.ofBijective (fun p => ⟨⟨p.1.1, x p⟩, hxy p⟩) ⟨?_, ?_⟩)).symm
  · intro p q h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 (congrArg Subtype.val h)
    refine Subtype.ext (Prod.ext h1 (Surface.IdealTriangulation.side_unit_injective τ ?_))
    by_contra hne
    have h3 : x p = x q := eq_of_heq h2
    exact disjoint_left.1 (τ.edgeSet_disjoint hne) (hx p) (h3 ▸ hx q)
  · rintro ⟨⟨f, z⟩, hz⟩
    obtain ⟨k, hk, hzk⟩ := exists_mem_edgeSet hχ (show χ f z ∈ lam.edgeSet i from hz.symm ▸ hy)
    refine ⟨⟨(f, k), hk⟩, Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))⟩
    exact injOn_edgeSet hχ f k (hx ⟨(f, k), hk⟩) hzk ((hxy ⟨(f, k), hk⟩).trans hz.symm)

end Fibre

/-- The surface cut along the interior edges of a triangulation, with the faces of a smooth official
triangulation with the same edges as pieces. -/
def gluing (hs : lam.side = T.side)
    (he : ∀ i, Subtype.val '' lam.edgeSet i = (T.edge i).inner)
    (hl : lam.IsSmooth (𝓡∂ 2) (Manifold.Orientation.ofOther M.puncturedOrientation))
    (hτ : τ.IsSmooth (𝓡∂ 2)
      (Manifold.Orientation.ofOther (discSurface trianglePoints).puncturedOrientation))
    (hχ : lam.IsFaceMapFamily τ χ) : SurfaceGluing M where
  numPieces := T.numFaces
  piece _ := discSurface trianglePoints
  numCuts := Nat.card {i : Fin T.numEdges // (T.edge i).IsInterior}
  cutArc c := T.edge (T.interiorEdge c)
  cutArc_isInterior c := (T.interiorEdge c).2
  cutArc_disjoint _ _ h := T.edge_disjoint fun e => h (T.interiorEdge.injective (Subtype.ext e))
  proj := χ
  proj_contMDiff := hχ.contMDiff hτ hl
  proj_orientation f := (Manifold.Orientation.preserves_ofOther_iff _ _ _).1 (hχ.preserves hτ hl f)
  isQuotientMap := hχ.isQuotientMap
  injective_off_cut := by
    rintro ⟨f, x⟩ ⟨g, y⟩ h hc
    rcases eq_or_exists_interior hs hχ h with ⟨rfl, rfl⟩ | ⟨i, hi, hx⟩
    · rfl
    · refine (hc (T.interiorEdge.symm ⟨i, hi⟩) ?_).elim
      rw [Equiv.apply_symm_apply, ← he]
      exact mem_image_of_mem _ hx
  fibre_cut := by
    rintro y ⟨c, hc⟩
    rw [← he, Subtype.val_injective.mem_set_image] at hc
    refine ⟨ncard_fibre hs hχ (T.interiorEdge c).2 hc, fun x hx => ?_⟩
    obtain ⟨k, -, hk⟩ := exists_mem_edgeSet hχ (hx.symm ▸ hc)
    exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
      (Surface.IdealTriangulation.edgeSet_subset_boundary
        (Surface.IdealTriangulation.isBoundaryEdge_unit τ _) hk)

/-- The triangulation is assembled from those of the pieces with one face. -/
theorem isCompatible_gluing (hs : lam.side = T.side)
    (he : ∀ i, Subtype.val '' lam.edgeSet i = (T.edge i).inner)
    (hl : lam.IsSmooth (𝓡∂ 2) (Manifold.Orientation.ofOther M.puncturedOrientation))
    (hτ : τ.IsSmooth (𝓡∂ 2)
      (Manifold.Orientation.ofOther (discSurface trianglePoints).puncturedOrientation))
    (hχ : lam.IsFaceMapFamily τ χ) (hτs : ∀ k, τ.side () k = k)
    (hτe : ∀ k, Subtype.val '' τ.edgeSet k = (triangleEdge k).inner) :
    (gluing T hs he hl hτ hχ).IsCompatible T (fun _ => triangleTriangulation) T.side := by
  refine ⟨fun f (k : Fin 3) => ?_, fun i => ?_, fun c => ⟨_, rfl⟩⟩
  · have h := hχ.image_edgeSet f k
    rw [hτs] at h
    refine Eq.trans ?_ ((congrArg (Subtype.val '' ·) h).trans ((he _).trans (by rw [hs])))
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, Subtype.val_injective.mem_set_image.1 ((hτe k).symm ▸ hx), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, (hτe k).subset (mem_image_of_mem _ hx), rfl⟩
  · obtain ⟨⟨f, k⟩, h⟩ := T.exists_side_eq i
    exact ⟨f, k, h⟩

end Published2.Links.FaceCutting
