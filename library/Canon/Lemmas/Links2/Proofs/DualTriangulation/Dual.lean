/-
Gluings read from a special polyhedron and the triangulations dual to it.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Recognition
import Canon.Lemmas.Links2.Proofs.DualSpine.SpineSet
import Canon.Lemmas.Links2.Proofs.DualTriangulation.Reading
import Canon.Published2.DualTriangulation

/-!
# Gluings read from a spine and dual triangulations

The proofs read a gluing of tetrahedra from a triangulated special polyhedron: the tetrahedra are
the vertices of the polyhedron and faces are glued along its triple lines.  This says that the
polyhedron and the gluing are dual: the polyhedron is homeomorphic to the dual spine of the gluing.
The gluing may have edges that are glued to themselves backwards.

## Main results

* `Published2.Links.DualTriangulation.exists_isReading_iff`: the gluings read from a polyhedron are
  the triangulations dual to it.
* `Published2.Links.DualTriangulation.exists_isReading_of_isDual`: one direction holds for all
  simple polyhedra.
-/

noncomputable section

open Canon Canon.GluingSpines Canon.Ends Geometry Published2.DualSpine Published2.DualTriangulation

namespace Published2.Links.DualTriangulation

variable {σ : Type} [Finite σ] {g : TetrahedralGluing σ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] {L : SimplicialComplex ℝ E}
  (hL : L.faces.Finite)

/-- The complex of the proofs triangulates the official dual spine. -/
theorem nonempty_homeomorph_dualSpineComplex (g : TetrahedralGluing σ)
    [Fintype g.secondSubdivision.Vertices] [DecidableEq g.secondSubdivision.Vertices] :
    Nonempty (dualSpine g ≃ₜ g.dualSpineComplex.space) := by
  rw [← DualSpine.spineSet_eq_dualSpine]
  have := g.compactSpace_spineSet
  have h := g.isSpineRealisation_secondWeights
  have hc : Continuous fun x : g.spineSet => (⟨g.secondWeights x,
      h.image_eq.subset (Set.mem_image_of_mem _ x.2)⟩ : g.dualSpineComplex.space) :=
    (g.continuous_secondWeights.comp continuous_subtype_val).subtype_mk _
  exact ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _
    ⟨fun x y e => Subtype.ext (h.injOn x.2 y.2 (congrArg Subtype.val e)),
      fun z => let ⟨x, hx, hxz⟩ := h.image_eq.superset z.2; ⟨⟨x, hx⟩, Subtype.ext hxz⟩⟩)⟩

/-- **Dual gluings are read**: a gluing is read from every triangulated simple polyhedron that is
homeomorphic to its dual spine. -/
theorem exists_isReading_of_isDual (h : IsSimpleSpine L.space) (hg : IsDual g L.space) :
    ∃ η germ, IsReading hL g η germ := by
  classical
  have := Fintype.ofFinite g.secondSubdivision.Vertices
  obtain ⟨e⟩ := hg
  obtain ⟨e'⟩ := nonempty_homeomorph_dualSpineComplex g
  obtain ⟨η, germ, hr⟩ := g.exists_isReading_dualSpineComplex
  exact exists_isReading_of_homeomorph hL h (isSimpleSpine_of_homeomorph (e.trans e').symm h)
    (.refl _) (e.trans e') hr

omit [Finite σ] in
/-- A special polyhedron has a vertex. -/
theorem nonempty_of_isReading (h : IsSpecialPolyhedron L.space) {η : σ → E} {germ : σ → Fin 4 → E}
    (hr : IsReading hL g η germ) : Nonempty σ := by
  by_contra hσ
  rw [not_nonempty_iff] at hσ
  have h1 : spineSingularSet L.space = ∅ := by
    rw [← Set.image_eq_empty (f := Subtype.val), image_spineSingularSet hL h.1]
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨e, he, -⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨k, v, i, hv, -⟩ :=
      exists_tripleLine_through (isSpineComplex_of_isSimpleSpine hL h.1) h he
    exact (hr.node_bijOn.surjOn hv.first).elim fun t _ => hσ.elim t
  -- a surface without triple lines is compact, and its regions are not
  obtain ⟨⟨⟨x⟩, hc, -⟩, hR, -⟩ := h
  obtain ⟨e⟩ := hR x (by simp [h1])
  rw [h1, Set.compl_empty, connectedComponentIn_univ] at e
  have := isCompact_iff_compactSpace.1 (isClosed_connectedComponent (x := x)).isCompact
  have := e.compactSpace
  exact noncompact_univ (EuclideanSpace ℝ (Fin 2)) isCompact_univ

/-- **Gluings read from a special polyhedron are dual to it.** -/
theorem isDual_of_isReading (h : IsSpecialPolyhedron L.space)
    {η : σ → E} {germ : σ → Fin 4 → E} (hr : IsReading hL g η germ) : IsDual g L.space := by
  classical
  have := nonempty_of_isReading hL h hr
  have := Fintype.ofFinite g.secondSubdivision.Vertices
  -- a triangulation with full singular set
  obtain ⟨c, hc⟩ := exists_isCentreMap L
  have hsub := isSubdivision_derived hc
  have hK := finite_derived (hc := hc) hL
  obtain ⟨germ', hr', -⟩ := exists_isReading_of_isSubdivision hL hK hsub h.1 hr
  have hfull := isFullSingular_derived hL h.1 hc
  have hK' : IsSpecialPolyhedron (derived L c hc).space := by rwa [hsub.space_eq]
  -- the dual spine reads the same
  obtain ⟨η₂, germ₂, hr₂⟩ := g.exists_isReading_dualSpineComplex
  have hD := g.isSpecialPolyhedron_dualSpineComplex
  obtain ⟨φ, hφ⟩ := exists_bijOn_of_isReading (isSpineComplex_of_isSimpleSpine hK hK'.1)
    (isSpineComplex_of_isSimpleSpine g.finite_faces_dualSpineComplex hD.1) hfull
    g.isFullSingular_dualSpineComplex hK' hD hr' hr₂
  rw [hsub.space_eq] at hφ
  have := h.1.2.1
  obtain ⟨e⟩ := nonempty_homeomorph_dualSpineComplex g
  have hcont : Continuous (hφ.bijOn.equiv φ) :=
    (continuousOn_iff_continuous_domRestrict.1 hφ.isPiecewiseAffineOn.1).subtype_mk _
  exact ⟨hcont.homeoOfEquivCompactToT2.trans e.symm⟩

/-- **Readings are dualities**: a gluing of finitely many tetrahedra is read from a triangulated
special polyhedron exactly when it is dual to the polyhedron. -/
theorem exists_isReading_iff (h : IsSpecialPolyhedron L.space) :
    (∃ η germ, IsReading hL g η germ) ↔ IsDual g L.space :=
  ⟨fun ⟨_, _, hr⟩ => isDual_of_isReading hL h hr, exists_isReading_of_isDual hL h.1⟩

end Published2.Links.DualTriangulation
