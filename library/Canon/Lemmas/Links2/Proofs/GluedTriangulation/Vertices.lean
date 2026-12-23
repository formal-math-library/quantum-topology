/-
The truncated tetrahedra and the interior vertices of a triangulation: those of the proofs and the
official ones.
-/
import Canon.Lemmas.Links2.Proofs.GluedTriangulation.PartiallyIdeal

/-!
# Truncated tetrahedra and interior vertices

`Canon.TetrahedralGluing` and the official `TruncatedTetrahedralGluing` cut the same corners off the
same tetrahedra. The proofs take an interior vertex as a class of corners of tetrahedra, the
official triangulation takes it as a point of the manifold; each class has one point, and this is a
bijection.

## Main results

* `Published2.Links.GluedTriangulation.exists_homeomorph_pieces`: the truncated tetrahedra agree.
* `Published2.Links.GluedTriangulation.exists_equiv_interiorVertex`: so do the interior vertices.
-/

noncomputable section

open Set

namespace Published2.Links.GluedTriangulation

/-- **The truncated tetrahedra `Canon.TetrahedralGluing.TruncatedPieces` are the official
`TruncatedTetrahedralGluing.Pieces`**, for every official gluing `g`: the homeomorphism keeps the
tetrahedron and the barycentric coordinates of each point. -/
theorem exists_homeomorph_pieces (g : TruncatedTetrahedralGluing) :
    ∃ e : (ofTruncated g).TruncatedPieces ≃ₜ g.Pieces,
      ∀ p, (e p).1 = p.1.1 ∧ ((e p).2 : Fin 4 → ℝ) = p.1.2 :=
  ⟨(pieces (ofTruncated g)).symm, fun _ => ⟨rfl, rfl⟩⟩

variable (G : Canon.TetrahedralGluing)

/-- The vertices at which a point of a truncated tetrahedron has a positive coordinate. -/
def carrier (p : G.TruncatedPieces) : Set G.Vertex :=
  G.vertex p.1.1 '' {v | (p.1.2 : Fin 4 → ℝ) v ≠ 0}

/-- Glued points have the same vertices with positive coordinates. -/
theorem carrier_eq_of_pointRel {p q : G.TruncatedPieces} (h : G.PointRel p q) :
    carrier G p = carrier G q := by
  obtain ⟨i, hi, hq, hv⟩ := h
  have key : ∀ v, (p.1.2 : Fin 4 → ℝ) v ≠ 0 →
      G.vertex p.1.1 v = G.vertex q.1.1 (G.vertexMap (p.1.1, i) v) := fun v hp =>
    Quot.sound ⟨i, fun h => hp (by rw [← hi]; exact congrArg _ h.symm), Prod.ext hq rfl⟩
  ext x
  constructor
  · rintro ⟨v, hp, rfl⟩
    exact ⟨_, by rwa [mem_ofPred_eq, hv], (key v hp).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, rfl⟩ := (G.vertexMap (p.1.1, i)).surjective w
    rw [mem_ofPred_eq, hv] at hw
    exact ⟨v, hw, key v hw⟩

/-- The corner `v` of the tetrahedron `t`, which is not truncated, as a point. -/
def corner (t : G.Tetrahedron) (v : Fin 4) (h : ¬G.IsIdealCorner t v) : G.TruncatedPieces :=
  ⟨⟨t, Pi.single v 1, single_mem_stdSimplex ℝ v⟩, fun w hw => by
    have hne : w ≠ v := by
      rintro rfl
      exact h hw
    have h0 : (Pi.single v 1 : Fin 4 → ℝ) w = 0 := Pi.single_eq_of_ne hne _
    exact h0.le.trans (by norm_num)⟩

variable {G}

/-- The only vertex at which a corner has a positive coordinate is its own. -/
theorem carrier_corner {t : G.Tetrahedron} {v : Fin 4} (h : ¬G.IsIdealCorner t v) :
    carrier G (corner G t v h) = {G.vertex t v} := by
  have : {w | (Pi.single v 1 : Fin 4 → ℝ) w ≠ 0} = {v} := by
    ext w
    by_cases e : w = v <;> simp [e]
  exact (congrArg (G.vertex t '' ·) this).trans image_singleton

/-- Corners of one class are glued to one point. -/
theorem mk_corner_eq_iff {t t' : G.Tetrahedron} {v v' : Fin 4} (h : ¬G.IsIdealCorner t v)
    (h' : ¬G.IsIdealCorner t' v') :
    Quot.mk G.PointRel (corner G t v h) = Quot.mk _ (corner G t' v' h') ↔
      G.vertex t v = G.vertex t' v' := by
  constructor
  · intro e
    have := congrArg (Quot.lift (carrier G) fun _ _ => carrier_eq_of_pointRel G) e
    simpa only [carrier_corner, singleton_eq_singleton_iff] using this
  · suffices key : ∀ u w, Relation.EqvGen G.VertexRel u w →
        (G.IsIdealCorner u.1 u.2 ↔ G.IsIdealCorner w.1 w.2) ∧ ∀ hu hw,
          Quot.mk G.PointRel (corner G u.1 u.2 hu) = Quot.mk _ (corner G w.1 w.2 hw) from
      fun e => (key _ _ (Quot.eqvGen_exact e)).2 h h'
    intro u w huw
    induction huw with
    | rel u w huw =>
      obtain ⟨i, hi, rfl⟩ := huw
      have h0 : (Pi.single u.2 1 : Fin 4 → ℝ) i = 0 := Pi.single_eq_of_ne hi _
      refine ⟨G.isIdealCorner_glue (u.1, i) u.2 hi.symm, fun hu hw => Quot.sound
        ⟨i, h0, rfl, fun v => ?_⟩⟩
      change (Pi.single (G.vertexMap (u.1, i) u.2) (1 : ℝ) : Fin 4 → ℝ) (G.vertexMap (u.1, i) v) =
        (Pi.single u.2 (1 : ℝ) : Fin 4 → ℝ) v
      simp only [Pi.single_apply, EmbeddingLike.apply_eq_iff_eq]
    | refl u => exact ⟨Iff.rfl, fun _ _ => rfl⟩
    | symm u w _ ih => exact ⟨ih.1.symm, fun hu hw => (ih.2 hw hu).symm⟩
    | trans u w z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hu hz =>
        (ih.2 hu fun hw => hu (ih.1.2 hw)).trans (ih'.2 _ hz)⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- **The interior vertices `Canon.TetrahedralGluing.InteriorVertex` of a triangulation of `M` are
the official ones**, `PartiallyIdealTriangulation.interiorVertices`: the bijection takes the class
of a corner that is not truncated to the point of `M` at that corner. -/
theorem exists_equiv_interiorVertex (T : Canon.GluedTriangulation M) :
    ∃ e : T.InteriorVertex ≃ (toPartiallyIdeal T).interiorVertices,
      ∀ t v (h : ¬T.IsIdealCorner t v),
        (e ⟨T.vertex t v, (not_congr (T.isIdeal_vertex_iff t v)).2 h⟩ : M) =
          T.homeomorph (Quot.mk _ (corner T.toTetrahedralGluing t v h)) := by
  have hrep : ∀ c : T.InteriorVertex, ∃ t v, ∃ h : ¬T.IsIdealCorner t v, T.vertex t v = c.1 := by
    rintro ⟨c, hc⟩
    induction c using Quot.ind with
    | mk x => exact ⟨x.1, x.2, (not_congr (T.isIdeal_vertex_iff x.1 x.2)).1 hc, rfl⟩
  choose t v h hc using hrep
  let f : T.InteriorVertex → (toPartiallyIdeal T).interiorVertices := fun c =>
    ⟨T.homeomorph (Quot.mk _ (corner _ (t c) (v c) (h c))),
      (pieces T.toTetrahedralGluing).symm (corner _ (t c) (v c) (h c)), ⟨v c, h c, rfl⟩, rfl⟩
  refine ⟨Equiv.ofBijective f ⟨fun c d hcd => Subtype.ext ?_, ?_⟩, fun t' v' h' => ?_⟩
  · rw [← hc, ← hc, ← mk_corner_eq_iff (h c) (h d)]
    exact T.homeomorph.injective (congrArg Subtype.val hcd)
  · rintro ⟨_, ⟨t', x, hx⟩, ⟨v', h', hv'⟩, rfl⟩
    obtain rfl : x = Pi.single v' 1 := hv'
    refine ⟨⟨T.vertex t' v', (not_congr (T.isIdeal_vertex_iff t' v')).2 h'⟩, Subtype.ext ?_⟩
    exact congrArg T.homeomorph ((mk_corner_eq_iff _ h').2 (hc _))
  · exact congrArg T.homeomorph ((mk_corner_eq_iff _ h').2 (hc _))

end Published2.Links.GluedTriangulation

end
