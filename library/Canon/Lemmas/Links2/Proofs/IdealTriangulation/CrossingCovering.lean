/-
The covering of a triangulated marked surface given by permutations of the sides.
-/
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.Punctured
import Canon.Lemmas.Links2.Voltage.DerivedSurface
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.CrossingCover

/-!
# Coverings given by permutations of the sides of the faces

For an ideal triangulation `T` of a marked surface and a permutation of a set for each side of each
face, the proofs construct a covering of the surface without its marked points from local
trivialisations over the open faces and the stars of the edges (`T.crossingCore`).  Officially the
covering is glued from copies of the triangles, as the derived surface of a voltage assignment.

## Main definitions

* `Published2.Links.IdealTriangulation.crossingHomeomorph`: the official covering surface is
  homeomorphic to the one of the proofs.

## Main results

* `Published2.Links.IdealTriangulation.crossingProj_crossingHomeomorph`: the homeomorphism is one of
  coverings.
* `Published2.Links.IdealTriangulation.localTriv_crossingHomeomorph` and
  `Published2.Links.IdealTriangulation.localTriv_crossingHomeomorph_side`: the copies of the faces
  and of the edges are the sheets of the local trivialisations of the proofs.
-/

open Set Filter Topology

noncomputable section

namespace Published2.Links.IdealTriangulation

open Surface (idealTriangle)
open Published2.Voltage

variable {M : Canon.MarkedSurface} (T : Canon.IdealTriangulation M) {A : Type*}
  (w : Fin T.numFaces → Fin 3 → Equiv.Perm A)

/-- The points inside a triangle go to the open face. -/
theorem faceMap_mem_openFace (f : Fin T.numFaces) {x : idealTriangle}
    (hx : ∀ i, 0 < (x : Fin 3 → ℝ) i) :
    ((toOfficial T).faceMap f x : M.carrier) ∈ T.openFace f := by
  obtain ⟨h, -, -, hi, -, hf⟩ := exists_faceMap_toOfficial T f
  rw [hf]
  refine mem_image_of_mem _ (hi.mapsTo ?_)
  rw [Surface.mem_stdTriangleInterior_iff, planeToTriangle_planePoint x.2.1]
  exact hx

/-- The points of a side go to the open edge on which it lies. -/
theorem faceMap_mem_inner {f : Fin T.numFaces} {k : Fin 3} {x : idealTriangle}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    ((toOfficial T).faceMap f x : M.carrier) ∈ (T.edge (T.side f k)).inner := by
  rw [← image_edgeSet_toOfficial]
  exact ⟨_, ⟨f, k, x, by rw [toOfficial_side], hx, rfl⟩, rfl⟩

/-- Near a point of a side the points inside the triangle go to the sector along this side. -/
theorem eventually_faceMap_mem_sector {f : Fin T.numFaces} {k : Fin 3} {x : idealTriangle}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    ∀ᶠ y : idealTriangle in 𝓝 x, (∀ i, 0 < (y : Fin 3 → ℝ) i) →
      ((toOfficial T).faceMap f y : M.carrier) ∈ T.face f '' Canon.stdTriangleSector k := by
  obtain ⟨h, hc, -, hi, hk, hf⟩ := exists_faceMap_toOfficial T f
  have hxs : h (planePoint x) ∈ Canon.stdTriangleSide k := by
    refine (hk k).mapsTo ?_
    rw [← Canon.sidePath_image, Surface.eq_sideAt x.2 hx, planePoint_sideAt]
    exact mem_image_of_mem _
      ⟨(Surface.idealTriangle_pos_of_side x.2 hx).2, Surface.idealTriangle_lt_one x.2 _⟩
  have hcont : Continuous fun y : idealTriangle => h (planePoint y) :=
    hc.comp_continuous (continuous_planePoint.comp continuous_subtype_val)
      fun y => planePoint_mem y.2.1
  have hj : ∀ j, ∀ᶠ y : idealTriangle in 𝓝 x,
      h (planePoint y) ∈ Canon.stdTriangleClosedSector j → j = k := fun j => by
    by_cases hjk : j = k
    · exact Eventually.of_forall fun _ _ => hjk
    · filter_upwards [hcont.continuousAt.eventually
        ((Canon.isCompact_stdTriangleClosedSector j).isClosed.isOpen_compl.mem_nhds fun h' =>
          hjk (Canon.eq_of_mem_side_of_mem_closedSector hxs h').symm)] with y hy h'
      exact (hy h').elim
  filter_upwards [eventually_all.2 hj] with y hy hpos
  have hy' : h (planePoint y) ∈ Canon.stdTriangleInterior := hi.mapsTo <| by
    rw [Surface.mem_stdTriangleInterior_iff, planeToTriangle_planePoint y.2.1]
    exact hpos
  obtain ⟨n, hn⟩ := Canon.exists_mem_stdTriangleClosedSector
    (Canon.stdTriangleInterior_subset hy')
  rw [hf]
  exact mem_image_of_mem _ (Canon.mem_stdTriangleSector_of_unique hy' (hy n hn ▸ hn) hy)

/-- Near a point of a side every point of the triangle is inside it or on this side. -/
theorem eventually_pos_or_side {k : Fin 3} {x : idealTriangle}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    ∀ᶠ y : idealTriangle in 𝓝 x,
      (∀ i, 0 < (y : Fin 3 → ℝ) i) ∨ (y : Fin 3 → ℝ) (k + 2) = 0 := by
  filter_upwards [(Surface.IdealRealization.isOpen_nearSide k).mem_nhds
    (Surface.nearSide_of_side x.2 hx)] with y hy
  refine or_iff_not_imp_left.2 fun h => ?_
  push Not at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := Surface.exists_side_of_eq_zero
    (le_antisymm hi (Surface.idealTriangle_nonneg y.2 i))
  exact (Surface.nearSide_of_side y.2 hj).unique hy ▸ hj

variable [TopologicalSpace A] [DiscreteTopology A]

/-- The point of the covering over a point of the triangle `f`, in the copy `a`. -/
theorem exists_copyPoint (p : Fin T.numFaces × A) (x : idealTriangle) :
    ∃ e : T.CrossingSpace w, T.crossingProj w e = (toOfficial T).faceMap p.1 x ∧
      ((∀ i, 0 < (x : Fin 3 → ℝ) i) → T.sheet w (.inl p.1) e = p.2) ∧
      ∀ k, (x : Fin 3 → ℝ) (k + 2) = 0 → T.sheet w (.inr (T.side p.1 k)) e = w p.1 k p.2 := by
  by_cases hx : ∀ i, 0 < (x : Fin 3 → ℝ) i
  · have h := faceMap_mem_openFace T p.1 hx
    exact ⟨T.sheetPoint w (.inl p.1) _ p.2, T.crossingProj_sheetPoint w h _,
      fun _ => T.sheet_sheetPoint w h _, fun k hk => ((hx _).ne' hk).elim⟩
  · have h := hx
    push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨k, hk⟩ := Surface.exists_side_of_eq_zero
      (le_antisymm hi (Surface.idealTriangle_nonneg x.2 i))
    have h : (toOfficial T).faceMap p.1 x ∈ T.chartSet (.inr (T.side p.1 k)) :=
      Or.inl (faceMap_mem_inner T hk)
    refine ⟨T.sheetPoint w (.inr (T.side p.1 k)) _ (w p.1 k p.2), T.crossingProj_sheetPoint w h _,
      fun h => (hx h).elim, fun j hj => ?_⟩
    rw [Surface.side_unique x.2 hj hk]
    exact T.sheet_sheetPoint w h _

/-- The point of the covering over the point `x` of a triangle, in one of its copies. -/
def copyPoint (p : Fin T.numFaces × A) (x : idealTriangle) : T.CrossingSpace w :=
  (exists_copyPoint T w p x).choose

/-- The point of a copy lies over the point of the triangle. -/
theorem crossingProj_copyPoint (p : Fin T.numFaces × A) (x : idealTriangle) :
    T.crossingProj w (copyPoint T w p x) = (toOfficial T).faceMap p.1 x :=
  (exists_copyPoint T w p x).choose_spec.1

/-- The sheet over the open face of a point of a copy is the number of the copy. -/
theorem sheet_copyPoint (p : Fin T.numFaces × A) {x : idealTriangle}
    (hx : ∀ i, 0 < (x : Fin 3 → ℝ) i) : T.sheet w (.inl p.1) (copyPoint T w p x) = p.2 :=
  (exists_copyPoint T w p x).choose_spec.2.1 hx

/-- The sheet over the star of an edge of a point of a copy. -/
theorem sheet_copyPoint_side (p : Fin T.numFaces × A) {x : idealTriangle} {k : Fin 3}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    T.sheet w (.inr (T.side p.1 k)) (copyPoint T w p x) = w p.1 k p.2 :=
  (exists_copyPoint T w p x).choose_spec.2.2 k hx

/-- Two points of the covering over one point of a chart are equal when their sheets are. -/
theorem eq_of_sheet_eq {c : Fin T.numFaces ⊕ Fin T.numEdges} {e e' : T.CrossingSpace w}
    (he : T.crossingProj w e ∈ T.chartSet c) (h : T.crossingProj w e = T.crossingProj w e')
    (hs : T.sheet w c e = T.sheet w c e') : e = e' := by
  rw [← T.sheetPoint_sheet w he, ← T.sheetPoint_sheet w (e := e') (h ▸ he), h, hs]

/-- The copy of a triangle in the covering depends continuously on the point. -/
theorem continuous_copyPoint (p : Fin T.numFaces × A) : Continuous (copyPoint T w p) := by
  have hp : Continuous fun x => T.crossingProj w (copyPoint T w p x) := by
    simp_rw [crossingProj_copyPoint]
    exact (toOfficial T).toHomeomorph.continuous.comp
      (Surface.IdealRealization.continuous_mk _ p.1)
  have key {c : Fin T.numFaces ⊕ Fin T.numEdges} {x : idealTriangle} {b : A}
      (hx : T.crossingProj w (copyPoint T w p x) ∈ T.chartSet c)
      (h : ∀ᶠ y in 𝓝 x, T.sheet w c (copyPoint T w p y) = b) :
      ContinuousAt (copyPoint T w p) x := by
    refine ((T.crossingCore w).localTriv c).continuousAt_of_comp_left hp.continuousAt hx ?_
    refine (hp.continuousAt.prodMk (continuousAt_const (y := b))).congr ?_
    filter_upwards [h, hp.continuousAt.eventually ((T.isOpen_chartSet c).mem_nhds hx)] with y hy hy'
    rw [← hy]
    exact (((T.crossingCore w).localTriv c).mk_proj_snd' hy').symm
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : ∀ i, 0 < (x : Fin 3 → ℝ) i
  · refine key (c := .inl p.1) (b := p.2) ?_ ?_
    · rw [crossingProj_copyPoint]
      exact faceMap_mem_openFace T p.1 hx
    · have h (i : Fin 3) : ∀ᶠ y : idealTriangle in 𝓝 x, 0 < (y : Fin 3 → ℝ) i :=
        ((continuous_apply i).comp continuous_subtype_val).continuousAt.eventually
          (lt_mem_nhds (hx i))
      filter_upwards [eventually_all.2 h] with y hy
      exact sheet_copyPoint T w p hy
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    obtain ⟨k, hk⟩ := Surface.exists_side_of_eq_zero
      (le_antisymm hi (Surface.idealTriangle_nonneg x.2 i))
    refine key (c := .inr (T.side p.1 k)) (b := w p.1 k p.2) ?_ ?_
    · rw [crossingProj_copyPoint]
      exact Or.inl (faceMap_mem_inner T hk)
    · filter_upwards [eventually_faceMap_mem_sector T (f := p.1) hk, eventually_pos_or_side hk]
        with y hy hy'
      refine hy'.elim (fun h => ?_) (sheet_copyPoint_side T w p)
      rw [T.sheet_edgeStar w (by rw [crossingProj_copyPoint]; exact hy h), sheet_copyPoint T w p h]

/-- Glued points of the copies are the same point of the covering. -/
theorem copyPoint_eq_copyPoint (p q : (_ : Fin T.numFaces × A) × idealTriangle)
    (h : Surface.SideGlued (derivedSide (toOfficial T).side w) p q) :
    copyPoint T w p.1 p.2 = copyPoint T w q.1 q.2 := by
  have h' : (toOfficial T).faceMap p.1.1 p.2 = (toOfficial T).faceMap q.1.1 q.2 :=
    congrArg (fun z => (toOfficial T).toHomeomorph (proj _ w z)) (Quot.sound h)
  obtain ⟨k, l, -, hs, hx, hy, -⟩ := h
  have hs' : T.side p.1.1 k = T.side q.1.1 l := by
    rw [← toOfficial_side]
    exact congrArg Prod.fst hs
  refine eq_of_sheet_eq T w (c := .inr (T.side p.1.1 k)) ?_ ?_ ?_
  · rw [crossingProj_copyPoint]
    exact Or.inl (faceMap_mem_inner T hx)
  · rw [crossingProj_copyPoint, crossingProj_copyPoint, h']
  · rw [sheet_copyPoint_side T w p.1 hx, hs', sheet_copyPoint_side T w q.1 hy]
    exact congrArg Prod.snd hs

/-- The map from the official covering surface to the covering of the proofs. -/
def crossingMap : DerivedSurface (toOfficial T).side w → T.CrossingSpace w :=
  Surface.IdealRealization.lift (copyPoint T w) (copyPoint_eq_copyPoint T w)

/-- The map is one of spaces over the surface without its marked points. -/
theorem crossingProj_crossingMap (z : DerivedSurface (toOfficial T).side w) :
    T.crossingProj w (crossingMap T w z) = (toOfficial T).toHomeomorph (proj _ w z) := by
  obtain ⟨p, x, rfl⟩ := Surface.IdealRealization.exists_rep z
  exact crossingProj_copyPoint T w p x

/-- The map is continuous, as it is on each triangle. -/
theorem continuous_crossingMap : Continuous (crossingMap T w) :=
  Surface.IdealRealization.continuous_lift _ (continuous_copyPoint T w)

/-- The map is bijective: the sheets over a point are numbered by the copies of it. -/
theorem bijective_crossingMap : Function.Bijective (crossingMap T w) := by
  have hside (x : idealTriangle) :
      (∀ i, 0 < (x : Fin 3 → ℝ) i) ∨ ∃ k, (x : Fin 3 → ℝ) (k + 2) = 0 :=
    (pos_or_exists_sideAt x).imp_right fun ⟨k, s, _, hx⟩ =>
      ⟨k, by rw [hx, Surface.sideAt_add_two]⟩
  constructor
  · intro z z' h
    have h' : (toOfficial T).toHomeomorph (proj _ w z) =
        (toOfficial T).toHomeomorph (proj _ w z') := by
      rw [← crossingProj_crossingMap, h, crossingProj_crossingMap]
    obtain ⟨⟨f, a⟩, x, rfl⟩ := Surface.IdealRealization.exists_rep z
    obtain ⟨b, rfl⟩ := (proj_eq_mk_iff (toOfficial T).sideLeTwo).1
      ((toOfficial T).toHomeomorph.injective h').symm
    have h : copyPoint T w (f, a) x = copyPoint T w (f, b) x := h
    suffices a = b by rw [this]
    rcases hside x with hx | ⟨k, hx⟩
    · exact (sheet_copyPoint T w (f, a) hx).symm.trans
        ((congrArg _ h).trans (sheet_copyPoint T w (f, b) hx))
    · exact (w f k).injective ((sheet_copyPoint_side T w (f, a) hx).symm.trans
        ((congrArg _ h).trans (sheet_copyPoint_side T w (f, b) hx)))
  · intro e
    obtain ⟨f, x, hx⟩ := Surface.IdealRealization.exists_rep
      ((toOfficial T).toHomeomorph.symm (T.crossingProj w e))
    have he : (toOfficial T).faceMap f x = T.crossingProj w e :=
      (toOfficial T).toHomeomorph.eq_symm_apply.1 hx
    suffices ∃ a, copyPoint T w (f, a) x = e from
      this.imp' (fun a => Surface.IdealRealization.mk _ (f, a) x) fun _ h => h
    rcases hside x with hx | ⟨k, hx⟩
    · refine ⟨T.sheet w (.inl f) e, eq_of_sheet_eq T w (c := .inl f) ?_ ?_ ?_⟩
      · rw [crossingProj_copyPoint]
        exact faceMap_mem_openFace T f hx
      · rw [crossingProj_copyPoint, he]
      · exact sheet_copyPoint T w _ hx
    · refine ⟨(w f k).symm (T.sheet w (.inr (T.side f k)) e),
        eq_of_sheet_eq T w (c := .inr (T.side f k)) ?_ ?_ ?_⟩
      · rw [crossingProj_copyPoint]
        exact Or.inl (faceMap_mem_inner T hx)
      · rw [crossingProj_copyPoint, he]
      · rw [sheet_copyPoint_side T w (f, (w f k).symm _) hx, Equiv.apply_symm_apply]

/-- For an ideal triangulation of a marked surface and a permutation of a discrete set `A` for each
side of each face, the official derived surface is homeomorphic to the total space of the covering
that the proofs construct from local trivialisations. -/
def crossingHomeomorph : DerivedSurface (toOfficial T).side w ≃ₜ T.CrossingSpace w :=
  (IsLocalHomeomorph.of_comp
    (by
      rw [show T.crossingProj w ∘ crossingMap T w = (toOfficial T).toHomeomorph ∘ proj _ w from
        funext (crossingProj_crossingMap T w)]
      exact (toOfficial T).toHomeomorph.isLocalHomeomorph.comp
        (isCoveringMap_proj (toOfficial T).sideLeTwo).isLocalHomeomorph)
    (T.isCoveringMap_crossingProj w).isLocalHomeomorph
    (continuous_crossingMap T w)).toHomeomorphOfBijective (bijective_crossingMap T w)

/-- The homeomorphism is one of coverings of the surface without its marked points. -/
theorem crossingProj_crossingHomeomorph (z : DerivedSurface (toOfficial T).side w) :
    T.crossingProj w (crossingHomeomorph T w z) = (toOfficial T).toHomeomorph (proj _ w z) :=
  crossingProj_crossingMap T w z

/-- The copy `a` of the open face `f` is the sheet `a` of the local trivialisation over this
face. -/
theorem localTriv_crossingHomeomorph (f : Fin T.numFaces) (a : A) {x : idealTriangle}
    (hx : ∀ i, 0 < (x : Fin 3 → ℝ) i) :
    (T.crossingCore w).localTriv (.inl f)
      (crossingHomeomorph T w (Surface.IdealRealization.mk _ (f, a) x)) =
        ((toOfficial T).faceMap f x, a) :=
  Prod.ext (crossingProj_copyPoint T w (f, a) x) (sheet_copyPoint T w (f, a) hx)

/-- On the side `k` of the copy `a` of the triangle `f` the sheet of the local trivialisation over
the star of the edge is the voltage of this side applied to `a`. -/
theorem localTriv_crossingHomeomorph_side (f : Fin T.numFaces) (a : A) {x : idealTriangle}
    {k : Fin 3} (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    (T.crossingCore w).localTriv (.inr (T.side f k))
      (crossingHomeomorph T w (Surface.IdealRealization.mk _ (f, a) x)) =
        ((toOfficial T).faceMap f x, w f k a) :=
  Prod.ext (crossingProj_copyPoint T w (f, a) x) (sheet_copyPoint_side T w (f, a) hx)

end Published2.Links.IdealTriangulation
