/-
Ideal triangulations of a marked surface as glued ideal triangles.
-/
import Canon.Bridge.Proofs.MullerSkein.Triangulation
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Scheme

/-!
# Ideal triangulations of a marked surface as glued ideal triangles

An ideal triangulation of a marked surface can be given by its edges, which are arcs between marked
points, and characteristic maps of the closed triangle (`Canon.IdealTriangulation`), or, on the
surface without its marked points, by a homeomorphism from ideal triangles glued along their sides
(`Surface.IdealTriangulation`).  This file turns every triangulation of the first kind into one of
the second kind with the same edges, the same faces and the same labels of the sides.  In the other
direction `Surface.IdealTriangulation.exists_other` turns every smooth positively oriented
triangulation of the second kind into one of the first.

In the first kind the two characteristic maps at an edge need not agree along it, in the second they
do: so the faces are first reparametrised until they follow the parameters of the edges.

## Main definitions

* `Published2.Links.IdealTriangulation.toOfficial`: the triangulation by glued triangles.

## Main results

* `Published2.Links.IdealTriangulation.toOfficial_side`,
  `Published2.Links.IdealTriangulation.image_edgeSet_toOfficial`,
  `Published2.Links.IdealTriangulation.image_faceSet_toOfficial`: it has the same labels of the
  sides, the same edges and the same faces.
-/

open Set

noncomputable section

namespace Published2.Links.IdealTriangulation

open Surface (idealTriangle planeToTriangle SideGlued sideAt)

variable {M : Canon.MarkedSurface} (T : Canon.IdealTriangulation M)

/-- Two different sides on one edge run along it in opposite directions. -/
theorem sidePoint_opposite {p r : Fin T.numFaces × Fin 3} (hne : p ≠ r)
    (h : T.side p.1 p.2 = T.side r.1 r.2) (s : ℝ) :
    T.sidePoint p.1 p.2 s = T.sidePoint r.1 r.2 (1 - s) := by
  rw [Canon.IdealTriangulation.sidePoint, Canon.IdealTriangulation.sidePoint,
    T.sense_eq_not hne h, h]
  cases T.sense r.1 r.2 <;> simp

/-- The points of an open side are the points of its open edge. -/
theorem sidePoint_mem_inner (f : Fin T.numFaces) (k : Fin 3) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    T.sidePoint f k s ∈ (T.edge (T.side f k)).inner := by
  rw [Canon.IdealTriangulation.sidePoint]
  split_ifs
  exacts [⟨s, hs, rfl⟩, ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩]

/-- An open side runs injectively. -/
theorem injOn_sidePoint (f : Fin T.numFaces) (k : Fin 3) :
    InjOn (T.sidePoint f k) (Ioo (0 : ℝ) 1) := by
  intro s hs u hu h
  rw [Canon.IdealTriangulation.sidePoint, Canon.IdealTriangulation.sidePoint] at h
  split_ifs at h
  · exact (T.edge _).injOn hs hu h
  · have := (T.edge _).injOn (x₁ := 1 - s) (x₂ := 1 - u) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ h
    linarith

/-- The ends of a side are marked points. -/
theorem sidePoint_zero_mem (f : Fin T.numFaces) (k : Fin 3) : T.sidePoint f k 0 ∈ M.marked := by
  rw [Canon.IdealTriangulation.sidePoint]
  split_ifs
  · exact (T.edge _).zero_mem
  · rw [sub_zero]
    exact (T.edge _).one_mem

/-- Every point of an open edge is a point of each open side on it. -/
theorem exists_sidePoint_eq (f : Fin T.numFaces) (k : Fin 3) {x : M.carrier}
    (hx : x ∈ (T.edge (T.side f k)).inner) : ∃ s ∈ Ioo (0 : ℝ) 1, T.sidePoint f k s = x := by
  obtain ⟨t, ht, rfl⟩ := hx
  by_cases h : T.sense f k
  · exact ⟨t, ht, by rw [Canon.IdealTriangulation.sidePoint, if_pos h]⟩
  · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by
      rw [Canon.IdealTriangulation.sidePoint, if_neg h, sub_sub_cancel]⟩

/-- The open side `k` of the plane triangle in barycentric coordinates. -/
theorem planeToTriangle_sidePath (k : Fin 3) (s : ℝ) :
    planeToTriangle (Canon.sidePath k s) = sideAt k s :=
  Surface.planeToTriangle_planeSide k s

/-- The point of the plane with given barycentric coordinates. -/
def planePoint (x : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x 1, x 2]

/-- The point of the plane depends continuously on its coordinates. -/
theorem continuous_planePoint : Continuous planePoint :=
  (PiLp.continuous_toLp 2 _).comp (by fun_prop)

/-- A point of the plane is given by its barycentric coordinates. -/
theorem planePoint_planeToTriangle (p : EuclideanSpace ℝ (Fin 2)) :
    planePoint (planeToTriangle p) = p := by
  ext i
  fin_cases i
  · exact Surface.planeToTriangle_apply_one p
  · exact Surface.planeToTriangle_apply_two p

/-- The barycentric coordinates of the point with given coordinates. -/
theorem planeToTriangle_planePoint {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    planeToTriangle (planePoint x) = x := by
  have h := hx.2
  rw [Fin.sum_univ_three] at h
  funext i
  fin_cases i
  · show planeToTriangle (planePoint x) 0 = x 0
    rw [Surface.planeToTriangle_apply_zero]
    show 1 - x 1 - x 2 = x 0
    linarith
  · exact Surface.planeToTriangle_apply_one _
  · exact Surface.planeToTriangle_apply_two _

/-- The points of the simplex are those of the closed plane triangle. -/
theorem planePoint_mem {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    planePoint x ∈ Canon.stdTriangle := by
  rw [Surface.mem_stdTriangle_iff, planeToTriangle_planePoint hx]
  exact hx.1

/-- The sides of the simplex are those of the plane triangle. -/
theorem planePoint_sideAt (k : Fin 3) (s : ℝ) : planePoint (sideAt k s) = Canon.sidePath k s := by
  rw [← planeToTriangle_sidePath, planePoint_planeToTriangle]

/-- A point of the ideal triangle is inside or on one side. -/
theorem pos_or_exists_sideAt (x : idealTriangle) :
    (∀ i, 0 < (x : Fin 3 → ℝ) i) ∨
      ∃ k, ∃ s ∈ Ioo (0 : ℝ) 1, (x : Fin 3 → ℝ) = sideAt k s := by
  refine or_iff_not_imp_left.2 fun h => ?_
  push Not at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨k, hk⟩ := Surface.exists_side_of_eq_zero
    (le_antisymm hi (Surface.idealTriangle_nonneg x.2 i))
  exact ⟨k, _, ⟨(Surface.idealTriangle_pos_of_side x.2 hk).2,
    Surface.idealTriangle_lt_one x.2 _⟩, Surface.eq_sideAt x.2 hk⟩

/-- Characteristic maps of the closed triangle which follow the parameters of the edges along the
sides glue to an ideal triangulation of the punctured surface, with the same labels of sides. -/
theorem exists_official_of_faces (φ : Fin T.numFaces → EuclideanSpace ℝ (Fin 2) → M.carrier)
    (hc : ∀ f, ContinuousOn (φ f) Canon.stdTriangle)
    (hi : ∀ f, BijOn (φ f) Canon.stdTriangleInterior (T.openFace f))
    (hs : ∀ f k, ∀ s ∈ Icc (0 : ℝ) 1, φ f (Canon.sidePath k s) = T.sidePoint f k s) :
    ∃ U : Surface.IdealTriangulation M.punctured (Fin T.numFaces) (Fin T.numEdges),
      U.side = T.side ∧ ∀ f p (hp : planeToTriangle p ∈ idealTriangle),
        (U.faceMap f ⟨planeToTriangle p, hp⟩ : M.carrier) = φ f p := by
  have hsurj : ∀ e : Fin T.numEdges, ∃ f k, T.side f k = e := fun e => by
    obtain ⟨p, hp⟩ := T.exists_side_eq e
    exact ⟨p.1, p.2, hp⟩
  have hle : Surface.SideLeTwo T.side := fun p q r h h' => by
    by_contra! hne
    have h1 := T.sense_eq_not hne.1 h
    have h2 := T.sense_eq_not hne.2.1 h'
    have h3 := T.sense_eq_not hne.2.2 (h.trans h')
    rw [h2] at h1
    cases hp : T.sense p.1 p.2 <;> cases hr : T.sense r.1 r.2 <;> simp_all
  -- the points of the open triangle and of the open sides
  have hpos : ∀ x : idealTriangle, (∀ i, 0 < (x : Fin 3 → ℝ) i) →
      planePoint x ∈ Canon.stdTriangleInterior := fun x hx => by
    rwa [Surface.mem_stdTriangleInterior_iff, planeToTriangle_planePoint x.2.1]
  have hside : ∀ f k, ∀ s ∈ Ioo (0 : ℝ) 1, φ f (planePoint (sideAt k s)) = T.sidePoint f k s :=
    fun f k s h => by rw [planePoint_sideAt, hs f k s (Ioo_subset_Icc_self h)]
  have hnm : ∀ f (x : idealTriangle), φ f (planePoint x) ∉ M.marked := fun f x => by
    rcases pos_or_exists_sideAt x with h | ⟨k, s, hs', e⟩
    · obtain ⟨z, hz, e⟩ := (hi f).mapsTo (hpos x h)
      rw [← e]
      exact T.notMem_marked f z hz
    · rw [e, hside f k s hs']
      obtain ⟨t, ht, e'⟩ := sidePoint_mem_inner T f k hs'
      rw [← e']
      exact (T.edge _).notMem_marked t ht
  have hglue' : ∀ f g (x y : idealTriangle), φ f (planePoint x) = φ g (planePoint y) →
      (⟨f, x⟩ : (_ : Fin T.numFaces) × idealTriangle) = ⟨g, y⟩ ∨
        SideGlued T.side ⟨f, x⟩ ⟨g, y⟩ := by
    intro f g x y h
    rcases pos_or_exists_sideAt x with hx | ⟨k, s, hs', ex⟩ <;>
      rcases pos_or_exists_sideAt y with hy | ⟨l, u, hu, ey⟩
    · left
      have hfx := (hi f).mapsTo (hpos x hx)
      have hgy := (hi g).mapsTo (hpos y hy)
      obtain rfl : f = g := by_contra fun hne =>
        disjoint_left.1 (T.face_disjoint hne) hfx (h ▸ hgy)
      have e := congrArg planeToTriangle ((hi f).injOn (hpos x hx) (hpos y hy) h)
      rw [planeToTriangle_planePoint x.2.1, planeToTriangle_planePoint y.2.1] at e
      rw [Subtype.ext e]
    · rw [ey, hside g l u hu] at h
      exact (disjoint_left.1 (T.edge_face_disjoint _ f) (sidePoint_mem_inner T g l hu)
        (h ▸ (hi f).mapsTo (hpos x hx))).elim
    · rw [ex, hside f k s hs'] at h
      exact (disjoint_left.1 (T.edge_face_disjoint _ g) (sidePoint_mem_inner T f k hs')
        (h ▸ (hi g).mapsTo (hpos y hy))).elim
    · rw [ex, ey, hside f k s hs', hside g l u hu] at h
      have hlab : T.side f k = T.side g l := by_contra fun hne =>
        disjoint_left.1 (T.edge_disjoint hne) (sidePoint_mem_inner T f k hs')
          (h ▸ sidePoint_mem_inner T g l hu)
      by_cases hp : ((f, k) : Fin T.numFaces × Fin 3) = (g, l)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        left
        have := injOn_sidePoint T f k hs' hu h
        rw [show x = y from Subtype.ext (by rw [ex, ey, this])]
      · right
        have hsu : s = 1 - u := by
          have e : T.sidePoint f k s = T.sidePoint f k (1 - u) := by
            rw [h, sidePoint_opposite T (p := (g, l)) (r := (f, k)) (Ne.symm hp) hlab.symm]
          exact injOn_sidePoint T f k hs' ⟨by linarith [hu.2], by linarith [hu.1]⟩ e
        refine ⟨k, l, hp, hlab, ?_, ?_, ?_, ?_⟩ <;> simp only [ex, ey]
        · exact Surface.sideAt_add_two k s
        · exact Surface.sideAt_add_two l u
        · rw [Surface.sideAt_self, Surface.sideAt_add_one, hsu]
        · rw [Surface.sideAt_self, Surface.sideAt_add_one, hsu, sub_sub_cancel]
  have hglue : ∀ p q : (_ : Fin T.numFaces) × idealTriangle,
      φ p.1 (planePoint (Surface.toSimplex p.2)) = φ q.1 (planePoint (Surface.toSimplex q.2)) ↔
        p = q ∨ SideGlued T.side p q := by
    rintro ⟨f, x⟩ ⟨g, y⟩
    refine ⟨hglue' f g x y, ?_⟩
    rintro (h | ⟨k, l, hne, hlab, hx, hy, h1, h2⟩)
    · rw [h]
    · simp only at hne hlab hx hy h1 h2
      have ex := Surface.eq_sideAt x.2 hx
      have ey := Surface.eq_sideAt y.2 hy
      have hx1 := Surface.idealTriangle_pos_of_side x.2 hx
      have hy1 := Surface.idealTriangle_pos_of_side y.2 hy
      show φ f (planePoint x) = φ g (planePoint y)
      rw [ex, ey, hside f k _ ⟨hx1.2, Surface.idealTriangle_lt_one x.2 _⟩,
        hside g l _ ⟨hy1.2, Surface.idealTriangle_lt_one y.2 _⟩,
        sidePoint_opposite T (p := (f, k)) (r := (g, l)) hne hlab, h2]
      congr 1
      have := Surface.idealTriangle_sum x.2 k
      linarith
  have hV : ∀ f (x : stdSimplex ℝ (Fin 3)), φ f (planePoint x) ∈ (M.marked : Set M.carrier) ↔
      ∃ i, (x : Fin 3 → ℝ) i = 1 := by
    intro f x
    constructor
    · intro h
      by_contra! hne
      exact hnm f ⟨x, x.2, hne⟩ h
    · rintro ⟨k, hk⟩
      have e : x.1 = sideAt k 0 := by
        have hk' : x.1 k = 1 := hk
        have h := x.2.2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk', add_eq_left] at h
        funext j
        rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 by decide) j k with rfl | hj | hj
        · rw [hk', Surface.sideAt_self, sub_zero]
        all_goals
          rw [(Finset.sum_eq_zero_iff_of_nonneg fun i _ => x.2.1 i).1 h j (by simp [hj]), hj]
        exacts [(Surface.sideAt_add_one k 0).symm, (Surface.sideAt_add_two k 0).symm]
      show φ f (planePoint x.1) ∈ _
      rw [e, planePoint_sideAt, hs f k 0 (left_mem_Icc.2 zero_le_one)]
      exact sidePoint_zero_mem T f k
  have hcov : ∀ y, y ∉ (M.marked : Set M.carrier) →
      ∃ f, ∃ x : stdSimplex ℝ (Fin 3), φ f (planePoint x) = y := fun y hy => by
    rcases (T.cover y).resolve_left hy with ⟨i, hi'⟩ | ⟨f, hf⟩
    · obtain ⟨⟨f, k⟩, rfl⟩ := T.exists_side_eq i
      obtain ⟨s, hs', e⟩ := exists_sidePoint_eq T f k hi'
      exact ⟨f, ⟨_, (Surface.sideAt_mem k hs'.1 hs'.2).1⟩, (hside f k s hs').trans e⟩
    · obtain ⟨p, hp, rfl⟩ := (hi f).surjOn hf
      have h := Surface.mem_stdTriangleInterior_iff.1 hp
      exact ⟨f, ⟨_, (Surface.planeToTriangle_mem_of_pos h).1⟩,
        congrArg (φ f) (planePoint_planeToTriangle p)⟩
  refine ⟨Surface.IdealTriangulation.ofClosed (M.marked : Set M.carrier) T.side hsurj hle
    (fun f x => φ f (planePoint x)) (fun f => (hc f).comp_continuous
      (continuous_planePoint.comp continuous_subtype_val) fun x => planePoint_mem x.2)
    hcov hV hglue, rfl, fun f p hp => ?_⟩
  exact congrArg (φ f) (planePoint_planeToTriangle p)

/-- The faces can be reparametrised so that they follow the parameters of the edges along their
sides.  The reparametrisation is a bijection of the closed triangle that keeps every open side. -/
theorem exists_matchedFace (f : Fin T.numFaces) :
    ∃ h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContinuousOn h Canon.stdTriangle ∧ BijOn h Canon.stdTriangle Canon.stdTriangle ∧
      BijOn h Canon.stdTriangleInterior Canon.stdTriangleInterior ∧
      (∀ k, BijOn h (Canon.stdTriangleSide k) (Canon.stdTriangleSide k)) ∧
      ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, T.face f (h (Canon.sidePath k s)) = T.sidePoint f k s := by
  classical
  obtain ⟨e, he⟩ := T.exists_facePolygon f
  obtain ⟨e₀, he₀⟩ := Canon.exists_homeomorph_stdTriangle_of_isRimLoop (n := 3)
    (β := Canon.rimPath) (by exact_mod_cast Canon.isRimLoop_rimPath)
  have hks : ∀ (k : Fin 3), ∀ s ∈ Icc (0 : ℝ) 1, ((k : ℕ) : ℝ) + s ∈ Icc (0 : ℝ) (3 : ℕ) := by
    intro k s hs
    have : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : (k : ℕ) ≤ 2)
    exact ⟨by linarith [hs.1, (k : ℕ).cast_nonneg (α := ℝ)], by push_cast; linarith [hs.2]⟩
  have he₀' : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ h, e₀.symm ⟨Canon.sidePath k s, h⟩ =
      Canon.polygonPoint 3 ((k : ℕ) + s) := fun k s hs h =>
    e₀.symm_apply_eq.2 (Subtype.ext (by rw [he₀ _ (hks k s hs), Canon.rimPath_add k hs]))
  let H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p =>
    if hp : p ∈ Canon.stdTriangle then e (e₀.symm ⟨p, hp⟩) else p
  have hH : ∀ p (hp : p ∈ Canon.stdTriangle), H p = e (e₀.symm ⟨p, hp⟩) := fun p hp => dif_pos hp
  have hHs : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1,
      H (Canon.sidePath k s) = e (Canon.polygonPoint 3 ((k : ℕ) + s)) := fun k s hs => by
    rw [hH _ (Canon.sidePath_mem_stdTriangle k hs), he₀' k s hs]
  have hmaps : MapsTo H Canon.stdTriangle Canon.stdTriangle := fun p hp => by
    rw [hH p hp]
    exact (e _).2
  have hinj : InjOn H Canon.stdTriangle := fun p hp q hq h => by
    rw [hH p hp, hH q hq] at h
    exact congrArg Subtype.val (e₀.symm.injective (e.injective (Subtype.ext h)))
  -- the boundary of the triangle is kept
  have hbd : ∀ q ∈ Canon.stdTriangle, q ∉ Canon.stdTriangleInterior →
      ∃ k, ∃ s ∈ Icc (0 : ℝ) 1, q = Canon.sidePath k s := fun q hq hq' => by
    rcases Canon.mem_stdTriangle_cases hq with h | ⟨k, hk⟩ | ⟨k, rfl⟩
    · exact absurd h hq'
    · rw [← Canon.sidePath_image] at hk
      obtain ⟨s, hs, rfl⟩ := hk
      exact ⟨k, s, Ioo_subset_Icc_self hs, rfl⟩
    · exact ⟨k, 0, left_mem_Icc.2 zero_le_one, by simp [Canon.sidePath]⟩
  have hnot : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, Canon.sidePath k s ∉ Canon.stdTriangleInterior := by
    intro k s _ h
    have := Surface.mem_stdTriangleInterior_iff.1 h (k + 2)
    rw [planeToTriangle_sidePath, Surface.sideAt_add_two] at this
    exact lt_irrefl _ this
  -- the vertices and the open sides are kept
  have h0 : ∀ k, H (Canon.sidePath k 0) = Canon.sidePath k 0 := fun k => by
    rw [hHs k 0 (left_mem_Icc.2 zero_le_one), (he k 0 (left_mem_Icc.2 zero_le_one)).2.2.1 rfl]
    simp [Canon.sidePath]
  have h1 : ∀ k, H (Canon.sidePath k 1) = Canon.sidePath k 1 := fun k => by
    rw [hHs k 1 (right_mem_Icc.2 zero_le_one), (he k 1 (right_mem_Icc.2 zero_le_one)).2.2.2 rfl]
    simp [Canon.sidePath]
  have hfwd : ∀ k, ∀ s ∈ Ioo (0 : ℝ) 1, H (Canon.sidePath k s) ∈ Canon.stdTriangleSide k := by
    intro k s hs
    have hs' := Ioo_subset_Icc_self hs
    obtain ⟨v, hv, ev⟩ := (he k s hs').1
    rw [hHs k s hs', ← ev]
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hv with rfl | rfl | hv'
    · have h2 := hinj (Canon.sidePath_mem_stdTriangle k hs')
        (Canon.sidePath_mem_stdTriangle k hv) ((hHs k s hs').trans (ev.symm.trans (h0 k).symm))
      exact absurd (Canon.sidePath_injective k h2) hs.1.ne'
    · have h2 := hinj (Canon.sidePath_mem_stdTriangle k hs')
        (Canon.sidePath_mem_stdTriangle k hv) ((hHs k s hs').trans (ev.symm.trans (h1 k).symm))
      exact absurd (Canon.sidePath_injective k h2) hs.2.ne
    · exact Canon.sidePath_image k ▸ mem_image_of_mem (Canon.sidePath k) hv'
  have hback' : ∀ k, ∀ u ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo (0 : ℝ) 1,
      H (Canon.sidePath k s) = Canon.sidePath k u := fun k u hu => by
    have hmem := Canon.sidePath_image k ▸ mem_image_of_mem (Canon.sidePath k) hu
    obtain ⟨s, hs, es⟩ := exists_sidePoint_eq T f k ((T.face_side f k).mapsTo hmem)
    refine ⟨s, hs, (T.face_side f k).injOn (hfwd k s hs) hmem ?_⟩
    rw [hHs k s (Ioo_subset_Icc_self hs), (he k s (Ioo_subset_Icc_self hs)).2.1, es]
  have hback : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1,
      H (Canon.sidePath k s) = Canon.sidePath k u := fun k u hu => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu'
    · exact ⟨0, hu, h0 k⟩
    · exact ⟨1, hu, h1 k⟩
    · obtain ⟨s, hs, h⟩ := hback' k u hu'
      exact ⟨s, Ioo_subset_Icc_self hs, h⟩
  refine ⟨H, ?_, ⟨hmaps, hinj, fun q hq => ⟨e₀ (e.symm ⟨q, hq⟩), (e₀ _).2, ?_⟩⟩,
    ⟨fun p hp => ?_, hinj.mono Canon.stdTriangleInterior_subset, fun q hq => ?_⟩,
    fun k => ⟨?_, hinj.mono (Canon.stdTriangleSide_subset k), ?_⟩,
    fun k s hs => by rw [hHs k s hs]; exact (he k s hs).2.1⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (e.continuous.comp e₀.symm.continuous)).congr
      fun p => (hH p p.2).symm
  · rw [hH _ (e₀ _).2, Subtype.coe_eta, e₀.symm_apply_apply, e.apply_symm_apply]
  · by_contra h
    have hp' := Canon.stdTriangleInterior_subset hp
    obtain ⟨k, u, hu, e'⟩ := hbd _ (hmaps hp') h
    obtain ⟨s, hs, e''⟩ := hback k u hu
    have := hinj hp' (Canon.sidePath_mem_stdTriangle k hs) (e'.trans e''.symm)
    exact hnot k s hs (this ▸ hp)
  · have hq' := Canon.stdTriangleInterior_subset hq
    refine ⟨e₀ (e.symm ⟨q, hq'⟩), ?_, ?_⟩
    · by_contra h
      obtain ⟨k, s, hs, e'⟩ := hbd _ (e₀ _).2 h
      obtain ⟨⟨u, hu, e''⟩, -⟩ := he k s hs
      refine hnot k u hu ?_
      rw [e'', ← hHs k s hs, ← e', hH _ (e₀ _).2, Subtype.coe_eta, e₀.symm_apply_apply,
        e.apply_symm_apply]
      exact hq
    · rw [hH _ (e₀ _).2, Subtype.coe_eta, e₀.symm_apply_apply, e.apply_symm_apply]
  · rw [← Canon.sidePath_image]
    rintro _ ⟨s, hs, rfl⟩
    exact Canon.sidePath_image k ▸ hfwd k s hs
  · rw [← Canon.sidePath_image]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨s, hs, h⟩ := hback' k u hu
    exact ⟨_, ⟨s, hs, rfl⟩, h⟩

/-- **Every ideal triangulation of a marked surface is glued from ideal triangles.**  The surface
without its marked points has an ideal triangulation glued from ideal triangles which has the same
edges and the same closed faces, and in which the sides of each face, read counterclockwise, lie
on the same edges.  The characteristic maps of the faces differ by bijections of the closed triangle
that keep the open sides. -/
theorem exists_official :
    ∃ U : Surface.IdealTriangulation M.punctured (Fin T.numFaces) (Fin T.numEdges),
      U.side = T.side ∧ (∀ i, Subtype.val '' U.edgeSet i = (T.edge i).inner) ∧
      (∀ f, Subtype.val '' U.faceSet f = T.face f '' Canon.stdTriangle \ M.marked) ∧
      ∀ f, ∃ h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        ContinuousOn h Canon.stdTriangle ∧ BijOn h Canon.stdTriangle Canon.stdTriangle ∧
        BijOn h Canon.stdTriangleInterior Canon.stdTriangleInterior ∧
        (∀ k, BijOn h (Canon.stdTriangleSide k) (Canon.stdTriangleSide k)) ∧
        ∀ x : idealTriangle, (U.faceMap f x : M.carrier) = T.face f (h (planePoint x)) := by
  choose h hc hb hi hk hs using exists_matchedFace T
  have hm : ∀ f, MapsTo (h f) Canon.stdTriangle Canon.stdTriangle := fun f => (hb f).mapsTo
  obtain ⟨U, hU, hface⟩ := exists_official_of_faces T (fun f p => T.face f (h f p))
    (fun f => (T.face_continuousOn f).comp (hc f) (hm f))
    (fun f => ((T.face_injOn f).bijOn_image).comp (hi f)) hs
  have hface' : ∀ f (x : idealTriangle),
      (U.faceMap f x : M.carrier) = T.face f (h f (planePoint x)) := fun f x => by
    rw [← hface f (planePoint x) (by rw [planeToTriangle_planePoint x.2.1]; exact x.2)]
    congr 2
    exact Subtype.ext (planeToTriangle_planePoint x.2.1).symm
  have hside : ∀ f k, ∀ s (hs' : s ∈ Ioo (0 : ℝ) 1),
      (U.faceMap f ⟨_, Surface.sideAt_mem k hs'.1 hs'.2⟩ : M.carrier) = T.sidePoint f k s :=
    fun f k s hs' => by rw [hface', planePoint_sideAt, hs f k s (Ioo_subset_Icc_self hs')]
  refine ⟨U, hU, fun i => Subset.antisymm ?_ fun y hy => ?_,
    fun f => Subset.antisymm ?_ fun y hy => ?_, fun f => ⟨h f, hc f, hb f, hi f, hk f, hface' f⟩⟩
  · rintro _ ⟨_, ⟨f, k, x, rfl, hx, rfl⟩, rfl⟩
    have hs' := (Surface.idealTriangle_pos_of_side x.2 hx).2
    have hs'' := Surface.idealTriangle_lt_one x.2 (k + 1)
    rw [show x = ⟨_, Surface.sideAt_mem k hs' hs''⟩ from Subtype.ext (Surface.eq_sideAt x.2 hx),
      hside f k _ ⟨hs', hs''⟩, hU]
    exact sidePoint_mem_inner T f k ⟨hs', hs''⟩
  · obtain ⟨⟨f, k⟩, rfl⟩ := T.exists_side_eq i
    obtain ⟨s, hs', rfl⟩ := exists_sidePoint_eq T f k hy
    exact ⟨_, ⟨f, k, _, by rw [hU], Surface.sideAt_add_two k s, rfl⟩, hside f k s hs'⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨hface' f x ▸ mem_image_of_mem _ (hm f (planePoint_mem x.2.1)), (U.faceMap f x).2⟩
  · obtain ⟨⟨p, hp, rfl⟩, hy⟩ := hy
    rcases Canon.mem_stdTriangle_cases hp with hp | ⟨k, hk⟩ | ⟨k, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := (hi f).surjOn hp
      have hq' := Surface.planeToTriangle_mem_of_pos (Surface.mem_stdTriangleInterior_iff.1 hq)
      exact ⟨_, ⟨⟨_, hq'⟩, rfl⟩, by rw [hface', planePoint_planeToTriangle]⟩
    · obtain ⟨s, hs', e⟩ := exists_sidePoint_eq T f k ((T.face_side f k).mapsTo hk)
      exact ⟨_, ⟨_, rfl⟩, (hside f k s hs').trans e⟩
    · exact absurd (T.face_vertex_mem_marked f k) hy

/-- The ideal triangulation of the punctured surface, glued from ideal triangles, with the edges and
the faces of a triangulation of the marked surface. -/
def toOfficial :
    Surface.IdealTriangulation M.punctured (Fin T.numFaces) (Fin T.numEdges) :=
  (exists_official T).choose

/-- The sides of the faces of the two triangulations lie on the same edges. -/
theorem toOfficial_side : (toOfficial T).side = T.side :=
  (exists_official T).choose_spec.1

/-- The two triangulations have the same edges. -/
theorem image_edgeSet_toOfficial (i : Fin T.numEdges) :
    Subtype.val '' (toOfficial T).edgeSet i = (T.edge i).inner :=
  (exists_official T).choose_spec.2.1 i

/-- The two triangulations have the same faces, up to the marked points at their corners. -/
theorem image_faceSet_toOfficial (f : Fin T.numFaces) :
    Subtype.val '' (toOfficial T).faceSet f = T.face f '' Canon.stdTriangle \ M.marked :=
  (exists_official T).choose_spec.2.2.1 f

/-- The characteristic maps of the faces of the two triangulations differ by bijections of the
closed triangle that keep the open triangle and the open sides. -/
theorem exists_faceMap_toOfficial (f : Fin T.numFaces) :
    ∃ h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContinuousOn h Canon.stdTriangle ∧ BijOn h Canon.stdTriangle Canon.stdTriangle ∧
      BijOn h Canon.stdTriangleInterior Canon.stdTriangleInterior ∧
      (∀ k, BijOn h (Canon.stdTriangleSide k) (Canon.stdTriangleSide k)) ∧
      ∀ x : idealTriangle, ((toOfficial T).faceMap f x : M.carrier) = T.face f (h (planePoint x)) :=
  (exists_official T).choose_spec.2.2.2 f

end Published2.Links.IdealTriangulation
