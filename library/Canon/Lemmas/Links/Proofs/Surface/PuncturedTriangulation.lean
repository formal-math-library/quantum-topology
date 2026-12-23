import Canon.Lemmas.FareySet.IsotopyInvariance
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Exceptional
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.OpenFace
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideEnds
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideProgress

/-!
# Triangulations of a marked surface and of the punctured surface

An ideal triangulation of a marked surface, `Canon.IdealTriangulation`, consists of smooth arcs
between the marked points and of smooth triangles. Removing the marked points it becomes an ideal
triangulation of the punctured surface in the sense of `Surface.IdealTriangulation`: a family of
ideal triangles glued along their sides. The triangles are reparametrised near their sides, so
that two sides on one edge run through it at the same speed.

## Main definitions and results

* `Published.Links.Triangulation.toPunctured`: the triangulation of the punctured surface.
* `Published.Links.Triangulation.toPunctured_side`: it has the same sides.
* `Published.Links.Triangulation.image_edgeSet_toPunctured`: it has the same edges.
-/

open Set Function Topology

noncomputable section

namespace Published.Links.Triangulation

open Canon Surface Canon.IdealTriangulation

variable {M : Canon.MarkedSurface} (T : Canon.IdealTriangulation M)

/-- The vertices in cyclic order from any of them. -/
theorem fin_three_cases : ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by decide

/-- A sum over the three vertices may start at any vertex. -/
theorem sum_cyclic (k : Fin 3) (b : Fin 3 → ℝ) :
    b 0 + b 1 + b 2 = b k + b (k + 1) + b (k + 2) := by
  fin_cases k
  · rfl
  · show b 0 + b 1 + b 2 = b 1 + b 2 + b 0
    ring
  · show b 0 + b 1 + b 2 = b 2 + b 0 + b 1
    ring

/-- The straightening of a face covers the closed triangle. -/
theorem surjOn_straighten (e : ℝ) (f : Fin T.numFaces) :
    SurjOn (T.straighten e f) stdTriangle stdTriangle := by
  intro y hy
  obtain ⟨k, hk⟩ := exists_mem_stdTriangleClosedSector hy
  obtain ⟨-, h₁, h₂⟩ := hk
  have hsum : stdTriangleCoord k y + stdTriangleCoord (k + 1) y + stdTriangleCoord (k + 2) y =
      1 := by
    rw [← sum_cyclic k fun j => stdTriangleCoord j y]
    exact sum_stdTriangleCoord y
  have hm0 := mem_stdTriangle_iff_coord.1 hy (k + 2)
  set m := stdTriangleCoord (k + 2) y with hm
  set s := stdTriangleCoord k y + stdTriangleCoord (k + 1) y - 2 * m with hs
  have hs0 : 0 ≤ s := by linarith
  -- the position along the side is reached by the intermediate value theorem
  obtain ⟨t, ht, hty⟩ : ∃ t ∈ Icc (0 : ℝ) 1, s * ((1 - marginWeight e m) * t +
      marginWeight e m * T.sideProgress f k t) = stdTriangleCoord (k + 1) y - m := by
    rcases hs0.eq_or_lt with h | h
    · exact ⟨0, left_mem_Icc.2 zero_le_one, by rw [← h, zero_mul]; linarith⟩
    · obtain ⟨b₀, b₁, -, -⟩ := T.blend_spec f k (marginWeight_mem e m)
      have hc : ContinuousOn (fun t => (1 - marginWeight e m) * t +
          marginWeight e m * T.sideProgress f k t) (Icc 0 1) :=
        ((continuous_const.mul continuous_id).add
          (continuous_const.mul (T.continuous_sideProgress f k))).continuousOn
      obtain ⟨t, ht, e'⟩ := intermediate_value_Icc zero_le_one hc
        (show (stdTriangleCoord (k + 1) y - m) / s ∈ Icc _ _ from
          ⟨b₀.trans_le (div_nonneg (by linarith) h.le),
            ((div_le_one h).2 (by linarith)).trans_eq b₁.symm⟩)
      exact ⟨t, ht, (congrArg (s * ·) e').trans (by field_simp)⟩
  have hne : ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 2 ≠ j + 1 := by decide
  obtain ⟨n₁, n₂, n₃⟩ := hne k
  set b : Fin 3 → ℝ := fun j =>
    if j = k then m + s * (1 - t) else if j = k + 1 then m + s * t else m with hb
  have hbs : b 0 + b 1 + b 2 = 1 := by
    rw [sum_cyclic k b]
    simp only [hb, if_true, n₁, n₂, n₃, if_false]
    linarith
  have c₀ : stdTriangleCoord k (stdTriangleCombo b) = m + s * (1 - t) := by
    rw [stdTriangleCoord_combo hbs]; simp [hb]
  have c₁ : stdTriangleCoord (k + 1) (stdTriangleCombo b) = m + s * t := by
    rw [stdTriangleCoord_combo hbs]; simp [hb, n₁]
  have c₂ : stdTriangleCoord (k + 2) (stdTriangleCombo b) = m := by
    rw [stdTriangleCoord_combo hbs]; simp [hb, n₂, n₃]
  have hst : 0 ≤ s * t := mul_nonneg hs0 ht.1
  have hst' : 0 ≤ s * (1 - t) := mul_nonneg hs0 (by linarith [ht.2])
  have hz : stdTriangleCombo b ∈ stdTriangleClosedSector k := by
    refine ⟨mem_stdTriangle_iff_coord.2 fun j => ?_, by rw [c₀, c₂]; linarith,
      by rw [c₁, c₂]; linarith⟩
    rcases fin_three_cases j k with rfl | rfl | rfl
    · rw [c₀]; linarith
    · rw [c₁]; linarith
    · rw [c₂]; exact hm0
  refine ⟨_, hz.1, ?_⟩
  obtain ⟨d₂, d₀, d₁⟩ := T.straighten_coord_of_mem e f hz m (s * (1 - t)) (s * t) _ c₂.symm
    (by rw [c₀]; ring) (by rw [c₁]; ring) rfl
  have hsum' : s * (1 - t) + s * t = s := by ring
  rw [hsum'] at d₀ d₁
  have key : s * ((1 - marginWeight e m) * (s * t / s) +
      marginWeight e m * T.sideProgress f k (s * t / s)) = stdTriangleCoord (k + 1) y - m := by
    rcases hs0.eq_or_lt with h | h
    · rw [← h, zero_mul] at hty ⊢
      exact hty
    · rwa [mul_div_cancel_left₀ t h.ne']
  refine eq_of_stdTriangleCoord_eq fun j => ?_
  rcases fin_three_cases j k with rfl | rfl | rfl
  · rw [d₀, mul_sub, mul_one, key]; linarith
  · rw [d₁, key]; linarith
  · rw [d₂]

/-- The straightening of a face with margin one quarter, as a homeomorphism of the closed
triangle. -/
def straightenHomeomorph (f : Fin T.numFaces) : stdTriangle ≃ₜ stdTriangle :=
  have : CompactSpace stdTriangle := isCompact_iff_compactSpace.1 isCompact_stdTriangle
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun z : stdTriangle => (⟨T.straighten (1 / 4) f z, T.straighten_mem_stdTriangle _ f z.2⟩ :
        stdTriangle))
      ⟨fun z w h => Subtype.ext (T.straighten_injOn _ f z.2 w.2 (congrArg Subtype.val h)),
        fun w => by
          obtain ⟨z, hz, h⟩ := surjOn_straighten T (1 / 4) f w.2
          exact ⟨⟨z, hz⟩, Subtype.ext h⟩⟩)
    (((T.continuous_straighten _ f).comp continuous_subtype_val).subtype_mk _)

/-- The value of the straightening. -/
theorem coe_straightenHomeomorph (f : Fin T.numFaces) (z : stdTriangle) :
    (straightenHomeomorph T f z : EuclideanSpace ℝ (Fin 2)) = T.straighten (1 / 4) f z :=
  rfl

/-- A point of the closed simplex as a point of the closed triangle in the plane. -/
def trianglePoint (x : stdSimplex ℝ (Fin 3)) : stdTriangle :=
  ⟨stdTriangleCombo x.1, mem_stdTriangle_iff_coord.2 fun j => by
    rw [stdTriangleCoord_combo ((Fin.sum_univ_three _).symm.trans x.2.2)]
    exact x.2.1 j⟩

/-- The barycentric coordinates of a point of the triangle. -/
theorem coord_trianglePoint (x : stdSimplex ℝ (Fin 3)) (j : Fin 3) :
    stdTriangleCoord j (trianglePoint x) = x.1 j :=
  stdTriangleCoord_combo ((Fin.sum_univ_three _).symm.trans x.2.2) j

/-- The passage to the plane is continuous. -/
theorem continuous_trianglePoint : Continuous trianglePoint := by
  refine Continuous.subtype_mk ?_ _
  have h : ∀ j, Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 j := fun j =>
    (continuous_apply j).comp continuous_subtype_val
  exact (((h 0).smul continuous_const).add ((h 1).smul continuous_const)).add
    ((h 2).smul continuous_const)

/-- Every point of the triangle comes from the simplex. -/
theorem surjective_trianglePoint : Surjective trianglePoint := fun z =>
  ⟨⟨fun j => stdTriangleCoord j z, fun j => mem_stdTriangle_iff_coord.1 z.2 j,
    (Fin.sum_univ_three _).trans (sum_stdTriangleCoord _)⟩,
    Subtype.ext (eq_of_stdTriangleCoord_eq fun j => coord_trianglePoint _ j)⟩

/-- The passage to the plane is injective. -/
theorem injective_trianglePoint : Injective trianglePoint := fun x y h =>
  Subtype.ext (funext fun j => (coord_trianglePoint x j).symm.trans
    ((congrArg (fun z : stdTriangle => stdTriangleCoord j z) h).trans (coord_trianglePoint y j)))

/-- The characteristic map of a face on the closed simplex, run through along each side in the
parameter of the edge. -/
def evenFace (f : Fin T.numFaces) (x : stdSimplex ℝ (Fin 3)) : M.carrier :=
  T.face f ((straightenHomeomorph T f).symm (trianglePoint x) : EuclideanSpace ℝ (Fin 2))

/-- The characteristic maps are continuous. -/
theorem continuous_evenFace (f : Fin T.numFaces) : Continuous (evenFace T f) :=
  (T.face_continuousOn f).comp_continuous (continuous_subtype_val.comp
    ((straightenHomeomorph T f).symm.continuous.comp continuous_trianglePoint)) fun x =>
      ((straightenHomeomorph T f).symm (trianglePoint x)).2

/-- The characteristic map at a straightened point. -/
theorem evenFace_of_straighten (f : Fin T.numFaces) {x : stdSimplex ℝ (Fin 3)}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangle)
    (h : T.straighten (1 / 4) f z = trianglePoint x) : evenFace T f x = T.face f z := by
  have : (straightenHomeomorph T f).symm (trianglePoint x) = ⟨z, hz⟩ :=
    (straightenHomeomorph T f).symm_apply_eq.2 (Subtype.ext h.symm)
  rw [evenFace, this]

/-- The sign of a side: whether it starts at the start of its edge. -/
def Starts (f : Fin T.numFaces) (k : Fin 3) : Prop := T.sideParam f k 0 = 0

open scoped Classical in
/-- On the side `k` of a face the characteristic map is the edge, in its own parameter or in the
reversed one. -/
theorem evenFace_side (f : Fin T.numFaces) (k : Fin 3) {x : stdSimplex ℝ (Fin 3)}
    (hx : x.1 (k + 2) = 0) :
    evenFace T f x = T.edge (T.side f k) (if Starts T f k then x.1 (k + 1)
      else 1 - x.1 (k + 1)) := by
  have hu : x.1 (k + 1) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨x.2.1 _, ?_⟩
    have h := (sum_cyclic k x.1).symm.trans ((Fin.sum_univ_three _).symm.trans x.2.2)
    linarith [x.2.1 k, x.2.1 (k + 2)]
  obtain ⟨p₀, p₁, -, -, -⟩ := T.sideProgress_spec f k
  obtain ⟨s, hs, hsu⟩ := intermediate_value_Icc zero_le_one
    (T.continuous_sideProgress f k).continuousOn (by rwa [p₀, p₁] : x.1 (k + 1) ∈ _)
  have hne : ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 2 ≠ j + 1 := by decide
  obtain ⟨n₁, n₂, n₃⟩ := hne k
  rw [evenFace_of_straighten T f (sidePath_mem_stdTriangle k hs) ?_, ← T.edge_sideParam f k hs]
  · congr 1
    rw [T.sideProgress_eq f k hs] at hsu
    unfold Starts
    split_ifs at hsu ⊢
    · exact hsu
    · linarith
  · rw [T.straighten_sidePath _ f k hs, hsu]
    refine eq_of_stdTriangleCoord_eq fun j => ?_
    rw [coord_trianglePoint, stdTriangleCoord_sidePath]
    have h := (sum_cyclic k x.1).symm.trans ((Fin.sum_univ_three _).symm.trans x.2.2)
    rcases fin_three_cases j k with rfl | rfl | rfl
    · simp only [if_true]; linarith
    · simp only [n₁, if_true, if_false]
    · simp only [n₂, n₃, if_false]; exact hx.symm

/-- Two sides along one edge start at different ends of it. -/
theorem starts_iff_not {p q : Fin T.numFaces × Fin 3} (hne : p ≠ q)
    (h : T.side p.1 p.2 = T.side q.1 q.2) : Starts T p.1 p.2 ↔ ¬ Starts T q.1 q.2 := by
  have e := T.sideEnd_eq_of_side_eq hne h
  rw [T.sideEnd_succ] at e
  have ep : T.sideEnd p.1 p.2 p.2 = T.sideParam p.1 p.2 0 := by simp [sideEnd]
  have eq : T.sideEnd q.1 q.2 q.2 = T.sideParam q.1 q.2 0 := by simp [sideEnd]
  rw [ep, eq] at e
  unfold Starts
  rw [e]
  rcases T.sideEnd_eq_zero_or_one q.1 q.2 q.2 with h' | h' <;> rw [eq] at h' <;> simp [h']

/-- The point of the triangle in the plane whose image is a value of the even face map. -/
theorem exists_evenFace_eq (f : Fin T.numFaces) (x : stdSimplex ℝ (Fin 3)) :
    ∃ z ∈ stdTriangle, T.straighten (1 / 4) f z = trianglePoint x ∧ evenFace T f x = T.face f z :=
  ⟨_, ((straightenHomeomorph T f).symm (trianglePoint x)).2,
    congrArg Subtype.val ((straightenHomeomorph T f).apply_symm_apply (trianglePoint x)), rfl⟩

/-- Two points of the simplex with the same image in the triangle after straightening agree. -/
theorem eq_of_straighten_eq {x y : stdSimplex ℝ (Fin 3)} {f : Fin T.numFaces}
    {z : EuclideanSpace ℝ (Fin 2)} (hx : T.straighten (1 / 4) f z = trianglePoint x)
    (hy : T.straighten (1 / 4) f z = trianglePoint y) : x = y :=
  injective_trianglePoint (Subtype.ext (hx.symm.trans hy))

/-- A point of the ideal triangle lies inside or on exactly one open side. -/
theorem idealTriangle_cases (x : idealTriangle) :
    (∀ j, 0 < x.1 j) ∨ ∃ k : Fin 3, x.1 (k + 2) = 0 ∧ x.1 (k + 1) ∈ Ioo (0 : ℝ) 1 ∧
      x.1 k = 1 - x.1 (k + 1) := by
  by_cases h : ∀ j, 0 < x.1 j
  · exact .inl h
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have hj0 : x.1 j = 0 := le_antisymm hj (x.2.1.1 j)
    have e : ∀ j : Fin 3, j + 1 + 2 = j ∧ j + 1 + 1 = j + 2 := by decide
    obtain ⟨e₁, e₂⟩ := e j
    have hs := (sum_cyclic j x.1).symm.trans ((Fin.sum_univ_three _).symm.trans x.2.1.2)
    refine .inr ⟨j + 1, by rw [e₁, hj0], ⟨?_, ?_⟩, by rw [e₂]; linarith⟩
    · rw [e₂]
      refine (x.2.1.1 _).lt_of_ne fun h0 => x.2.2 (j + 1) ?_
      linarith
    · rw [e₂]
      refine lt_of_le_of_ne ?_ (x.2.2 (j + 2))
      linarith [x.2.1.1 (j + 1)]

/-- Points of the simplex with positive coordinates come from the open triangle. -/
theorem mem_interior_of_pos {x : stdSimplex ℝ (Fin 3)} (hx : ∀ j, 0 < x.1 j)
    {f : Fin T.numFaces} {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangle)
    (h : T.straighten (1 / 4) f z = trianglePoint x) : z ∈ stdTriangleInterior := by
  have key : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, z ≠ sidePath k s := fun k s hs e => by
    have h0 := hx (k + 2)
    have hne : ∀ j : Fin 3, j + 2 ≠ j ∧ j + 2 ≠ j + 1 := by decide
    obtain ⟨n₂, n₃⟩ := hne k
    rw [← coord_trianglePoint, ← h, e, T.straighten_sidePath _ f k hs, stdTriangleCoord_sidePath,
      if_neg n₂, if_neg n₃] at h0
    exact lt_irrefl _ h0
  rcases mem_stdTriangle_cases hz with hi | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact hi
  · rw [← sidePath_image] at hk
    obtain ⟨s, hs, e⟩ := hk
    exact (key k s (Ioo_subset_Icc_self hs) e.symm).elim
  · exact (key k 0 (left_mem_Icc.2 zero_le_one) (by simp [sidePath, hk])).elim

/-- On an open side the face map lies on the edge along it. -/
theorem evenFace_param_mem {f : Fin T.numFaces} {k : Fin 3} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    [Decidable (Starts T f k)] : (if Starts T f k then t else 1 - t) ∈ Ioo (0 : ℝ) 1 := by
  split_ifs
  · exact ht
  · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- **Points of the surface off the marked points are glued along the sides only.** -/
theorem evenFace_eq_iff (p q : (_ : Fin T.numFaces) × idealTriangle) :
    evenFace T p.1 (toSimplex p.2) = evenFace T q.1 (toSimplex q.2) ↔
      p = q ∨ SideGlued T.side p q := by
  classical
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  obtain ⟨z, hz, hzx, ex⟩ := exists_evenFace_eq T f (toSimplex x)
  obtain ⟨w, hw, hwy, ey⟩ := exists_evenFace_eq T g (toSimplex y)
  have hxy : toSimplex x = toSimplex y → x = y := fun h =>
    Subtype.ext (congrArg (fun s : stdSimplex ℝ (Fin 3) => s.1) h)
  constructor
  · intro h
    have h' : T.face f z = T.face g w := ex.symm.trans (h.trans ey)
    rcases idealTriangle_cases x with hx | ⟨k, hk0, hk1, hk2⟩
    · obtain ⟨rfl, rfl⟩ := T.eq_of_face_eq_interior hw (mem_interior_of_pos T hx hz hzx) h'.symm
      exact .inl (congrArg _ (hxy (eq_of_straighten_eq T hzx hwy)))
    rcases idealTriangle_cases y with hy | ⟨l, hl0, hl1, hl2⟩
    · obtain ⟨rfl, rfl⟩ := T.eq_of_face_eq_interior hz (mem_interior_of_pos T hy hw hwy) h'
      exact .inl (congrArg _ (hxy (eq_of_straighten_eq T hzx hwy)))
    have h2 := (evenFace_side T f k (x := toSimplex x) hk0).symm.trans
      (h.trans (evenFace_side T g l (x := toSimplex y) hl0))
    have hu := evenFace_param_mem T (f := f) (k := k) hk1
    have hv := evenFace_param_mem T (f := g) (k := l) hl1
    have hside : T.side f k = T.side g l := by
      by_contra hne
      exact disjoint_left.1 (T.edge_disjoint hne) (mem_image_of_mem _ hu)
        (h2 ▸ mem_image_of_mem _ hv)
    by_cases hp : (f, k) = (g, l)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      have h3 := (T.edge _).injOn hu hv h2
      have h4 : x.1 (k + 1) = y.1 (k + 1) := by
        split_ifs at h3
        · exact h3
        · exact sub_right_injective h3
      refine .inl (congrArg _ (Subtype.ext (funext fun j => ?_)))
      rcases fin_three_cases j k with rfl | rfl | rfl
      · rw [hk2, hl2, h4]
      · exact h4
      · rw [hk0, hl0]
    · have hst := starts_iff_not T hp hside
      have h3 : (if Starts T f k then x.1 (k + 1) else 1 - x.1 (k + 1)) =
          if Starts T g l then y.1 (l + 1) else 1 - y.1 (l + 1) := by
        have : T.edge (T.side f k) = T.edge (T.side g l) := congrArg _ hside
        exact (T.edge _).injOn hu hv (h2.trans (by rw [hside]; rfl))
      have h4 : x.1 (k + 1) = 1 - y.1 (l + 1) := by
        by_cases hs : Starts T g l
        · rw [if_neg (fun h => hst.1 h hs), if_pos hs] at h3
          linarith
        · rw [if_pos (hst.2 hs), if_neg hs] at h3
          exact h3
      exact .inr ⟨k, l, hp, hside, hk0, hl0, by rw [hl2, h4], by rw [hk2, h4]; ring⟩
  · rintro (h | ⟨k, l, hp, hside, hk0, hl0, h1, h2⟩)
    · cases h
      rfl
    · refine (evenFace_side T f k (x := toSimplex x) hk0).trans (Eq.trans ?_
        (evenFace_side T g l (x := toSimplex y) hl0).symm)
      have hst := starts_iff_not T hp hside
      have h1' : y.1 l = x.1 (k + 1) := h1
      have hs := (sum_cyclic l y.1).symm.trans ((Fin.sum_univ_three _).symm.trans y.2.1.2)
      have hl0' : y.1 (l + 2) = 0 := hl0
      have h4 : x.1 (k + 1) = 1 - y.1 (l + 1) := by linarith
      show T.edge (T.side f k) (if Starts T f k then x.1 (k + 1) else 1 - x.1 (k + 1)) =
        T.edge (T.side g l) (if Starts T g l then y.1 (l + 1) else 1 - y.1 (l + 1))
      have hside' : T.side f k = T.side g l := hside
      rw [hside']
      congr 1
      by_cases hs : Starts T g l
      · rw [if_neg (fun h => hst.1 h hs), if_pos hs]
        linarith
      · rw [if_pos (hst.2 hs), if_neg hs]
        exact h4

/-- The value of a face map is marked exactly at the vertices. -/
theorem evenFace_mem_marked_iff (f : Fin T.numFaces) (x : stdSimplex ℝ (Fin 3)) :
    evenFace T f x ∈ (M.marked : Set M.carrier) ↔ ∃ i, x.1 i = 1 := by
  obtain ⟨z, hz, hzx, ex⟩ := exists_evenFace_eq T f x
  rw [ex, Finset.mem_coe, T.face_mem_marked_iff hz]
  constructor
  · rintro ⟨i, rfl⟩
    rw [T.straighten_vertex] at hzx
    exact ⟨i, by
      rw [← coord_trianglePoint, ← hzx, stdTriangleCoord_vertex, if_pos rfl]⟩
  · rintro ⟨i, hi⟩
    have hv : T.straighten (1 / 4) f (stdTriangleVertex i) = trianglePoint x := by
      rw [T.straighten_vertex]
      refine eq_of_stdTriangleCoord_eq fun j => ?_
      rw [coord_trianglePoint, stdTriangleCoord_vertex]
      split_ifs with h
      · rw [h, hi]
      · have hs := (sum_cyclic i x.1).symm.trans ((Fin.sum_univ_three _).symm.trans x.2.2)
        have h1 := x.2.1 (i + 1)
        have h2 := x.2.1 (i + 2)
        rcases fin_three_cases j i with rfl | rfl | rfl
        · exact (h rfl).elim
        · linarith
        · linarith
    exact ⟨i, T.straighten_injOn _ f (stdTriangleVertex_mem i) hz (hv.trans hzx.symm)⟩

/-- Every edge lies on one side of a face or on two. -/
theorem side_le_two : SideLeTwo T.side := by
  intro p q r hpq hqr
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  have hcard : ({p, q, r} : Set (Fin T.numFaces × Fin 3)).ncard = 3 := by
    rw [Set.ncard_eq_toFinset_card']
    simp [h1, h2, h3]
  have hsub : ({p, q, r} : Set (Fin T.numFaces × Fin 3)) ⊆
      {s | T.side s.1 s.2 = T.side q.1 q.2} := by
    rintro s (rfl | rfl | rfl)
    exacts [hpq, rfl, hqr.symm]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rcases (T.edge (T.side q.1 q.2)).isInterior_or_isBoundary with hi | hi
  · rw [T.ncard_interior _ hi] at hle
    omega
  · rw [T.ncard_boundary _ hi] at hle
    omega

/-- The surface without its marked points, cut into ideal triangles along the edges of a
triangulation of the marked surface. -/
def toPunctured : Surface.IdealTriangulation {x : M.carrier // x ∉ (M.marked : Set M.carrier)}
    (Fin T.numFaces) (Fin T.numEdges) :=
  Surface.IdealTriangulation.ofClosed (M.marked : Set M.carrier) T.side
    (fun e => by
      obtain ⟨p, hp⟩ := T.exists_side_eq e
      exact ⟨p.1, p.2, hp⟩)
    (side_le_two T) (evenFace T) (continuous_evenFace T)
    (fun y _ => by
      obtain ⟨f, z, hz, rfl⟩ := T.exists_face_eq y
      obtain ⟨x, hx⟩ := surjective_trianglePoint (straightenHomeomorph T f ⟨z, hz⟩)
      exact ⟨f, x, evenFace_of_straighten T f hz (congrArg Subtype.val hx).symm⟩)
    (evenFace_mem_marked_iff T) (evenFace_eq_iff T)

/-- The triangulation of the punctured surface has the same sides. -/
@[simp]
theorem toPunctured_side (f : Fin T.numFaces) (k : Fin 3) :
    (toPunctured T).side f k = T.side f k :=
  rfl

/-- The face maps of the triangulation of the punctured surface. -/
theorem coe_toPunctured_faceMap (f : Fin T.numFaces) (x : idealTriangle) :
    ((toPunctured T).faceMap f x : M.carrier) = evenFace T f (toSimplex x) :=
  rfl

open scoped Classical in
/-- A side of a face of the triangulation of the punctured surface runs through its edge in the
parameter of the edge or in the reversed one. -/
theorem coe_edgeArc_toPunctured (f : Fin T.numFaces) (k : Fin 3) (t : Ioo (0 : ℝ) 1) :
    (FareySet.edgeArc (toPunctured T) f k t).1 =
      T.edge (T.side f k) (if Starts T f k then (t : ℝ) else 1 - t) := by
  refine (evenFace_side T f k (x := toSimplex (FareySet.sideArc k t))
    (sideAt_add_two k t)).trans ?_
  show T.edge (T.side f k) (if Starts T f k then sideAt k t (k + 1)
    else 1 - sideAt k t (k + 1)) = _
  rw [sideAt_add_one]

/-- The edges of the triangulation of the punctured surface are the open edges. -/
theorem image_edgeSet_toPunctured (i : Fin T.numEdges) :
    Subtype.val '' (toPunctured T).edgeSet i = (T.edge i).inner := by
  classical
  obtain ⟨⟨f, k⟩, rfl⟩ := T.exists_side_eq i
  have h := FareySet.range_edgeArc (toPunctured T) f k
  rw [toPunctured_side] at h
  rw [← h, ← range_comp]
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, evenFace_param_mem T t.2, (coe_edgeArc_toPunctured T f k t).symm⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨_, evenFace_param_mem T (f := f) (k := k) ht⟩, ?_⟩
    refine (coe_edgeArc_toPunctured T f k _).trans ?_
    congr 1
    split_ifs <;> simp

end Published.Links.Triangulation
