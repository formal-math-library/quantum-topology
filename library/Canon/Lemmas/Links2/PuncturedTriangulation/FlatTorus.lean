/-
The flat torus with one puncture, cut into two triangles.
-/
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Surface.PuncturedTriangulation

/-!
# Two triangles on the flat torus

The unit square cut along its diagonal is a triangulation of the torus `ℝ² / ℤ²` with one vertex,
three edges and two triangles.

## Main definitions

* `Links2.PuncturedTriangulation.trianglePoint f x`: the point of the plane with barycentric
  coordinates `x` in the triangle `f`, up to a translation by an integer vector.
* `Links2.PuncturedTriangulation.flatTorus`: the triangulation of the torus by the two triangles.
-/

open Manifold Surface

noncomputable section

namespace Links2.PuncturedTriangulation

/-- The sides `0, 1, 2` of the two triangles are glued in pairs. -/
def torusSide : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- The point with barycentric coordinates `x` in the first triangle, whose corners are `(0, 0)`,
`(1, 0)` and `(1, 1)`, moved by `(-1, 0)`; and its negative, for the second triangle. -/
def trianglePoint (f : Fin 2) (x : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if f = 0 then !₂[-x 0, x 2] else !₂[x 0, -x 2]

/-- The point of the torus with barycentric coordinates `x` in the triangle `f`. -/
def torusPoint (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) : FlatTorus 2 :=
  FlatTorus.proj (trianglePoint f x)

theorem continuous_trianglePoint (f : Fin 2) : Continuous (trianglePoint f) := by
  unfold trianglePoint
  fin_cases f <;> simp <;> fun_prop

theorem continuous_torusPoint (f : Fin 2) : Continuous (torusPoint f) :=
  FlatTorus.continuous_proj.comp ((continuous_trianglePoint f).comp continuous_subtype_val)

theorem sideLeTwo_torusSide : SideLeTwo torusSide := by
  intro p q r h1 h2
  change p.2 = q.2 at h1
  change q.2 = r.2 at h2
  obtain ⟨a, i⟩ := p
  obtain ⟨b, j⟩ := q
  obtain ⟨c, k⟩ := r
  simp only at h1 h2
  subst h1 h2
  simp only [Prod.mk.injEq, and_true]
  omega

/-- A number that is an integer and lies between `-1` and `1` is `-1`, `0` or `1`. -/
theorem eq_of_intCast {t : ℝ} {n : ℤ} (h : t = n) (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    t = -1 ∨ t = 0 ∨ t = 1 := by
  subst h
  have a : -1 ≤ n := by exact_mod_cast h1
  have b : n ≤ 1 := by exact_mod_cast h2
  have c : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  rcases c with rfl | rfl | rfl <;> simp

/-- Points of the sides `k` of the two triangles are glued when their coordinates are exchanged. -/
theorem closedSideGlued {x y : stdSimplex ℝ (Fin 3)} (k : Fin 3) (hx : (x : Fin 3 → ℝ) (k + 2) = 0)
    (hy : (y : Fin 3 → ℝ) (k + 2) = 0) (h1 : (y : Fin 3 → ℝ) k = (x : Fin 3 → ℝ) (k + 1))
    (h2 : (y : Fin 3 → ℝ) (k + 1) = (x : Fin 3 → ℝ) k) :
    ClosedSideGlued torusSide ⟨0, x⟩ ⟨1, y⟩ :=
  ⟨k, k, by simp, rfl, hx, hy, h1, h2⟩

/-- The six corners of the two triangles are one point of the glued space. -/
theorem eqvGen_corner (f : Fin 2) (i : Fin 3) :
    Relation.EqvGen (ClosedSideGlued torusSide) ⟨f, triangleCorner i⟩ ⟨0, triangleCorner 0⟩ := by
  have a : ∀ k : Fin 3, Relation.EqvGen (ClosedSideGlued torusSide) ⟨0, triangleCorner k⟩
      ⟨1, triangleCorner (k + 1)⟩ := fun k => .rel _ _ (closedSideGlued k
        (by rw [triangleCorner_apply]; fin_cases k <;> simp)
        (by rw [triangleCorner_apply]; fin_cases k <;> simp)
        (by rw [triangleCorner_apply, triangleCorner_apply]; fin_cases k <;> simp)
        (by rw [triangleCorner_apply, triangleCorner_apply]; fin_cases k <;> simp))
  have b : ∀ k : Fin 3, Relation.EqvGen (ClosedSideGlued torusSide) ⟨0, triangleCorner (k + 1)⟩
      ⟨1, triangleCorner k⟩ := fun k => .rel _ _ (closedSideGlued k
        (by rw [triangleCorner_apply]; fin_cases k <;> simp)
        (by rw [triangleCorner_apply]; fin_cases k <;> simp)
        (by rw [triangleCorner_apply, triangleCorner_apply]; fin_cases k <;> simp)
        (by rw [triangleCorner_apply, triangleCorner_apply]; fin_cases k <;> simp))
  have c : ∀ k : Fin 3, Relation.EqvGen (ClosedSideGlued torusSide) ⟨0, triangleCorner (k + 2)⟩
      ⟨0, triangleCorner k⟩ := fun k => by
    have h := (b (k + 1)).trans _ _ _ (a k).symm
    rwa [add_assoc, show (1 : Fin 3) + 1 = 2 from rfl] at h
  have d : ∀ k : Fin 3, Relation.EqvGen (ClosedSideGlued torusSide) ⟨0, triangleCorner k⟩
      ⟨0, triangleCorner 0⟩ := fun k => by
    fin_cases k
    · exact .refl _
    · exact (c 2).trans _ _ _ (c 0)
    · exact c 0
  fin_cases f
  · exact d i
  · exact (b i).symm.trans _ _ _ (d (i + 1))

/-- The triangles map the interiors injectively, and their sides as the gluing says. -/
theorem torusPoint_eq_iff (p q : (_ : Fin 2) × stdSimplex ℝ (Fin 3))
    (h : torusPoint p.1 p.2 = torusPoint q.1 q.2) :
    Relation.EqvGen (ClosedSideGlued torusSide) p q := by
  have corner : ∀ {f g : Fin 2} {x y : stdSimplex ℝ (Fin 3)},
      (∃ i, (x : Fin 3 → ℝ) i = 1) → (∃ i, (y : Fin 3 → ℝ) i = 1) →
      Relation.EqvGen (ClosedSideGlued torusSide) ⟨f, x⟩ ⟨g, y⟩ := by
    rintro f g x y ⟨i, hi⟩ ⟨j, hj⟩
    rw [eq_triangleCorner hi, eq_triangleCorner hj]
    exact (eqvGen_corner f i).trans _ _ _ (eqvGen_corner g j).symm
  -- two points of one triangle
  have same : ∀ (f : Fin 2) (x y : stdSimplex ℝ (Fin 3)) (m n : ℤ),
      (y : Fin 3 → ℝ) 0 - (x : Fin 3 → ℝ) 0 = m → (y : Fin 3 → ℝ) 2 - (x : Fin 3 → ℝ) 2 = n →
      Relation.EqvGen (ClosedSideGlued torusSide) ⟨f, x⟩ ⟨f, y⟩ := by
    intro f x y m n hm hn
    obtain ⟨x0, x1, x2, sx⟩ := stdSimplex_coords x
    obtain ⟨y0, y1, y2, sy⟩ := stdSimplex_coords y
    rcases eq_of_intCast hm (by linarith) (by linarith) with h | h | h <;>
      rcases eq_of_intCast hn (by linarith) (by linarith) with h' | h' | h'
    case inr.inl.inr.inl =>
      have e0 : x 0 = y 0 := by linarith
      have e1 : x 1 = y 1 := by linarith
      have e2 : x 2 = y 2 := by linarith
      have e : x = y := Subtype.ext (funext fun i => by
        fin_cases i
        exacts [e0, e1, e2])
      rw [e]
      exact .refl _
    all_goals
      refine corner ?_ ?_ <;>
        first
          | exact ⟨0, by linarith⟩
          | exact ⟨1, by linarith⟩
          | exact ⟨2, by linarith⟩
  -- two points of different triangles
  have other : ∀ (x y : stdSimplex ℝ (Fin 3)) (m n : ℤ),
      (y : Fin 3 → ℝ) 0 + (x : Fin 3 → ℝ) 0 - 1 = m →
      (y : Fin 3 → ℝ) 2 + (x : Fin 3 → ℝ) 2 - 1 = n →
      Relation.EqvGen (ClosedSideGlued torusSide) ⟨0, x⟩ ⟨1, y⟩ := by
    intro x y m n hm hn
    obtain ⟨x0, x1, x2, sx⟩ := stdSimplex_coords x
    obtain ⟨y0, y1, y2, sy⟩ := stdSimplex_coords y
    rcases eq_of_intCast hm (by linarith) (by linarith) with h | h | h <;>
      rcases eq_of_intCast hn (by linarith) (by linarith) with h' | h' | h'
    all_goals
      first
        | exact .rel _ _ (closedSideGlued 0 (by simp; linarith) (by simp; linarith)
            (by simp; linarith) (by simp; linarith))
        | exact .rel _ _ (closedSideGlued 1 (by simp; linarith) (by simp; linarith)
            (by simp; linarith) (by simp; linarith))
        | exact .rel _ _ (closedSideGlued 2 (by simp; linarith) (by simp; linarith)
            (by simp; linarith) (by simp; linarith))
        | (refine corner ?_ ?_ <;>
            first
              | exact ⟨0, by linarith⟩
              | exact ⟨1, by linarith⟩
              | exact ⟨2, by linarith⟩)
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  have h := FlatTorus.proj_eq_proj_iff.1 h
  obtain ⟨m, hm⟩ := h 0
  obtain ⟨n, hn⟩ := h 1
  fin_cases f <;> fin_cases g <;> simp [trianglePoint] at hm hn ⊢
  · exact same 0 x y (-m) n (by push_cast; linarith) hn
  · exact other x y (m - 1) (-n - 1) (by push_cast; linarith) (by push_cast; linarith)
  · exact (other y x (-m - 1) (n - 1) (by push_cast; linarith) (by push_cast; linarith)).symm
  · exact same 1 x y m (-n) hm (by push_cast; linarith)

/-- Points that are glued have the same image in the torus. -/
theorem torusPoint_eq_of_glued (p q : (_ : Fin 2) × stdSimplex ℝ (Fin 3))
    (h : ClosedSideGlued torusSide p q) : torusPoint p.1 p.2 = torusPoint q.1 q.2 := by
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  obtain ⟨k, l, hne, hs, hx, hy, h1, h2⟩ := h
  obtain rfl : k = l := hs
  obtain ⟨-, -, -, sx⟩ := stdSimplex_coords x
  obtain ⟨-, -, -, sy⟩ := stdSimplex_coords y
  refine FlatTorus.proj_eq_proj_iff.2 fun i => ?_
  fin_cases f <;> fin_cases g <;> simp at hne <;> fin_cases k <;> fin_cases i <;>
    simp [trianglePoint] at hx hy h1 h2 ⊢ <;>
    first
      | exact ⟨0, by push_cast; linarith⟩
      | exact ⟨1, by push_cast; linarith⟩
      | exact ⟨-1, by push_cast; linarith⟩

/-- The two triangles cover the torus. -/
theorem exists_torusPoint_eq (s : FlatTorus 2) : ∃ f x, torusPoint f x = s := by
  have h0 : ∀ i, 0 ≤ FlatTorus.lift s i ∧ FlatTorus.lift s i < 1 := fun i => by
    have h := (AddCircle.equivIco (1 : ℝ) 0 (s i)).2
    exact ⟨h.1, h.2.trans_eq (zero_add 1)⟩
  obtain ⟨a0, a1⟩ := h0 0
  obtain ⟨b0, b1⟩ := h0 1
  rw [← FlatTorus.proj_lift s]
  rcases le_or_gt (FlatTorus.lift s 1) (FlatTorus.lift s 0) with h | h
  · refine ⟨0, ⟨![1 - FlatTorus.lift s 0, FlatTorus.lift s 0 - FlatTorus.lift s 1,
      FlatTorus.lift s 1], fun i => ?_, ?_⟩, FlatTorus.proj_eq_proj_iff.2 fun i => ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]
    · fin_cases i
      · refine ⟨1, ?_⟩
        change FlatTorus.lift s 0 - -(1 - FlatTorus.lift s 0) = ((1 : ℤ) : ℝ)
        push_cast
        ring
      · refine ⟨0, ?_⟩
        change FlatTorus.lift s 1 - FlatTorus.lift s 1 = ((0 : ℤ) : ℝ)
        simp
  · refine ⟨1, ⟨![FlatTorus.lift s 0, FlatTorus.lift s 1 - FlatTorus.lift s 0,
      1 - FlatTorus.lift s 1], fun i => ?_, ?_⟩, FlatTorus.proj_eq_proj_iff.2 fun i => ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]
    · fin_cases i
      · refine ⟨0, ?_⟩
        change FlatTorus.lift s 0 - FlatTorus.lift s 0 = ((0 : ℤ) : ℝ)
        simp
      · refine ⟨1, ?_⟩
        change FlatTorus.lift s 1 - -(1 - FlatTorus.lift s 1) = ((1 : ℤ) : ℝ)
        push_cast
        ring

/-- The corners of the triangles are the origin of the torus. -/
theorem torusPoint_triangleCorner (f : Fin 2) (i : Fin 3) :
    torusPoint f (triangleCorner i) = 0 := by
  rw [← FlatTorus.proj_zero]
  refine FlatTorus.proj_eq_proj_iff.2 fun j => ?_
  fin_cases f <;> fin_cases i <;> fin_cases j <;>
    first
      | (refine ⟨0, ?_⟩; simp [trianglePoint, triangleCorner_apply]; done)
      | (refine ⟨1, ?_⟩; simp [trianglePoint, triangleCorner_apply]; done)
      | (refine ⟨-1, ?_⟩; simp [trianglePoint, triangleCorner_apply])

/-- The torus `ℝ² / ℤ²` is triangulated by the two halves of the unit square, with the origin as
the only vertex. -/
def flatTorus : PuncturedIdealTriangulation (FlatTorus 2) {0} (Fin 2) (Fin 3) :=
  .ofFaceMaps torusSide (fun e => ⟨0, e, rfl⟩) sideLeTwo_torusSide torusPoint continuous_torusPoint
    exists_torusPoint_eq torusPoint_eq_of_glued torusPoint_eq_iff (by
      ext z
      simp only [Set.mem_range, Set.mem_singleton_iff, torusPoint_triangleCorner]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨(0, 0), h.symm⟩⟩)

end Links2.PuncturedTriangulation
