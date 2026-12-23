/-
Closed surfaces glued from triangles.
-/
import Canon.Lemmas.InstantonFloer.Admissible.TriangleDisc
import Canon.Lemmas.Links2.PolygonPresentation.Surface

/-!
# Closed surfaces glued from triangles

The sides of finitely many triangles are glued in pairs, each in the order of its vertices.  This
gives a closed surface, and maps of the triangles that agree on the sides give a map of the surface.

## Main definitions

* `RefinedNotions.GluedTriangles p`: the surface glued by the pairing `p` of the sides.
* `RefinedNotions.GluedTriangles.triangle`: the triangles in it.
* `RefinedNotions.GluedTriangles.lift`: the map of the surface given by maps of the triangles.
-/

open Published2 Published2.PolygonPresentation unitInterval Topology Set Metric

noncomputable section

namespace RefinedNotions

variable {ι : Type} (p : (Σ _ : ι, Fin 3) → Σ _ : ι, Fin 3)

namespace GluedTriangles

/-- The point of a side of a triangle in the order of the vertices. -/
def segment (t : I) : stdSimplex ℝ (Fin 2) :=
  ⟨![1 - t, t], fun i => by fin_cases i; exacts [sub_nonneg.2 t.2.2, t.2.1], by simp⟩

/-- The parameter of a side as one of a polygon. -/
def turn (k : Fin 3) (t : I) : I := cond (k == 2) (σ t) t

theorem turn_turn (k : Fin 3) (t : I) : turn k (turn k t) = t := by
  unfold turn
  cases k == 2 <;> simp

theorem side_eq (k : Fin 3) (t : I) :
    TriangleDisc.side k t = stdSimplex.map (k + 2).succAbove (segment (turn k t)) := by
  refine Subtype.ext (funext fun i => ?_)
  show TriangleDisc.sideCoord k t i =
    FunOnFinite.linearMap ℝ ℝ (k + 2).succAbove (segment (turn k t)).1 i
  rw [FunOnFinite.linearMap_apply_apply]
  fin_cases k <;> fin_cases i <;>
    simp [TriangleDisc.sideCoord, turn, segment, Finset.sum_filter, Fin.sum_univ_two,
      Fin.succAbove]

theorem exists_segment_eq (u : stdSimplex ℝ (Fin 2)) : ∃ t, segment t = u := by
  refine ⟨⟨u.1 1, stdSimplex.zero_le u 1, stdSimplex.le_one u 1⟩, Subtype.ext (funext fun i => ?_)⟩
  have := stdSimplex.add_eq_one u
  fin_cases i
  · exact (eq_sub_of_add_eq this).symm
  · rfl

theorem turn_cond (k k' : Fin 3) (t : I) :
    turn k' (cond ((k == 2) == (k' == 2)) t (σ t)) = turn k t := by
  unfold turn
  cases k == 2 <;> cases k' == 2 <;> simp

/-- The pairing of the sides of the polygons. -/
def pair (x : Σ _ : ι, Fin 3) : Σ _ : ι, Fin 3 :=
  ⟨(p ⟨x.1, x.2 + 2⟩).1, (p ⟨x.1, x.2 + 2⟩).2 + 1⟩

/-- Paired sides run in the same direction around their polygons if both or none are run through
against the order of the vertices. -/
def isParallel (x : Σ _ : ι, Fin 3) : Bool := (x.2 == 2) == ((pair p x).2 == 2)

theorem add_two_add_one (a : Fin 3) : a + 2 + 1 = a := by
  revert a
  decide

theorem add_one_add_two (a : Fin 3) : a + 1 + 2 = a := by
  revert a
  decide

variable {p}

theorem pair_pair (hp : ∀ x, p (p x) = x) (x : Σ _ : ι, Fin 3) : pair p (pair p x) = x := by
  have h : (⟨(pair p x).1, (pair p x).2 + 2⟩ : Σ _ : ι, Fin 3) = p ⟨x.1, x.2 + 2⟩ :=
    Sigma.ext rfl (heq_of_eq (add_one_add_two _))
  show (⟨(p ⟨(pair p x).1, (pair p x).2 + 2⟩).1, (p ⟨(pair p x).1, (pair p x).2 + 2⟩).2 + 1⟩ :
    Σ _ : ι, Fin 3) = x
  rw [h, hp]
  exact Sigma.ext rfl (heq_of_eq (add_two_add_one _))

theorem pair_ne (hne : ∀ x, p x ≠ x) (x : Σ _ : ι, Fin 3) : pair p x ≠ x := by
  intro h
  refine hne ⟨x.1, x.2 + 2⟩ ?_
  have h1 : (⟨(pair p x).1, (pair p x).2 + 2⟩ : Σ _ : ι, Fin 3) = p ⟨x.1, x.2 + 2⟩ :=
    Sigma.ext rfl (heq_of_eq (add_one_add_two _))
  rw [← h1, h]

end GluedTriangles

open GluedTriangles

/-- The surface glued from triangles by the pairing `p` of their sides, each in the order of its
vertices. -/
def GluedTriangles : Type := Quot (Glued (n := fun _ : ι => 3) (pair p) (isParallel p))

namespace GluedTriangles

instance : TopologicalSpace (GluedTriangles p) := inferInstanceAs (TopologicalSpace (Quot _))

variable {p}

/-- The presentation of the surface by polygons. -/
def presentation [Finite ι] (hp : ∀ x, p (p x) = x) (hne : ∀ x, p x ≠ x) :
    PolygonPresentation (GluedTriangles p) where
  Face := ι
  finite_face := ‹_›
  numSides := fun _ => 3
  two_le_numSides := fun _ => by norm_num
  pair := pair p
  pair_pair := pair_pair hp
  pair_ne := pair_ne hne
  isParallel := isParallel p
  isParallel_pair x := by
    unfold isParallel
    rw [pair_pair hp, Bool.beq_comm]
  map := Quot.mk _
  isQuotientMap_map := isQuotientMap_quot_mk
  map_eq_map_iff _ _ := ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

variable (p) in
/-- The triangle `i` in the surface. -/
def triangle (i : ι) : C(stdSimplex ℝ (Fin 3), GluedTriangles p) where
  toFun x := Quot.mk _ ⟨i, TriangleDisc.toDisc x⟩
  continuous_toFun := continuous_quot_mk.comp
    (continuous_sigmaMk.comp TriangleDisc.toDisc.continuous)

/-- The triangles cover the surface. -/
theorem exists_triangle_eq (y : GluedTriangles p) : ∃ i x, triangle p i x = y := by
  obtain ⟨⟨i, z⟩, rfl⟩ := Quot.mk_surjective y
  exact ⟨i, TriangleDisc.toDisc.symm z, congrArg (fun z => Quot.mk _ (⟨i, z⟩ : Σ _ : ι, _))
    (TriangleDisc.toDisc.apply_symm_apply z)⟩

theorem triangle_side (i : ι) (k : Fin 3) (t : I) :
    triangle p i (TriangleDisc.side k t) =
      Quot.mk _ (sidePoint (n := fun _ : ι => 3) ⟨i, k⟩ t) :=
  congrArg (fun z => Quot.mk _ (⟨i, z⟩ : Σ _ : ι, _)) (TriangleDisc.toDisc_side k t)

/-- Paired sides are glued in the order of their vertices. -/
theorem triangle_face (x : Σ _ : ι, Fin 3) (u : stdSimplex ℝ (Fin 2)) :
    triangle p x.1 (stdSimplex.map x.2.succAbove u) =
      triangle p (p x).1 (stdSimplex.map (p x).2.succAbove u) := by
  obtain ⟨t, rfl⟩ := exists_segment_eq u
  have h (y : Σ _ : ι, Fin 3) : stdSimplex.map y.2.succAbove (segment t) =
      TriangleDisc.side (y.2 + 1) (turn (y.2 + 1) t) := by
    rw [side_eq, turn_turn, add_one_add_two]
  have h1 : pair p ⟨x.1, x.2 + 1⟩ = ⟨(p x).1, (p x).2 + 1⟩ := by
    unfold pair
    rw [add_one_add_two]
  rw [h, h, triangle_side, triangle_side, ← h1]
  refine Quot.sound ⟨_, _, rfl, congrArg (sidePoint _) ?_⟩
  rw [← turn_turn ((p x).2 + 1) (cond _ _ _), isParallel, h1, turn_cond, turn_turn]

variable {X : Type*} [TopologicalSpace X] (f : ι → C(stdSimplex ℝ (Fin 3), X))
  (hf : ∀ x u, f x.1 (stdSimplex.map x.2.succAbove u) =
    f (p x).1 (stdSimplex.map (p x).2.succAbove u))

/-- The map of the surface given by maps of the triangles that agree on paired sides. -/
def lift : C(GluedTriangles p, X) where
  toFun := Quot.lift (fun z => f z.1 (TriangleDisc.toDisc.symm z.2)) (by
    rintro _ _ ⟨s, t, rfl, rfl⟩
    have h (s : Σ _ : ι, Fin 3) (t : I) :
        f (sidePoint (n := fun _ : ι => 3) s t).1
          (TriangleDisc.toDisc.symm (sidePoint (n := fun _ : ι => 3) s t).2) =
        f s.1 (stdSimplex.map (s.2 + 2).succAbove (segment (turn s.2 t))) := by
      rw [← side_eq]
      exact congrArg (f s.1)
        (TriangleDisc.toDisc.symm_apply_eq.2 (TriangleDisc.toDisc_side _ _).symm)
    rw [h, h, hf ⟨s.1, s.2 + 2⟩, isParallel, turn_cond]
    exact congrArg (fun a : Fin 3 => f (pair p s).1 (stdSimplex.map a.succAbove _))
      (add_one_add_two _).symm)
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_sigma fun i => ?_)
    exact (f i).continuous.comp TriangleDisc.toDisc.symm.continuous

theorem lift_triangle (i : ι) (x : stdSimplex ℝ (Fin 3)) : lift f hf (triangle p i x) = f i x :=
  congrArg (f i) (TriangleDisc.toDisc.symm_apply_apply x)

end GluedTriangles

end RefinedNotions
