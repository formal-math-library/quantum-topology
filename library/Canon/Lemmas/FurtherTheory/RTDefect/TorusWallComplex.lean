/-
The grid torus with a wall along one of its circles, as a decorated surface.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.CircleWall
import Canon.Lemmas.Triangulation.TorusGrid

/-!
# A wall along a circle of the torus

The torus of the grid of nine squares, each cut along a diagonal, with the circle of the first
column in a wall and the rest in one region, is a decorated surface: at a vertex of the wall the
link is a hexagon crossed by the wall in two opposite points, elsewhere a hexagon in the region.

## Main definitions

* `FurtherTheory.RTDefect.torusWallComplex`: the shaded complex.
* `FurtherTheory.RTDefect.torusWallObj hx`: that decorated surface for a wall with one region on
  both of its sides.
-/

open Finset
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect AbstractSimplicialComplex

noncomputable section

universe u

namespace FurtherTheory.RTDefect

/-- A nonempty set of vertices inside one of the eighteen triangles of the grid. -/
def IsGridFace (s : Finset ℕ) : Prop :=
  s.Nonempty ∧ ∃ i j : Fin 3,
    s ⊆ (gridLower i j).image Fin.val ∨ s ⊆ (gridUpper i j).image Fin.val

instance : DecidablePred IsGridFace := fun s =>
  inferInstanceAs (Decidable (s.Nonempty ∧ ∃ i j : Fin 3,
    s ⊆ (gridLower i j).image Fin.val ∨ s ⊆ (gridUpper i j).image Fin.val))

/-- A face of the grid has its vertices below nine. -/
theorem IsGridFace.subset_range {s : Finset ℕ} (h : IsGridFace s) : s ⊆ range 9 := by
  obtain ⟨-, i, j, h | h⟩ := h <;>
  exact h.trans (image_subset_iff.2 fun k _ => mem_range.2 k.isLt)

/-- The shade of a simplex: the first column is the wall. -/
def torusShade (s : Finset ℕ) : Option (Σ i, Shade i) :=
  if IsGridFace s then
    if s ⊆ ({0, 1, 2} : Finset ℕ) then some wallShade else some (regionShade true)
  else none

/-- The step in one coordinate from `p` to `q` along the shorter way round three places. -/
def step (p q : ℕ) : ℤ :=
  (((q + 4 - p) % 3 : ℕ) : ℤ) - 1

/-- The least vertex of a set of vertices of the grid. -/
def lowest (s : Finset ℕ) : ℕ :=
  8 - s.sup fun k => 8 - k

/-- The sign of a simplex top in its stratum: a triangle has the sign of its increasing listing in
the plane, an edge of the wall that of the direction of growing rows. -/
def torusSign (s : Finset ℕ) : ℤˣ :=
  if s.card = 2 then (if s = {0, 2} then -1 else 1) else
    let a := lowest s
    let c := s.sup id
    let b := s.sum id - a - c
    if 0 < step (a / 3) (b / 3) * step (a % 3) (c % 3) -
        step (a % 3) (b % 3) * step (a / 3) (c / 3) then 1 else -1

/-- The shaded torus. -/
def torusWallComplex : StratifiedComplex Shade 1 where
  label := torusShade
  label_empty := by simp [torusShade, IsGridFace]
  finite_faces := by
    refine ((range 9).powerset.finite_toSet).subset fun s hs => ?_
    simp only [Set.mem_ofPred_eq, torusShade] at hs
    split_ifs at hs with h
    · exact mem_powerset.2 h.subset_range
    · exact mem_powerset.2 h.subset_range
    · simp at hs
  isSome_of_subset s t hs hts ht := by
    simp only [torusShade] at hs ⊢
    split_ifs at hs with h
    · rw [if_pos (show IsGridFace t from
        ⟨ht, h.2.imp fun i => Exists.imp fun j => Or.imp hts.trans hts.trans⟩)]
      split_ifs <;> rfl
    · rw [if_pos (show IsGridFace t from
        ⟨ht, h.2.imp fun i => Exists.imp fun j => Or.imp hts.trans hts.trans⟩)]
      split_ifs <;> rfl
    · simp at hs
  card_le s x hx := by
    have key : ∀ s ∈ (range 9).powerset,
        ((torusShade s).all fun x => decide (s.card + 1 ≤ (x.1 : ℕ) + 1)) = true := by
      decide +kernel
    have hs : IsGridFace s := by
      simp only [torusShade] at hx
      split_ifs at hx with h
      all_goals exact h
    have h := key s (mem_powerset.2 hs.subset_range)
    rw [hx] at h
    simpa using h
  orient := topOrient torusShade 1 torusSign
  orient_eq_one := topOrient_eq_one _ _ _

/-- Its simplices. -/
theorem mem_faces_torusWallComplex {s : Finset ℕ} :
    s ∈ torusWallComplex.faces ↔ IsGridFace s := by
  change (torusShade s).isSome = true ↔ _
  unfold torusShade
  split_ifs with h <;> simp [h]

/-- Its signs. -/
theorem hasSigns_torusWallComplex : HasSigns torusWallComplex torusSign :=
  fun _ ⟨x, hx, hc⟩ => if_pos ⟨x, hx, hc⟩

/-- Its vertices. -/
theorem liesIn_torusWallComplex : LiesIn torusWallComplex (range 9) :=
  fun _ hs => (mem_faces_torusWallComplex.1 hs).subset_range

/-- The two points transverse to the wall, both in the one region. -/
abbrev sidePair : StratifiedComplex Shade 3 :=
  twoPointSphere (regionShade true).2 (regionShade true).2

/-- The square at a point of the wall with the same region on both sides. -/
abbrev squareModel (o : ℤˣ) : StratifiedComplex Shade 2 :=
  joinSphere 2 wallShade o sidePair

/-- The signs of the square. -/
theorem hasSigns_squareModel (o : ℤˣ) : HasSigns (squareModel o) fun u =>
    o * (-1) ^ ((range 2 \ evenPart u).sum id) *
      (if oddPart u = ∅ then 1 else -(if oddPart u = {0} then (-1 : ℤˣ) else 1)) *
      shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·)) :=
  HasSigns.joinSphere (c := 2) (x := wallShade) (gS := fun s => if s = {0} then -1 else 1)
    (fun _ => rfl) o

/-- The vertices of the square. -/
theorem liesIn_squareModel (o : ℤˣ) : LiesIn (squareModel o) {0, 2, 1, 3} := fun u hu => by
  refine (LiesIn.joinSphere (c := 2) (x := wallShade) (S := sidePair) (V := {0, 1})
    (fun s hs => ?_) o u hu).trans (by decide)
  have h : (sidePair.label s).isSome := hs
  simp only [sidePair, twoPointSphere] at h
  split_ifs at h with h0 h1
  · simp [h0]
  · simp [h1]
  · simp at h

/-- The place of the neighbour `w` of the vertex `v` in the hexagon around it, counted against
the clock from the right, and a number beyond twenty for the two vertices that are no
neighbours. -/
def hexagonPlace (v w : ℕ) : ℕ :=
  match ((w / 3 + 3 - v / 3) % 3) * 3 + (w % 3 + 3 - v % 3) % 3 with
  | 3 => 0
  | 4 => 1
  | 1 => 2
  | 6 => 3
  | 8 => 4
  | 2 => 5
  | k => 20 + k

/-- The names of the hexagon in the subdivided triangle. -/
def regionNames (v w : ℕ) : ℕ :=
  ([0, 6, 2, 8, 4, 10] : List ℕ).getD (hexagonPlace v w) (30 + w)

/-- The names of the hexagon in the subdivided square. -/
def wallNames (v w : ℕ) : ℕ :=
  ([7, 3, 0, 5, 1, 2] : List ℕ).getD (hexagonPlace v w) (30 + w)

/-- The link of a vertex off the wall is a circle in the region. -/
theorem exists_link_region : ∀ v ∈ range 9, 3 ≤ v → ∃ o : ℤˣ,
    Equivalent (torusWallComplex.link v) (discModel o) := by
  intro v hv h3
  rw [mem_range] at hv
  refine ⟨1, equivalence_equivalent.trans
    (equivalent_of_table (hasSigns_torusWallComplex.link v)
      ((((hasSigns_discModel _).starEdge 0 2 6).starEdge 2 4 8).starEdge 4 0 10)
      (liesIn_torusWallComplex.link v)
      ((((liesIn_discModel _).starEdge 0 2 6).starEdge 2 4 8).starEdge 4 0 10)
      (f := regionNames v) ?_ ?_ ?_)
    (equivalence_equivalent.symm (equivalence_equivalent.trans (equivalent_starEdge ?_)
      (equivalence_equivalent.trans (equivalent_starEdge ?_) (equivalent_starEdge ?_))))⟩
  all_goals interval_cases v <;> decide +kernel

/-- The link of a vertex of the wall is a circle crossed twice by the wall. -/
theorem exists_link_wallPoint : ∀ v < 3, ∃ o : ℤˣ,
    Equivalent (torusWallComplex.link v) (squareModel o) := by
  intro v hv
  refine ⟨1, equivalence_equivalent.trans
    (equivalent_of_table (hasSigns_torusWallComplex.link v)
      (((hasSigns_squareModel _).starEdge 0 1 5).starEdge 2 3 7)
      (liesIn_torusWallComplex.link v)
      (((liesIn_squareModel _).starEdge 0 1 5).starEdge 2 3 7)
      (f := wallNames v) ?_ ?_ ?_)
    (equivalence_equivalent.symm (equivalence_equivalent.trans (equivalent_starEdge ?_)
      (equivalent_starEdge ?_)))⟩
  all_goals interval_cases v <;> decide +kernel

variable {D : DefectData.{u} 3} {x : D.Label 2} {a : D.Label 3}

/-- The torus with the wall `x` along a circle and the region `a`, as a decorated surface. -/
def torusWallObj (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a a)) : DefectObj D where
  complex := torusWallComplex.mapLabel (shadeMap x a a)
  isModelled v hv := by
    rw [show (torusWallComplex.mapLabel (shadeMap x a a)).vertices =
      torusWallComplex.vertices by simp [StratifiedComplex.vertices, faces_mapLabel]] at hv
    have hv9 : v < 9 :=
      mem_range.1 (liesIn_torusWallComplex {v} hv (mem_singleton_self v))
    by_cases h3 : 3 ≤ v
    · obtain ⟨o, h⟩ := exists_link_region v (mem_range.2 hv9) h3
      have hl : torusWallComplex.label {v} = some (regionShade true) := by
        interval_cases v <;> decide +kernel
      refine ⟨⟨3, a⟩, o, by simp [StratifiedComplex.mapLabel, hl, shadeMap], by norm_num,
        Or.inl ⟨rfl, fun h' => absurd (show (3 : ℕ) = 1 from h') (by norm_num), ?_⟩⟩
      rw [link_mapLabel]
      exact (congrArg (Equivalent _) (joinSphere_mapLabel (shadeMap x a a) 2 (regionShade true) o
        (StratifiedComplex.empty Shade 4))).mp (h.mapLabel (shadeMap x a a))
    · obtain ⟨o, h⟩ := exists_link_wallPoint v (by omega)
      have hl : torusWallComplex.label {v} = some wallShade := by
        interval_cases v <;> decide +kernel
      refine ⟨⟨2, x⟩, o, ?_, by norm_num, Or.inr ⟨2, x, 1, twoPointSphere a a, rfl, hx.symm,
        fun h' => absurd h' (by decide), fun _ => rfl, fun h' => absurd h' (by decide), ?_⟩⟩
      · simp only [StratifiedComplex.mapLabel, hl, Option.map_some]
        rfl
      · have h' := h.mapLabel (shadeMap x a a)
        rw [joinSphere_mapLabel, ← link_mapLabel] at h'
        have e : sidePair.mapLabel (shadeMap x a a) = twoPointSphere a a := by
          simp only [StratifiedComplex.mapLabel, twoPointSphere, StratifiedComplex.mk.injEq,
            and_true]
          funext s
          split_ifs <;> rfl
        exact (congrArg (fun S : StratifiedComplex D.Label 3 =>
          Equivalent _ (joinSphere 2 (⟨2, x⟩ : Σ i, D.Label i) o S)) e).mp h'

end FurtherTheory.RTDefect

end
