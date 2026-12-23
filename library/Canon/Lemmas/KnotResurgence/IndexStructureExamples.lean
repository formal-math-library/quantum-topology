/-
Small ideal triangulations for the 3D index, with their incidence numbers.
-/
import Canon.KnotResurgence.CuspLoop
import Canon.Lemmas.TuraevViro.GluingExamples

/-!
# Examples for index structures and the 3D index

The incidence numbers of the figure-eight triangulation, of the doubled tetrahedron and of two
gluings with an edge of small or large valence, and a loop on the cusp of each of the first two.
In `ForcedAngle` every generalised angle structure has angle `0` at one pair of opposite edges of
the first tetrahedron, so there are such structures but there is no index structure; `DegreeOne`
has one.  In `ForcedNegative` every generalised angle structure has one angle `-2`.
-/

noncomputable section

namespace TuraevViro.IdealExamples

open GluedTetrahedra

/-- The incidence numbers of the two edges of the figure-eight triangulation. -/
theorem edgeCount_edges_figureEight (t : Bool) (j : Fin 3) :
    figureEight.edgeCount (figureEight.edge false ⟨{0, 1}, rfl⟩) t j =
        (if t then ![1, 0, 2] j else ![2, 1, 0] j) ∧
      figureEight.edgeCount (figureEight.edge false ⟨{0, 2}, rfl⟩) t j =
        (if t then ![1, 2, 0] j else ![0, 1, 2] j) := by
  simp only [edgeCount, edge_figureEight_eq_iff]
  revert t j
  decide +kernel

/-- A loop across one truncation triangle of each tetrahedron. -/
@[reducible] def twoStepLoop : figureEight.CuspLoop where
  n := 1
  step := ![(false, 1), (true, (Equiv.swap 0 2).trans ((Equiv.swap 0 1).trans (Equiv.swap 1 3)))]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- The corner counts of the loop of two steps. -/
theorem cornerCount_twoStepLoop (t : Bool) (j : Fin 3) :
    twoStepLoop.cornerCount t j = if t then ![0, 1, 0] j else ![-1, 0, 0] j := by
  revert t j
  simp only [CuspLoop.cornerCount]
  intro t j
  fin_cases t <;> fin_cases j <;> simp +decide

/-- A loop around a vertex of a cusp of the doubled tetrahedron. -/
@[reducible] def vertexLoop : doubled.CuspLoop where
  n := 1
  step := ![(false, 1), (true, Equiv.swap 2 3)]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- The incidence numbers of the six edges of the doubled tetrahedron. -/
theorem edgeCount_edges_doubled (s : TetEdge) (t : Bool) (j : Fin 3) :
    doubled.edgeCount (doubled.edge false s) t j = if s.parameterIndex = j then 1 else 0 := by
  simp only [edgeCount, edge_doubled_eq_iff]
  revert s t j
  decide +kernel

end TuraevViro.IdealExamples

namespace TuraevViro.GluedTetrahedra.ForcedAngle

/-- The incidence numbers of the two edges. -/
theorem edgeCount_rep (b t : Bool) (j : Fin 3) :
    gluing.edgeCount (gluing.edge false (rep b)) t j =
      if b then (if t then ![1, 1, 1] j else ![1, 0, 1] j)
      else (if t then ![1, 1, 1] j else ![1, 2, 1] j) := by
  classical
  have h : ∀ (t' : Bool) (s : TetEdge), gluing.edge t' s = gluing.edge false (rep b) ↔
      decide ((t', s.1) ∈ five) = b := by
    intro t' s
    rw [edge_eq_rep]
    constructor
    · intro h
      cases hd : decide ((t', s.1) ∈ five) <;> cases b <;> simp only [hd] at h ⊢
      · exact absurd h.symm edge_rep_ne
      · exact absurd h edge_rep_ne
    · intro h; rw [h]
  simp only [edgeCount, h]
  clear h
  revert b t j
  decide +kernel

end TuraevViro.GluedTetrahedra.ForcedAngle

namespace TuraevViro.GluedTetrahedra.DegreeOne

/-- The incidence numbers of the two edges. -/
theorem edgeCount_rep (b t : Bool) (j : Fin 3) :
    gluing.edgeCount (gluing.edge false (rep b)) t j =
      if b then (if t then ![0, 0, 0] j else ![1, 0, 0] j)
      else (if t then ![2, 2, 2] j else ![1, 2, 2] j) := by
  classical
  have h : ∀ (t' : Bool) (s : TetEdge), gluing.edge t' s = gluing.edge false (rep b) ↔
      single (t', s.1) = b := by
    intro t' s
    rw [edge_eq_rep]
    constructor
    · intro h
      cases hd : single (t', s.1) <;> cases b <;> simp only [hd] at h ⊢
      · exact absurd h.symm edge_rep_ne
      · exact absurd h edge_rep_ne
    · intro h; rw [h]
  simp only [edgeCount, h]
  clear h
  revert b t j
  decide +kernel

end TuraevViro.GluedTetrahedra.DegreeOne

namespace TuraevViro.GluedTetrahedra.ForcedNegative

/-- The sides of the six faces. -/
def side : Fin 6 × Bool ≃ Fin 3 × Fin 4 where
  toFun p :=
    if p.2 then (![1, 0, 1, 2, 0, 0] p.1, ![1, 1, 3, 0, 0, 2] p.1)
    else (![2, 2, 1, 2, 1, 0] p.1, ![2, 1, 0, 3, 2, 3] p.1)
  invFun q := ![![(4, true), (1, true), (5, true), (5, false)], ![(2, false), (0, true), (4, false), (2, true)], ![(3, true), (1, false), (0, false), (3, false)]] q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- The gluing maps of the six faces. -/
def perm (f : Fin 6) : Equiv.Perm (Fin 4) where
  toFun := ![![2, 3, 1, 0], ![3, 1, 0, 2], ![3, 0, 2, 1], ![2, 3, 1, 0], ![3, 1, 0, 2], ![0, 1, 3, 2]] f
  invFun := ![![3, 2, 0, 1], ![2, 1, 3, 0], ![1, 3, 2, 0], ![3, 2, 0, 1], ![2, 1, 3, 0], ![0, 1, 3, 2]] f
  left_inv := by revert f; decide
  right_inv := by revert f; decide

/-- Three tetrahedra with an edge of valence one, whose angle `2` forces an angle `-2` in the
second tetrahedron. -/
abbrev gluing : GluedTetrahedra (GluedSpace side perm fun _ _ => True) where
  Tet := Fin 3
  Face := Fin 6
  side := side
  perm := perm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The number of the edge on which a side lies. -/
abbrev colour (x : Fin 3 × Finset (Fin 4)) : Fin 3 :=
  if x = (0, {0, 1}) then 0
  else if x ∈ [(0, {1, 2}), (0, {1, 3}), (1, {0, 1}), (1, {1, 3})] then 2
  else 1

/-- The representatives of the three edges. -/
abbrev rep : Fin 3 → TetEdge := ![⟨{0, 1}, rfl⟩, ⟨{0, 2}, rfl⟩, ⟨{1, 2}, rfl⟩]

/-- One step towards a representative. -/
def walk (x : Fin 3 × TetEdge) : Fin 3 × TetEdge :=
  if x.1 = 0 ∧ x.2.1 = {0, 3} then (0, ⟨{0, 2}, rfl⟩)
  else if x.1 = 0 ∧ x.2.1 = {1, 3} then (0, ⟨{1, 2}, rfl⟩)
  else if x.1 = 0 ∧ x.2.1 = {2, 3} then (1, ⟨{0, 3}, rfl⟩)
  else if x.1 = 1 ∧ x.2.1 = {0, 1} then (1, ⟨{1, 3}, rfl⟩)
  else if x.1 = 1 ∧ x.2.1 = {0, 2} then (1, ⟨{1, 2}, rfl⟩)
  else if x.1 = 1 ∧ x.2.1 = {0, 3} then (2, ⟨{1, 3}, rfl⟩)
  else if x.1 = 1 ∧ x.2.1 = {1, 2} then (1, ⟨{2, 3}, rfl⟩)
  else if x.1 = 1 ∧ x.2.1 = {1, 3} then (0, ⟨{1, 2}, rfl⟩)
  else if x.1 = 1 ∧ x.2.1 = {2, 3} then (2, ⟨{0, 1}, rfl⟩)
  else if x.1 = 2 ∧ x.2.1 = {0, 1} then (2, ⟨{2, 3}, rfl⟩)
  else if x.1 = 2 ∧ x.2.1 = {0, 2} then (0, ⟨{0, 3}, rfl⟩)
  else if x.1 = 2 ∧ x.2.1 = {0, 3} then (1, ⟨{0, 2}, rfl⟩)
  else if x.1 = 2 ∧ x.2.1 = {1, 2} then (2, ⟨{0, 2}, rfl⟩)
  else if x.1 = 2 ∧ x.2.1 = {1, 3} then (2, ⟨{1, 2}, rfl⟩)
  else if x.1 = 2 ∧ x.2.1 = {2, 3} then (0, ⟨{0, 2}, rfl⟩)
  else x

/-- A step of the walk around an edge stays on its class. -/
theorem edge_walk (x : Fin 3 × TetEdge) :
    gluing.edge (walk x).1 (walk x).2 = gluing.edge x.1 x.2 := by
  have h : ∀ x : Fin 3 × TetEdge, walk x = x ∨
      (∃ f : Fin 6, x.1 = (side (f, false)).1 ∧ (side (f, false)).2 ∉ x.2.1 ∧
        (walk x).1 = (side (f, true)).1 ∧ (walk x).2.1 = x.2.1.image (perm f)) ∨
      ∃ f : Fin 6, (walk x).1 = (side (f, false)).1 ∧ (side (f, false)).2 ∉ (walk x).2.1 ∧
        x.1 = (side (f, true)).1 ∧ x.2.1 = (walk x).2.1.image (perm f) := by
    decide +kernel
  rcases h x with h | h | h
  · rw [h]
  · exact (Quot.sound h).symm
  · exact Quot.sound h

/-- Every side lies in the class of one of the three representatives. -/
theorem edge_eq_rep (t : Fin 3) (s : TetEdge) :
    gluing.edge t s = gluing.edge 0 (rep (colour (t, s.1))) := by
  have hr : ∀ x : Fin 3 × TetEdge,
      walk^[6] x = (0, rep (colour (x.1, x.2.1))) := by decide +kernel
  have hw : ∀ (n : ℕ) (x : Fin 3 × TetEdge),
      gluing.edge (walk^[n] x).1 (walk^[n] x).2 = gluing.edge x.1 x.2 := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun x => by rw [Function.iterate_succ_apply, ih, edge_walk]
  simpa only [hr] using (hw 6 (t, s)).symm

/-- The three representative edges differ. -/
theorem edge_rep_injective : Function.Injective fun c => gluing.edge 0 (rep c) := by
  intro c d h
  have hc : ∀ x y : Fin 3 × TetEdge, gluing.EdgeStep x y →
      colour (x.1, x.2.1) = colour (y.1, y.2.1) := by
    unfold GluedTetrahedra.EdgeStep
    decide +kernel
  have h' : colour (0, (rep c).1) = colour (0, (rep d).1) := congrArg (Quot.lift _ hc) h
  clear h hc
  revert h'
  revert c d
  decide

/-- The gluing has just the three representative edges. -/
theorem edge_cases (e : gluing.Edge) : ∃ c, e = gluing.edge 0 (rep c) := by
  induction e using Quot.ind with
  | _ x => exact ⟨_, edge_eq_rep x.1 x.2⟩

/-- The incidence numbers of the three edges. -/
theorem edgeCount_rep (c : Fin 3) (t : Fin 3) (j : Fin 3) :
    gluing.edgeCount (gluing.edge 0 (rep c)) t j =
      ![![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![1, 1, 1], ![1, 1, 2], ![2, 2, 2]], ![![0, 1, 1], ![1, 1, 0], ![0, 0, 0]]] c t j := by
  classical
  have h : ∀ (t' : Fin 3) (s : TetEdge), gluing.edge t' s = gluing.edge 0 (rep c) ↔
      colour (t', s.1) = c := by
    intro t' s
    rw [edge_eq_rep]
    exact edge_rep_injective.eq_iff (f := fun c => gluing.edge 0 (rep c))
  simp only [edgeCount, h]
  clear h
  revert c t j
  decide +kernel

end TuraevViro.GluedTetrahedra.ForcedNegative

end
