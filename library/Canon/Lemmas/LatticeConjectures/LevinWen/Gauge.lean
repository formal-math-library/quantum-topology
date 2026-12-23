/-
Gauge transformations of the crossing labellings of a trivalent map.
-/
import Canon.CombinatorialMap.Branching
import Canon.Lemmas.CombinatorialMap.EdgeWord

/-!
# Crossing labellings of a trivalent map and their gauge transformations

A configuration of a pointed Levin–Wen model labels every dart by a group element, the value
picked up on passing from the face on the right of the dart to the face on its left. Admissible
configurations are the flat labellings. A function on the faces acts on them by gauge
transformations.

## Main definitions

* `LatticeConjectures.IsCrossingFlat`: labellings inverse on the two darts of an edge, with
  trivial product around every vertex.
* `LatticeConjectures.gauge`: the gauge transform of a labelling by a function on the faces.
* `LatticeConjectures.IsGaugeRegion`: a set of faces and a set of edges on which the gauge
  transformations account for every change of a flat labelling inside a given set of edges.
-/

namespace LatticeConjectures

variable {D V E F : Type*} [Finite D] {G : Type*} [Group G] (Γ : CombinatorialMapB D V E F)

/-- A labelling of the darts is flat, read across the darts, when the two darts of an edge have
inverse labels and the labels around every vertex of a trivalent map multiply to one, taken
clockwise. -/
structure IsCrossingFlat (l : D → G) : Prop where
  /-- The two darts of an edge have inverse labels. -/
  flip : ∀ d, l (Γ.flip d) = (l d)⁻¹
  /-- The clockwise product around the vertex of a dart is trivial. -/
  vertex : ∀ d, l d * l (Γ.rot (Γ.rot d)) * l (Γ.rot d) = 1

/-- The gauge transform of a labelling by a function on the faces: the label of a dart is
multiplied on the left by the value at the face on its left and on the right by the inverse of
the value at the face on its right. -/
def gauge (g : F → G) (l : D → G) (d : D) : G :=
  g (Γ.face d) * l d * (g (Γ.face (Γ.flip d)))⁻¹

/-- The dart that follows a dart around the face on its left lies on the same face. -/
theorem face_rot_symm_flip (d : D) : Γ.face (Γ.rot.symm (Γ.flip d)) = Γ.face d :=
  ((Γ.face_eq_iff d _).2 ⟨1, rfl⟩).symm

variable {Γ} in
/-- At a trivalent vertex the dart before a dart is the dart two turns after it. -/
theorem rot_symm_eq (hΓ : Γ.IsTrivalent) (d : D) : Γ.rot.symm d = Γ.rot (Γ.rot d) := by
  rw [Equiv.symm_apply_eq, (hΓ d).1]

variable {Γ} in
/-- At a trivalent vertex the face on the right of a dart is the face on the left of the dart two
turns after it. -/
theorem face_flip_rot_rot (hΓ : Γ.IsTrivalent) (d : D) :
    Γ.face (Γ.flip d) = Γ.face (Γ.rot (Γ.rot d)) := by
  rw [CombinatorialMapB.face_flip_eq, rot_symm_eq hΓ]

/-- The trivial gauge transformation fixes every labelling. -/
@[simp]
theorem gauge_one (l : D → G) : gauge Γ 1 l = l := by
  funext d
  simp [gauge]

/-- Gauge transformations compose as the functions on the faces multiply. -/
theorem gauge_mul (g h : F → G) (l : D → G) : gauge Γ (g * h) l = gauge Γ g (gauge Γ h l) := by
  funext d
  simp [gauge, mul_assoc]

/-- A gauge transform at a dart only reads the label of that dart. -/
theorem gauge_congr {g : F → G} {l l' : D → G} {d : D} (h : l d = l' d) :
    gauge Γ g l d = gauge Γ g l' d := by
  simp only [gauge, h]

/-- The trivial labelling is flat. -/
theorem isCrossingFlat_one : IsCrossingFlat Γ (1 : D → G) :=
  ⟨fun _ => by simp, fun _ => by simp⟩

/-- A set `Fc` of faces and a set `W` of edges form a gauge region for a set `A` of edges: `W`
contains `A` and all edges at the vertices of the faces in `Fc`; flat labellings that agree off
`A` differ by a gauge transformation supported in `Fc`; and any two flat labellings differ on `W`
by a gauge transformation. -/
structure IsGaugeRegion (G : Type*) [Group G] (A : Set E) (Fc : Set F) (W : Set E) : Prop where
  /-- The edges of `A` are in `W`. -/
  subset : A ⊆ W
  /-- The edges at a vertex of a face in `Fc` are in `W`. -/
  star : ∀ d, Γ.face d ∈ Fc → ∀ d', Γ.vert d' = Γ.vert d → Γ.edge d' ∈ W
  /-- A change of a flat labelling inside `A` is a gauge transformation supported in `Fc`. -/
  reach : ∀ l l' : D → G, IsCrossingFlat Γ l → IsCrossingFlat Γ l' →
    (∀ d, Γ.edge d ∉ A → l' d = l d) → ∃ g : F → G, (∀ p ∉ Fc, g p = 1) ∧ gauge Γ g l = l'
  /-- Two flat labellings differ on `W` by a gauge transformation. -/
  transitive : ∀ l l' : D → G, IsCrossingFlat Γ l → IsCrossingFlat Γ l' →
    ∃ g : F → G, ∀ d, Γ.edge d ∈ W → gauge Γ g l d = l' d

end LatticeConjectures
