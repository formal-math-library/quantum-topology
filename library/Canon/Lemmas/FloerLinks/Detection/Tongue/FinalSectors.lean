/-
Lemmas only: faces of octants at edges and the signs that sectors see.
-/
import Canon.Lemmas.FloerLinks.Detection.LayerBlocks
import Canon.Lemmas.FloerLinks.Detection.Tongue.Fan
import Canon.Lemmas.FloerLinks.Detection.Tongue.Push

/-!
# Faces at edges and signs in sectors

The steps of the axes at a vertex, the signs of the boundaries of the faces of its octants on
them, and what two faces of one sector that show different signs say: the sector does not see one
sign.
-/

open Grid.Cubical Relation

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace SameSector IsExposed)

/-- The neighbour of a vertex along the normal of the plane, on the given side. -/
def axisStep (v : Vertex) (r : Plane) (ε : Bool) : Vertex :=
  ⟨v.x + dirSign ε * r.normal.x, v.y + dirSign ε * r.normal.y, v.z + dirSign ε * r.normal.z⟩

/-- Two neighbours differ by a step along an axis. -/
theorem exists_axisStep_eq {v w : Vertex} (h : Adjacent v w) : ∃ r ε, axisStep v r ε = w := by
  obtain ⟨x, y, z⟩ := v
  obtain ⟨a, b, c⟩ := w
  simp only [Adjacent] at h
  have key : ((a = x + 1 ∨ a = x - 1) ∧ b = y ∧ c = z) ∨
      (a = x ∧ ((b = y + 1 ∨ b = y - 1) ∧ c = z ∨ b = y ∧ (c = z + 1 ∨ c = z - 1))) := by
    rcases (show a = x ∨ a ≠ x from em _) with h₁ | h₁ <;>
      rcases (show b = y ∨ b ≠ y from em _) with h₂ | h₂ <;> omega
  rcases key with ⟨rfl | rfl, rfl, rfl⟩ | ⟨rfl, ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩⟩
  exacts [⟨.yz, true, by simp [axisStep, Plane.normal, dirSign]⟩,
    ⟨.yz, false, by simp [axisStep, Plane.normal, dirSign, sub_eq_add_neg]⟩,
    ⟨.xz, true, by simp [axisStep, Plane.normal, dirSign]⟩,
    ⟨.xz, false, by simp [axisStep, Plane.normal, dirSign, sub_eq_add_neg]⟩,
    ⟨.xy, true, by simp [axisStep, Plane.normal, dirSign]⟩,
    ⟨.xy, false, by simp [axisStep, Plane.normal, dirSign, sub_eq_add_neg]⟩]

/-- The sign of the turn from the edge normal to `r` into the plane `p`. -/
def planeTurn : Plane → Plane → ℤ
  | .yz, .xy => 1
  | .yz, _ => -1
  | .xz, .yz => 1
  | .xz, _ => -1
  | .xy, .xz => 1
  | .xy, _ => -1

/-- A step to a neighbouring octant changes the orientation. -/
theorem octantOrientation_flip (o : Lattice.Octant) (p : Plane) :
    octantOrientation (o.flip p) = -octantOrientation o := by
  obtain ⟨a, b, c⟩ := o
  cases p <;> cases a <;> cases b <;> cases c <;> rfl

/-- The octants at an edge are four. -/
theorem eq_or_eq_of_side_eq {r f g : Plane} (hf : f ≠ r) (hg : g ≠ r) (hfg : f ≠ g)
    (o a : Lattice.Octant) (h : a.side r = o.side r) :
    a = o ∨ a = o.flip f ∨ a = o.flip g ∨ a = (o.flip f).flip g := by
  revert hf hg hfg o a
  cases r <;> cases f <;> cases g <;> decide +kernel

variable {ι : Type*} {sq : ι → Square} {τ : ι → ℤˣ} {v : Vertex} {o : Lattice.Octant}

/-- **The sign of a face at an edge of its octant.** -/
theorem boundary_octantFace {p r : Plane} (hp : p ≠ r) (a : Lattice.Octant) :
    (octantFace v a p).boundary v (axisStep v r (a.side r)) =
      dirSign (a.side p) * p.orientation * octantOrientation a * planeTurn r p := by
  obtain ⟨x, y, z⟩ := v
  obtain ⟨i, j, k⟩ := a
  cases p <;> cases r <;> first
    | exact absurd rfl hp
    | (cases i <;> cases j <;> cases k <;>
        simp [octantFace, Square.boundary, edgeChain, Square.top, Square.middle₁, Square.middle₂,
          axisStep, Plane.normal, dirSign, Lattice.Octant.side, octantOrientation, planeTurn,
          Plane.orientation, sub_eq_add_neg])

/-- The factors of the sign of a face are units. -/
theorem boundary_octantFace_units {p r : Plane} (hp : p ≠ r) (a : Lattice.Octant) :
    (octantFace v a p).boundary v (axisStep v r (a.side r)) = 1 ∨
      (octantFace v a p).boundary v (axisStep v r (a.side r)) = -1 := by
  rw [boundary_octantFace hp]
  obtain ⟨i, j, k⟩ := a
  revert hp
  cases p <;> cases r <;> cases i <;> cases j <;> cases k <;> decide +kernel

/-- **The side from which an octant sees a square at an edge**, from the sign of the square on
the edge, the parity of the octant and the turn into the plane of the square. -/
theorem side_beq_negSide {t : ι} {o' : Lattice.Octant} {p r : Plane} (hp : p ≠ r)
    (ht : sq t = octantFace v o' p) :
    (o'.side p == (sq t).negSide (τ t)) =
      decide (edgeSign sq τ t v (axisStep v r (o'.side r)) * octantOrientation o' * planeTurn r p =
        -1) := by
  rw [edgeSign, ht, boundary_octantFace hp]
  have hpl : (octantFace v o' p).plane = p := by cases p <;> rfl
  simp only [Square.negSide, hpl]
  obtain ⟨i, j, k⟩ := o'
  revert hp
  rcases Int.units_eq_one_or (τ t) with e | e <;> rw [e] <;>
    cases p <;> cases r <;> cases i <;> cases j <;> cases k <;> decide +kernel

/-- A square on the edge is one of the four faces round it. -/
theorem exists_face_of_boundary_ne_zero {s : Square} {r : Plane} {ε : Bool}
    (h : s.boundary v (axisStep v r ε) ≠ 0) :
    ∃ o' : Lattice.Octant, o'.side r = ε ∧ s.plane ≠ r ∧ s = octantFace v o' s.plane := by
  have d := (Square.side_of_boundary_ne_zero _ h).2
  obtain ⟨x, y, z⟩ := v
  obtain ⟨⟨a, b, c⟩, p⟩ := s
  refine ⟨(if r = .yz then ε else decide (a = x), if r = .xz then ε else decide (b = y),
    if r = .xy then ε else decide (c = z)), ?_, ?_, ?_⟩ <;>
    cases p <;> cases r <;> cases ε <;>
    simp [axisStep, Plane.normal, dirSign, Square.top, Lattice.Octant.side, octantFace] at d ⊢ <;>
    omega

/-- **Two squares in a sector decide it**: shown from different sides, they see both signs. -/
theorem not_seesOneSign_of_pair {o₁ o₂ : Lattice.Octant} {p₁ p₂ : Plane} {t₁ t₂ : ι}
    (h₁ : SameSector (Set.range sq) v o o₁) (e₁ : sq t₁ = octantFace v o₁ p₁)
    (h₂ : SameSector (Set.range sq) v o o₂) (e₂ : sq t₂ = octantFace v o₂ p₂)
    (hne : (o₁.side p₁ == (sq t₁).negSide (τ t₁)) ≠ (o₂.side p₂ == (sq t₂).negSide (τ t₂))) :
    ¬ SeesOneSign sq τ v o := fun ⟨_, hb⟩ =>
  hne ((hb o₁ p₁ t₁ h₁ e₁).trans (hb o₂ p₂ t₂ h₂ e₂).symm)

/-- Sectors that are the same see the same. -/
theorem SeesOneSign.congr {o' : Lattice.Octant} (h : SeesOneSign sq τ v o)
    (hs : SameSector (Set.range sq) v o o') : SeesOneSign sq τ v o' :=
  h.imp fun _ hb o'' p t h'' e => hb o'' p t (hs.trans h'') e

end FloerLinks.Detection
