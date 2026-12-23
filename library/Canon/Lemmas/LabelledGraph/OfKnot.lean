/-
Labelled graphs with signs in the units of the integers, read with Boolean signs.
-/
import Canon.Knot.LabelledGraph
import Canon.Lemmas.LabelledGraph.GreatWeb

/-!
# Labelled graphs with unit signs, read with Boolean signs

The graphs of `Knot.LabelledGraph` carry their signs in the units of the integers, the lemmas on
great webs and failing types in `Canon.Lemmas.LabelledGraph` carry them as Booleans.  The
translation keeps endpoints, corners, face maps, separating cycles and regions.

## Main statements

* `LabelledGraph.ofKnot`: the translation.
* `LabelledGraph.ofKnot_face_side`, `LabelledGraph.ofKnot_cyclesSeparate`: face maps and
  separation by cycles.
* `LabelledGraph.reflTransGen_cross_ofKnot_iff`: regions of the surface cut along some edges.
-/

open Relation

namespace LabelledGraph

variable {V F : Type*} {m : ℕ}

/-- A unit is `1` or not, and its negative the other way round. -/
theorem decide_beq_ne_of_mul_eq_neg_mul {a b c d : ℤˣ} (h : a * b = -(c * d)) :
    (decide (c = 1) == decide (d = 1)) ≠ (decide (a = 1) == decide (b = 1)) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;> rcases Int.units_eq_one_or d with rfl | rfl <;>
    simp_all (config := {decide := true})

/-- A graph with unit signs as one with Boolean signs: `true` is positive. -/
def ofKnot (Γ : Knot.LabelledGraph V m) : LabelledGraph V m where
  edge := Γ.partner
  edge_edge := Γ.partner_partner
  edge_ne d h := by
    have hp := Γ.parity_rule d
    rw [h] at hp
    rcases Int.units_eq_one_or (Γ.vertexSign d.1 * Γ.labelSign d.2) with e | e <;>
      rw [e] at hp <;> exact absurd hp (by decide)
  sign v := decide (Γ.vertexSign v = 1)
  parity i := decide (Γ.labelSign i = 1)
  parity_rule d := decide_beq_ne_of_mul_eq_neg_mul (Γ.parity_rule d)

variable (Γ : Knot.LabelledGraph V m)

/-- The translation keeps the edges. -/
@[simp] theorem ofKnot_edge : (ofKnot Γ).edge = Γ.partner := rfl

/-- The corner after an endpoint is the same. -/
@[simp] theorem ofKnot_after (d : V × ZMod m) : (ofKnot Γ).after d = Γ.ccwCorner d := by
  simp [after, ofKnot, Knot.LabelledGraph.ccwCorner]

/-- The corner before an endpoint is the same. -/
@[simp] theorem ofKnot_before (d : V × ZMod m) : (ofKnot Γ).before d = Γ.cwCorner d := by
  simp [before, ofKnot, Knot.LabelledGraph.cwCorner]

/-- Signs agree after the translation exactly when they agree before it. -/
theorem ofKnot_sign_eq_iff (v w : V) :
    (ofKnot Γ).sign v = (ofKnot Γ).sign w ↔ Γ.vertexSign v = Γ.vertexSign w := by
  simp only [ofKnot]
  rcases Int.units_eq_one_or (Γ.vertexSign v) with h | h <;>
    rcases Int.units_eq_one_or (Γ.vertexSign w) with h' | h' <;> simp [h, h']

variable {Γ} {face : V × ZMod m → F}

/-- A face map gives one face to the two corners on one side of an edge. -/
theorem ofKnot_face_side (hface : Γ.IsFaceMap face) (d : GraphDart V m) :
    face ((ofKnot Γ).after d) = face ((ofKnot Γ).before ((ofKnot Γ).edge d)) := by
  simpa using hface d

/-- Cycles which separate still separate. -/
theorem ofKnot_cyclesSeparate (hsep : Γ.CyclesSeparate face) :
    (ofKnot Γ).CyclesSeparate face := fun p _ d hinj hnext hne => by
  simpa using hsep.2 p d ⟨hinj, hnext, hne⟩

/-- Crossing edges in either direction generates the regions. -/
theorem reflTransGen_cross_ofKnot_iff {A : Set (V × ZMod m)} {a b : F} :
    ReflTransGen ((ofKnot Γ).Cross face Aᶜ) a b ↔ Γ.SameRegion face A a b := by
  have hsymm : ∀ {x y}, ReflTransGen ((ofKnot Γ).Cross face Aᶜ) x y →
      ReflTransGen ((ofKnot Γ).Cross face Aᶜ) y x := fun {x y} h => by
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hs ih =>
      obtain ⟨d, hd, hs⟩ := hs
      exact ih.head ⟨d, hd, hs.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩⟩
  constructor
  · intro h
    induction h with
    | refl => exact EqvGen.refl _
    | @tail x y _ hs ih =>
      obtain ⟨d, hd, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hs
      · exact ih.trans _ _ _ (EqvGen.rel _ _ ⟨d, hd, by simpa using h₁, by simpa using h₂⟩)
      · exact ih.trans _ _ _
          (EqvGen.symm _ _ (EqvGen.rel _ _ ⟨d, hd, by simpa using h₂, by simpa using h₁⟩))
  · intro h
    induction h with
    | rel x y hxy =>
      obtain ⟨d, hd, h₁, h₂⟩ := hxy
      exact ReflTransGen.single ⟨d, hd, Or.inl ⟨by simpa using h₁, by simpa using h₂⟩⟩
    | refl x => exact ReflTransGen.refl
    | symm x y _ ih => exact hsymm ih
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Faces joined across all edges are joined in the translated graph. -/
theorem reflTransGen_cross_univ_ofKnot {a b : F} (h : Γ.SameRegion face ∅ a b) :
    ReflTransGen ((ofKnot Γ).Cross face Set.univ) a b := by
  simpa using reflTransGen_cross_ofKnot_iff.2 h

end LabelledGraph
