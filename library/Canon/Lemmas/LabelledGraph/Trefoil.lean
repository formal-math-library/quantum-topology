/-
The standard diagram of the trefoil as a labelled graph on the sphere.
-/
import Canon.Lemmas.LabelledGraph.ConnectedFaces
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# The trefoil as a labelled graph

The four ends of the arcs at each crossing are labelled counterclockwise, and the sign of a label
says whether the strand runs over or under.  An arc of an alternating diagram joins an end above to
one below, which is the parity rule.

## Main results

* `Knot.LabelledGraph.trefoil`: the graph, with three vertices and four labels.
* `Knot.LabelledGraph.isSphereFaceMap_trefoil`: its five faces.
* `Knot.LabelledGraph.isRepresentedBy_trefoil_iff`: the types that they represent.
-/

namespace Knot.LabelledGraph

/-- The closure of three crossings of two strands.  The ends at each crossing are the lower left,
the lower right, the upper right and the upper left one. -/
def trefoil : LabelledGraph (ZMod 3) 4 where
  partner :=
    { toFun := fun d => (if d.2 = 2 ∨ d.2 = 3 then d.1 + 1 else d.1 - 1, 3 - d.2)
      invFun := fun d => (if d.2 = 2 ∨ d.2 = 3 then d.1 + 1 else d.1 - 1, 3 - d.2)
      left_inv := by decide
      right_inv := by decide }
  partner_partner := by decide
  vertexSign _ := 1
  labelSign i := if i = 0 ∨ i = 2 then 1 else -1
  parity_rule := by decide

/-- The regions of the diagram: the two outside the braid and the three bigons. -/
def trefoilFace (c : ZMod 3 × ZMod 4) : Bool ⊕ ZMod 3 :=
  if c.2 = 1 then .inl true else if c.2 = 3 then .inl false
    else .inr (if c.2 = 2 then c.1 else c.1 - 1)

/-- The diagram has three crossings, six arcs and five regions. -/
theorem isSphereFaceMap_trefoil : trefoil.IsSphereFaceMap trefoilFace := by
  refine (isSphereFaceMap_iff_of_connected fun v w => ?_).2 ⟨?_, ?_, ?_⟩
  · have h : ∀ a : ZMod 3, ∃ i j, trefoil.partner (a, i) = (a + 1, j) := by decide
    have key : ∀ v w : ZMod 3, w = v ∨ w = v + 1 ∨ w = v + 1 + 1 := by decide
    rcases key v w with rfl | rfl | rfl
    exacts [.refl, .single (h _), .tail (.single (h _)) (h _)]
  · unfold Function.Surjective; decide
  · decide +kernel
  · simp [Nat.card_eq_fintype_card]

/-- The regions outside the braid see one interval at all crossings and represent every type.  A
bigon sees the opposite intervals from `0` to `1` and from `2` to `3`. -/
theorem isRepresentedBy_trefoil_iff (τ : ZMod 4 → ℤˣ) (f : Bool ⊕ ZMod 3) :
    trefoil.IsRepresentedBy trefoilFace τ f ↔ f.isLeft ∨ τ 0 = τ 2 := by
  have he : trefoil.faceEuler trefoilFace f = 1 := by
    obtain ⟨c, rfl⟩ := isSphereFaceMap_trefoil.surjective f
    exact faceEuler_eq_one_of_sameCycle (by decide +kernel) c
  have hs : ∀ v, trefoil.vertexSign v = 1 := fun _ => rfl
  have key : ∀ c c' : ZMod 3 × ZMod 4, trefoilFace c = trefoilFace c' → c.2 = c'.2 ∨
      (trefoilFace c).isLeft = false ∧ (c.2 = 0 ∧ c'.2 = 2 ∨ c.2 = 2 ∧ c'.2 = 0) := by decide
  simp only [IsRepresentedBy, he, true_and, hs, one_mul]
  constructor
  · intro h
    rcases f with b | k
    · exact Or.inl rfl
    · have hk : ∀ k : ZMod 3, trefoilFace (k + 1, 0) = .inr k ∧ trefoilFace (k, 2) = .inr k := by
        decide
      exact Or.inr (h (k + 1, 0) (k, 2) (hk k).1 (hk k).2)
  · rintro h c c' rfl hc
    rcases key c c' hc.symm with h' | ⟨hf, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [h']
    all_goals
      rw [h1, h2]
      rw [hf] at h
      simpa [eq_comm] using h

end Knot.LabelledGraph
