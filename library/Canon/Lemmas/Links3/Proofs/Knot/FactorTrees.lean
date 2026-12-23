import Canon.Lemmas.Knot.Menasco.CoverTree
import Canon.Published3.SquareComplex.FactorGraph

/-!
# The two trees of the cover of a square complex

The proofs on closed incompressible surfaces use the trees that arise from the cover of a square
complex with two vertices when the black edges, or the white ones, are collapsed. They are the two
factor graphs of the cover.

* `Published3.Links.FactorTrees.exists_whiteTree_equiv`,
  `Published3.Links.FactorTrees.exists_blackTree_equiv`: the statements.
-/

open Knot.Menasco Knot.Menasco.SquareData SimpleGraph

namespace Published3.Links.FactorTrees

/-- The classes of the equivalence relation that a relation `r` generates are the connected
components of its graph. So the graph of a relation `p` in which they are collapsed is the factor
graph, if `p` joins no two points of one class. -/
theorem exists_quot_equiv {X : Type*} (p r : X → X → Prop)
    (hp : ∀ x y, p x y → Quot.mk r x ≠ Quot.mk r y) :
    ∃ e : Quot r ≃ (fromRel r).ConnectedComponent,
      (∀ x, e (Quot.mk r x) = (fromRel r).connectedComponentMk x) ∧
        ∀ x y, (SquareComplex.factorGraph (fromRel p) (fromRel r)).Adj (e x) (e y) ↔
          ∃ w w', (p w w' ∨ p w' w) ∧ Quot.mk r w = x ∧ Quot.mk r w' = y := by
  have h (x y : X) (hxy : r x y) : (fromRel r).connectedComponentMk x =
      (fromRel r).connectedComponentMk y := by
    by_cases hne : x = y
    · rw [hne]
    · exact ConnectedComponent.sound (Adj.reachable ⟨hne, Or.inl hxy⟩)
  have h' (x y : X) (w : (fromRel r).Walk x y) : Quot.mk r x = Quot.mk r y := by
    induction w with
    | nil => rfl
    | cons hxy _ ih => exact (hxy.2.elim (Quot.sound ·) (Quot.sound · |>.symm)).trans ih
  let e : Quot r ≃ (fromRel r).ConnectedComponent :=
    { toFun := Quot.lift _ h
      invFun := ConnectedComponent.lift (Quot.mk r) fun x y w _ => h' x y w
      left_inv := Quot.ind fun _ => rfl
      right_inv := ConnectedComponent.ind fun _ => rfl }
  refine ⟨e, fun x => rfl, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨-, w, w', hw, hx, hy⟩
    exact ⟨w, w', hw.2, e.injective hx, e.injective hy⟩
  · rintro ⟨w, w', hw, rfl, rfl⟩
    have hne : Quot.mk r w ≠ Quot.mk r w' := hw.elim (hp _ _) fun hw => (hp _ _ hw).symm
    exact ⟨e.injective.ne hne, w, w', ⟨fun h => hne (congrArg _ h), hw⟩, rfl, rfl⟩

variable {H V K : Type*} (S : SquareData H V K)

/-- The graph of the white edges of the cover. -/
def whiteEdges : SimpleGraph S.Vertex :=
  fromRel fun w w' => ∃ a, S.step (.inl a) w = w'

/-- The graph of the black edges of the cover. -/
def blackEdges : SimpleGraph S.Vertex :=
  fromRel fun w w' => ∃ b, S.step (.inr b) w = w'

/-- Neighbours in a rooted tree are different. -/
theorem ne_of_adj {T : Type*} (D : DepthTree T) {x y : T} (h : D.Adj x y) : x ≠ y := by
  rintro rfl
  have := D.step h
  omega

/-- The tree of white edges is the graph that is left when the black edges are collapsed. -/
theorem exists_whiteTree_equiv : ∃ e : S.WhiteTree ≃ (blackEdges S).ConnectedComponent,
    (∀ w, e (Quot.mk _ w) = (blackEdges S).connectedComponentMk w) ∧ ∀ x y, S.whiteTree.Adj x y ↔
      (SquareComplex.factorGraph (whiteEdges S) (blackEdges S)).Adj (e x) (e y) := by
  obtain ⟨e, he, h⟩ := exists_quot_equiv (fun w w' => ∃ a, S.step (.inl a) w = w')
    (fun w w' : S.Vertex => ∃ b, S.step (.inr b) w = w')
    fun w w' ⟨a, ha⟩ => ne_of_adj S.whiteTree ⟨w, a, rfl, congrArg _ ha⟩
  refine ⟨e, he, fun x y => Iff.trans ⟨?_, ?_⟩ (h x y).symm⟩
  · rintro ⟨w, a, hx, hy⟩
    exact ⟨w, _, Or.inl ⟨a, rfl⟩, hx, hy⟩
  · rintro ⟨w, w', ⟨a, rfl⟩ | ⟨a, rfl⟩, hx, hy⟩
    · exact ⟨w, a, hx, hy⟩
    · exact S.whiteTree.symm ⟨w', a, hy, hx⟩

/-- The tree of black edges is the graph that is left when the white edges are collapsed. -/
theorem exists_blackTree_equiv : ∃ e : S.BlackTree ≃ (whiteEdges S).ConnectedComponent,
    (∀ w, e (Quot.mk _ w) = (whiteEdges S).connectedComponentMk w) ∧ ∀ x y, S.blackTree.Adj x y ↔
      (SquareComplex.factorGraph (blackEdges S) (whiteEdges S)).Adj (e x) (e y) := by
  obtain ⟨e, he, h⟩ := exists_quot_equiv (fun w w' => ∃ b, S.step (.inr b) w = w')
    (fun w w' : S.Vertex => ∃ a, S.step (.inl a) w = w')
    fun w w' ⟨b, hb⟩ => ne_of_adj S.blackTree ⟨w, b, rfl, congrArg _ hb⟩
  refine ⟨e, he, fun x y => Iff.trans ⟨?_, ?_⟩ (h x y).symm⟩
  · rintro ⟨w, b, hx, hy⟩
    exact ⟨w, _, Or.inl ⟨b, rfl⟩, hx, hy⟩
  · rintro ⟨w, w', ⟨b, rfl⟩ | ⟨b, rfl⟩, hx, hy⟩
    · exact ⟨w, b, hx, hy⟩
    · exact S.blackTree.symm ⟨w', b, hy, hx⟩

end Published3.Links.FactorTrees
