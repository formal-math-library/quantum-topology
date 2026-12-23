import Canon.Khovanov.ArcAlgebra.TangleComplex

/-!
# A tangle diagram with one crossing

The diagram has two bottom and two top end points, joined to the four ends at its crossing.  Closed
up by the matchings of two points, one of its resolutions has one circle and the other has two.
-/

open KhovanovArc TangleB

namespace Published3.OneCrossing

/-- The arcs of the diagram: the four ends at the crossing are joined to the end points. -/
def edge : (Fin 1 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin 1 × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)
  | Sum.inl (_, 0) => Sum.inr (Sum.inl 1)
  | Sum.inl (_, 1) => Sum.inr (Sum.inr 1)
  | Sum.inl (_, 2) => Sum.inr (Sum.inr 0)
  | Sum.inl (_, 3) => Sum.inr (Sum.inl 0)
  | Sum.inr (Sum.inl 0) => Sum.inl (0, 3)
  | Sum.inr (Sum.inl 1) => Sum.inl (0, 0)
  | Sum.inr (Sum.inr 0) => Sum.inl (0, 2)
  | Sum.inr (Sum.inr 1) => Sum.inl (0, 1)

/-- The diagram with one crossing, of the sort `t`. -/
def diagram (t : Bool) : PD (2 * 1) (2 * 1) :=
  ⟨1, edge, by decide, by decide, fun _ => t, 0, by decide⟩

/-- The closures of the two resolutions have one and two circles. -/
theorem card_circle (t : Bool) (a c : Matching 1) (k : (diagram t).Crossing) :
    Fintype.card (Circle (diagram t) (resolutionAt (diagram t) ∅) a c) = (if t then 1 else 2) ∧
      Fintype.card (Circle (diagram t) (resolutionAt (diagram t) (insert k ∅)) a c) =
        (if t then 2 else 1) := by
  revert k t
  revert a c
  decide +kernel

/-- The saddle of the crossing is the product `A ⊗ A → A` when two circles become one and the
coproduct `A → A ⊗ A` when one circle becomes two. -/
theorem saddleSurfaceCoeff_eq (t : Bool) (a c : Matching 1) (k : (diagram t).Crossing)
    (ℓ : Circle (diagram t) (resolutionAt (diagram t) ∅) a c → Bool)
    (ℓ' : Circle (diagram t) (resolutionAt (diagram t) (insert k ∅)) a c → Bool) :
    saddleSurfaceCoeff (diagram t) (resolutionAt (diagram t) ∅)
        (resolutionAt (diagram t) (insert k ∅)) k a c ℓ ℓ' =
      if (Finset.univ.filter (ℓ' · = true)).card =
        (Finset.univ.filter (ℓ · = true)).card + (if t then 1 else 0) then 1 else 0 := by
  revert ℓ ℓ'
  revert k
  revert a c
  revert t
  decide +kernel

/-- Some saddle has the coefficient one at some labellings. -/
theorem exists_saddleSurfaceCoeff_eq_one :
    ∃ (m n : ℕ) (D : PD (2 * n) (2 * m)) (a : Matching n) (c : Matching m) (k : D.Crossing)
      (ℓ : Circle D (resolutionAt D ∅) a c → Bool)
      (ℓ' : Circle D (resolutionAt D (insert k ∅)) a c → Bool),
      saddleSurfaceCoeff D (resolutionAt D ∅) (resolutionAt D (insert k ∅)) k a c ℓ ℓ' = 1 := by
  obtain ⟨a⟩ : Nonempty (Matching 1) := Fintype.card_pos_iff.1 (by decide +kernel)
  refine ⟨1, 1, diagram false, a, a, (0 : Fin 1), fun _ => false, fun _ => false, ?_⟩
  refine (saddleSurfaceCoeff_eq false a a _ _ _).trans (if_pos ?_)
  simp only [Bool.false_eq_true, Finset.filter_false, Finset.card_empty, if_false, add_zero]

end Published3.OneCrossing
