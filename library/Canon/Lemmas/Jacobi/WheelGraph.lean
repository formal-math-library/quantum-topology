import Canon.Jacobi.WheelDiagram
import Canon.Jacobi.Primitive
import Canon.Lemmas.Jacobi.Linked

/-!
# The graph of a wheel

The wheel with at least one spoke is connected, it has as many legs as spokes and its degree is
the number of spokes; so its class on the Wilson loop lies in the last term of the filtration of
the primitive space by the number of legs.

* `Jacobi.wheelGraph_connected`: the graph of a wheel with at least one spoke is connected.
* `Jacobi.wheelDiagram_degree`, `Jacobi.wheelDiagram_numLegs`: the degree and the number of legs.
* `Jacobi.closedWheel_mem_primitiveFiltration`: the closed wheel with `n ≥ 1` spokes lies in
  `P_n^n`.
-/

namespace Jacobi

/-- The rim of the wheel joins every vertex to the first one. -/
theorem wheelGraph_linked_zero (n : ℕ) (i : Fin (n + 1)) :
    (wheelGraph (n + 1)).Linked (Sum.inl 0) (Sum.inl i) := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => exact Diagram.Linked.refl _ _
  | succ m ih =>
    refine (ih (by omega)).trans ?_
    have h := (wheelGraph (n + 1)).linked_pair (Sum.inl (⟨m, by omega⟩, 1))
    have e : (wheelGraph (n + 1)).pair (Sum.inl (⟨m, by omega⟩, 1)) =
        Sum.inl (⟨m + 1, hm⟩, 2) := by
      change wheelFun (n + 1) (Sum.inl (⟨m, by omega⟩, 1)) = _
      have hr : finRotate (n + 1) ⟨m, by omega⟩ = ⟨m + 1, hm⟩ :=
        finRotate_of_lt (by omega)
      simp [wheelFun, hr]
    rw [e] at h
    exact h

/-- The graph of a wheel with at least one spoke is connected. -/
theorem wheelGraph_connected (n : ℕ) : (wheelGraph (n + 1)).Connected := by
  have key : ∀ a : Fin (n + 1) ⊕ Fin (n + 1), (wheelGraph (n + 1)).Linked (Sum.inl 0) a := by
    rintro (i | i)
    · exact wheelGraph_linked_zero n i
    · refine (wheelGraph_linked_zero n i).trans ?_
      exact ((wheelGraph (n + 1)).linked_pair (Sum.inr i)).symm
  exact ⟨⟨Sum.inl 0⟩, fun a b => (key a).symm.trans (key b)⟩

/-- The wheel with `n` spokes has degree `n`. -/
theorem wheelDiagram_degree (n : ℕ) : (wheelDiagram n).degree = n := by
  change (Fintype.card (Fin n) + Fintype.card (Fin n)) / 2 = n
  rw [Fintype.card_fin]
  omega

/-- The wheel with `n` spokes has `n` legs. -/
theorem wheelDiagram_numLegs (n : ℕ) : (wheelDiagram n).numLegs () = n :=
  List.length_finRange

/-- The closed wheel with `n ≥ 1` spokes lies in the term `P_n^n` of the filtration of the
primitive space by the number of legs. -/
theorem closedWheel_mem_primitiveFiltration (k : Type*) [CommRing k] (n : ℕ) :
    closedWheel k (n + 1) ∈ primitiveFiltration k (n + 1) (n + 1) :=
  Submodule.subset_span ⟨wheelDiagram (n + 1), wheelGraph_connected n, wheelDiagram_degree _,
    (wheelDiagram_numLegs _).le, rfl⟩

end Jacobi
