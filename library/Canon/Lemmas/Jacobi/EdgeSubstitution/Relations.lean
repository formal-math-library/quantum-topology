/-
The relations of diagrams and their cuts.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.Component

/-!
# The relations of diagrams and their cuts

What is glued at the cuts of a diagram respects the relations of the diagram.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram

namespace Diagram

variable {V L : Type*} [DecidableEq V] [DecidableEq L] {n : ℕ} (Γ : Diagram V L)
  (c : Fin n → HalfEdge V L)

/-- An edge without a cut stays. -/
theorem cut_pair_of_ne {l : List (Fin n)} {x : HalfEdge V L} (hx : ∀ i ∈ l, c i ≠ x)
    (hx' : ∀ i ∈ l, c i ≠ Γ.pair x) :
    (Γ.cut c l).pair (Sum.map id Sum.inl x) = Sum.map id Sum.inl (Γ.pair x) := by
  induction l with
  | nil => rw [cut_nil, addStruts_pair_old]
  | cons i l ih =>
    have e : ∀ y, c i ≠ y → cutSwap c i (Sum.map id Sum.inl y) = Sum.map id Sum.inl y :=
      fun y hy => Equiv.swap_apply_of_ne_of_ne (old_injective.ne hy.symm) (map_inl_ne_inr _ _)
    rw [cut_cons]
    conv_lhs => rw [← e x (hx i List.mem_cons_self)]
    rw [map_pair_apply, ih (fun j hj => hx j (List.mem_cons_of_mem _ hj))
      fun j hj => hx' j (List.mem_cons_of_mem _ hj), e _ (hx' i List.mem_cons_self)]

end Diagram

variable {k : Type*} [Field k] [CharZero k] {S : Type} {κ : S → SiteKind} {n : ℕ}
  {D E : TangleDiagram S} {c : Fin n → HalfEdge D.V D.L} {l : List (Fin n)}

/-- Identified diagrams with cuts at the same half-edges. -/
theorem cutValue_of_iso (z : TangleSpace k (colourKinds n)) (hl : l.Nodup) (f : D.V ≃ E.V)
    (g : D.L ≃ E.L) (hg : E.graph = D.graph.map (halfEdgeEquiv f g))
    (hlegs : ∀ s, (κ s).SameLegs (E.legs s) ((D.legs s).map g)) :
    cutValue k κ E (halfEdgeEquiv f g ∘ c) hl z = cutValue k κ D c hl z := by
  refine congrArg (fun x => cutPairing k κ x z)
    (of_iso ⟨f, Equiv.sumCongr g (Equiv.refl _), ?_, ?_⟩)
  · change E.graph.cut (halfEdgeEquiv f g ∘ c) l = _
    rw [hg, cut_map]
    refine congrArg (fun e => Diagram.map e (D.graph.cut c l)) (Equiv.ext fun z => ?_)
    rcases z with z | z | z <;> rfl
  · rintro (s | i)
    · have e : ∀ m : List D.L, (m.map g).map (Sum.inl : E.L → E.L ⊕ Fin n × Fin 2) =
          (m.map Sum.inl).map (Equiv.sumCongr g (Equiv.refl _)) := fun m => by
        rw [List.map_map, List.map_map]
        rfl
      exact ((hlegs s).map Sum.inl).trans (SiteKind.SameLegs.of_eq _ (e (D.legs s)))
    · exact SiteKind.SameLegs.of_eq _ rfl

variable (c)

/-- The antisymmetry relation. -/
theorem cutValue_swapSlots (z : TangleSpace k (colourKinds n)) (hl : l.Nodup) (v : D.V)
    {i j : Fin 3} (hij : i ≠ j) :
    cutValue k κ (D.swapSlots v i j)
        (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) ∘ c) hl z = - cutValue k κ D c hl z := by
  have e : (D.graph.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).cut
      (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) ∘ c) l =
      (D.graph.cut c l).conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) := by
    rw [cut_map, oldEquiv_swap]
    rfl
  refine Eq.trans (congrArg (fun x => cutPairing k κ x z) ?_) (LinearMap.map_neg₂ _ _ _)
  refine Eq.trans (congrArg (of k _) ?_) (of_swapSlots (D.cutDiagram c hl) v hij)
  exact (D.cutDiagram c hl).withGraph_congr e _ _

/-- The relation `IHX`, for cuts off its edge. -/
theorem cutValue_ihx (z : TangleSpace k (colourKinds n)) (hl : l.Nodup) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w)
    (hv : ∀ i ∈ l, c i ≠ Sum.inl (v, 0)) (hw : ∀ i ∈ l, c i ≠ Sum.inl (w, 0)) :
    cutValue k κ D c hl z =
      cutValue k κ (D.ihxSwap v w 1 hD (by decide))
          (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)) ∘ c) hl z +
        cutValue k κ (D.ihxSwap v w 2 hD (by decide))
          (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)) ∘ c) hl z := by
  have e : ∀ j : Fin 3, (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).cut
      (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)) ∘ c) l =
      (D.graph.cut c l).conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j))) := fun j => by
    rw [cut_map, oldEquiv_swap]
    rfl
  have hF : (D.cutDiagram c hl).graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) := by
    have h := D.graph.cut_pair_of_ne c hv (x := Sum.inl (v, 0)) fun i hi => hD ▸ hw i hi
    rw [hD] at h
    exact h
  have h := congrArg (fun x => cutPairing k κ x z)
    (of_ihx (k := k) (κ := cutKinds κ n SiteKind.asterisk) (D.cutDiagram c hl) hF hvw)
  refine h.trans ((LinearMap.map_add₂ _ _ _ _).trans (congrArg₂ _ ?_ ?_)) <;>
    refine congrArg (fun x => cutPairing k κ (of k _ x) z) ?_
  · exact (D.cutDiagram c hl).withGraph_congr (e 1).symm _ _
  · exact (D.cutDiagram c hl).withGraph_congr (e 2).symm _ _

end Jacobi

end
