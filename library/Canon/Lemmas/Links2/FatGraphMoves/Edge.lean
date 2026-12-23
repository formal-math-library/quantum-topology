import Canon.Published2.FatGraphMoves.Subgraph

/-!
# One edge as a subgraph

## Main results

* `Published2.FatGraphMoves.isContractible_edge`: an edge between different vertices can be
  contracted.
-/

namespace Published2.FatGraphMoves

variable {V L : Type*}

/-- An edge between different vertices can be contracted, if no vertex is marked. -/
theorem isContractible_edge {Γ : LinkGraph V L} {i : L} (h : Γ.source i ≠ Γ.target i) :
    IsContractible Γ ∅ {i, Γ.reverse i} := by
  have h1 : Γ.source (Γ.reverse i) = Γ.target i := congrArg Γ.target (Γ.reverse_reverse i)
  have h2 : ∀ e, e = i ∨ e = Γ.reverse i → Γ.source e ≠ Γ.target e := by
    rintro e (rfl | rfl)
    exacts [h, h1 ▸ h.symm]
  refine ⟨?_, fun x p hp hr hS => ?_, fun x => by simp⟩
  · rintro e (rfl | rfl)
    exacts [.inr rfl, .inl (Γ.reverse_reverse _)]
  · match p with
    | [] => rfl
    | [e] => exact (h2 e (hS e (by simp)) (hp.1.trans hp.2.symm)).elim
    | e :: e' :: p =>
      have h3 : Γ.source e' = Γ.target e := hp.2.1
      have h4 := (List.isChain_cons_cons.1 hr).1
      obtain rfl | rfl := hS e (by simp) <;> obtain rfl | rfl := hS e' (by simp)
      exacts [(h h3).elim, (h4 rfl).elim, (h4 (Γ.reverse_reverse _).symm).elim, (h2 _ (.inr rfl) h3).elim]

end Published2.FatGraphMoves
