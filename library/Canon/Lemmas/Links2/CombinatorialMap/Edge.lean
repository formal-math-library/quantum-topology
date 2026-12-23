/-
The two darts of an edge of a ribbon graph.
-/
import Canon.Skein.Teichmuller.Fock.RibbonGraph

/-!
# The darts of an edge of a ribbon graph

An edge of a ribbon graph has two darts, which the involution of the graph exchanges. So the darts
can be named by the edges with a sign.

## Main results

* `Published2.Links.CombinatorialMap.edge_eq_edge_iff`: the darts of one edge.
* `Published2.Links.CombinatorialMap.exists_signs`: the darts as edges with a sign.
-/

namespace Published2.Links.CombinatorialMap

/-- The cycles of an involution are the pairs of a point and its image. -/
theorem sameCycle_iff_of_involutive {α : Type*} {f : Equiv.Perm α} (hf : ∀ x, f (f x) = x)
    {a b : α} : f.SameCycle a b ↔ b = a ∨ b = f a := by
  have h2 : f ^ (2 : ℤ) = 1 := Equiv.ext hf
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
    · exact Or.inl (by rw [zpow_mul, h2, one_zpow, Equiv.Perm.one_apply])
    · exact Or.inr (by rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one])
  · rintro (rfl | rfl)
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by rw [zpow_one]⟩

variable (Γ : CombinatorialMap)

/-- Two darts have the same edge exactly when they are equal or exchanged by the involution. -/
theorem edge_eq_edge_iff (h h' : Γ.H) : Γ.edge h = Γ.edge h' ↔ h' = h ∨ h' = Γ.opp h :=
  Quotient.eq.trans (sameCycle_iff_of_involutive Γ.opp_opp)

/-- The darts of a ribbon graph can be named by the edges with a sign, so that the two darts of an
edge get the two signs: one dart is chosen on each edge. -/
theorem exists_signs : ∃ f : Γ.H ≃ Γ.Edge × Bool,
    (∀ h, (f h).1 = Γ.edge h) ∧ ∀ h, f (Γ.opp h) = ((f h).1, !(f h).2) := by
  let s : Γ.Edge → Γ.H := Quotient.out
  have hs : ∀ E, Γ.edge (s E) = E := Quotient.out_eq
  have hopp : ∀ h, Γ.edge (Γ.opp h) = Γ.edge h := fun h =>
    ((edge_eq_edge_iff Γ h _).2 (Or.inr rfl)).symm
  have hcases : ∀ h, h = s (Γ.edge h) ∨ h = Γ.opp (s (Γ.edge h)) := fun h =>
    (edge_eq_edge_iff Γ _ h).1 (hs _)
  refine ⟨{ toFun := fun h => (Γ.edge h, decide (h = s (Γ.edge h)))
            invFun := fun p => if p.2 then s p.1 else Γ.opp (s p.1)
            left_inv := fun h => ?_
            right_inv := fun p => ?_ }, fun _ => rfl, fun h => ?_⟩
  · by_cases h' : h = s (Γ.edge h)
    · simp [← h']
    · simpa [h'] using ((hcases h).resolve_left h').symm
  · obtain ⟨E, b⟩ := p
    cases b <;> simp [hopp, hs, Γ.opp_ne]
  · refine Prod.ext (hopp h) ?_
    simp only [Equiv.coe_fn_mk, hopp]
    rcases hcases h with h' | h'
    · simp [← h', Γ.opp_ne]
    · have h1 : Γ.opp h = s (Γ.edge h) := by rw [h', Γ.opp_opp, ← h']
      have h2 : h ≠ s (Γ.edge h) := fun h2 => Γ.opp_ne h (h1.trans h2.symm)
      simp [h1, h2]

end Published2.Links.CombinatorialMap
