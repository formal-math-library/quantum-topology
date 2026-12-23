/-
Finite generation of groups acting on connected graphs.
-/
import Mathlib.GroupTheory.Finiteness
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Relation

/-!
# Groups acting cofinitely on connected graphs

A group acting on a connected graph with finitely many orbits of vertices and of edges and with
finitely generated stabilisers of vertices is finitely generated.

## Main results

* `MulAction.fg_of_connected`: the statement.
-/

open Set

namespace MulAction

/-- **A group acting cofinitely on a connected graph with finitely generated vertex stabilisers is
finitely generated.** -/
theorem fg_of_connected {G V : Type*} [Group G] [MulAction G V] [Nonempty V] (E : V → V → Prop)
    (hconn : ∀ a b, Relation.ReflTransGen E a b) {R : Set V} (hR : R.Finite)
    (hRrep : ∀ a, ∃ g : G, ∃ r ∈ R, g • r = a) {W : Set (V × V)} (hW : W.Finite)
    (hWrep : ∀ a b, E a b → ∃ g : G, (g • a, g • b) ∈ W)
    (hfg : ∀ r ∈ R, (stabilizer G r).FG) : Group.FG G := by
  classical
  choose rep r hrR hrep using hRrep
  -- an element carrying one representative to another of the same orbit
  let link : V × V → G := fun p => if h : ∃ g : G, g • p.1 = p.2 then h.choose else 1
  have hlink : ∀ {p q : V} {g : G}, g • p = q → link (p, q) • p = q := fun {p q g} h => by
    have h' : ∃ x : G, x • (p, q).1 = (p, q).2 := ⟨g, h⟩
    simp only [link, dif_pos h']
    exact h'.choose_spec
  set M : Subgroup G := (⨆ p ∈ R, stabilizer G p) ⊔ Subgroup.closure
    (link '' R ×ˢ R ∪ (fun w : V × V => (rep w.1)⁻¹ * rep w.2) '' W) with hM
  have hMfg : M.FG := (Subgroup.FG.biSup hR _ hfg).sup
    ((Subgroup.fg_iff _).2 ⟨_, rfl, ((hR.prod hR).image _).union (hW.image _)⟩)
  have hmove : ∀ {p q : V} {g : G}, p ∈ R → q ∈ R → g • p = q → g ∈ M := by
    intro p q g hp hq h
    rw [← mul_inv_cancel_left (link (p, q)) g]
    refine mul_mem (Subgroup.mem_sup_right (Subgroup.subset_closure (.inl ⟨_, ⟨hp, hq⟩, rfl⟩))) ?_
    refine Subgroup.mem_sup_left (Subgroup.mem_iSup_of_mem p (Subgroup.mem_iSup_of_mem hp ?_))
    rw [mem_stabilizer_iff, mul_smul, h, inv_smul_eq_iff, hlink h]
  obtain ⟨v⟩ := ‹Nonempty V›
  have key : ∀ a, ∀ g : G, ∀ p ∈ R, g • p = a → g ∈ M := by
    intro a
    induction hconn (r v) a with
    | refl => exact fun g p hp h => hmove hp (hrR v) h
    | @tail a b _ hab ih =>
      intro g p hp h
      obtain ⟨x, hx⟩ := hWrep a b hab
      have h₁ : (rep (x • a))⁻¹ * (x * rep a) ∈ M := hmove (hrR a) (hrR _) (by
        rw [mul_smul, mul_smul, hrep, inv_smul_eq_iff, hrep])
      have h₂ : (rep (x • b))⁻¹ * (x * g) ∈ M := hmove hp (hrR _) (by
        rw [mul_smul, mul_smul, h, inv_smul_eq_iff, hrep])
      have h₃ : (rep (x • a))⁻¹ * rep (x • b) ∈ M :=
        Subgroup.mem_sup_right (Subgroup.subset_closure (.inr ⟨_, hx, rfl⟩))
      have e : g = rep a * ((rep (x • a))⁻¹ * (x * rep a))⁻¹ *
          ((rep (x • a))⁻¹ * rep (x • b)) * ((rep (x • b))⁻¹ * (x * g)) := by group
      rw [e]
      exact mul_mem (mul_mem (mul_mem (ih _ _ (hrR a) (hrep a)) (inv_mem h₁)) h₃) h₂
  refine Group.fg_def.2 ?_
  rwa [show (⊤ : Subgroup G) = M from
    (eq_top_iff.2 fun g _ => key (g • r v) g (r v) (hrR v) rfl).symm]

end MulAction
