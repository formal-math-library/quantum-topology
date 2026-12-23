/-
The Freiheitssatz for actions on trees given as simple graphs.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.Freeness
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.SetTheory.Cardinal.Order

/-!
# The Freiheitssatz for actions on trees given as simple graphs

A group that acts on a tree without inversions and with trivial stabilisers of the edges gives a
tree with a free action on oriented edges, so the Freiheitssatz and local indicability apply.

## Main results

* `TreeSpelling.stabilizer_inf_normalClosure_of_isTree`.
* `TreeSpelling.isLocallyIndicable_of_isTree`.

This file contains lemmas and auxiliary definitions only.
-/

namespace TreeSpelling

open NormalSurfaces.Haken

universe u v

variable {G : Type u} {V : Type v} [Group G] [MulAction G V] (Γ : SimpleGraph V)

/-- A tree with an action without inversions and with trivial edge stabilisers gives a tree with a
free action on oriented edges and the same vertices. -/
theorem exists_freeTree (hΓ : Γ.IsTree)
    (hadj : ∀ (g : G) a b, Γ.Adj a b → Γ.Adj (g • a) (g • b))
    (hinv : ∀ (g : G) a b, Γ.Adj a b → g • a = b → g • b ≠ a)
    (hfree : ∀ (g : G) a b, Γ.Adj a b → g • a = a → g • b = b → g = 1) :
    ∃ (E : Type v) (_ : MulAction G E), Nonempty (FreeTree G E V) := by
  classical
  let O : V → V → Prop := fun a b => WellOrderingRel
    (Quotient.mk (MulAction.orbitRel G (V × V)) (a, b))
    (Quotient.mk (MulAction.orbitRel G (V × V)) (b, a))
  have hO : ∀ (g : G) a b, O (g • a) (g • b) ↔ O a b := fun g a b => by
    have h : ∀ x y : V, Quotient.mk (MulAction.orbitRel G (V × V)) (g • x, g • y) =
        Quotient.mk (MulAction.orbitRel G (V × V)) (x, y) := fun x y =>
      Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
    simp only [O, h]
  have htot : ∀ a b, Γ.Adj a b → O a b ∨ O b a := fun a b hab => by
    rcases trichotomous_of WellOrderingRel
      (Quotient.mk (MulAction.orbitRel G (V × V)) (a, b))
      (Quotient.mk (MulAction.orbitRel G (V × V)) (b, a)) with h | h | h
    · exact .inl h
    · obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h.symm)
      exact absurd (congrArg Prod.snd hg) (hinv g a b hab (congrArg Prod.fst hg))
    · exact .inr h
  have hasymm : ∀ a b, O a b → ¬ O b a := fun a b h h' => asymm_of WellOrderingRel h h'
  let E := {p : V × V // Γ.Adj p.1 p.2 ∧ O p.1 p.2}
  let act : MulAction G E :=
    { smul := fun g e => ⟨g • e.1, hadj g _ _ e.2.1, (hO g _ _).2 e.2.2⟩
      one_smul := fun e => Subtype.ext (one_smul G e.1)
      mul_smul := fun g h e => Subtype.ext (mul_smul g h e.1) }
  let ends : E → Bool → V := fun e b => if b then e.1.2 else e.1.1
  let D : E → SimpleGraph V := fun e => Γ.deleteEdges {s(e.1.1, e.1.2)}
  refine ⟨E, act, ⟨{
    ends := ends
    colour := fun e x => decide ((D e).Reachable x e.1.2)
    colour_self := fun e b => ?_
    colour_other := fun e f hf b => ?_
    ends_smul := fun g e b => by cases b <;> rfl
    connected := fun x y => ?_
    free := fun g e he => hfree g _ _ e.2.1 (congrArg Prod.fst (congrArg Subtype.val he))
      (congrArg Prod.snd (congrArg Subtype.val he)) }⟩⟩
  · cases b
    · have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hΓ.isAcyclic e.2.1
      simpa [ends] using SimpleGraph.isBridge_iff.1 hbr
    · simp [ends]
  · have hne : s(f.1.1, f.1.2) ≠ s(e.1.1, e.1.2) := by
      intro h
      rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact hf (Subtype.ext (Prod.ext h₁ h₂))
      · exact hasymm _ _ e.2.2 (by rw [← h₂, ← h₁]; exact f.2.2)
    have hadjD : (D e).Adj f.1.1 f.1.2 := by
      simp only [D, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨f.2.1, hne⟩
    have hiff : (D e).Reachable f.1.1 e.1.2 ↔ (D e).Reachable f.1.2 e.1.2 :=
      ⟨fun h => hadjD.symm.reachable.trans h, fun h => hadjD.reachable.trans h⟩
    cases b <;> simp [ends, hiff]
  · obtain ⟨p⟩ := hΓ.connected.preconnected x y
    induction p with
    | nil => exact ⟨[], rfl⟩
    | @cons a b c hab p ih =>
      obtain ⟨l, hl⟩ := ih
      rcases htot a b hab with h | h
      · exact ⟨(⟨(a, b), hab, h⟩, true) :: l, rfl, hl⟩
      · exact ⟨(⟨(b, a), hab.symm, h⟩, false) :: l, rfl, hl⟩

/-- **The Freiheitssatz for an action on a tree.** -/
theorem stabilizer_inf_normalClosure_of_isTree (hΓ : Γ.IsTree)
    (hadj : ∀ (g : G) a b, Γ.Adj a b → Γ.Adj (g • a) (g • b))
    (hinv : ∀ (g : G) a b, Γ.Adj a b → g • a = b → g • b ≠ a)
    (hfree : ∀ (g : G) a b, Γ.Adj a b → g • a = a → g • b = b → g = 1)
    (hloc : ∀ v : V, IsLocallyIndicable ↥(MulAction.stabilizer G v)) {r : G}
    (hr : ∀ v : V, r • v ≠ v) (v : V) :
    MulAction.stabilizer G v ⊓ Subgroup.normalClosure ({r} : Set G) = ⊥ := by
  obtain ⟨E, _, ⟨T⟩⟩ := exists_freeTree Γ hΓ hadj hinv hfree
  exact T.stabilizer_inf_normalClosure hloc hr v

include Γ in
/-- A group that acts on a tree without inversions, with trivial edge stabilisers and locally
indicable vertex stabilisers, is locally indicable. -/
theorem isLocallyIndicable_of_isTree (hΓ : Γ.IsTree)
    (hadj : ∀ (g : G) a b, Γ.Adj a b → Γ.Adj (g • a) (g • b))
    (hinv : ∀ (g : G) a b, Γ.Adj a b → g • a = b → g • b ≠ a)
    (hfree : ∀ (g : G) a b, Γ.Adj a b → g • a = a → g • b = b → g = 1)
    (hloc : ∀ v : V, IsLocallyIndicable ↥(MulAction.stabilizer G v)) :
    IsLocallyIndicable G := by
  have := hΓ.connected.nonempty
  obtain ⟨E, _, ⟨T⟩⟩ := exists_freeTree Γ hΓ hadj hinv hfree
  exact T.isLocallyIndicable hloc

end TreeSpelling
