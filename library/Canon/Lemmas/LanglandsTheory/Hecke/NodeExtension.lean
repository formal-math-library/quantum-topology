import Canon.LanglandsStatement.GlobalAutomorphicPoints
import Canon.Lemmas.LanglandsSpectral.HK.Segal.MorphismsFromCuts

/-!
# Parts whose nodes miss only those before the first modification

A map to a part is a node extension when it matches the labels, the nodes of the part are among
those of the whole with the order they have there, and all other nodes have made no modification.
This is so when the part keeps all acting Hecke colours but the first. The node from which the
first modification can be undone is then the least one of the part over the start.

## Main definitions

* `LanglandsTheory.Hecke.IsNodeExtension o`, `LanglandsTheory.Hecke.IsLeastOverStart o N`.

## Main results

* `LanglandsTheory.Hecke.IsNodeExtension.exists_cut_lift_or_start`: the cuts of the whole.
-/

noncomputable section

universe u

open CategoryTheory LanglandsStatement LanglandsStatement.ModuleOperation LanglandsSpectral

namespace LanglandsTheory.Hecke

variable {ρ ρ' : ModuleOperation.{u + 1}}

/-- The nodes of the part are those of the whole with some modification, up to the start. -/
structure IsNodeExtension (o : ρ ⟶ ρ') : Prop where
  /-- The labels match. -/
  label_bijective : Function.Bijective (labelMap o)
  /-- Nodes of the part are distinct in the whole. -/
  lift_injective : Function.Injective (GlobalNode.lift o)
  /-- Their order is the one they have in the whole. -/
  le_of_lift_le : ∀ {n m : GlobalNode ρ'}, n.lift o ≤ m.lift o → n ≤ m
  /-- The nodes of the part depend on their colours alone. -/
  exists_lift_eq : ∀ (n : GlobalNode ρ) (m : GlobalNode ρ'),
    n.inputs = (m.lift o).inputs → ∃ m' : GlobalNode ρ', m'.lift o = n
  /-- The other nodes have made no modification. -/
  inputs_eq_empty : ∀ n : GlobalNode ρ, (∀ m : GlobalNode ρ', m.lift o ≠ n) → n.inputs = ∅

/-- The node `N` is the least one of the part that lies over the start of the whole. -/
structure IsLeastOverStart (o : ρ ⟶ ρ') (N : GlobalNode ρ') : Prop where
  /-- It has made no modification of the part. -/
  inputs_eq_empty : N.inputs = ∅
  /-- It lies over the start. -/
  start_le : (GlobalCut.start ρ).1 ≤ N.lift o
  /-- It is the least such node. -/
  le_of_start_le : ∀ m : GlobalNode ρ', (GlobalCut.start ρ).1 ≤ m.lift o → N ≤ m

/-- A cut without modification is the start. -/
theorem eq_start_of_inputs_eq_empty (c : GlobalCut ρ) (h : c.1.inputs = ∅) :
    c = GlobalCut.start ρ :=
  Subtype.ext (GlobalNode.ext h c.2)

/-- The start restricts to every node without modification. -/
theorem start_le_of_inputs_eq_empty {n : GlobalNode ρ} (h : n.inputs = ∅) :
    (GlobalCut.start ρ).1 ≤ n :=
  ⟨Set.empty_subset _, fun _ ha => absurd (by rw [h]; rfl) ha⟩

/-- Along an identification of operations a node keeps having no modification. -/
theorem inputs_lift_eqToHom (e : ρ = ρ') {n : GlobalNode ρ'} (h : n.inputs = ∅) :
    (n.lift (eqToHom e)).inputs = ∅ := by
  subst e
  rw [show eqToHom rfl = 𝟙 ρ from rfl, GlobalNode.lift_id, h]

/-- Along an identification of operations the start goes to the start. -/
theorem start_lift_eqToHom (e : ρ = ρ') :
    (GlobalCut.start ρ').lift (eqToHom e) = GlobalCut.start ρ :=
  eq_start_of_inputs_eq_empty _ (inputs_lift_eqToHom e rfl)

variable {o : ρ ⟶ ρ'}

/-- Node extensions stay so along identifications of both operations. -/
theorem IsNodeExtension.conj (h : IsNodeExtension o) {σ σ' : ModuleOperation.{u + 1}} (e : σ = ρ)
    (e' : ρ' = σ') : IsNodeExtension (eqToHom e ≫ o ≫ eqToHom e') := by
  subst e e'
  simpa using h

/-- The node of the part with every label punctured lies over all nodes of the whole. -/
theorem IsNodeExtension.le_lift_wholeNode (h : IsNodeExtension o) (n : GlobalNode ρ) :
    n ≤ (wholeNode ρ').lift o := by
  have e : ((wholeNode ρ').lift o).punctured = Set.univ :=
    Set.image_univ.trans h.label_bijective.2.range_eq
  exact ⟨e ▸ Set.subset_univ _, fun _ _ j _ => e ▸ Set.mem_univ j⟩

/-- **A cut of the whole comes from the part or is the start.** -/
theorem IsNodeExtension.exists_cut_lift_or_start (h : IsNodeExtension o) (c : GlobalCut ρ) :
    (∃ c' : GlobalCut ρ', c = c'.lift o) ∨
      (c = GlobalCut.start ρ ∧ ∀ m : GlobalNode ρ', m.lift o ≠ c.1) := by
  by_cases hc : ∃ m : GlobalNode ρ', m.lift o = c.1
  · obtain ⟨m, hm⟩ := hc
    have hp : m.punctured = ∅ :=
      Set.image_eq_empty.1 ((congrArg GlobalNode.punctured hm).trans c.2)
    exact Or.inl ⟨⟨m, hp⟩, Subtype.ext hm.symm⟩
  · rw [not_exists] at hc
    exact Or.inr ⟨eq_start_of_inputs_eq_empty c (h.inputs_eq_empty c.1 hc), hc⟩

/-- A cut of the whole comes from at most one cut of the part. -/
theorem IsNodeExtension.cut_lift_injective (h : IsNodeExtension o) :
    Function.Injective (GlobalCut.lift o) := fun _ _ e =>
  Subtype.ext (h.lift_injective (congrArg Subtype.val e))

end LanglandsTheory.Hecke

end
