/-
Families with chains of levels, as families of discrete cut sets.
-/
import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Levels
import Canon.Lemmas.Links2.Proofs.RepresentingSpace.FamilyClass
import Canon.Published2.CutSets.Families

/-!
# Families with chains of levels

The proofs about the cobordism category take a class of families of submanifolds with a field and a
condition on a submanifold and a level, such as that the submanifold has no points at the level. The
families of the class with a chain of levels at which the condition holds form a simplicial space
(`CobordismProgram.Delooping.levels`). Officially this is the simplicial space of discrete cut sets
(`Published2.CutSets.discreteCutFamilies`) for the presheaf of the families of the class, where the
critical levels of a submanifold are those at which the condition fails. These presheaves are the
official spaces of submanifolds, by `Published2.Links.ManifoldSpace.familiesIso`.

## Main definitions

* `Published2.Links.CutSets.criticalLevels G C`: the levels at which the condition fails.
* `Published2.Links.CutSets.levelsIso`: the isomorphism of simplicial spaces.
-/

open CategoryTheory Opposite CobordismProgram.Delooping CobordismProgram.Submanifolds
open Published2.CutSets Published2.Links.RepresentingSpace

noncomputable section

namespace Published2.Links.CutSets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : FieldKind E}
  (G : FamilyClass (Member D)) (C : ℝ → Member D → Prop)

/-- The levels at which the condition `C` fails for a member of the class `G`. The member is given
as a family over a point, the level as a vector with one coordinate. -/
def criticalLevels : Set ((families G).obj (op (TopCat.of PUnit)) × (Fin 1 → ℝ)) :=
  {p | ¬ C (p.2 0) (p.1.1 PUnit.unit)}

variable {G C}

/-- A cut set is a member with a chain of levels at which the condition holds. -/
theorem mem_cutSets_criticalLevels {q : ℕ}
    {p : (families G).obj (op (TopCat.of PUnit)) × (Fin (q + 1) → Fin 1 → ℝ)} :
    p ∈ cutSets (criticalLevels G C) q ↔
      Monotone (fun i => p.2 i 0) ∧ ∀ i, C (p.2 i 0) (p.1.1 PUnit.unit) := by
  refine and_congr ⟨fun h i j hij => h hij 0, fun h i j hij => Fin.forall_fin_one.2 (h hij)⟩
    ⟨fun h i => not_not.1 (h i i _ fun _ => .inl rfl), fun h i j c hc => not_not.2 ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, c 0 = p.2 l 0 := (hc 0).elim (⟨i, ·⟩) (⟨j, ·⟩)
  exact (congrArg (C · _) hl).mpr (h l)

variable (G C)

/-- Over a connected space the families of discrete cut sets are the families of the class with one
chain of levels at which the condition holds for all members. -/
def levelFamilyEquiv (q : ℕ) (P : TopCat.{0}) [ConnectedSpace P] :
    (Σ a : Fin (q + 1) →o ℝ, {v : P → Member D // (levelClass G C a).IsMember v}) ≃
      DiscreteCutFamily (families G) (criticalLevels G C) q P where
  toFun x :=
    { family := ⟨x.2.1, x.2.2.1⟩
      levels := .const _ fun i _ => x.1 i
      mem_cutSets := fun p => mem_cutSets_criticalLevels.2 ⟨x.1.monotone, x.2.2.2 p⟩ }
  invFun s := ⟨⟨fun i => s.levels (Classical.arbitrary P) i 0,
      (mem_cutSets_criticalLevels.1 (s.mem_cutSets _)).1⟩, s.family.1, s.family.2, fun p i => by
    have h := (mem_cutSets_criticalLevels.1 (s.mem_cutSets p)).2 i
    rwa [s.levels.apply_eq_of_preconnectedSpace p (Classical.arbitrary P)] at h⟩
  left_inv _ := rfl
  right_inv s := DiscreteCutFamily.ext rfl <| LocallyConstant.ext fun p => funext₂ fun i j => by
    rw [s.levels.apply_eq_of_preconnectedSpace p (Classical.arbitrary P), Subsingleton.elim j 0]
    rfl

/-- **Families with chains of levels.** For every class of families of submanifolds with a field and
every condition on a submanifold and a level, the simplicial space of the families with chains of
levels in the proofs is the official simplicial space of discrete cut sets. In the proofs a space is
given by its families over the topological simplices alone. -/
def levelsIso : levels G C ≅
    ((SimplicialObject.whiskering _ _).obj
      ((Functor.whiskeringLeft _ _ _).obj SimplexCategory.toTop₀.op)).obj
        (discreteCutFamilies (families G) (criticalLevels G C)) :=
  NatIso.ofComponents fun n => NatIso.ofComponents fun L =>
    (levelFamilyEquiv G C n.unop.len (SimplexCategory.toTop₀.obj L.unop)).toIso

end Published2.Links.CutSets
