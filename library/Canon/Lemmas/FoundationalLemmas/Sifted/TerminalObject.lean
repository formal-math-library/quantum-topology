import Canon.Lemmas.FoundationalLemmas.Cofinal.Basic
import Canon.Lemmas.InfinityCat.CofinalAdjoint

/-!
# Categories with a terminal object have sifted nerves

The inclusion of a terminal object is a right adjoint, hence its nerve is cofinal, and so is the
inclusion of the pair of two copies of it. So the diagonal is cofinal by cancellation. A partial
order with a greatest element thus has a sifted nerve, although two of its elements may lack a
least upper bound: binary coproducts are not necessary.

## Main results

* `FoundationalLemmas.Sifted.isSifted_nerve_of_isTerminal`: a category with a terminal object has
  a sifted nerve.
* `FoundationalLemmas.Sifted.exists_isSifted_nerve_not_isLUB`: a sifted nerve of a partial order
  in which two elements have no least upper bound.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat

noncomputable section

namespace FoundationalLemmas.Sifted

variable {C : Type u} [SmallCategory C]

/-- The functor from the point with a terminal value is a right adjoint. -/
def terminalAdjunction {T : C} (hT : IsTerminal T) :
    (Functor.const C).obj (⟨PUnit.unit⟩ : Discrete PUnit.{u + 1}) ⊣
      Functor.fromPUnit T :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun c _ =>
        { toFun := fun _ => hT.from c
          invFun := fun _ => eqToHom (Subsingleton.elim _ _)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => hT.hom_ext _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => hT.hom_ext _ _ }

/-- A pair of terminal objects is terminal in the product of the two categories. -/
def isTerminalProd {T : C} (hT : IsTerminal T) : IsTerminal ((T, T) : C × C) :=
  IsTerminal.ofUniqueHom (fun X => (hT.from X.1, hT.from X.2))
    fun _ _ => Prod.ext (hT.hom_ext _ _) (hT.hom_ext _ _)

/-- The nerve of a category with a terminal object is sifted. -/
theorem isSifted_nerve_of_isTerminal {T : C} (hT : IsTerminal T) : IsSifted (nerve C) := by
  refine ⟨⟨nerveEquiv.symm T⟩,
    Cofinal.isCofinal_of_comp (isCofinal_nerveMap_of_adjunction (terminalAdjunction hT)) ?_⟩
  have h := isCofinal_nerveMap_comp_iso_of_adjunction (terminalAdjunction (isTerminalProd hT))
    (nerveProdIso C C)
  exact h

/-- The nerve of a preorder with a greatest element is sifted. -/
theorem isSifted_nerve_of_orderTop (P : Type u) [Preorder P] [OrderTop P] :
    IsSifted (nerve P) :=
  isSifted_nerve_of_isTerminal (T := (⊤ : P))
    (IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) fun _ _ => Subsingleton.elim _ _)

/-- Two elements of a partial order with sifted nerve need not have a least upper bound: in the
sets `{0}`, `{1}`, `{0, 1, 2}`, `{0, 1, 3}` and their union the first two have two minimal upper
bounds. -/
theorem exists_isSifted_nerve_not_isLUB :
    ∃ (P : Type) (_ : PartialOrder P), IsSifted (nerve P) ∧
      ∃ a b : P, ∀ c, ¬ IsLUB {a, b} c := by
  let P := {s : Finset (Fin 4) // s = {0} ∨ s = {1} ∨ s = {0, 1, 2} ∨ s = {0, 1, 3} ∨
    s = Finset.univ}
  let : OrderTop P :=
    { top := ⟨Finset.univ, by simp⟩
      le_top := fun s => Finset.subset_univ s.1 }
  refine ⟨P, inferInstance, isSifted_nerve_of_orderTop P, ⟨{0}, by simp⟩, ⟨{1}, by simp⟩,
    fun c hc => ?_⟩
  have h2 : c.1 ⊆ {0, 1, 2} := hc.2 (show (⟨{0, 1, 2}, by simp⟩ : P) ∈ upperBounds _ by
    rintro x (rfl | rfl) <;> exact show (_ : Finset (Fin 4)) ⊆ _ by decide)
  have h3 : c.1 ⊆ {0, 1, 3} := hc.2 (show (⟨{0, 1, 3}, by simp⟩ : P) ∈ upperBounds _ by
    rintro x (rfl | rfl) <;> exact show (_ : Finset (Fin 4)) ⊆ _ by decide)
  have h0 : {0} ⊆ c.1 := hc.1 (Set.mem_insert _ _)
  have h1 : {1} ⊆ c.1 := hc.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨s, hs⟩ := c
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> revert h0 h1 h2 h3 <;> decide

end FoundationalLemmas.Sifted
