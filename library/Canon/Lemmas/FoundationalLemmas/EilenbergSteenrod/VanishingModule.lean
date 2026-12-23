import Canon.Lemmas.FoundationalLemmas.EilenbergSteenrod.FunctionClass
import Mathlib.Topology.UnitInterval

/-!
# All functions: exactness and excision without homotopy invariance

The functions, continuous or not, that are zero on the subspace satisfy exactness, excision and
the dimension axiom of Eilenberg and Steenrod, and not homotopy invariance: the module of a pair
is nonzero as soon as some point lies outside `A`, also for `([0, 1], (0, 1])`.  They are the
module-valued form of `TopPair.vanishingFunctions` and the witness against weakenings of the
homotopy axiom.
-/

universe u

open CategoryTheory Opposite

namespace FoundationalLemmas.EilenbergSteenrod

variable (R : Type u) [Ring R]

/-- All functions. -/
def allFunctions : FunctionClass R where
  submodule _ := ⊤
  comp_mem _ _ _ := trivial

/-- Every function on the subspace extends. -/
theorem exists_extension (P : TopPair.{u}) (φ : P.snd → R)
    (_ : φ ∈ (allFunctions R).submodule P.snd) :
    ∃ ψ ∈ (allFunctions R).submodule P.fst, ∀ a, ψ (P.map a) = φ a :=
  ⟨Function.extend P.map φ 0, trivial, P.isEmbedding_map.injective.extend_apply φ 0⟩

/-- In particular `H⁰([0, 1], (0, 1])` is nonzero: the function that is `1` at `0`. -/
theorem nontrivial_interval_Ioc {R : Type} [Ring R] [Nontrivial R] :
    Nontrivial (((allFunctions R).H 0).obj (op (TopPair.ofSubset (X := TopCat.of unitInterval)
      {x | 0 < (x : ℝ)}))) := by
  classical
  refine ⟨⟨⟨fun y : unitInterval => if y = 0 then 1 else 0, trivial, fun a => if_neg ?_⟩, 0,
    fun e => ?_⟩⟩
  · intro ha
    have h0 : (0 : ℝ) < (a.1 : unitInterval) := a.2
    have e : (a.1 : unitInterval) = 0 := ha
    rw [e] at h0
    simp at h0
  · exact one_ne_zero ((if_pos rfl).symm.trans
      (congrFun (congrArg Subtype.val e) (0 : unitInterval)))

end FoundationalLemmas.EilenbergSteenrod
