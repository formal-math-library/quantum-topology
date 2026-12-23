/-
The two actions and the grading of the bimodule of a crossing on classes of lists of pieces.
-/
import Canon.FoamCategories.Webster.Braiding
import Canon.Lemmas.FoamCategories.Webster.CrossingFinite

/-!
# Top, bottom and degree of a diagram in the bimodule of a crossing

In every block the class of a list of pieces lies in the piece of its degree, it is fixed by the
idempotent of its top from the left and by that of its bottom from the right, and it is killed
by the other idempotents.

## Main results

* `KhovanovStudies.WebsterCrossingAdjoint.stackClass_mem_crossingPiece`: the degree.
* `KhovanovStudies.WebsterCrossingAdjoint.idem_smul_stackClass`: the idempotents at the top.
* `KhovanovStudies.WebsterCrossingAdjoint.op_idem_smul_stackClass`: those at the bottom.
-/

universe u v

open MulOpposite

noncomputable section

namespace KhovanovStudies.WebsterCrossingAdjoint

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.WStendhalDiagram (stackDegree toSpan rawGen rawGenBottom topGen_comp_toSpan
  bottomGen_comp_toSpan)

variable {I : Type u} {k : Type v} [Field k] {l : ℕ} {lam : Fin l → I → ℕ}
  {w : Equiv.Perm (Fin l)} {ν : Multiset I} (Q : I → I → MvPolynomial (Fin 2) k)

open Classical in
/-- The idempotent of a triple at the top keeps the classes with this top and kills the
others. -/
theorem idem_smul_stackClass (s a b : StendhalTriple lam ν)
    (D : List (WStendhalDiagram.Piece lam ν)) :
    TensorProductAlgebra.idem Q lam s • stackClass w Q (a, D, b) =
      if b = s then stackClass w Q (a, D, b) else 0 := by
  by_cases h : b = s
  · rw [if_pos h]
    subst h
    exact gen_smul_stackClass Q (Sum.inl b : StendhalAlgebra.Gen lam ν) a D
  · rw [if_neg h]
    refine (BraidingBimodule.gen_smul_mk _ _).trans ?_
    refine (congrArg (fun v => BraidingBimodule.mk Q lam w ν (LocalWQuotient.mk v))
      ((LinearMap.congr_fun (topGen_comp_toSpan (Sum.inl s : StendhalAlgebra.Gen lam ν)) _).trans
        ?_)).trans ((congrArg _ (map_zero _)).trans (map_zero _))
    rw [LinearMap.comp_apply, rawGen, Finsupp.linearCombination_single, one_smul]
    exact (congrArg _ (if_neg fun e => h e)).trans (map_zero _)

open Classical in
/-- The idempotent of a triple at the bottom keeps the classes with this bottom and kills the
others. -/
theorem op_idem_smul_stackClass (s : StendhalTriple (lam ∘ ⇑w⁻¹) ν) (a b : StendhalTriple lam ν)
    (D : List (WStendhalDiagram.Piece lam ν)) :
    op (TensorProductAlgebra.idem Q (lam ∘ ⇑w⁻¹) s) • stackClass w Q (a, D, b) =
      if a = s.relabel lam then stackClass w Q (a, D, b) else 0 := by
  by_cases h : a = s.relabel lam
  · rw [if_pos h]
    subst h
    exact (op_gen_smul_stackClass Q (Sum.inl s : StendhalAlgebra.Gen (lam ∘ ⇑w⁻¹) ν) b D).trans
      (congrArg (fun E => stackClass w Q (s.relabel lam, E, b)) (List.append_nil D))
  · rw [if_neg h]
    refine (BraidingBimodule.op_gen_smul_mk _ _).trans ?_
    refine (congrArg (fun v => BraidingBimodule.mk Q lam w ν (LocalWQuotient.mk v))
      ((LinearMap.congr_fun
        (bottomGen_comp_toSpan (Sum.inl s : StendhalAlgebra.Gen (lam ∘ ⇑w⁻¹) ν)) _).trans
        ?_)).trans ((congrArg _ (map_zero _)).trans (map_zero _))
    rw [LinearMap.comp_apply, rawGenBottom, Finsupp.linearCombination_single, one_smul]
    exact (congrArg _ (if_neg fun e => h e)).trans (map_zero _)

variable {C : CartanDatum I} {D : ℕ} [NeZero D] [Fintype I] [DecidableEq I] {i : Fin (l - 1)}

/-- **The class of a list of pieces lies in the piece of its degree, in every block.** -/
theorem stackClass_mem_crossingPiece (a b : StendhalTriple lam ν)
    (E : List (WStendhalDiagram.Piece lam ν)) :
    stackClass (crossingPerm i) Q (a, E, b) ∈ crossingPiece C D Q lam i ν
      (stackDegree (scaledDatum C D) (redPair C D lam) 1 E) :=
  BraidingBimodule.mk_toSpan_mem_deg (C := scaledDatum C D) (pair := redPair C D lam)
    (a, E, b)

end KhovanovStudies.WebsterCrossingAdjoint

end
