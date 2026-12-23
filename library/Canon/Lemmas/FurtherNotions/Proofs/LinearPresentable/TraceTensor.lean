/-
The trace of a monoidal presentable infinity-category is a relative tensor product.
-/
import Canon.Lemmas.InfinityCat.HochschildTrace.Proofs.RelativeTensor
import Canon.FurtherNotions.SelfPairing

/-!
# The trace as a relative tensor product

The trace of a monoidal presentable infinity-category `C` is the relative tensor product of the
right module `C` and the left module `C` over `C ⊗ C^op`.

## Main result

* `FurtherNotions.exists_isRelativeTensorProduct_of_isSelfPairing`
-/

universe w u

open CategoryTheory SSet Simplicial Limits InfinityCat FurtherTheory
open ComparisonTheorems.IntervalAlgebra ComparisonTheorems.IntervalModules

namespace FurtherNotions

/-- **The trace of `C` is `C ⊗_{C ⊗ C^op} C`.** There are a right and a left module over one
algebra, given together as an algebra `E` over `AssocRL`, that both are `C` as a bimodule over
itself, and every trace of `C` is the relative tensor product of the two.  The right module is read
backwards, as a left module over the opposite algebra. -/
theorem exists_isRelativeTensorProduct_of_isSelfPairing {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    [IsSymmetricMonoidal q] {U : V ⟶ PrLTensor.{w, u}} {S : assNerve.{u + 1} ⟶ V}
    (hS : IsOperadMap AssociativeCut.forgetMap q S) :
    ∃ E, IsOperadMap assocRL.2 q E ∧
      (∃ K, IsRegularBimodule q (onIntervals hS) K ∧
        K.1 ≫ selfTensored.source _ ≫ pullback.fst _ _ =
          nerveMap TraceDouble.leftFamilies ≫ E) ∧
      (∃ K, IsRegularBimodule q (onIntervals hS.oppositeAlgebra) K ∧
        K.1 ≫ selfTensored.source _ ≫ pullback.fst _ _ =
          nerveMap (TraceDouble.leftFamilies ⋙ TraceDouble.mirror) ≫ E) ∧
      ∀ {x : V _⦋0⦌} {A M N T : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}
        {P : pullback r l ⟶ T}, IsSelfPairing q U S x p r l P →
          ∃ X : (underlying q : SSet.{u + 1}) _⦋0⦌, X.1 = x ∧ IsRelativeTensorProduct q E X := by
  obtain ⟨E, hE, hl, hr, h⟩ := exists_isRelativeTensorProduct_iff_isHochschildTrace hS
  refine ⟨E, hE, hl, hr, fun hP => ?_⟩
  obtain ⟨c, hc, rfl, -⟩ := hP.through.2
  obtain ⟨γ, hγ, h1, -⟩ := hc.exists_legs
  refine ⟨⟨c.app _ barConeApex, (vertex_mem_fibre_iff _ _ _).2 (nerveEquiv.injective ?_)⟩, rfl,
    (h _).2 ⟨c, hc, rfl⟩⟩
  exact (congrArg (fun φ : nerve _ ⟶ NFin.{u + 1} => nerveEquiv (φ.app _ barConeApex)) hγ).trans
    (congrArg FinPtd.of h1)

end FurtherNotions
