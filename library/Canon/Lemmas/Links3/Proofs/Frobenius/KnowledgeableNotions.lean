import Canon.Lemmas.Frobenius.OpenClosed.FreeEquivalence
import Canon.Lemmas.Frobenius.OpenClosed.KnowledgeableModuleCat
import Canon.Published3.Frobenius.KnowledgeableEvaluation
import Canon.Published3.Frobenius.KnowledgeableVectorSpace

/-!
# Knowledgeable Frobenius algebras and symmetric monoidal functors

The constructions that the proofs on open-closed field theories use for knowledgeable Frobenius
algebras are the official ones.

## Main results

* `imageObj_eq`: the image under a symmetric monoidal functor.
* `evalFunctor_eq`: the evaluation of functors.
* `knowledgeableAlgebra_eq`: the algebras of a knowledgeable Frobenius algebra in vector spaces.
-/

open CategoryTheory

universe v₀ u₀ v u

namespace Published3.Links.KnowledgeableNotions

variable {X : Type u₀} [Category.{v₀} X] [MonoidalCategory X] [SymmetricCategory X]
  (P : CategoryTheory.KnowledgeableFrobenius X) {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [SymmetricCategory V]

/-- The images under a symmetric monoidal functor agree. -/
theorem imageObj_eq (F : X ⥤ V) [F.Braided] :
    P.imageObj F = Published3.KnowledgeableFrobenius.map F P :=
  rfl

variable (V) in
/-- The functors that evaluate at a knowledgeable Frobenius algebra agree. -/
theorem evalFunctor_eq : P.evalFunctor V = Published3.KnowledgeableFrobenius.evaluation V P :=
  rfl

/-- The two algebras of a knowledgeable Frobenius algebra in vector spaces, with their forms and the
maps between them, agree. -/
theorem knowledgeableAlgebra_eq {k : Type u} [Field k]
    (Q : CategoryTheory.KnowledgeableFrobenius (ModuleCat.{u} k)) :
    ModuleCat.knowledgeableAlgebra Q = Published3.KnowledgeableFrobenius.toAlgebra Q :=
  rfl

end Published3.Links.KnowledgeableNotions
