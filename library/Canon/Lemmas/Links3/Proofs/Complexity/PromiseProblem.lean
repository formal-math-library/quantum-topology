import Canon.Other.Proofs.Complexity.Problem
import Canon.Published3.Complexity.FunctionProblem

/-!
# Computational problems on bit strings

A computational problem of the proofs about complexity is an official search problem with a promise
on words of bits, and the same functions solve it.

## Main results

* `Published3.Links.PromiseProblem.problemEquiv`: the problems.
* `Published3.Links.PromiseProblem.isSolvedBy_iff`: their solutions.
* `Published3.Links.PromiseProblem.problemEquiv_ofFun`,
  `Published3.Links.PromiseProblem.isAnswer_ofEncoded_iff`: the problems of computing a function.
-/

open Canon.Complexity

namespace Published3.Links.PromiseProblem

/-- **The problems** of the proofs are the official search problems on words of bits. -/
def problemEquiv : Problem ≃ SearchProblem Bool Bool where
  toFun P := ⟨{x | P.Promise x}, P.Acceptable, P.exists_acceptable⟩
  invFun P := ⟨fun x => x ∈ P.promise, P.IsAnswer, P.exists_isAnswer⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The same functions **solve** a problem. -/
theorem isSolvedBy_iff (P : Problem) (g : List Bool → List Bool) :
    P.IsSolvedBy g ↔ (problemEquiv P).IsSolvedBy g :=
  Iff.rfl

/-- The problem of computing **a function of words** is the official one. -/
theorem problemEquiv_ofFun (f : List Bool → List Bool) :
    problemEquiv (Problem.ofFun f) = SearchProblem.ofFun f :=
  rfl

/-- The problem of computing **a function of encoded objects** has the official promise, and on the
promised inputs the official answers. -/
theorem isAnswer_ofEncoded_iff {α β : Type*} {ea : α → List Bool} (hea : ea.Injective)
    (eb : β → List Bool) (f : α → β) :
    (problemEquiv (Problem.ofEncoded ea hea eb f)).promise =
        (SearchProblem.ofEncoded ea eb f).promise ∧
      ∀ x ∈ (SearchProblem.ofEncoded ea eb f).promise, ∀ y,
        (problemEquiv (Problem.ofEncoded ea hea eb f)).IsAnswer x y ↔
          (SearchProblem.ofEncoded ea eb f).IsAnswer x y := by
  refine ⟨rfl, ?_⟩
  rintro _ ⟨a, rfl⟩ y
  exact ⟨fun h => ⟨a, rfl, (h a rfl).symm⟩, fun ⟨b, hb, h⟩ c hc => by
    rw [hea (hc.trans hb.symm), h]⟩

end Published3.Links.PromiseProblem
