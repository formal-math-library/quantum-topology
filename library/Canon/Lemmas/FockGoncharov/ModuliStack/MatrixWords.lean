/-
Words in the matrices of a framed representation.
-/
import Canon.Lemmas.FockGoncharov.ModuliStack.FramedMatrices
import Canon.Lemmas.FockGoncharov.ModuliStack.Words

/-!
# Words in the matrices of a framed representation

The values of a framed representation given by matrices are words in these matrices.

## Main definitions and statements

* `FockGoncharov.FramedMatrices.word`: the matrix of a word in the generators.
* `FockGoncharov.PunctureGenerators.hom_eq_mk_word`: the values are given by the matrices of words.
-/

open Matrix
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u

variable {m g n : ℕ} {A : Type*} [CommRing A]

namespace FramedMatrices

/-- The matrix of a word in the generators. -/
def word (y : FramedMatrices m g n A) : FreeGroup (Fin g ⊕ Fin g ⊕ Fin n) →* GL (Fin m) A :=
  FreeGroup.lift (Sum.elim y.a (Sum.elim y.b fun k => y.h k * y.t k * (y.h k)⁻¹))

theorem word_map {R : Type*} [CommRing R] (f : A →+* R) (y : FramedMatrices m g n A)
    (w : FreeGroup (Fin g ⊕ Fin g ⊕ Fin n)) :
    (y.map f).word w = GeneralLinearGroup.map f (y.word w) :=
  DFunLike.congr_fun (FreeGroup.ext_hom (y.map f).word ((GeneralLinearGroup.map f).comp y.word)
    fun k => by rcases k with i | i | k <;> simp [word, map]) w

end FramedMatrices

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {x₀ : ↥((P : Set M)ᶜ)}
  {K : Type} [Field K]

/-- The values of a framed representation given by matrices are words in these matrices. -/
theorem PunctureGenerators.hom_eq_mk_word (S : PunctureGenerators P x₀ g n)
    {r : PunctureRepresentation K S.toDiscs m} {y : FramedMatrices m g n K}
    (h : S.toPoint r = y.representation) (c : FundamentalGroup ↥((P : Set M)ᶜ) x₀) :
    r.hom c = ProjGenLinGroup.mk (y.word (S.word c)) :=
  S.hom_eq_mk_lift_word r (u := Sum.elim y.a (Sum.elim y.b fun k => y.h k * y.t k * (y.h k)⁻¹))
    (fun i => congrFun (congrArg FramedRepresentation.α h) i)
    (fun i => congrFun (congrArg FramedRepresentation.β h) i)
    (fun i => congrFun (congrArg FramedRepresentation.γ h) i) c

/-- The flags of a framed representation given by matrices are those of these matrices. -/
theorem PunctureGenerators.flag_eq_mk (S : PunctureGenerators P x₀ g n)
    {r : PunctureRepresentation K S.toDiscs m} {y : FramedMatrices m g n K}
    (h : S.toPoint r = y.representation) (p : P) : r.flag p = (y.h (S.index p) : Flag K m) := by
  have e := congrFun (congrArg FramedRepresentation.flag h) (S.index p)
  refine MatrixAut.bijective_ofFlag.1 (Eq.trans ?_ e)
  exact congrArg (fun p => MatrixAut.ofFlag (r.flag p)) (S.puncture_index p).symm

end FockGoncharov
