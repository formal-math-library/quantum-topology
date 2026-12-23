/-
Finite tensor categories and finite bimodule categories as cells of `Alg₁(Cat_k)`.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Bicategory
import Canon.Lemmas.HigherFusion.GappedBoundary.FiniteEssentiallySmall
import Canon.Lemmas.TensorCat.Finite.Morita
import Canon.TensorCat.TC.Bicategory
import Canon.TensorCat.TC.Vect
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall

/-!
# Finite tensor categories inside `Alg₁(Cat_k)`

A finite tensor category is a tensor category in the sense of Freed and Teleman. A finite
`A`–`B`-bimodule category is a 1-morphism from `B` to `A` of `Alg₁(Cat_k)`, in which the left
action is that of the target: the identification reverses 1-morphisms and keeps 2-morphisms and
3-morphisms.

* `HigherFusion.finToCatC`, `HigherFusion.finBimodToCatC`: the identification.
* `HigherFusion.finHomToCatC`: on 2-morphisms.
* `HigherFusion.hasAdjointChain_finHomToCatC`: adjunction chains of 2-morphisms are kept.
-/

namespace HigherFusion

open CategoryTheory MonoidalCategory TensorCat

universe w

variable {k : Type w} [Field k]

/-- A finite tensor category as an object of `Alg₁(Cat_k)`. -/
@[reducible]
def finToCatC (C : FinTensorCat.{w, w, w + 1} k) : TensorCatC k where
  carrier := C.carrier
  hasFiniteColimits := hasFiniteColimits_of_isFiniteAbelian k C.carrier
  essentiallySmall := essentiallySmall_of_isFiniteAbelian k C.carrier
  tensor_bilinear := C.tensor_bilinear

/-- The finite tensor category of vector spaces is the unit object of `Alg₁(Cat_k)`. -/
theorem finToCatC_vect : finToCatC (FinTensorCat.vect k) = TensorCatC.vect k := rfl

/-- A finite `A`–`B`-bimodule category as a 1-morphism from `B` to `A` of `Alg₁(Cat_k)`. -/
@[reducible]
def finBimodToCatC {A B : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k A B) :
    BimodCatC k (finToCatC B) (finToCatC A) where
  carrier := M.carrier
  hasFiniteColimits := hasFiniteColimits_of_isFiniteAbelian k M.carrier
  essentiallySmall := essentiallySmall_of_isFiniteAbelian k M.carrier
  leftAction_bilinear := M.leftAction_bilinear
  rightAction_bilinear := M.rightAction_bilinear

/-- The identity bimodule category is sent to the identity 1-morphism. -/
theorem finBimodToCatC_regular (A : FinTensorCat.{w, w, w + 1} k) :
    finBimodToCatC (FinBimodCat.regular A) = BimodCatC.regular (finToCatC A) := rfl

/-- A bimodule functor between finite bimodule categories as a 2-morphism of `Alg₁(Cat_k)`. -/
@[reducible]
def finHomToCatC {A B : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k A B} (f : M ⟶ N) :
    finBimodToCatC M ⟶ finBimodToCatC N :=
  f

/-- An adjunction between bimodule functors of finite bimodule categories is one in
`Alg₁(Cat_k)`. -/
theorem nonempty_adjunction_finHomToCatC {A B : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k A B} {f : M ⟶ N} {g : N ⟶ M}
    (h : Nonempty (Bicategory.Adjunction f g)) :
    Nonempty (Bicategory.Adjunction (finHomToCatC f) (finHomToCatC g)) := by
  obtain ⟨a⟩ := h
  exact ⟨⟨a.unit, a.counit, a.left_triangle, a.right_triangle⟩⟩

/-- An infinite chain of adjunctions of bimodule functors is one in `Alg₁(Cat_k)`. -/
theorem hasAdjointChain_finHomToCatC {A B : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k A B} {f : M ⟶ N} (h : FinBimodCat.HasAdjointChain f) :
    BimodCatC.HasAdjointChain (finHomToCatC f) := by
  obtain ⟨F, G, h0, hFG⟩ := h
  exact ⟨fun n => finHomToCatC (F n), fun n => finHomToCatC (G n), h0, fun n =>
    ⟨nonempty_adjunction_finHomToCatC (hFG n).1, nonempty_adjunction_finHomToCatC (hFG n).2⟩⟩

end HigherFusion
