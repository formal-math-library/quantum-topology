/-
Multifusion categories in characteristic zero are fully dualizable in `Alg₁(Cat_k)`.
-/
import Canon.Lemmas.DrinfeldCenter.CharZeroSeparable
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.FullDualizability

/-!
# Multifusion categories are fully dualizable in `Alg₁(Cat_k)`

Over a field of characteristic zero a multifusion category is separable (Etingof–Nikshych–Ostrik),
so the full dualizability of separable tensor categories of Douglas, Schommer-Pries and Snyder
applies to it.

* `HigherFusion.fullDualizability_and_isTwoDualizable_of_isMultifusion`: the forward direction
  of Theorem B of Freed and Teleman, over any field of characteristic zero.

Route: Douglas–Schommer-Pries–Snyder Theorem 1.4, carried into `Alg₁(Cat_k)` by reversing
1-morphisms and by the Kelly universal property of semisimple Deligne products.
-/

namespace HigherFusion

open CategoryTheory TensorCat

universe w

variable {k : Type w} [Field k] [CharZero k]

/-- A multifusion category over a field of characteristic zero is fully dualizable in
`Alg₁(Cat_k)`, and its regular left module is a 2-dualizable 1-morphism from the unit object. -/
theorem fullDualizability_and_isTwoDualizable_of_isMultifusion (Ψ : TensorCatC k)
    [h : IsMultifusion k Ψ.carrier] :
    Nonempty Ψ.FullDualizability ∧
      ∃ M : BimodCatC k (TensorCatC.vect k) Ψ, M.IsLeftRegular ∧ M.IsTwoDualizable := by
  let C : FinTensorCat.{w, w, w + 1} k :=
    { carrier := Ψ.carrier
      isFiniteAbelian := IsMultifusion.toIsFiniteAbelian
      tensor_bilinear := Ψ.tensor_bilinear
      rigid := h.rigid }
  have hC : IsSeparable k C.carrier := IsMultifusion.isSeparable_of_charZero k Ψ.carrier
  exact ⟨nonempty_fullDualizability_finToCatC C hC, exists_isLeftRegular_isTwoDualizable C hC⟩

end HigherFusion
