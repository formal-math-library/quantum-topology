/-
Separable commutative algebras on the unit of a linear Gray monoid split.
-/
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Sections
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.SplitAlgebras
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Central
import Canon.TensorCat.SeparableAlgebra

/-!
# Splitting separable commutative algebras

* `exists_splitAlgebra`: when separable monads split, a separable commutative algebra of
  endomorphisms of the unit of a linear Gray monoid is a split commutative monad.
-/

universe w u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)}

/-- When separable monads split, a separable commutative algebra of endomorphisms of the unit is a
split commutative monad. -/
theorem exists_splitAlgebra (h : SeparableMonadsSplit (D.hom 0 0)) (R : D.EndUnit 0) [MonObj R]
    [IsCommMonObj R] (hR : TensorCat.IsSeparableAlgebra R) : ∃ S : SplitAlgebra D, S.mon = R := by
  obtain ⟨s, h₁, h₂, h₃⟩ := hR
  obtain ⟨b, l, r, T, _⟩ := h (D.unit 0) R ⟨s, h₂.symm, h₃.symm, h₁⟩
  refine ⟨{ mon := R, mul := monadMul R, one := monadUnit R, obj := b, free := l,
            split := Codescent.ofMonadSplitting T, comm := ?_ }, rfl⟩
  rw [← Cells.cell_braiding D R R, ← Cells.cell_comp]
  exact congrArg Cells.cell (IsCommMonObj.mul_comm R)

end FurtherProofs.MultifusionClassification
