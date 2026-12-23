import Canon.Lemmas.Links3.Proofs.Category.UnitaryFusion

/-!
# Unitary braided fusion categories

Some proofs use the unitary structures `Canon.UnitaryStructure` on a `ℂ`-linear braided monoidal
category and call the category unitary when it has one. On a braided fusion category over `ℂ`, those
that are positive as in a C*-category are the daggers for which it is a unitary braided fusion
category in the official sense, `TensorCat.IsUnitaryBraidedFusion`.
-/

universe v u

open CategoryTheory

namespace Published3.Links.UnitaryFusion

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [TensorCat.IsFusion ℂ C]

/-- **Unitary structures on braided categories.** On a braided fusion category over `ℂ`, a unitary
structure in the sense of the proofs for which every `f† ∘ f` is also `g† ∘ g` for an endomorphism
`g` is the same as a dagger that makes the category a unitary braided fusion category in the
official sense. The condition on `f† ∘ f` is part of the official sense, but not of
`Canon.UnitaryStructure`. -/
def braidedEquiv : {U : Canon.UnitaryStructure C //
      ∀ (X Y : C) (f : X ⟶ Y), ∃ g : X ⟶ X, f ≫ U.dagger f = g ≫ U.dagger g} ≃
    {_D : TensorCat.DaggerCategory C // TensorCat.IsUnitaryBraidedFusion C} where
  toFun U :=
    letI := daggerCategory U.1.toMonoidalUnitaryStructure
    ⟨this, { (equiv C ⟨U.1.toMonoidalUnitaryStructure, U.2⟩).2 with
      dagger_braiding := U.1.dagger_braiding }⟩
  invFun D :=
    letI := D.1
    let U := (equiv C).symm ⟨D.1, D.2.toIsUnitaryFusion⟩
    ⟨{ U.1 with dagger_braiding := D.2.dagger_braiding }, U.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Unitary categories.** A braided fusion category over `ℂ` has a unitary structure in the sense
of the proofs for which every `f† ∘ f` is also `g† ∘ g` for an endomorphism `g` exactly when some
dagger makes it a unitary braided fusion category in the official sense. -/
theorem isUnitary_iff : (∃ U : Canon.UnitaryStructure C,
      ∀ (X Y : C) (f : X ⟶ Y), ∃ g : X ⟶ X, f ≫ U.dagger f = g ≫ U.dagger g) ↔
    ∃ _D : TensorCat.DaggerCategory C, TensorCat.IsUnitaryBraidedFusion C :=
  nonempty_subtype.symm.trans ((braidedEquiv C).nonempty_congr.trans nonempty_subtype)

end Published3.Links.UnitaryFusion
