import Canon.LambdaLattice.Associated
import Canon.Lemmas.LambdaLattice.Associated.RowZero
import Canon.Lemmas.LambdaLattice.Tensor
import Canon.Lemmas.TensorCat.SelfConjugate
import Canon.Lemmas.TensorCat.VecG.DegreeScalar
import Canon.Lemmas.TensorCat.VecG.Unitary

/-!
# Module naturality in the algebras `A i j`

The algebra `A i (i + n)` of the λ-lattice of `(C, M, X)` consists of the values at `X^(i)` of
the natural endomorphisms of the product of the last `n` factors that commute with its module
structure. For `n = 0` and odd `i` these are the module endomorphisms of the identity functor
of `M`. When `C` acts on itself and the endomorphisms of its unit object are scalars, they are
the scalars (`TensorCat.altTailEnd_one_zero_self`), although the identity functor may have
other natural endomorphisms: over the `ℤ/2`-graded vector spaces the sign of the degree is
one, and it is not a scalar at `𝟙 ⊗ (𝟙 ⊕ g)`.

The λ-lattice of an object depends on the category: the tensor λ-lattice of modulus `2`, the
λ-lattice of `ℂ²` over the Hilbert spaces, is not associated with the object `𝟙 ⊕ g` of the
`ℤ/2`-graded vector spaces (`LambdaLattice.not_isAssociated_tensorLattice_signGraded`).
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction

/-- A natural endomorphism `η` of the identity functor of a monoidal category with
`η (c ⊗ y) = c ⊗ η y` is determined by its value at the unit object: if that is the scalar `t`,
then `η` is the scalar `t` everywhere. -/
theorem app_eq_smul_id_of_whiskerLeft_app {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (η : 𝟭 C ⟶ 𝟭 C) (hη : ∀ c y : C, c ◁ η.app y = η.app (c ⊗ y)) (t : ℂ)
    (ht : η.app (𝟙_ C) = t • 𝟙 (𝟙_ C)) (y : C) : η.app y = t • 𝟙 y := by
  have h : (ρ_ y).hom ≫ η.app y = η.app (y ⊗ 𝟙_ C) ≫ (ρ_ y).hom := η.naturality (ρ_ y).hom
  rw [← cancel_epi (ρ_ y).hom, h, ← hη, ht, MonoidalLinear.whiskerLeft_smul]
  erw [whiskerLeft_id]
  rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id]
  erw [Category.id_comp]

/-- For a monoidal category `C` acting on itself whose unit object has only scalar
endomorphisms, the endomorphisms `1 ⊗ f` of `X^(1)`, for `f` an endomorphism of the empty
product, are the scalars: they are the values at `X^(1)` of the natural endomorphisms `η` of
the identity functor with `η (c ⊗ y) = c ⊗ η y`. -/
theorem altTailEnd_one_zero_self {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (hC : ∀ f : End (𝟙_ C), ∃ t : ℂ, f = t • 𝟙 (𝟙_ C)) (X Y : C) :
    altTailEnd C X (selfConj C Y) 1 0 =
      Set.range fun t : ℂ => t • 𝟙 (altObj C X (selfConj C Y) (1 + 0)) := by
  ext g
  constructor
  · rintro ⟨η, hη, rfl⟩
    let η' : 𝟭 C ⟶ 𝟭 C := η
    have hη' : ∀ c y : C, c ◁ η'.app y = η'.app (c ⊗ y) := by
      intro c y
      have h0 := hη c y
      change 𝟙 _ ≫ c ◁ η'.app y = η'.app (c ⊗ y) ≫ 𝟙 _ at h0
      rwa [Category.id_comp, Category.comp_id] at h0
    obtain ⟨t, ht⟩ := hC (η'.app (𝟙_ C))
    refine ⟨t, ?_⟩
    change t • 𝟙 (𝟙_ C ⊗ X) = 𝟙 _ ≫ η'.app (𝟙_ C ⊗ X) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact (app_eq_smul_id_of_whiskerLeft_app η' hη' t ht _).symm
  · rintro ⟨t, rfl⟩
    let η' : 𝟭 C ⟶ 𝟭 C :=
      { app := fun y => t • 𝟙 y
        naturality := fun y y' f => by
          change f ≫ (t • 𝟙 y') = (t • 𝟙 y) ≫ f
          rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] }
    refine ⟨η', fun c y => ?_, ?_⟩
    · change 𝟙 _ ≫ c ◁ (t • 𝟙 y) = (t • 𝟙 (c ⊗ y)) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
    · change t • 𝟙 (𝟙_ C ⊗ X) = 𝟙 _ ≫ (t • 𝟙 (𝟙_ C ⊗ X)) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]

end TensorCat

namespace LambdaLattice

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction Module

/-- The tensor λ-lattice of modulus `2` is not associated with the object `𝟙 ⊕ g` of the
`ℤ/2`-graded vector spaces, whatever the solution of the conjugate equations: its algebra
`A 0 1` is `M₂(ℂ)`, of dimension `4`, while the endomorphisms of `𝟙 ⊗ (𝟙 ⊕ g)` are diagonal
matrices and form a space of dimension at most `2`. -/
theorem not_isAssociated_tensorLattice_signGraded
    (rbar : 𝟭 SignGraded ⟶ actionRight SignGraded SignGraded.unitPlusSign ⋙
      selfConj SignGraded SignGraded.unitPlusSign)
    (r : 𝟭 SignGraded ⟶ selfConj SignGraded SignGraded.unitPlusSign ⋙
      actionRight SignGraded SignGraded.unitPlusSign) :
    ¬ (tensorLattice 2).IsAssociated SignGraded.unitPlusSign
      (selfConj SignGraded SignGraded.unitPlusSign) rbar r := by
  intro h
  have h1 : finrank ℂ ((tensorLattice 2).alg 0 1) =
      finrank ℂ (End (𝟙_ SignGraded ⊗ SignGraded.unitPlusSign)) := h.finrank_alg_zero 1
  have h2 : finrank ℂ ((tensorLattice 2).alg 0 1) = 4 := by
    change finrank ℂ (TensorTower.loc 2 (Finset.Ico 0 1)) = 4
    rw [TensorTower.finrank_loc, Nat.card_Ico]
    norm_num
  have h3 := SignGraded.finrank_end_unit_tensor_unitPlusSign_le
  omega

end LambdaLattice
