/-
Every unitary fusion category has a fusion theory as its coordinates.
-/
import Canon.Lemmas.Checks.TensorCat.UnitaryBraiding
import Canon.Lemmas.FusionTheory.UnitaryCoordinates.Twist
import Canon.Lemmas.TensorCat.GaussSum

/-!
# Coordinates of unitary fusion categories

A fusion theory is a unitary fusion category in coordinates.  Here the coordinates are shown to
exist: for simple objects with one object in each class, a unitary fusion category has orthonormal
bases of splittings in which the associativity isomorphisms are given by a fusion theory.  With a
braiding, and with its positive twist, the category has the coordinates of a braided fusion theory.

## Main statements

* `FusionTheory.exists_splittings`: unitary fusion categories.
* `FusionTheory.exists_isCoordinatesOf`: unitary fusion categories with a braiding.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace FusionTheory

variable {M : Type w} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [IsFusion ℂ C] {S : M → C} [∀ a, Simple (S a)]

/-- In a family of simple objects of a fusion category with one object in each class, every object
has a dual in the family. -/
theorem exists_exactPairing (hsurj : ∀ X : C, Simple X → ∃ a, Nonempty (X ≅ S a)) (a : M) :
    ∃ b, Nonempty (ExactPairing (S a) (S b)) := by
  obtain ⟨h⟩ := IsMultitensor.rigid (k := ℂ) (C := C)
  have := IsMultifusion.toIsSemisimple (k := ℂ) (C := C)
  obtain ⟨b, ⟨e⟩⟩ := hsurj ((S a)ᘁ) (simple_of_exactPairing_left ℂ (S a) _)
  exact ⟨b, ⟨exactPairingCongrRight e.symm⟩⟩

variable [Fintype M] [DecidableEq M] [DaggerCategory C] [IsUnitaryFusion C]

/-- **Coordinates of a unitary fusion category.**  For simple objects `S a`, one in each class,
there are a fusion theory `T` and orthonormal bases of the splittings, indexed by the sets `T.V`, in
which the associativity isomorphisms have the matrices `T.F`. -/
theorem exists_splittings (hS : ∀ a b, Nonempty (S a ≅ S b) → a = b)
    (hsurj : ∀ X : C, Simple X → ∃ a, Nonempty (X ≅ S a)) :
    ∃ (T : FusionTheory M) (unit : S T.one ≅ 𝟙_ C) (e : ∀ {a b c}, T.V a b c → (S c ⟶ S a ⊗ S b)),
      dagger unit.hom = unit.inv ∧
      (∀ a b c (ψ ψ' : T.V a b c), e ψ ≫ dagger (e ψ') = if ψ = ψ' then 𝟙 (S c) else 0) ∧
      (∀ a b, ∑ c, ∑ ψ : T.V a b c, dagger (e ψ) ≫ e ψ = 𝟙 (S a ⊗ S b)) ∧
      (∀ a, Nonempty (ExactPairing (S a) (S (T.dual a)))) ∧
      (∀ a, e (T.unitL a) = (ρ_ (S a)).inv ≫ S a ◁ unit.inv) ∧
      (∀ a, e (T.unitR a) = (λ_ (S a)).inv ≫ unit.inv ▷ S a) ∧
      ∀ a b c u (l : Σ p, T.V a b p × T.V p c u),
        e l.2.2 ≫ e l.2.1 ▷ S c ≫ (α_ (S a) (S b) (S c)).hom =
          ∑ r : Σ q, T.V a q u × T.V b c q, T.F a b c u l r • (e r.2.1 ≫ S a ◁ e r.2.2) := by
  obtain ⟨E⟩ := OrthonormalSplittings.nonempty_of_simple hS hsurj
  choose d hd using exists_exactPairing hsurj
  exact ⟨E.theory hS d hd, E.unit, E.e, E.dagger_unit, fun a b c => E.e_comp_dagger,
    E.sum_dagger_comp, hd, fun a => E.e_right a _, fun a => E.e_left a _, fun a b c u l =>
    (Category.assoc _ _ _).symm.trans (E.leftTree_associator hS l)⟩

/-- **Coordinates of a unitary fusion category with a braiding.**  For simple objects `S a`, one in
each class, a fusion theory with a braiding gives the coordinates of the category with its positive
twist. -/
theorem exists_isCoordinatesOf [BraidedCategory C] [RightRigidCategory C]
    (hS : ∀ a b, Nonempty (S a ≅ S b) → a = b)
    (hsurj : ∀ X : C, Simple X → ∃ a, Nonempty (X ≅ S a)) {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsPositiveTwist (RingHom.id ℂ) θ) :
    ∃ (T : FusionTheory M) (B : T.Braiding), B.IsCoordinatesOf θ S := by
  obtain ⟨E⟩ := OrthonormalSplittings.nonempty_of_simple hS hsurj
  choose d hd using exists_exactPairing hsurj
  have hβ := (Checks.UnitaryBraiding.isUnitaryBraidedFusion_of_isUnitaryFusion C).dagger_braiding
  obtain ⟨θ', h, h'⟩ := E.exists_isPositiveTwist_isCoordinatesOf hS hβ d hd hsurj
  rw [IsPositiveTwist.eq_of_isPremodular hθ.1 h.1 hθ h]
  exact ⟨_, _, h'⟩

end FusionTheory
