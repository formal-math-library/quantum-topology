import Canon.Lemmas.KTheory.KrullSchmidtBasis
import Canon.FurtherNotions.GeometricCanonicalBasis.ShiftSums
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Bases of Grothendieck groups of shifted sums

Let `M b` represent the isomorphism classes of the objects with a property `P` of an additive
category with a shift. If their endomorphism rings are local and no `M b` is isomorphic to a shift
of another one or to a proper shift of itself, their classes form a basis over `ℤ[v, v⁻¹]` of the
Grothendieck group of the finite direct sums of shifts of objects of `P`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits KTheory LaurentPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- The members of the basis of a direct sum that is made of bases of the summands. -/
theorem dfinsuppBasis_apply {ι R : Type*} [Semiring R] {η M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [DecidableEq ι]
    (β : ∀ i, Module.Basis (η i) R (M i)) (i : ι) (j : η i) :
    DFinsupp.basis β ⟨i, j⟩ = DFinsupp.single i (β i j) := by
  refine Module.Basis.apply_eq_iff.2 ?_
  change (sigmaFinsuppLequivDFinsupp R).symm (DFinsupp.mapRange.linearEquiv (fun i => (β i).repr)
    (DFinsupp.single i _)) = _
  rw [LinearEquiv.symm_apply_eq, DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single,
    Module.Basis.repr_self]
  exact (sigmaFinsuppEquivDFinsupp_single (⟨i, j⟩ : Σ i, η i) (1 : R)).symm

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [HasShift C ℤ]

/-- The objects of `P` are direct sums of shifts of objects of `P`. -/
theorem le_shiftSums (P : ObjectProperty C) : P ≤ shiftSums P := fun X hX =>
  ⟨1, fun _ => X, fun _ => 0, fun _ => hX, ⟨((shiftFunctorZero _ ℤ).app X).symm ≪≫
    (biproductUniqueIso fun _ : Fin 1 => X⟦(0 : ℤ)⟧).symm⟩⟩

/-- The classes of representatives of the objects of `P` form a basis of the Grothendieck group of
the direct sums of shifts of objects of `P`. -/
theorem exists_basis_shiftSums [∀ n : ℤ, (shiftFunctor C n).Additive] (P : ObjectProperty C)
    {B : Type w} (M : B → C) (hM : ∀ b, P (M b)) (hrep : ∀ X, P X → ∃ b, Nonempty (X ≅ M b))
    (hend : ∀ b, IsLocalRing (End (M b)))
    (hinj : ∀ b b' (s : ℤ), Nonempty (M b ≅ (M b')⟦s⟧) → b = b' ∧ s = 0) :
    ∃ β : Module.Basis B ℤ[T;T⁻¹] (SplitK0 (shiftSums P).FullSubcategory), ∀ b,
      β b = SplitK0.of ⟨M b, le_shiftSums P _ (hM b)⟩ := by
  refine SplitK0.exists_basis_laurent_of_isLocalRing (C := (shiftSums P).FullSubcategory)
    (fun b => ⟨M b, le_shiftSums P _ (hM b)⟩) ?_ ?_ ?_
  · exact fun b => ((shiftSums P).ι.isLocalRing_end_obj_iff _).1 (hend b)
  · rintro ⟨X, m, L, n, hL, ⟨e⟩⟩
    choose c hc using fun r => hrep _ (hL r)
    refine ⟨m, c, n, ⟨(shiftSums P).isoMk (e ≪≫ ?_ ≪≫ ((shiftSums P).ι.mapBiproduct _).symm)⟩⟩
    exact biproduct.mapIso fun r => (shiftFunctor C (n r)).mapIso (hc r).some ≪≫
      (((shiftSums P).ι.commShiftIso (n r)).app ⟨M (c r), le_shiftSums P _ (hM (c r))⟩).symm
  · rintro b b' s ⟨e⟩
    exact hinj b b' s ⟨(shiftSums P).ι.mapIso e ≪≫ ((shiftSums P).ι.commShiftIso s).app _⟩

end ComparisonTheorems.GeometricCanonicalBasis
