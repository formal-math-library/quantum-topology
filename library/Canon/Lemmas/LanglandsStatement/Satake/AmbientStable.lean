import Canon.Lemmas.AlgebraicGeometry.ClosedCondition
import Canon.Lemmas.AlgebraicGeometry.SchemePointsHom
import Canon.Lemmas.LanglandsStatement.Satake.AmbientFamilies

/-!
# Stable families in the lattice ambients

The families of direct summands that are stable under given matrices are the points of a closed
subscheme of the lattice ambient.

## Main result

* `MainEquivalence.LatticeModel.exists_isClosedImmersion_stable`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Grassmannian LanglandsStatement
open scoped Matrix

namespace MainEquivalence.LatticeModel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- **The stable families are the points of a closed subscheme.** -/
theorem exists_isClosedImmersion_stable (N : ℕ) {K : Type u} [CommRing K]
    (Φ : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K) :
    ∃ (Z : Over (Spec (CommRingCat.of K))) (i : Z ⟶ ρ.latticeAmbient N K),
      IsClosedImmersion i.left ∧ ∀ (R : Type u) [CommRing R] [Algebra K R]
        (x : algebraPoint K R ⟶ ρ.latticeAmbient N K), (∃ h, h ≫ i = x) ↔
          ∀ j, ∀ v ∈ (summandsEquiv ρ N x j).1,
            (Φ j).map (algebraMap K R) *ᵥ v ∈ (summandsEquiv ρ N x j).1 := by
  let X := ρ.latticeAmbient N K
  let S (R : Type u) [CommRing R] [Algebra K R] (x : algebraPoint K R ⟶ X) : Prop :=
    ∀ j, ∀ v ∈ (summandsEquiv ρ N x j).1,
      (Φ j).map (algebraMap K R) *ᵥ v ∈ (summandsEquiv ρ N x j).1
  let C (A : CommRingCat.{u}) (g : Spec A ⟶ X.left) : Prop :=
    ∃ (_ : Algebra K A) (x : algebraPoint K A ⟶ X), x.left = g ∧ S A x
  have hC (R : Type u) [CommRing R] [a : Algebra K R] (x : algebraPoint K R ⟶ X) :
      C (.of R) x.left ↔ S R x := by
    refine ⟨fun ⟨b, y, hy, h⟩ => ?_, fun h => ⟨a, x, rfl, h⟩⟩
    obtain rfl : b = a := Algebra.algebra_ext _ _ fun r => congrArg
      (fun m : CommRingCat.of K ⟶ CommRingCat.of R => m.hom r) (Spec.map_injective
        ((Over.w y).symm.trans ((congrArg (· ≫ X.hom) hy).trans (Over.w x))))
    obtain rfl : y = x := Over.OverMorphism.ext hy
    exact h
  have hS (A : Type u) [CommRing A] [Algebra K A] (x : algebraPoint K A ⟶ X) : ∃ I : Ideal A,
      ∀ (B : Type u) [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B],
        S B (algebraPointMap K A B ≫ x) ↔ I ≤ RingHom.ker (algebraMap A B) := by
    have h (j) : ∃ I : Ideal A, ∀ (B : Type u) [CommRing B] [Algebra A B], _ :=
      haveI := (summandsEquiv ρ N x j).2
      exists_ideal_stable_extendSubmodule.{u, u} (summandsEquiv ρ N x j).1
        {(Φ j).map (algebraMap K A)}
    choose I hI using h
    refine ⟨⨆ j, I j, fun B _ _ _ _ => ?_⟩
    rw [iSup_le_iff]
    refine forall_congr' fun j => Iff.trans ?_ (hI j B)
    rw [summandsEquiv_map]
    simp [Matrix.map_map, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
  obtain ⟨Z, i, hi, hZ⟩ := exists_isClosedImmersion_forall_factors_iff C fun A g => by
    obtain ⟨_, x, rfl⟩ := Scheme.exists_point_left_eq (Z := X) g
    obtain ⟨I, hI⟩ := hS A x
    refine ⟨I, fun B f => ?_⟩
    let _ : Algebra A B := f.hom.toAlgebra
    let _ : Algebra K B := (f.hom.comp (algebraMap K A)).toAlgebra
    have : IsScalarTower K A B := .of_algebraMap_eq' rfl
    exact (hC B (algebraPointMap K A B ≫ x)).trans (hI B)
  refine ⟨Over.mk (i ≫ X.hom), Over.homMk i rfl, hi, fun R _ _ x => Iff.trans ?_
    ((hZ (.of R) x.left).trans (hC R x))⟩
  exact ⟨fun ⟨h, e⟩ => ⟨h.left, congrArg CommaMorphism.left e⟩, fun ⟨h, e⟩ =>
    ⟨Over.homMk h ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.hom) e).trans (Over.w x))),
      Over.OverMorphism.ext e⟩⟩

end MainEquivalence.LatticeModel

end
