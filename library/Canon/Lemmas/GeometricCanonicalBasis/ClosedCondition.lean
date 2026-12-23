import Canon.Lemmas.GeometricCanonicalBasis.LineIdempotent
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Schemes of solutions

A condition on the homomorphisms out of a ring is closed when it holds exactly for those that vanish
on an ideal. Closed conditions on families of functions on the schemes over an affine scheme have
universal solutions.

## Main definitions

* `IsClosedCondition`: closed conditions.

## Main results

* `isClosedCondition_matrix`: equations between matrices are closed conditions.
* `exists_universal_solution`: the scheme of solutions.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {R : Type u} [CommRing R]

/-- The condition `P` holds exactly for the homomorphisms that vanish on some fixed ideal. -/
def IsClosedCondition (P : ∀ ⦃S : Type u⦄ [CommRing S], (R →+* S) → Prop) : Prop :=
  ∃ I : Ideal R, ∀ ⦃S : Type u⦄ [CommRing S] (φ : R →+* S), P φ ↔ I ≤ RingHom.ker φ

/-- That two elements have the same image is a closed condition. -/
theorem isClosedCondition_eq (a b : R) : IsClosedCondition fun _ _ φ => φ a = φ b :=
  ⟨Ideal.span {a - b}, fun S _ φ => by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub,
      sub_eq_zero]⟩

/-- A family of closed conditions is a closed condition. -/
theorem isClosedCondition_forall {ι : Sort*}
    {P : ι → ∀ ⦃S : Type u⦄ [CommRing S], (R →+* S) → Prop} (h : ∀ i, IsClosedCondition (P i)) :
    IsClosedCondition fun _ _ φ => ∀ i, P i φ := by
  choose I hI using h
  exact ⟨⨆ i, I i, fun S _ φ => by simp only [hI, iSup_le_iff]⟩

/-- Two closed conditions together are a closed condition. -/
theorem isClosedCondition_and {P Q : ∀ ⦃S : Type u⦄ [CommRing S], (R →+* S) → Prop}
    (hP : IsClosedCondition P) (hQ : IsClosedCondition Q) :
    IsClosedCondition fun _ _ φ => P φ ∧ Q φ := by
  obtain ⟨I, hI⟩ := hP
  obtain ⟨J, hJ⟩ := hQ
  exact ⟨I ⊔ J, fun S _ φ => by simp only [hI, hJ, sup_le_iff]⟩

/-- That two matrices have the same image is a closed condition. -/
theorem isClosedCondition_matrix {m n : Type*} (a b : Matrix m n R) :
    IsClosedCondition fun _ _ φ => a.map φ = b.map φ := by
  simp only [← Matrix.ext_iff]
  exact isClosedCondition_forall fun i => isClosedCondition_forall fun j =>
    isClosedCondition_eq (a i j) (b i j)

/-- Lines are given by equations. -/
theorem isClosedCondition_isLine {ι : Type*} [Fintype ι] (f : Matrix ι ι R) :
    IsClosedCondition fun _ _ φ => IsLine (f.map φ) := by
  have (S : Type u) [CommRing S] (φ : R →+* S) : IsLine (f.map φ) ↔
      (∀ a a' b b', φ (f a b * f a' b') = φ (f a b' * f a' b)) ∧ φ f.trace = φ 1 := by
    refine ⟨fun h => ⟨fun a a' b b' => ?_, ?_⟩, fun h => ⟨fun a a' b b' => ?_, ?_⟩⟩
    · simpa using h.hasRankLEOne a a' b b'
    · rw [map_one, ← h.trace_eq]
      exact AddMonoidHom.map_trace φ f
    · simpa using h.1 a a' b b'
    · rw [← map_one φ, ← h.2]
      exact (AddMonoidHom.map_trace φ f).symm
  simp only [this]
  exact isClosedCondition_and (isClosedCondition_forall fun a => isClosedCondition_forall fun a' =>
    isClosedCondition_forall fun b => isClosedCondition_forall fun b' =>
      isClosedCondition_eq _ _) (isClosedCondition_eq _ _)

/-- A closed condition on the functions of an affine scheme describes a closed subscheme. -/
theorem IsClosedCondition.exists_isClosedImmersion {X : Scheme.{u}} [IsAffine X]
    {P : ∀ ⦃S : Type u⦄ [CommRing S], (Γ(X, ⊤) →+* S) → Prop} (hP : IsClosedCondition P) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X), IsClosedImmersion i ∧ ∀ (T : Scheme.{u}) (x : T ⟶ X),
      (∃ g : T ⟶ Z, g ≫ i = x) ↔ P x.appTop.hom := by
  obtain ⟨I, hI⟩ := hP
  let J := Scheme.IdealSheafData.ofIdealTop I
  have hJ (T : Scheme.{u}) (x : T ⟶ X) : P x.appTop.hom ↔ J ≤ x.ker := by
    rw [hI, Scheme.ker_of_isAffine]
    exact (map_le_map_iff Scheme.IdealSheafData.equivOfIsAffine.symm).symm
  refine ⟨J.subscheme, J.subschemeι, inferInstance, fun T x => ?_⟩
  rw [hJ]
  constructor
  · rintro ⟨g, rfl⟩
    exact J.ker_subschemeι.symm.le.trans (Scheme.Hom.le_ker_comp _ _)
  · exact fun h => ⟨IsClosedImmersion.lift J.subschemeι x (J.ker_subschemeι.le.trans h),
      IsClosedImmersion.lift_fac J.subschemeι x _⟩

end

/-- A closed condition on pairs of a morphism to an affine scheme `X` and a family of functions has
a universal solution. It is a closed subscheme of an affine space over `X`. -/
theorem exists_universal_solution {X : Scheme.{u}} [IsAffine X] {σ : Type}
    {P : ∀ ⦃S : Type u⦄ [CommRing S], (Γ(X, ⊤) →+* S) → (σ → S) → Prop}
    (hP : IsClosedCondition (R := Γ(𝔸(ULift.{u} σ; X), ⊤)) fun _ _ φ =>
      P (φ.comp (𝔸(ULift.{u} σ; X) ↘ X).appTop.hom) fun j => φ (AffineSpace.coord X ⟨j⟩)) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ 𝔸(ULift.{u} σ; X)) (v : σ → Γ(Z, ⊤)), IsClosedImmersion i ∧
      P (i ≫ 𝔸(ULift.{u} σ; X) ↘ X).appTop.hom v ∧
      ∀ ⦃T : Scheme.{u}⦄ (x : T ⟶ X) (w : σ → Γ(T, ⊤)), P x.appTop.hom w →
        ∃! g : T ⟶ Z, g ≫ i ≫ 𝔸(ULift.{u} σ; X) ↘ X = x ∧ ∀ j, g.appTop (v j) = w j := by
  obtain ⟨Z, i, hi, h⟩ := hP.exists_isClosedImmersion
  refine ⟨Z, i, fun j => i.appTop (AffineSpace.coord X ⟨j⟩), hi,
    (h Z i).1 ⟨𝟙 Z, Category.id_comp i⟩, fun T x w hw => ?_⟩
  have hw' (j : ULift.{u} σ) : (AffineSpace.homOfVector x fun j => w j.down).appTop
      (AffineSpace.coord X j) = w j.down := AffineSpace.homOfVector_appTop_coord _ _ _
  obtain ⟨g, hg⟩ := (h T (AffineSpace.homOfVector x fun j => w j.down)).2 (by
    convert hw using 1
    · rw [← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, AffineSpace.homOfVector_over]
    · exact funext fun j => hw' ⟨j⟩)
  refine ⟨g, ⟨by rw [reassoc_of% hg, AffineSpace.homOfVector_over], fun j => ?_⟩, fun g' hg' => ?_⟩
  · rw [← hw' ⟨j⟩, ← hg, Scheme.Hom.comp_appTop]
    rfl
  · rw [← cancel_mono i, hg]
    refine AffineSpace.hom_ext ?_ fun j => ?_
    · rw [Category.assoc, hg'.1, AffineSpace.homOfVector_over]
    · rw [hw', ← hg'.2, Scheme.Hom.comp_appTop]
      rfl

end ComparisonTheorems.GeometricCanonicalBasis
