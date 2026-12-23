import Canon.Lemmas.GeometricCanonicalBasis.DerivedPullback
import Canon.Lemmas.GeometricCanonicalBasis.NormalCurve
import Canon.Lemmas.GeometricCanonicalBasis.PerversePoint
import Canon.Lemmas.GeometricCanonicalBasis.TensorProduct
import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Constant sheaves and inverse images

Facts on the constant sheaf that determine what Lusztig's induction makes of constant sheaves.

* `isTensorProduct_pullback_constant`: the tensor product of inverse images of constant sheaves.
* `nonempty_iso_of_section`: a complex is determined by its inverse image along a morphism with a
  section.
* `eq_zero_of_iso_shift`: a nonzero complex that is bounded below is not isomorphic to its shifts.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

section Shift

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- A nonzero complex that is bounded below is not isomorphic to its shifts. -/
theorem eq_zero_of_iso_shift {K : Plus C} (hK : ¬ IsZero K) {n : ℤ} (e : K ≅ K⟦n⟧) : n = 0 := by
  let S : Set ℤ := {i | ¬ IsZero ((Plus.homologyFunctor C i).obj K)}
  have hS (i j : ℤ) (hij : n + i = j) : i ∈ S ↔ j ∈ S := not_congr
    ((Plus.homologyFunctor C i).mapIso e ≪≫ homologyShiftIso K n i j hij).isZero_iff
  obtain ⟨a, ha : (Plus.ι.obj K).IsGE a⟩ := K.2
  obtain ⟨i, hi, hmin⟩ := Int.exists_least_of_bdd (P := (· ∈ S))
    ⟨a, fun i hi => not_lt.1 fun h => hi ((Plus.ι.obj K).isZero_of_isGE a i h)⟩
    (by by_contra! h; exact hK ((plus_isZero_iff K).2 fun i => not_not.1 (h i)))
  have h₁ := hmin _ ((hS i _ rfl).1 hi)
  have h₂ := hmin _ ((hS (i - n) i (by lia)).2 hi)
  lia

end Shift

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The tensor product of the inverse images of constant sheaves is the inverse image of a constant
sheaf. -/
theorem isTensorProduct_pullback_constant {X Y Z S : Scheme.{u}} (f : S ⟶ X) (g : S ⟶ Y)
    (h : S ⟶ Z) : AdicComplex.IsTensorProduct ((AdicComplex.pullback ℓ f).obj (.constant ℓ X))
      ((AdicComplex.pullback ℓ g).obj (.constant ℓ Y))
      ((AdicComplex.pullback ℓ h).obj (.constant ℓ Z)) :=
  AdicComplex.isTensorProduct_constant.of_iso (AdicComplex.pullbackConstantIso ℓ f).symm
    (AdicComplex.pullbackConstantIso ℓ g).symm (AdicComplex.pullbackConstantIso ℓ h).symm

/-- A complex is determined by its inverse image along a morphism with a section. -/
theorem nonempty_iso_of_section {S X : Scheme.{u}} {p : S ⟶ X} {s : X ⟶ S} (hs : s ≫ p = 𝟙 X)
    {M : AdicComplex ℓ X} {N : AdicComplex ℓ S} (e : (AdicComplex.pullback ℓ p).obj M ≅ N) :
    Nonempty (M ≅ (AdicComplex.pullback ℓ s).obj N) :=
  ⟨(AdicComplex.pullbackId ℓ).symm.app M ≪≫ (eqToIso (by rw [hs])).app M ≪≫
    (AdicComplex.pullbackComp ℓ s p).symm.app M ≪≫ (AdicComplex.pullback ℓ s).mapIso e⟩

/-- The derived direct image of the constant sheaf of a nonempty scheme has cohomology in degree
zero, and none below it. -/
theorem isGE_pushforward_constant_iff {X Y : Scheme.{u}} [Nonempty Y] (f : Y ⟶ X) {m n : ℤ} :
    Plus.IsGE (((AdicComplex.pushforward ℓ f).obj (.constant ℓ Y))⟦m⟧) n ↔ n ≤ -m := by
  let t := Plus.TStructure.t (C := AdicSheaf ℓ X)
  have : ((AdicComplex.constant ℓ Y)).IsGE 0 :=
    inferInstanceAs (((Plus.singleFunctor _ 0).obj _).IsGE 0)
  have h₀ : t.IsGE ((AdicComplex.pushforward ℓ f).obj (.constant ℓ Y)) 0 :=
    isGE_rightDerivedFunctorPlus_obj (AdicSheaf.pushforward ℓ f) _ 0
  refine (t.isGE_shift_iff _ (m + n) m n rfl).trans
    ⟨fun h => ?_, fun h => t.isGE_of_ge _ _ 0 (by lia)⟩
  by_contra! h'
  have e := AdicComplex.pullbackConstantIso ℓ f
  have : (AdicComplex.constant ℓ X).IsLE 0 :=
    inferInstanceAs (((Plus.singleFunctor _ 0).obj _).IsLE 0)
  have h₁ : e.hom = 0 := ((AdicComplex.pullbackPushforwardAdjunction ℓ f).homEquiv _ _).injective
    ((t.zero _ 0 (m + n) (by lia)).trans (t.zero _ 0 (m + n) (by lia)).symm)
  have h₂ : IsZero (AdicComplex.constant ℓ Y) := by
    rw [IsZero.iff_id_eq_zero, ← e.inv_hom_id, h₁, comp_zero]
  exact not_isZero_unit (isZero_of_isZero_single h₂)

/-- The direct image of the constant sheaf of a nonempty scheme is not zero. -/
theorem not_isZero_pushforward_constant {X Y : Scheme.{u}} [Nonempty Y] (f : Y ⟶ X) :
    ¬ IsZero ((AdicComplex.pushforward ℓ f).obj (.constant ℓ Y)) := fun h =>
  absurd ((isGE_pushforward_constant_iff f).1 (Plus.TStructure.t.isGE_of_isZero
    ((shiftFunctor _ (0 : ℤ)).map_isZero h) 1)) (by lia)

/-- The direct image of the constant sheaf does not change if the source is replaced by an
isomorphic scheme. -/
theorem nonempty_pushforward_constant_iso {X Y Z : Scheme.{u}} (e : Z ≅ Y) {p : Y ⟶ X} {q : Z ⟶ X}
    (h : e.hom ≫ p = q) : Nonempty ((AdicComplex.pushforward ℓ p).obj (.constant ℓ Y) ≅
      (AdicComplex.pushforward ℓ q).obj (.constant ℓ Z)) :=
  ⟨(AdicComplex.pushforward ℓ p).mapIso (AdicComplex.pushforwardConstantIso e.hom).symm ≪≫
    (AdicComplex.pushforwardComp ℓ e.hom p).app _ ≪≫
      (eqToIso (congrArg (AdicComplex.pushforward ℓ) h)).app _⟩

/-- Over an algebraically closed field the constant sheaf on a scheme that is a point is a simple
perverse sheaf. -/
theorem isSimplePerverse_constant_of_iso {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (e : Spec (.of k) ≅ X) : (AdicComplex.constant ℓ X).IsSimplePerverse :=
  isSimplePerverse_of_iso (AdicComplex.pushforwardConstantIso e.hom)
    (isSimplePerverse_pushforward e.hom isSimplePerverse_constant)

/-- The constant sheaf on the affine line, placed in degree `-1`, is a simple perverse sheaf. -/
theorem isSimplePerverse_constant_line (J : Type u) [Unique J] (k : Type u) [Field k] :
    AdicComplex.IsSimplePerverse ((AdicComplex.constant ℓ 𝔸(J; Spec (.of k)))⟦(1 : ℤ)⟧) := by
  let e := AffineSpace.SpecIso J (.of k)
  have h := isSimplePerverse_pushforward e.inv
    (isSimplePerverse_constant_curve (ℓ := ℓ) (MvPolynomial J k) (by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
        Nat.card_unique]
      rfl))
  exact isSimplePerverse_of_iso (((AdicComplex.pushforward ℓ e.inv).commShiftIso (1 : ℤ)).app _ ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (AdicComplex.pushforwardConstantIso e.inv)) h

end ComparisonTheorems.GeometricCanonicalBasis
