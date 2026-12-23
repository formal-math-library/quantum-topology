import Canon.Lemmas.GeometricCanonicalBasis.NormalCurve
import Canon.Lemmas.GeometricCanonicalBasis.PerversePoint
import Canon.Lemmas.GeometricCanonicalBasis.SimpleClosed
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.KrullDimension.Field

/-!
# Examples of simple perverse sheaves

The constant sheaf at a rational point of a scheme of finite type over an algebraically closed field
is a simple perverse sheaf, and it vanishes at all other rational points. On the affine line the
constant sheaf, placed in degree `-1`, is a simple perverse sheaf.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k]

/-- On the affine line the constant sheaf, placed in degree `-1`, is a simple perverse sheaf. -/
theorem isSimplePerverse_constant_affineLine {n : Type u} (hn : Nat.card n = 1) :
    AdicComplex.IsSimplePerverse ((AdicComplex.constant ℓ (𝔸(n; Spec (.of k))))⟦(1 : ℤ)⟧) := by
  have := (Nat.card_pos_iff.1 (hn ▸ one_pos)).2
  let e := AffineSpace.SpecIso n (.of k)
  refine isSimplePerverse_of_iso (((AdicComplex.pushforward ℓ e.inv).commShiftIso (1 : ℤ)).app _ ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (AdicComplex.pushforwardConstantIso e.inv))
      (isSimplePerverse_pushforward e.inv (isSimplePerverse_constant_curve (MvPolynomial n k) ?_))
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, hn]
  rfl

section Closed

variable {X Y Z : Scheme.{u}} [NoetherianSpace X]

variable [IsAlgClosed k] {f : X ⟶ Spec (.of k)} [LocallyOfFiniteType f] {x y : Spec (.of k) ⟶ X}
  (hx : x ≫ f = 𝟙 _)
include hx

/-- The constant sheaf at a rational point is a simple perverse sheaf. -/
theorem isSimplePerverse_pushforward_of_comp_eq_id :
    AdicComplex.IsSimplePerverse ((AdicComplex.pushforward ℓ x).obj (AdicComplex.constant ℓ _)) :=
  have := isClosedImmersion_of_comp_eq_id _ _ hx
  (isSimplePerverse_pushforward_iff f x).2 isSimplePerverse_constant

/-- A sheaf at a rational point vanishes at every other rational point. -/
theorem isZero_pullback_pushforward_of_ne (hy : y ≫ f = 𝟙 _) (h : x ≠ y)
    (K : AdicComplex ℓ (Spec (.of k))) :
    IsZero ((AdicComplex.pullback ℓ y).obj ((AdicComplex.pushforward ℓ x).obj K)) := by
  have := isClosedImmersion_of_comp_eq_id _ _ hx
  refine isZero_pullback_pushforward_of_disjoint x y (Set.disjoint_left.2 ?_) K
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  exact h (ext_of_apply_closedPoint_eq f hx hy (by
    rwa [Subsingleton.elim s (IsLocalRing.closedPoint k), Subsingleton.elim t] at ht))

end Closed

end ComparisonTheorems.GeometricCanonicalBasis
