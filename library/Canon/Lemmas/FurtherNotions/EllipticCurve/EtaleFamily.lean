import Canon.Lemmas.FurtherTheory.StolzTeichner.EtaleSite
import Canon.Lemmas.FurtherNotions.EllipticCurve.DeuringUnique

/-!
# An elliptic curve classified by an étale map

The family of elliptic curves `y² + 3bxy + y = x³` over `ℤ[b][1 / 3(b³ - 1)]` is classified by an
étale map to the moduli stack of elliptic curves: it has exactly one extension to every deformation
of one of its members over a square-zero extension of rings.

## Main results

* `FurtherNotions.WeierstrassScheme.Deuring.isEtaleClassified_family`: the family of curves is
  classified by an étale map. Its ring is a domain of characteristic zero.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry AlgebraicGeometry.EllipticCurve
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective

universe u

namespace FurtherNotions.WeierstrassScheme.Deuring

/-- A morphism of elliptic curves over different rings is an isomorphism if the ring homomorphism is
one. -/
theorem isIso_of_ring {X Y : Total.{u}} (f : X ⟶ Y) [IsIso f.ring] : IsIso f := by
  obtain ⟨l, ⟨hl, hl'⟩, -⟩ := Total.existsUnique_hom f (𝟙 Y) (inv f.ring) (IsIso.hom_inv_id f.ring)
  refine ⟨l, ?_, hl'⟩
  refine (Total.existsUnique_hom f f (𝟙 X.R) (Category.comp_id _)).unique ⟨?_, ?_⟩ ⟨rfl, ?_⟩
  · change l.ring ≫ f.ring = _
    rw [hl, IsIso.inv_hom_id]
  · rw [Category.assoc, hl', Category.comp_id]
  · exact Category.id_comp f

variable {R : Type u} [CommRing R] {W : Projective R} [W.IsElliptic] {b : R} (hW : IsDeuring W b)

include hW in
/-- A morphism of elliptic curves to `W` is determined by its values modulo an ideal of square zero,
if it starts at a base change of `W`. -/
theorem eq_totalBaseChange (hb : IsUnit (3 * (b ^ 3 - 1))) {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] (hR : ∀ {φ ψ : R →+* A}, φ b = ψ b → φ = ψ)
    (hφ : Function.Surjective (algebraMap A B)) (hk : RingHom.ker (algebraMap A B) ^ 2 = ⊥)
    (h : total (W⁄A) ⟶ total W)
    (hc : totalBaseChange (W⁄A) B ≫ h = totalBaseChange (W⁄A) B ≫ totalBaseChange W A) :
    h = totalBaseChange W A := by
  let σ : R →+* A := h.ring.hom
  have h1 : (algebraMap A B).comp σ = (algebraMap A B).comp (algebraMap R A) :=
    congrArg (fun f => f.ring.hom) hc
  have h2 : baseChangeMap (W⁄A) B ≫ h.map = baseChangeMap (W⁄A) B ≫ baseChangeMap W A :=
    congrArg Total.Hom.map hc
  obtain ⟨h3, h4⟩ := eq_baseChangeMap hW (σ := σ) (g := h.map) hb hR hφ hk h.isPullback.w
    h.zero_comp h1 h2
  exact Total.Hom.ext (CommRingCat.hom_ext h3) h4

include hW in
/-- The curve `W` with the equation `y² + 3bxy + y = x³` is classified by an étale map, if its ring
has the universal property of `ℤ[b][1 / 3(b³ - 1)]`. -/
theorem isEtaleClassified_total (hb : IsUnit (3 * (b ^ 3 - 1))) [Algebra.FinitePresentation ℤ R]
    (hR : ∀ {A : Type u} [CommRing A] (a : A), IsUnit (3 * (a ^ 3 - 1)) → ∃ φ : R →+* A, φ b = a)
    (hR' : ∀ {A : Type u} [CommRing A] {φ ψ : R →+* A}, φ b = ψ b → φ = ψ) :
    IsEtaleClassified (total W) := by
  refine ⟨‹_›, fun Y B q hq hk g => ?_⟩
  let : Algebra R B.R := g.ring.hom.toAlgebra
  obtain ⟨k, ⟨hk₁, hk₂⟩, -⟩ := Total.existsUnique_hom g (totalBaseChange W B.R) (𝟙 B.R)
    (Category.comp_id _)
  have : IsIso k.ring := hk₁ ▸ inferInstanceAs (IsIso (𝟙 B.R))
  have := isIso_of_ring k
  refine existsUnique_of_exists_of_unique ?_ ?_
  · have hkq : (k ≫ q).ring = q.ring := by
      change q.ring ≫ k.ring = _
      rw [hk₁]
      exact Category.comp_id _
    have : Flat Y.E.obj.right.hom := by
      have := Y.E.property.2.1
      have := SmoothOfRelativeDimension.smooth 1 Y.E.obj.right.hom
      infer_instance
    obtain ⟨σ, h, h1, h2, h3, h4⟩ := exists_hom hW hb hR hR' (k ≫ q).isPullback (hkq ▸ hq)
      (hkq ▸ hk) (Over.w Y.E.obj.hom) (k ≫ q).zero_comp
    refine ⟨⟨σ, h, h1, h2⟩, (cancel_epi k).1 ?_⟩
    rw [hk₂]
    exact Total.Hom.ext ((Category.assoc _ _ _).trans h3) h4
  · intro h₁ h₂ e₁ e₂
    let : Algebra R Y.R := h₁.ring.hom.toAlgebra
    let : Algebra Y.R B.R := q.ring.hom.toAlgebra
    obtain ⟨θ, ⟨hθ, hθ₁⟩, -⟩ := Total.existsUnique_hom h₁ (totalBaseChange W Y.R) (𝟙 Y.R)
      (Category.comp_id _)
    have : IsIso θ.ring := hθ ▸ inferInstanceAs (IsIso (𝟙 Y.R))
    have := isIso_of_ring θ
    obtain ⟨l, ⟨-, hl⟩, -⟩ := Total.existsUnique_hom q (totalBaseChange (W⁄Y.R) B.R ≫ θ) (𝟙 B.R) (by
      change _ = θ.ring ≫ q.ring
      rw [hθ]
      exact (Category.comp_id q.ring).trans (Category.id_comp q.ring).symm)
    have h : totalBaseChange (W⁄Y.R) B.R ≫ θ ≫ h₂ =
        totalBaseChange (W⁄Y.R) B.R ≫ totalBaseChange W Y.R := by
      rw [← hθ₁, ← Category.assoc, ← hl, ← Category.assoc, ← hl, Category.assoc, Category.assoc, e₁,
        e₂]
    exact (cancel_epi θ).1 (hθ₁.trans (eq_totalBaseChange hW hb hR' hq hk _ h).symm)

section Family

open Polynomial in
/-- The ring `ℤ[b][1 / 3(b³ - 1)]`. -/
abbrev ParameterRing : Type := Localization.Away (3 * (X ^ 3 - 1) : ℤ[X])

/-- The parameter `b` of the family of curves `y² + 3bxy + y = x³`. -/
noncomputable def parameter : ParameterRing := algebraMap (Polynomial ℤ) _ .X

/-- The curves of the family are smooth. -/
theorem isUnit_parameter : IsUnit (3 * (parameter ^ 3 - 1)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := ParameterRing)
    (3 * (Polynomial.X ^ 3 - 1) : Polynomial ℤ)
  rwa [map_mul, map_ofNat, map_sub, map_pow, map_one] at h

/-- Ring homomorphisms out of the ring of parameters are given by the image of `b`. -/
theorem exists_parameter_eq {A : Type} [CommRing A] (a : A) (ha : IsUnit (3 * (a ^ 3 - 1))) :
    ∃ φ : ParameterRing →+* A, φ parameter = a := by
  have h : IsUnit ((Polynomial.aeval a : Polynomial ℤ →ₐ[ℤ] A).toRingHom
      (3 * (Polynomial.X ^ 3 - 1))) := by
    change IsUnit (Polynomial.aeval a (3 * (Polynomial.X ^ 3 - 1)))
    rwa [map_mul, map_ofNat, map_sub, map_pow, map_one, Polynomial.aeval_X]
  exact ⟨IsLocalization.Away.lift _ h, (IsLocalization.Away.lift_eq _ h _).trans
    (Polynomial.aeval_X a)⟩

/-- Ring homomorphisms out of the ring of parameters are determined by the image of `b`. -/
theorem ringHom_ext_parameter {A : Type} [CommRing A] {φ ψ : ParameterRing →+* A}
    (h : φ parameter = ψ parameter) : φ = ψ :=
  IsLocalization.ringHom_ext (.powers (3 * (Polynomial.X ^ 3 - 1) : Polynomial ℤ))
    (Polynomial.ringHom_ext' (Subsingleton.elim _ _) h)

/-- The polynomial `3(b³ - 1)` is not a zero divisor. -/
theorem le_nonZeroDivisors : Submonoid.powers (3 * (Polynomial.X ^ 3 - 1) : Polynomial ℤ) ≤
    nonZeroDivisors (Polynomial ℤ) :=
  powers_le_nonZeroDivisors_of_noZeroDivisors fun h => by
    have := congrArg (Polynomial.eval 0) h
    norm_num at this

instance : IsDomain ParameterRing :=
  IsLocalization.isDomain_localization le_nonZeroDivisors

instance : CharZero ParameterRing :=
  charZero_of_injective_algebraMap (R := Polynomial ℤ)
    (IsLocalization.injective _ le_nonZeroDivisors)

/-- The ring of parameters is finitely presented. -/
theorem finitePresentation_parameterRing :
    @Algebra.FinitePresentation ℤ ParameterRing _ _ (Ring.toIntAlgebra _) := by
  have : Algebra.FinitePresentation (Polynomial ℤ) ParameterRing :=
    IsLocalization.Away.finitePresentation (3 * (Polynomial.X ^ 3 - 1) : Polynomial ℤ)
  have h : Algebra.FinitePresentation ℤ ParameterRing := .trans ℤ (Polynomial ℤ) ParameterRing
  have e : (inferInstance : Algebra ℤ ParameterRing) = Ring.toIntAlgebra _ := Subsingleton.elim _ _
  exact e ▸ h

/-- The family of elliptic curves `y² + 3bxy + y = x³`. -/
noncomputable def family : Projective ParameterRing := ⟨3 * parameter, 0, 1, 0, 0⟩

/-- The equation of the family. -/
theorem isDeuring_family : IsDeuring family parameter := ⟨rfl, rfl, rfl, rfl, rfl⟩

instance : family.IsElliptic := ⟨by
  have h := isUnit_parameter
  have h3 := isUnit_of_mul_isUnit_left h
  have h27 : (27 : ParameterRing) * (parameter ^ 3 - 1) = 3 * 3 * (3 * (parameter ^ 3 - 1)) := by
    ring
  rw [isDeuring_family.Δ, h27]
  exact (h3.mul h3).mul h⟩

/-- The family of elliptic curves `y² + 3bxy + y = x³` over `ℤ[b][1 / 3(b³ - 1)]` is classified by
an étale map to the moduli stack. -/
theorem isEtaleClassified_family : IsEtaleClassified (total family) :=
  have := finitePresentation_parameterRing
  isEtaleClassified_total isDeuring_family isUnit_parameter exists_parameter_eq
    ringHom_ext_parameter

end Family

end FurtherNotions.WeierstrassScheme.Deuring
