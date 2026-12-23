/-
Restriction of torsors with connection to the overlap and the trivial one.
-/
import Canon.Lemmas.AffineGroup.Torsor.HomDerivation
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedDiscrete.GluedConnection

/-!
# Restriction to the overlap, and the trivial glued torsor with connection

A torsor with connection on either chart restricts to the overlap, so a glued torsor with
connection is a pair on the charts with an identification of the restrictions.  The trivial
torsors with the derivative in the coordinate form a rigidified one.

## Main definitions

* `LanglandsStatement.ProjectiveLine.ChartConnection.ofDerivation`

## Main results

* `LanglandsStatement.ProjectiveLine.ChartConnection.exists_restriction_zero`,
  `LanglandsStatement.ProjectiveLine.ChartConnection.exists_restriction_infinity`
* `LanglandsStatement.ProjectiveLine.RigidifiedConnection.nonempty`
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open LaurentPolynomial (T)
open scoped TensorProduct LaurentPolynomial Polynomial

universe u

namespace LanglandsStatement.ProjectiveLine

open HopfAlgebra

variable {k : Type u} [Field k]

/-- A derivation after a map out of polynomials is a multiple of the map after a derivation as
soon as it is one on the variable. -/
theorem derivation_map_polynomial {M : Type u} [CommRing M] [Algebra k M] (f : k[X] →ₐ[k] M)
    (D₀ : Derivation k k[X] k[X]) (D : Derivation k M M) {e : M}
    (hX : D (f Polynomial.X) = e * f (D₀ Polynomial.X)) (p : k[X]) : D (f p) = e * f (D₀ p) := by
  induction p using Polynomial.induction_on with
  | C a => simp [Polynomial.C_eq_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc]
    generalize Polynomial.C a * Polynomial.X ^ n = q at h ⊢
    rw [map_mul f, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, h, hX, map_add, map_mul f, map_mul f]
    ring

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The same over the parameters. -/
theorem baseDerivation_map {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
    (f : A →ₐ[k] A') (D : Derivation k A A) (D' : Derivation k A' A') {e : A'}
    (h : ∀ a, D' (f a) = e * f (D a)) (x : R ⊗[k] A) :
    baseDerivation R D' (Algebra.TensorProduct.map (AlgHom.id k R) f x) =
      (1 ⊗ₜ e) * Algebra.TensorProduct.map (AlgHom.id k R) f (baseDerivation R D x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul r a => simp [h]

variable (k) in
/-- The derivations of the line and of the punctured line in the coordinate at zero, and their
relations through the two restrictions. -/
theorem exists_puncturedDerivation :
    ∃ (D₀ : Derivation k (taut k).alg (taut k).alg)
      (D : Derivation k (puncturedTaut k).alg (puncturedTaut k).alg) (e : (puncturedTaut k).alg),
      D₀ (taut k).pt = 1 ∧ D (puncturedTaut k).pt = 1 ∧
      (∀ p, D ((tautToPunctured k).toAlgHom p) = 1 * (tautToPunctured k).toAlgHom (D₀ p)) ∧
      (∀ p, D (inftyPullback k p) = e * inftyPullback k (D₀ p)) ∧
      -((puncturedTaut k).pt * ((puncturedTaut k).pt * e)) = 1 := by
  obtain ⟨D₀, hD₀⟩ := isChartPoint_taut.exists_derivation (τ := taut k)
  obtain ⟨D, hD⟩ := isChartPoint_puncturedTaut.exists_derivation (τ := puncturedTaut k)
  let D₀' : Derivation k k[X] k[X] := D₀
  have hX : D₀' Polynomial.X = 1 := hD₀
  let t : (puncturedTaut k).alg := (puncturedTaut k).pt
  let s : (puncturedTaut k).alg := inftyPullback k (taut k).pt
  have hts : t * s = 1 := by
    show (T 1 : k[T;T⁻¹]) * (Polynomial.aeval (T (-1)) (Polynomial.X : k[X]) : k[T;T⁻¹]) = 1
    rw [Polynomial.aeval_X, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hs : D s = -(s * s) := by
    have h : D (t * s) = 0 := by rw [hts, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz, show D t = 1 from hD, smul_eq_mul, smul_eq_mul, mul_one] at h
    linear_combination (s : (puncturedTaut k).alg) * h - (D s) * hts
  refine ⟨D₀, D, -(s * s), hD₀, hD, fun p ↦ ?_, fun p ↦ ?_, ?_⟩
  · refine derivation_map_polynomial (M := (puncturedTaut k).alg) (tautToPunctured k).toAlgHom
      D₀' D (e := 1) ?_ p
    refine (congrArg D ((ofTaut_X _ _ _).trans (coord_alg (puncturedTaut k)))).trans (hD.trans ?_)
    rw [hX, one_mul]
    exact (map_one (tautToPunctured k).toAlgHom).symm
  · refine derivation_map_polynomial (M := (puncturedTaut k).alg) (inftyPullback k)
      D₀' D (e := -(s * s)) ?_ p
    refine hs.trans ?_
    rw [hX]
    exact ((congrArg (-(s * s) * ·) (map_one (inftyPullback k))).trans (mul_one _)).symm
  · linear_combination ((1 : (puncturedTaut k).alg) + t * s) * hts

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

namespace ChartConnection

/-- A torsor with an equivariant derivation over the derivative in the coordinate is one with
connection. -/
def ofDerivation {τ : LinePoint k} {D : Derivation k τ.alg τ.alg} (hD : D τ.pt = 1)
    (Q : AffineTorsor k H (R ⊗[k] τ.alg)) (hQ : Q.IsLocallyTrivial) (δ : Derivation k Q.A Q.A)
    (hδ : Q.coaction.IsEquivariant Q.coaction δ.toLinearMap)
    (hb : ∀ b, δ (algebraMap (R ⊗[k] τ.alg) Q.A b) =
      algebraMap (R ⊗[k] τ.alg) Q.A (baseDerivation R D b)) : ChartConnection H R τ where
  torsor := Q
  isLocallyTrivial := hQ
  deriv := δ
  equivariant := hδ
  deriv_scalar r := (hb _).trans
    (by rw [baseDerivation_tmul, D.map_one_eq_zero, TensorProduct.tmul_zero, map_zero])
  deriv_coord := (hb _).trans
    (by rw [baseDerivation_tmul, hD, ← Algebra.TensorProduct.one_def, map_one])

/-- The derivation in `1/t` of a function `a` is `-t² (e a)` when `-t² e = 1`. -/
theorem neg_coordinate_mul_mul {τ : LinePoint k} (Q : ChartConnection H R τ) {e : τ.alg}
    (he : -(τ.pt * (τ.pt * e)) = 1) (x : Q.torsor.A) :
    -(Q.coordinate * (Q.coordinate * (algebraMap (R ⊗[k] τ.alg) Q.torsor.A (1 ⊗ₜ e) * x))) = x := by
  rw [coordinate, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← neg_mul, ← map_neg,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one,
    ← TensorProduct.tmul_neg, mul_assoc, he, ← Algebra.TensorProduct.one_def, map_one, one_mul]

/-- A torsor with connection at zero restricts to the overlap. -/
theorem exists_restriction_zero (P : ChartConnection H R (taut k)) :
    ∃ (Q : ChartConnection H R (puncturedTaut k))
      (c : AffineTorsor.Hom (valuesMap R (tautToPunctured k)) P.torsor Q.torsor),
      ∀ a, c.toAlgHom (P.deriv a) = Q.deriv (c.toAlgHom a) := by
  obtain ⟨D₀, D, -, hD₀, hD, hzero, -, -⟩ := exists_puncturedDerivation k
  let c := P.torsor.baseChangeHom (valuesMap R (tautToPunctured k))
  obtain ⟨δ, hδ, hb, hc⟩ := c.exists_derivation P.deriv P.equivariant
    (P.deriv_algebraMap isChartPoint_taut hD₀) (baseDerivation R D)
    (baseDerivation_map _ D₀ D hzero)
  refine ⟨ofDerivation hD _ (P.isLocallyTrivial.of_hom c) δ hδ hb, c,
    fun a ↦ ((hc a).trans ?_).symm⟩
  rw [← Algebra.TensorProduct.one_def, map_one, one_mul]
  rfl

/-- A torsor with connection at infinity restricts to the overlap. -/
theorem exists_restriction_infinity (P : ChartConnection H R (taut k)) :
    ∃ (Q : ChartConnection H R (puncturedTaut k))
      (c : AffineTorsor.Hom (inftyValues R) P.torsor Q.torsor),
      ∀ a, c.toAlgHom (P.deriv a) =
        -(Q.coordinate * (Q.coordinate * Q.deriv (c.toAlgHom a))) := by
  obtain ⟨D₀, D, e, hD₀, hD, -, hinf, he⟩ := exists_puncturedDerivation k
  let c := P.torsor.baseChangeHom (inftyValues R)
  obtain ⟨δ, hδ, hb, hc⟩ := c.exists_derivation P.deriv P.equivariant
    (P.deriv_algebraMap isChartPoint_taut hD₀) (baseDerivation R D)
    (baseDerivation_map _ D₀ D hinf)
  refine ⟨ofDerivation hD _ (P.isLocallyTrivial.of_hom c) δ hδ hb, c, fun a ↦ ?_⟩
  refine ((neg_coordinate_mul_mul (ofDerivation hD _ (P.isLocallyTrivial.of_hom c) δ hδ hb) he
    (c.toAlgHom (P.deriv a))).symm.trans ?_)
  exact congrArg (fun z : (ofDerivation hD _ (P.isLocallyTrivial.of_hom c) δ hδ hb).torsor.A ↦
    -(coordinate (ofDerivation hD _ (P.isLocallyTrivial.of_hom c) δ hδ hb) *
      (coordinate (ofDerivation hD _ (P.isLocallyTrivial.of_hom c) δ hδ hb) * z))) (hc a).symm

/-- The trivial torsor with the derivative in the coordinate, vanishing on the trivialisation. -/
theorem exists_trivial {E : ObjectProperty (LinePoint k)} {τ : LinePoint k}
    (hτ : IsChartPoint E τ) :
    ∃ (P : ChartConnection H R τ) (φ : AffineTorsor.Hom (Algebra.ofId k (R ⊗[k] τ.alg))
      (AffineTorsor.unit k H) P.torsor), ∀ h, P.deriv (φ.toAlgHom h) = 0 := by
  obtain ⟨D, hD⟩ := hτ.exists_derivation
  obtain ⟨δ, hδ, hb, hc⟩ := (AffineTorsor.trivialisation k H (R ⊗[k] τ.alg)).exists_derivation
    (0 : Derivation k H H) (LinearMap.ext fun a ↦ by simp) (d := (0 : Derivation k k k))
    (fun b ↦ by simp) (baseDerivation R D) (e := 1)
    (fun b ↦ by simp [Algebra.ofId_apply])
  exact ⟨ofDerivation hD _ (AffineTorsor.isLocallyTrivial_trivial _) δ hδ hb,
    AffineTorsor.trivialisation k H (R ⊗[k] τ.alg), fun h ↦ (hc h).trans (by simp; rfl)⟩

end ChartConnection

/-- **There is a rigidified glued torsor with connection**: the trivial one. -/
theorem RigidifiedConnection.nonempty : Nonempty (RigidifiedConnection k R H) := by
  obtain ⟨D₀, D, e, hD₀, hD, hzero, hinf, he⟩ := exists_puncturedDerivation k
  obtain ⟨P, φ, hφ⟩ := ChartConnection.exists_trivial (H := H) (R := R)
    (isChartPoint_taut (k := k))
  obtain ⟨Q, c, hc⟩ := P.exists_restriction_zero
  -- the same torsor at infinity, glued by the trivialisations
  have hQφ : ∀ h, Q.deriv (c.toAlgHom (φ.toAlgHom h)) = 0 := fun h ↦ by
    rw [← hc, hφ, map_zero]
  obtain ⟨c', hc', -⟩ := φ.existsUnique_extend (χ := inftyValues R)
    (fun a ↦ ((inftyValues R).commutes a).symm) (c.mapTrivialisation φ)
  have hc'φ : ∀ h, c'.toAlgHom (φ.toAlgHom h) = c.toAlgHom (φ.toAlgHom h) :=
    fun h ↦ DFunLike.congr_fun hc' h
  obtain ⟨p, -, -⟩ := (c.mapTrivialisation φ).existsUnique_extend (χ := valuesAtOne R)
    (fun a ↦ ((valuesAtOne R).commutes a).symm) (AffineTorsor.trivialisation k H R)
  refine ⟨⟨⟨P, P, Q, c, hc, c', fun a ↦ ?_⟩, p⟩⟩
  induction a using φ.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, neg_add]
  | mul b h =>
    rw [Derivation.leibniz, hφ, smul_zero, zero_add, P.deriv_algebraMap isChartPoint_taut hD₀,
      smul_eq_mul, map_mul, map_mul, c'.map_algebraMap, c'.map_algebraMap, hc'φ,
      Derivation.leibniz, hQφ, smul_zero, zero_add, smul_eq_mul,
      Q.deriv_algebraMap isChartPoint_puncturedTaut hD, baseDerivation_map _ D₀ D hinf, map_mul]
    refine Eq.trans (ChartConnection.neg_coordinate_mul_mul Q he _).symm ?_
    ring

end LanglandsStatement.ProjectiveLine

end
