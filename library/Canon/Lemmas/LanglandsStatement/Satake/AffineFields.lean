/-
Vector fields on an affine space inside a smooth scheme.
-/
import Canon.ClassicalLanglands.DModule.TopForm
import Canon.Lemmas.SatakeCategory.CoordinateVectorFields
import Canon.Lemmas.LanglandsStatement.Semipurity.AutomorphismTransport
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Vector fields on an open affine space

On an affine open whose functions are a polynomial algebra the vector fields are the derivations
of that algebra.

## Main results

* `ClassicalLanglands.exists_vectorField_apply_eq`: every derivation is a vector field.
* `ClassicalLanglands.vectorFields_ext_apply`: vector fields with the same derivation are equal.
* `ClassicalLanglands.mem_basicOpen_of_constantCoeff_ne_zero`: functions non-zero at the origin.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {σ : Type*} [Finite σ]
  (e : MvPolynomial σ k ≃ₐ[k] Γ(X.left, U))
include hU e

omit [CharZero k] hU in
/-- A polynomial algebra has coordinates. -/
theorem exists_coordinateSystem :
    ∃ n, Nonempty (CoordinateSystem k Γ(X.left, U) (Fin n)) := by
  obtain ⟨n, ⟨i⟩⟩ := Finite.exists_equiv_fin σ
  exact ⟨n, ⟨Semipurity.transportCoordinates
    ⟨MvPolynomial.X, KaehlerDifferential.mvPolynomialBasis k (Fin n), fun i => by simp⟩
    ((MvPolynomial.renameEquiv k i.symm).trans e)⟩⟩

/-- **Every derivation of the functions is a vector field.** -/
theorem exists_vectorField_apply_eq (D : Derivation k Γ(X.left, U) Γ(X.left, U)) :
    ∃ v : vectorFields X U, ∀ a, vectorFieldApply v a = D a := by
  obtain ⟨n, ⟨c⟩⟩ := exists_coordinateSystem e
  let w : Fin n → vectorFields X U := fun l =>
    ⟨restrictOperators X le_rfl ((differentialFrameOn X hU c).op l),
      isVectorField_restrictOperators_op hU c le_rfl l⟩
  refine ⟨∑ l, D (c.coord l) • w l, fun a => ?_⟩
  have hsum : vectorFieldApply (∑ l, D (c.coord l) • w l) a =
      ∑ l, D (c.coord l) * c.deriv l a := by
    let ap : vectorFields X U →+ Γ(X.left, U) :=
      AddMonoidHom.mk' (fun θ => vectorFieldApply θ a) fun _ _ => rfl
    change ap _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    change restrictSections X le_rfl (D (c.coord l)) *
      ((differentialFrameOn X hU c).op l).1 ⟨U, le_rfl⟩ a = _
    rw [restrictSections_self, differentialFrameOn_op_apply X hU c l a]
  rw [hsum]
  refine Eq.symm ((DFunLike.congr_fun (c.derivation_eq_sum D) a).trans ?_)
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

/-- A derivation of the polynomial algebra is a vector field. -/
theorem exists_vectorField_chart (D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) :
    ∃ v : vectorFields X U, ∀ r, vectorFieldApply v (e r) = e (D r) := by
  let D' : Derivation k Γ(X.left, U) Γ(X.left, U) :=
    Derivation.mk' (e.toLinearMap ∘ₗ D.toLinearMap ∘ₗ e.symm.toLinearMap) fun p q => by
      simp [map_mul, smul_eq_mul]
  obtain ⟨v, hv⟩ := exists_vectorField_apply_eq hU e D'
  refine ⟨v, fun r => (hv (e r)).trans ?_⟩
  change e (D (e.symm (e r))) = _
  rw [e.symm_apply_apply]

/-- **A vector field is known by its derivation of the functions.** -/
theorem vectorFields_ext_apply {v w : vectorFields X U}
    (h : ∀ a, vectorFieldApply v a = vectorFieldApply w a) : v = w := by
  obtain ⟨n, ⟨c⟩⟩ := exists_coordinateSystem e
  refine Subtype.ext ?_
  rw [vectorField_eq_sum hU c le_rfl v.2, vectorField_eq_sum hU c le_rfl w.2]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact congrArg (fun a => mulOn X U a * _) (h _)

/-- A commutator that is a multiple of a field on the functions is that multiple. -/
theorem coe_bracket_eq_smul {v w u : vectorFields X U} {c : k}
    (h : ∀ r, vectorFieldApply v (vectorFieldApply w (e r)) -
      vectorFieldApply w (vectorFieldApply v (e r)) = c • vectorFieldApply u (e r)) :
    v.1 * w.1 - w.1 * v.1 = c • u.1 := by
  have key : vectorFieldBracket v w = algebraMap k Γ(X.left, U) c • u :=
    vectorFields_ext_apply hU e fun a => by
      obtain ⟨r, rfl⟩ := e.surjective a
      refine (h r).trans ?_
      rw [Algebra.smul_def]
      change _ = restrictSections X le_rfl _ * _
      rw [restrictSections_self]
      rfl
  refine (congrArg Subtype.val key).trans ?_
  refine Subtype.ext (funext fun W => LinearMap.ext fun s => ?_)
  change restrictSections X W.2 (algebraMap k Γ(X.left, U) c) * u.1.1 W s = c • u.1.1 W s
  rw [AlgHom.commutes, Algebra.smul_def]

omit [CharZero k] [Finite σ] hU in
/-- A function with non-zero constant term does not vanish at the origin. -/
theorem mem_basicOpen_of_constantCoeff_ne_zero {x : X.left} (hxU : x ∈ U)
    (hx : ∀ i, x ∉ X.left.basicOpen (e (MvPolynomial.X i))) {Q : MvPolynomial σ k}
    (hQ : MvPolynomial.constantCoeff Q ≠ 0) : x ∈ X.left.basicOpen (e Q) := by
  let G := (X.left.presheaf.germ U x hxU).hom
  have hpt : ∀ r : MvPolynomial σ k, G (e (r - MvPolynomial.C (MvPolynomial.constantCoeff r))) ∈
      IsLocalRing.maximalIdeal (X.left.presheaf.stalk x) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm, map_add, map_add]
      exact add_mem hp hq
    | mul_X p i _ =>
      have hi : G (e (MvPolynomial.X i)) ∈
          IsLocalRing.maximalIdeal (X.left.presheaf.stalk x) := fun hu =>
        hx i ((Scheme.mem_basicOpen _ _ _ hxU).2 hu)
      rw [map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero, sub_zero, map_mul, map_mul]
      exact Ideal.mul_mem_left _ _ hi
  rw [Scheme.mem_basicOpen _ _ _ hxU]
  by_contra hu
  have h1 : G (e Q) ∈ IsLocalRing.maximalIdeal (X.left.presheaf.stalk x) := hu
  have h2 := sub_mem h1 (hpt Q)
  rw [map_sub, map_sub, sub_sub_cancel, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes] at h2
  exact h2 (((isUnit_iff_ne_zero.2 hQ).map (algebraMap k Γ(X.left, U))).map G)

end ClassicalLanglands
