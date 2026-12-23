/-
Families of points of an affine group that depend polynomially on a vector.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.RootExponentials
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Elimination

/-!
# Polynomial families of points

A family of points of an affine group, with parameters in a vector space, is polynomial when every
function on the group has polynomial values along it.  Products of polynomial families are
polynomial, and so is the exponential of a polynomial family of eigenvectors of the bracket with an
element, of eigenvalue not zero.

## Main definitions

* `FurtherTheory.KostantSection.IsPolynomialFamily g`: the family `g` is polynomial.

## Main results

* `FurtherTheory.KostantSection.IsPolynomialFamily.mul`: products.
* `FurtherTheory.KostantSection.IsPolynomialFamily.inv`: inverses.
* `FurtherTheory.KostantSection.isPolynomialFamily_expPoint`: exponentials.
-/

noncomputable section

open HopfAlgebra Module WithConv

namespace FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {H : Type*} [CommRing H]
  [HopfAlgebra k H]

/-- A family of points is polynomial when every function has polynomial values along it. -/
def IsPolynomialFamily (g : V → WithConv (H →ₐ[k] k)) : Prop :=
  ∀ a : H, (fun v ↦ (g v).ofConv a) ∈ polynomialFunctions k V

/-- The convolution of two families of linear forms with polynomial values. -/
theorem convMul_mem_polynomialFunctions {φ ψ : V → WithConv (H →ₗ[k] k)}
    (hφ : ∀ a, (fun v ↦ (φ v).ofConv a) ∈ polynomialFunctions k V)
    (hψ : ∀ a, (fun v ↦ (ψ v).ofConv a) ∈ polynomialFunctions k V) (a : H) :
    (fun v ↦ (φ v * ψ v).ofConv a) ∈ polynomialFunctions k V := by
  have h : ∀ v, (φ v * ψ v).ofConv a =
      LinearMap.mul' k k (TensorProduct.map (φ v).ofConv (ψ v).ofConv (Coalgebra.comul a)) :=
    fun _ ↦ rfl
  simp only [h]
  induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact zero_mem _
  | add t t' ht ht' =>
    simp only [map_add]
    exact add_mem ht ht'
  | tmul b c => exact mul_mem (hφ b) (hψ c)

/-- The constant family of the unit. -/
theorem isPolynomialFamily_one : IsPolynomialFamily fun _ : V ↦ (1 : WithConv (H →ₐ[k] k)) :=
  fun a ↦ algebraMap_mem (polynomialFunctions k V) (Coalgebra.counit (R := k) a)

/-- Products of polynomial families are polynomial. -/
theorem IsPolynomialFamily.mul {g g' : V → WithConv (H →ₐ[k] k)} (hg : IsPolynomialFamily g)
    (hg' : IsPolynomialFamily g') : IsPolynomialFamily fun v ↦ g v * g' v :=
  convMul_mem_polynomialFunctions (φ := fun v ↦ toConv (g v).ofConv.toLinearMap)
    (ψ := fun v ↦ toConv (g' v).ofConv.toLinearMap) hg hg'

/-- Inverses of polynomial families are polynomial. -/
theorem IsPolynomialFamily.inv {g : V → WithConv (H →ₐ[k] k)} (hg : IsPolynomialFamily g) :
    IsPolynomialFamily fun v ↦ (g v)⁻¹ :=
  fun a ↦ hg (antipode k a)

/-- The convolution powers of a polynomial family of point derivations have polynomial values. -/
theorem pow_toForm_mem_polynomialFunctions {y : V → PointDerivation k H}
    (hy : IsPolynomialMap k y) (n : ℕ) (a : H) :
    (fun v ↦ (toConv (PointDerivation.toForm k H (y v)) ^ n).ofConv a) ∈
      polynomialFunctions k V := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero]
    exact isPolynomialFamily_one a
  | succ n ih =>
    simp only [pow_succ]
    exact convMul_mem_polynomialFunctions
      (φ := fun v ↦ toConv (PointDerivation.toForm k H (y v)) ^ n) ih
      (fun b ↦ hy (LinearMap.applyₗ b ∘ₗ PointDerivation.toForm k H)) a

variable [CharZero k]

/-- The iterates of the invariant derivations of the eigenvectors with a given eigenvalue, not
zero, vanish at a function from the same index on. -/
theorem exists_forall_iterate_eq_zero {d : PointDerivation k H} {c : k} (hc : c ≠ 0) (a : H) :
    ∃ N, ∀ ξ : PointDerivation k H, ⁅d, ξ⁆ = c • ξ → (invariantDerivation k H ξ)^[N] a = 0 := by
  obtain ⟨U, haU, _, hU⟩ := (RightComodule.self k H).exists_finite_stable a
  refine ⟨finrank k U, fun ξ hξ ↦ ?_⟩
  have h0 := isNilpotent_restrict_of_lie_eq_smul hU hc hξ
  have h1 := LinearMap.aeval_self_charpoly (((RightComodule.self k H).lieAction ξ).restrict
    fun _ hm ↦ hU.lieAction_mem ξ hm : Module.End k U)
  rw [h0.charpoly_eq_X_pow_finrank, map_pow, Polynomial.aeval_X] at h1
  have h2 := congrArg Subtype.val (LinearMap.congr_fun h1 ⟨a, haU⟩)
  simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero] at h2
  rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply] at h2
  rw [← h2, Module.End.pow_apply]
  rfl

variable [IsAlgClosed k] [Algebra.FiniteType k H]

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The exponential of a polynomial family of eigenvectors of the bracket with an element, of
eigenvalue not zero, is polynomial. -/
theorem isPolynomialFamily_expPoint {d : PointDerivation k H} {c : k} (hc : c ≠ 0)
    {y : V → PointDerivation k H} (hy : IsPolynomialMap k y) (hyd : ∀ v, ⁅d, y v⁆ = c • y v) :
    IsPolynomialFamily fun v ↦ toConv
      (expPoint (y v) (exists_iterate_invariantDerivation_eq_zero hc (hyd v)) 1) := fun a ↦ by
  obtain ⟨N, hN⟩ := exists_forall_iterate_eq_zero (d := d) hc a
  have h := sum_mem (S := polynomialFunctions k V) (t := Finset.range (N + 1))
    fun n _ ↦ (polynomialFunctions k V).smul_mem (pow_toForm_mem_polynomialFunctions hy n a)
      ((n.factorial : k)⁻¹)
  convert h using 1
  ext v
  rw [Finset.sum_apply, ofConv_toConv, expPoint_apply, Polynomial.eval_eq_sum_range' (n := N + 1)]
  · simp [coeff_expCurve]
  · refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn.le
    rw [coeff_expCurve, ← counit_formTranslate, ← iterate_invariantDerivation, add_comm,
      Function.iterate_add_apply, hN _ (hyd v), iterate_map_zero, map_zero, mul_zero]

/-- The exponential of an eigenvector of the bracket with an element, of eigenvalue not zero, acts
on the Lie algebra as the exponential series. -/
theorem isNilpotent_ad_and_adjoint_expPoint {d : PointDerivation k H} {c : k} (hc : c ≠ 0)
    {ξ : PointDerivation k H} (hξ : ⁅d, ξ⁆ = c • ξ) :
    IsNilpotent (LieAlgebra.ad k (PointDerivation k H) ξ) ∧
      lieAdjointRepresentation k H (toConv (expPoint ξ
        (exists_iterate_invariantDerivation_eq_zero hc hξ) 1)) = expAd (k := k) ξ := by
  have hnil : IsNilpotent (LieAlgebra.ad k (PointDerivation k H) ξ) :=
    isNilpotent_of_lie_eq_smul (H := LieAlgebra.ad k (PointDerivation k H) d) hc (by
      rw [← map_smul, ← hξ, LieHom.map_lie, Ring.lie_def])
  obtain ⟨N, hN⟩ := id hnil
  refine ⟨hnil, LinearMap.ext fun η ↦ ?_⟩
  have hit : ∀ n, (fun z ↦ ⁅ξ, z⁆)^[n] η = (LieAlgebra.ad k (PointDerivation k H) ξ ^ n) η :=
    fun n ↦ by rw [Module.End.pow_apply]; rfl
  rw [lieAdjointRepresentation_apply, ofConv_toConv, PointDerivation.adjoint_expPoint _ η _ 1
    (N := N) (by rw [hit, hN, LinearMap.zero_apply]), expAd_eq_sum hN, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [hit, LinearMap.smul_apply, one_pow, mul_one]

end FurtherTheory.KostantSection
