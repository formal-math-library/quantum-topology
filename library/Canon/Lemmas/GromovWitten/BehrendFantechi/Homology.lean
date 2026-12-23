/-
The localised equivariant homology of a space with an action of the multiplicative group.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Parameter
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Even

/-!
# Equivariant homology

The multiplicative group acts on a space `M`.  The equivariant cohomology of `M` is the cohomology
of the homotopy quotient, an algebra over the polynomials in the parameter `T`.  The equivariant
homology with the parameter inverted consists of the linear forms over these polynomials, with
values in the Laurent polynomials in `T`.

## Main definitions

* `GromovWitten.parameterClass`: the parameter `T`.
* `GromovWitten.EquivariantHomology`: the localised equivariant homology.
* `GromovWitten.EquivariantHomology.cap`: the cap product with the equivariant cohomology.
* `GromovWitten.EquivariantHomology.degree`: the degree.
* `GromovWitten.EquivariantHomology.map`: the push-forward along an equivariant map.
-/

open AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable (M : Type) [TopologicalSpace M] [MulAction (Unit → ℂˣ) M]

/-- The parameter `T` of the equivariant cohomology of a space: the pull-back of the generator of
the cohomology of the classifying space. -/
def parameterClass : ComplexCohomology (HomotopyQuotient Unit M) :=
  ComplexCohomology.pullback
    (homotopyQuotientMap id (ContinuousMap.const M ()) fun _ _ => rfl) (borelParameter Unit)

theorem parameterClass_eq [ContinuousSMul (Unit → ℂˣ) M] :
    parameterClass M = borelParameter M :=
  pullback_borelParameter _ _

/-- The linear forms on the equivariant cohomology over the polynomials in the parameter. -/
def equivariantForms :
    Submodule ℂ[T;T⁻¹] (ComplexCohomology (HomotopyQuotient Unit M) →ₗ[ℂ] ℂ[T;T⁻¹]) where
  carrier := {v | ∀ x, v (x * parameterClass M) = LaurentPolynomial.T 1 * v x}
  zero_mem' _ := (mul_zero _).symm
  add_mem' hv hw x := by
    rw [LinearMap.add_apply, LinearMap.add_apply, hv, hw, mul_add]
  smul_mem' a v hv x := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hv, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The **localised equivariant homology** of a space `M` on which the multiplicative group acts:
the linear forms on the equivariant cohomology over the polynomials in the parameter `T`, with
values in the Laurent polynomials in `T`.  It is a module over the Laurent polynomials. -/
def EquivariantHomology : Type :=
  equivariantForms M

namespace EquivariantHomology

instance : AddCommGroup (EquivariantHomology M) :=
  inferInstanceAs (AddCommGroup (equivariantForms M))

instance : Module ℂ[T;T⁻¹] (EquivariantHomology M) :=
  inferInstanceAs (Module ℂ[T;T⁻¹] (equivariantForms M))

instance : FunLike (EquivariantHomology M) (ComplexCohomology (HomotopyQuotient Unit M))
    ℂ[T;T⁻¹] where
  coe v := v.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

variable {M}

/-- The **cap product** of a class of the equivariant cohomology with one of the equivariant
homology. -/
def cap (x : ComplexCohomology (HomotopyQuotient Unit M)) (v : EquivariantHomology M) :
    EquivariantHomology M :=
  ⟨v.1 ∘ₗ LinearMap.mulLeft ℂ x, fun y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulLeft_apply, ← mul_assoc]
    exact v.2 _⟩

/-- The **degree** of a class of the equivariant homology: its value at `1`. -/
def degree (v : EquivariantHomology M) : ℂ[T;T⁻¹] :=
  v 1

variable (x y : ComplexCohomology (HomotopyQuotient Unit M)) (v : EquivariantHomology M)

theorem cap_apply : cap x v y = v (x * y) :=
  rfl

theorem one_cap : cap 1 v = v :=
  DFunLike.ext _ _ fun z => congrArg v (one_mul z)

theorem cap_cap : cap y (cap x v) = cap (x * y) v :=
  DFunLike.ext _ _ fun z => congrArg v (mul_assoc x y z).symm

theorem degree_cap : (cap x v).degree = v x :=
  congrArg v (mul_one x)

/-- The forms respect the powers of the parameter. -/
theorem apply_mul_pow (n : ℕ) :
    v (x * parameterClass M ^ n) = LaurentPolynomial.T n * v x := by
  induction n with
  | zero => rw [pow_zero, mul_one, Nat.cast_zero, LaurentPolynomial.T_zero, one_mul]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    refine (v.2 _).trans ((congrArg _ ih).trans ?_)
    rw [← mul_assoc, ← LaurentPolynomial.T_add, add_comm, Nat.cast_succ]

/-- The parameter commutes with all classes. -/
theorem apply_pow_mul (n : ℕ) :
    v (parameterClass M ^ n * x) = LaurentPolynomial.T n * v x := by
  have h : IsPureDegree 2 (parameterClass M) := IsPureDegree.pullback _ ⟨_, rfl⟩
  rw [(((isEvenClass_of_isPureDegree even_two h).commute x).pow_left n).eq, apply_mul_pow]

/-! ### Push-forward -/

variable {M' : Type} [TopologicalSpace M'] [MulAction (Unit → ℂˣ) M'] (f : C(M, M'))
  (hf : ∀ (t : Unit → ℂˣ) x, f (t • x) = t • f x)

/-- The parameter pulls back to the parameter. -/
theorem pullback_parameterClass :
    ComplexCohomology.pullback (homotopyQuotientMap id f hf) (parameterClass M') =
      parameterClass M := by
  refine (singularCohomologyRingMap_map ℂ _ _ _).trans
    (congrArg (fun g => ComplexCohomology.pullback g (borelParameter Unit)) ?_)
  exact ContinuousMap.ext (Quotient.mk_surjective.forall.2 fun _ => rfl)

/-- The **push-forward** of the equivariant homology along an equivariant map. -/
def map : EquivariantHomology M →ₗ[ℂ[T;T⁻¹]] EquivariantHomology M' where
  toFun v := ⟨v.1 ∘ₗ (ComplexCohomology.pullback (homotopyQuotientMap id f hf)).toLinearMap,
    fun x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, map_mul, pullback_parameterClass]
      exact v.2 _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end EquivariantHomology

end GromovWitten
