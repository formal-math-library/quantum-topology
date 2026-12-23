/-
Homomorphisms of a quantum torus given on a basis of its exponents.
-/
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Homomorphisms of a quantum torus given on a basis

Let the exponents of a quantum torus be a free abelian group.  Units of an algebra that commute up
to the same scalars as the monomials of a basis are the values of a homomorphism on these monomials.
The pairs of a unit and an exponent, multiplied with a twist by the form, are a group in which the
given units become commuting elements.

## Main results

* `FurtherTheorems.SLnNaturality.exists_algHom_of_basis`: the homomorphism.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Skein

variable {R : Type*} [CommRing R] {Λ : Type*} [AddCommGroup Λ]

/-- The pairs of a unit of an algebra and an exponent, to be multiplied with a twist by the form. -/
@[ext]
structure TwistedUnits (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (B : Type*) [Ring B] where
  /-- The unit. -/
  unit : Bˣ
  /-- The exponent. -/
  exponent : Λ

variable {q : Rˣ} {ω : Λ →+ Λ →+ ℤ} {B : Type*} [Ring B] [Algebra R B]

namespace TwistedUnits

/-- A unit of the coefficients as a unit of the algebra. -/
def scalar (c : Rˣ) : Bˣ := Units.map (algebraMap R B).toMonoidHom c

/-- Scalars commute with all units. -/
theorem mul_scalar (c : Rˣ) (x : Bˣ) : x * scalar c = scalar c * x :=
  Units.ext (Algebra.commutes (c : R) (x : B)).symm

/-- Scalars multiply. -/
theorem scalar_mul (c d : Rˣ) : scalar (B := B) (c * d) = scalar c * scalar d :=
  map_mul _ _ _

/-- The product, twisted by the form. -/
instance : Mul (TwistedUnits q ω B) :=
  ⟨fun x y => ⟨x.unit * y.unit * scalar (q ^ (-ω x.exponent y.exponent)),
    x.exponent + y.exponent⟩⟩

instance : One (TwistedUnits q ω B) := ⟨⟨1, 0⟩⟩

instance : Inv (TwistedUnits q ω B) :=
  ⟨fun x => ⟨x.unit⁻¹ * scalar (q ^ (-ω x.exponent x.exponent)), -x.exponent⟩⟩

theorem unit_mul (x y : TwistedUnits q ω B) :
    (x * y).unit = x.unit * y.unit * scalar (q ^ (-ω x.exponent y.exponent)) := rfl

theorem exponent_mul (x y : TwistedUnits q ω B) :
    (x * y).exponent = x.exponent + y.exponent := rfl

/-- The twisted product makes the pairs a group. -/
instance : Group (TwistedUnits q ω B) :=
  Group.ofLeftAxioms
    (fun x y z => by
      refine TwistedUnits.ext ?_ (add_assoc _ _ _)
      simp only [unit_mul, exponent_mul, map_add, AddMonoidHom.add_apply, neg_add, zpow_add,
        scalar_mul, mul_assoc]
      congr 2
      rw [← mul_assoc, ← mul_scalar, mul_assoc]
      congr 1
      simp only [← scalar_mul, ← zpow_add]
      congr 2
      ring)
    (fun x => by
      refine TwistedUnits.ext ?_ (zero_add _)
      show 1 * x.unit * scalar (q ^ (-ω 0 x.exponent)) = x.unit
      simp [scalar])
    (fun x => by
      refine TwistedUnits.ext ?_ (neg_add_cancel _)
      show x.unit⁻¹ * scalar (q ^ (-ω x.exponent x.exponent)) * x.unit *
        scalar (q ^ (-ω (-x.exponent) x.exponent)) = 1
      rw [mul_assoc x.unit⁻¹, ← mul_scalar, ← mul_assoc, inv_mul_cancel, one_mul, ← scalar_mul,
        ← zpow_add]
      simp [scalar])

end TwistedUnits

open TwistedUnits

/-- **A homomorphism of a quantum torus is given by its values on a basis.**  Units that commute up
to the same powers of the parameter as the monomials of a basis of the exponents are the images of
these monomials under a homomorphism. -/
theorem exists_algHom_of_basis (hω : ∀ a b, ω b a = -ω a b) {ι : Type*} (b : Module.Basis ι ℤ Λ)
    (u : ι → Bˣ)
    (hu : ∀ i j, (u i * u j : B) = ((q ^ (2 * ω (b i) (b j)) : Rˣ) : R) • (u j * u i : B)) :
    ∃ φ : QuantumTorus R q ω →ₐ[R] B, ∀ i, φ (QuantumTorus.e q ω (b i)) = u i := by
  let g : ι → TwistedUnits q ω B := fun i => ⟨u i, b i⟩
  have hg : ∀ i j, g i * g j = g j * g i := fun i j => by
    refine TwistedUnits.ext ?_ (add_comm _ _)
    rw [unit_mul, unit_mul]
    have h : u i * u j = scalar (q ^ (2 * ω (b i) (b j))) * (u j * u i) := Units.ext <| by
      rw [Units.val_mul, hu, Algebra.smul_def]
      rfl
    show u i * u j * scalar (q ^ (-ω (b i) (b j))) = u j * u i * scalar (q ^ (-ω (b j) (b i)))
    rw [h, ← mul_scalar, mul_assoc, ← scalar_mul, ← zpow_add, hω (b i) (b j)]
    congr 3
    ring
  let H := Subgroup.closure (Set.range g)
  have hH : IsMulCommutative H := Subgroup.isMulCommutative_closure (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hg i j)
  let _ : CommGroup H := { (inferInstance : Group H) with mul_comm := hH.is_comm.comm }
  let F : Λ →ₗ[ℤ] Additive H := b.constr ℤ fun i =>
    Additive.ofMul ⟨g i, Subgroup.subset_closure ⟨i, rfl⟩⟩
  let f : Λ → TwistedUnits q ω B := fun a => ((F a).toMul : H)
  have hadd : ∀ a c, f (a + c) = f a * f c := fun a c => by
    simp only [f, map_add]
    rfl
  have hzero : f 0 = 1 := by
    simp only [f, map_zero]
    rfl
  have hb : ∀ i, f (b i) = g i := fun i => by
    simp only [f, F, Module.Basis.constr_basis]
    rfl
  have hexp : ∀ a, (f a).exponent = a := by
    let G : Λ →+ Λ := AddMonoidHom.mk' (fun a => (f a).exponent) fun a c => by
      rw [hadd, exponent_mul]
    have hG : G.toIntLinearMap = LinearMap.id := b.ext fun i => congrArg exponent (hb i)
    exact fun a => DFunLike.congr_fun hG a
  refine ⟨QuantumTorus.lift (fun a => ((f a).unit : B)) (fun a c => ?_) ?_, fun i => ?_⟩
  · rw [hadd, unit_mul, hexp, hexp, Units.val_mul, Units.val_mul, Algebra.smul_def,
      Algebra.commutes, mul_assoc]
    have h : scalar (B := B) (q ^ (-ω a c)) * scalar (q ^ ω a c) = 1 := by
      rw [← scalar_mul, ← zpow_add, neg_add_cancel, zpow_zero]
      exact map_one _
    have h' := congrArg Units.val h
    rw [Units.val_mul, Units.val_one] at h'
    exact ((congrArg _ h').trans (mul_one _)).symm
  · rw [hzero]
    rfl
  · rw [QuantumTorus.lift_e, hb]

end FurtherTheorems.SLnNaturality
