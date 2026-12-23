/-
The unit group of the complex numbers as the points of the multiplicative group.
-/
import Canon.Lemmas.Hamiltonian.Plane
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# The points of the multiplicative group near one

The units of `ℂ` are the points of `Spec ℂ[t, t⁻¹]`.  A function of the units that is the restriction
of a function `g` on `ℂ` has the derivative of `g` as differential at one.

## Main definitions

* `MultiplicativeGroup.pointHom`: a unit as a point of `Spec ℂ[t, t⁻¹]`.
* `MultiplicativeGroup.tangentMap`: a complex number `c` as the derivation `tⁿ ↦ n c`.

## Main results

* `MultiplicativeGroup.hasMFDerivAt_val`: the inclusion of the units, differentiated at one.
* `MultiplicativeGroup.hasMFDerivAt_units`: differentiation at one of a function on the units.
* `MultiplicativeGroup.hasFDerivAt_pointHom`: the derivative of a Laurent polynomial at one.
-/

open scoped Manifold ContDiff

noncomputable section

namespace MultiplicativeGroup

/-- A unit as a point of `Spec ℂ[t, t⁻¹]`. -/
def pointHom : ℂˣ →* WithConv (AddMonoidAlgebra ℂ ℤ →ₐ[ℂ] ℂ) where
  toFun u := WithConv.toConv
    (AddMonoidAlgebra.lift ℂ ℂ ℤ ((Units.coeHom ℂ).comp (zpowersHom ℂˣ u)))
  map_one' := by
    refine WithConv.ofConv_injective (AlgHom.ext fun p => ?_)
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | single n c => simp [AlgHom.convOne_apply, -LaurentPolynomial.single_eq_C_mul_T]
  map_mul' u v := by
    refine WithConv.ofConv_injective (AlgHom.ext fun p => ?_)
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | single n c =>
      simp [AlgHom.convMul_apply, AddMonoidAlgebra.comul_single, mul_zpow, mul_left_comm,
        -LaurentPolynomial.single_eq_C_mul_T]

/-- The value of the point `u` at `c tⁿ`. -/
theorem pointHom_single (u : ℂˣ) (n : ℤ) (c : ℂ) :
    (pointHom u).ofConv (AddMonoidAlgebra.single n c) = c * (u : ℂ) ^ n := by
  refine (AddMonoidAlgebra.lift_single ..).trans ?_
  simp

/-- The derivation with value `c` at `t` is `c` times the one with value one. -/
theorem derivativeForm_eq_mul (c : ℂ) (p : AddMonoidAlgebra ℂ ℤ) :
    HamiltonianWitness.derivativeForm c p = HamiltonianWitness.derivativeForm 1 p * c := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, add_mul, hp, hq]
  | single n r =>
    rw [HamiltonianWitness.derivativeForm_single, HamiltonianWitness.derivativeForm_single]
    ring

/-- The derivation with value `n c` at `tⁿ`, as a real linear map of the tangent vector `c`. -/
def tangentMap : GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ →ₗ[ℝ]
    HopfAlgebra.PointDerivation ℂ (AddMonoidAlgebra ℂ ℤ) where
  toFun c := HopfAlgebra.PointDerivation.mk (HamiltonianWitness.derivativeForm (show ℂ from c))
    (HamiltonianWitness.derivativeForm_mul _)
  map_add' c d := HopfAlgebra.PointDerivation.ext fun p => by
    rw [map_add, LinearMap.add_apply, HopfAlgebra.PointDerivation.toForm_mk,
      HopfAlgebra.PointDerivation.toForm_mk, HopfAlgebra.PointDerivation.toForm_mk,
      derivativeForm_eq_mul, derivativeForm_eq_mul (show ℂ from c),
      derivativeForm_eq_mul (show ℂ from d), ← mul_add]
    rfl
  map_smul' a c := HopfAlgebra.PointDerivation.ext fun p => by
    show HamiltonianWitness.derivativeForm ((a : ℂ) * show ℂ from c) p =
      HopfAlgebra.PointDerivation.toForm ℂ (AddMonoidAlgebra ℂ ℤ) ((a : ℂ) •
        HopfAlgebra.PointDerivation.mk (HamiltonianWitness.derivativeForm (show ℂ from c))
          (HamiltonianWitness.derivativeForm_mul _)) p
    rw [map_smul, LinearMap.smul_apply, HopfAlgebra.PointDerivation.toForm_mk,
      derivativeForm_eq_mul, derivativeForm_eq_mul (show ℂ from c), smul_eq_mul]
    ring

/-- The value of `tangentMap c` at `r tⁿ`. -/
theorem toForm_tangentMap_single (c : GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ) (n : ℤ) (r : ℂ) :
    HopfAlgebra.PointDerivation.toForm ℂ _ (tangentMap c) (AddMonoidAlgebra.single n r) =
      r * (n * show ℂ from c) :=
  HamiltonianWitness.derivativeForm_single c n r

/-- The inclusion of the units of a Banach algebra has the identity as its differential at one. -/
theorem hasMFDerivAt_val {R : Type*} [NormedRing R] [CompleteSpace R] [NormedAlgebra ℝ R] :
    HasMFDerivAt 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) 1 (ContinuousLinearMap.id ℝ R) := by
  have hinv := fun z : R => (Units.isOpenEmbedding_val (R := R)).toOpenPartialHomeomorph_right_inv _
    (x := z)
  refine ⟨Units.continuous_val.continuousAt,
    (hasFDerivWithinAt_id (𝕜 := ℝ) (1 : R) _).congr_of_eventuallyEq ?_ (hinv _ ⟨1, rfl⟩)⟩
  filter_upwards [nhdsWithin_le_nhds ((Units.isOpenEmbedding_val (R := R)).isOpen_range.mem_nhds
    ⟨(1 : Rˣ), rfl⟩)] with z hz
  exact hinv z hz

/-- The differential at one of the restriction to the units of a function on `ℂ`. -/
theorem hasMFDerivAt_units {g : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} (hg : HasFDerivAt g L 1) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun u : ℂˣ => g u) 1 L :=
  (show HasFDerivAt g L ((1 : ℂˣ) : ℂ) from hg).hasMFDerivAt.comp (1 : ℂˣ) hasMFDerivAt_val

/-- A Laurent polynomial differentiated at one is its derivation. -/
theorem hasFDerivAt_pointHom (p : AddMonoidAlgebra ℂ ℤ) :
    ∃ g : ℂ → ℂ, (fun u : ℂˣ => (pointHom u).ofConv p) = (fun u : ℂˣ => g u) ∧
      HasFDerivAt g ((HamiltonianWitness.derivativeForm 1 p) • ContinuousLinearMap.id ℝ ℂ) 1 := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨fun _ => 0, by simp, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) (1 : ℂ)).congr_fderiv (by ext z; simp)⟩
  | add p q hp hq =>
    obtain ⟨g, hg, hg'⟩ := hp
    obtain ⟨h, hh, hh'⟩ := hq
    refine ⟨g + h, ?_, (hg'.add hh').congr_fderiv (by ext z; simp [add_mul])⟩
    funext u
    simp only [map_add, Pi.add_apply]
    rw [congrFun hg u, congrFun hh u]
  | single n c =>
    refine ⟨fun z => c * z ^ n, funext fun u => pointHom_single u n c, ?_⟩
    have h := ((hasDerivAt_zpow n (1 : ℂ) (Or.inl one_ne_zero)).const_mul c).hasFDerivAt
    refine (h.restrictScalars ℝ).congr_fderiv ?_
    ext z
    simp [HamiltonianWitness.derivativeForm_single, -LaurentPolynomial.single_eq_C_mul_T]
    ring

/-- The derivation `tangentMap` gives the differential of the point map at one. -/
theorem hasMFDerivAt_pointHom (p : AddMonoidAlgebra ℂ ℤ) :
    ∃ D, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun u : ℂˣ => (pointHom u).ofConv p) 1 D ∧
      ∀ c : GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ,
        HopfAlgebra.PointDerivation.toForm ℂ _ (tangentMap c) p = show ℂ from D c := by
  obtain ⟨g, hg, hg'⟩ := hasFDerivAt_pointHom p
  rw [hg]
  exact ⟨_, hasMFDerivAt_units hg', fun c => derivativeForm_eq_mul _ p⟩

end MultiplicativeGroup

end
