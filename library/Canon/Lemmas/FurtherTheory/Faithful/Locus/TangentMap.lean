import Canon.Lemmas.FurtherTheory.Faithful.Locus.Basic
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Pairing
import Canon.Lemmas.FurtherTheory.Faithful.Locus.WordForm
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Tangent vectors of the irreducible locus as cocycles

A linear map from the cocycles at a representation to the tangent vectors of the irreducible locus
at its class is the tangent map when it is onto, vanishes exactly on the coboundaries, and takes the
velocity of a smooth curve of representations to that of its classes.  It then also gives the
derivative of the classes of a smooth family of representations with several parameters.

## Main definitions

* `FurtherTheory.Faithful.IsCoboundary`: infinitesimal conjugations.
* `FurtherTheory.Faithful.IsTangentMap`: tangent vectors are cocycles modulo coboundaries.
* `FurtherTheory.Faithful.holonomyHom`: a representation as a homomorphism to the matrices.

## Main result

* `FurtherTheory.Faithful.IsTangentMap.mfderiv_family`: the derivative of a family of classes.
-/

open FlatConnection QuantumRep.SUn Filter Matrix
open scoped Manifold ContDiff Topology Matrix.Norms.Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- The tangent cocycle `c` is a coboundary: it does not move the class of the representation. -/
def IsCoboundary {ρ : IrreducibleRep g n d} (c : ρ.tangentCocycles) : Prop :=
  ∃ X : Matrix (Fin n) (Fin n) ℂ, star X = -X ∧ Matrix.trace X = 0 ∧
    ∀ w, c.1 w = X - ρ.holonomy w * X * star (ρ.holonomy w)

/-- The linear map `L` takes the velocities of the smooth curves of representations through `ρ` to
the tangent vectors of the irreducible locus at the class of `ρ`: it is onto, its kernel is the
space of coboundaries, and the classes of these curves are differentiable in the charts of the
locus. -/
structure IsTangentMap [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n)))
    (irreducibleModuli g n d)] (ρ : IrreducibleRep g n d)
    (L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))) : Prop where
  surjective : Function.Surjective L
  eq_zero_iff : ∀ c, L c = 0 ↔ IsCoboundary c
  mdifferentiableAt : ∀ γ : ℝ → IrreducibleRep g n d, IsSmoothRepCurve γ → γ 0 = ρ →
    MDifferentiableAt 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0
  mfderiv_eq : ∀ (γ : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ) (h : γ 0 = ρ),
    (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin (moduliDim g n))) = L (hγ.velocityCocycle h)

/-- A representation as a homomorphism from the free group to the matrices. -/
def holonomyHom (ρ : IrreducibleRep g n d) :
    FreeGroup (Fin g × Fin 2) →* Matrix (Fin n) (Fin n) ℂ where
  toFun := ρ.holonomy
  map_one' := by simp [IrreducibleRep.holonomy]
  map_mul' := ρ.holonomy_mul

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : P → IrreducibleRep g n d}
  {p : P}

/-- The value of a smooth family at a word is a smooth matrix function. -/
theorem IsSmoothFamilyAt.contDiffAt_holonomyHom (hF : IsSmoothFamilyAt 𝓘(ℝ, P) F p)
    (w : FreeGroup (Fin g × Fin 2)) : ContDiffAt ℝ ∞ (fun q => holonomyHom (F q) w) p := by
  have h : (fun q => holonomyHom (F q) w) = fun q => ∑ i, ∑ j,
      (F q).holonomy w i j • Matrix.single i j (1 : ℂ) := funext fun q => by
    refine (matrix_eq_sum_single ((F q).holonomy w)).trans ?_
    simp [Matrix.smul_single]
  rw [h]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (hF.contMDiffAt_holonomy w i j).contDiffAt.smul contDiffAt_const

/-- The velocity of a smooth family along a curve of parameters is the variation of the family. -/
theorem IsSmoothFamilyAt.velocity_comp (hF : IsSmoothFamilyAt 𝓘(ℝ, P) F p) {c : ℝ → P}
    (hp : c 0 = p) {v : P} (hc : HasDerivAt c v 0) (w : FreeGroup (Fin g × Fin 2)) :
    velocity (fun t => F (c t)) w = variation (fun q => holonomyHom (F q)) p v w := by
  subst hp
  have h := ((hF.contDiffAt_holonomyHom w).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    0 hc
  have hij : ∀ i j, deriv (fun t => (F (c t)).holonomy w i j) 0 =
      fderiv ℝ (fun q => holonomyHom (F q) w) (c 0) v i j := fun i j =>
    ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h).deriv
  rw [velocity, variation]
  simp only [hij]
  exact congrArg _ (holonomy_inv (F (c 0)) w).symm

/-- Every vector at a point where a family is smooth is the velocity of a curve along which the
family is smooth. -/
theorem exists_curve_of_isSmoothFamilyAt (hF : ∀ᶠ q in 𝓝 p, IsSmoothFamilyAt 𝓘(ℝ, P) F q)
    (v : P) : ∃ c : ℝ → P, c 0 = p ∧ HasDerivAt c v 0 ∧ IsSmoothRepCurve fun t => F (c t) := by
  obtain ⟨r, hr, hF⟩ := Metric.eventually_nhds_iff.1 hF
  obtain ⟨ε, hε, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * ‖v‖ < r := by
    refine ⟨r / (‖v‖ + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have hs : ContDiff ℝ ∞ fun t : ℝ => p + (ε * Real.sin (t / ε)) • v :=
    contDiff_const.add ((contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_id.div_const ε))).smul contDiff_const)
  refine ⟨fun t => p + (ε * Real.sin (t / ε)) • v, by simp, ?_, ?_⟩
  · have h := ((((hasDerivAt_id (0 : ℝ)).div_const ε).sin.const_mul ε).smul_const v).const_add p
    simpa [hε.ne'] using h
  · refine isSmoothRepCurve_iff.2 fun t => IsSmoothFamilyAt.comp (I := 𝓘(ℝ, P)) (hF ?_)
      hs.contDiffAt.contMDiffAt
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)) hεr
    exact mul_le_of_le_one_right hε.le (Real.abs_sin_le_one _)

/-- The variation of a smooth family of representations is a cocycle. -/
theorem variation_mem_tangentCocycles (hF : ∀ᶠ q in 𝓝 p, IsSmoothFamilyAt 𝓘(ℝ, P) F q) (v : P) :
    variation (fun q => holonomyHom (F q)) p v ∈ (F p).tangentCocycles := by
  obtain ⟨c, rfl, hv, hc⟩ := exists_curve_of_isSmoothFamilyAt hF v
  rw [← funext (hF.self_of_nhds.velocity_comp rfl hv)]
  exact hc.velocity_mem

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]

/-- **The derivative of a smooth family of classes** of representations is the tangent vector of
the variation. -/
theorem IsTangentMap.mfderiv_family
    {L : (F p).tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hL : IsTangentMap (F p) L) (hF : ∀ᶠ q in 𝓝 p, IsSmoothFamilyAt 𝓘(ℝ, P) F q)
    (hd : MDifferentiableAt 𝓘(ℝ, P) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) p) (v : P) :
    (mfderiv 𝓘(ℝ, P) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) p v :
      EuclideanSpace ℝ (Fin (moduliDim g n))) = L ⟨_, variation_mem_tangentCocycles hF v⟩ := by
  obtain ⟨c, rfl, hv, hc⟩ := exists_curve_of_isSmoothFamilyAt hF v
  have h := hL.mfderiv_eq _ hc rfl
  have h1 := congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) => A 1)
    (mfderiv_comp (I := 𝓘(ℝ)) (0 : ℝ) hd hv.differentiableAt.mdifferentiableAt)
  have h2 : (mfderiv 𝓘(ℝ) 𝓘(ℝ, P) c 0 (1 : ℝ) : P) = v :=
    (congrArg (fun A : ℝ →L[ℝ] P => A 1) mfderiv_eq_fderiv).trans
      (fderiv_apply_one_eq_deriv.trans hv.deriv)
  refine Eq.trans ?_ (h.trans (congrArg L (Subtype.ext
    (funext (hF.self_of_nhds.velocity_comp rfl hv)))))
  refine Eq.trans ?_ h1.symm
  exact congrArg (mfderiv 𝓘(ℝ, P) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) (c 0)) h2.symm

end Family

end FurtherTheory.Faithful
