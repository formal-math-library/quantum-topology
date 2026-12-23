/-
Functions on the quantised locus of a quiver as analytic functions of the coordinates.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.CoordinateRing
import Canon.Lemmas.ShortProofs.QuiverFinite.OverFrobenius
import Canon.Lemmas.ShortProofs.QuiverStability.Destabilisation
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Functions on the quantised locus

The points of the quantised locus are the tables of complex numbers at which a determinant does not
vanish.  The functions on the locus are analytic in the coordinates, and their partial derivatives
at a point are derivations.

## Main definitions

* `FurtherProofs.QuiverAzumaya.evaluation`: a function as one of the coordinates.
* `FurtherProofs.QuiverAzumaya.partialDerivation`: the partial derivatives at a point.
-/

noncomputable section

universe u v

open Matrix MvPolynomial Filter Topology

namespace FurtherProofs.QuiverAzumaya

open QuantumGroup SourceTargetQuiver QuantumGroup.QuiverFrobenius ShortProofs.QuiverStability
  FurtherTheory.QuiverAzumaya

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₁] {d : Q.I₀ → ℕ}

/-- The value of a polynomial at a point. -/
theorem apply_toFramed (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ)
    (P : MvPolynomial (Q.Entry d) ℂ) : x (toFramed P) = eval (coordinates x) P := by
  have h : (x.comp toFramed : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] ℂ) = aeval (coordinates x) :=
    MvPolynomial.algHom_ext fun e => by rw [aeval_X]; rfl
  rw [← coe_aeval_eq_eval]
  exact DFunLike.congr_fun h P

/-- The determinant does not vanish at a point. -/
theorem eval_framedDeterminant_ne_zero (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) :
    eval (coordinates x) (framedDeterminant ℂ Q d) ≠ 0 := by
  rw [← apply_toFramed]
  exact ((IsLocalization.map_units (Localization.Away (framedDeterminant ℂ Q d))
    (⟨_, Submonoid.mem_powers _⟩ : Submonoid.powers (framedDeterminant ℂ Q d))).map x).ne_zero

/-- **A table of complex numbers at which the determinant does not vanish is a point.** -/
theorem exists_coordinates_eq {y : Q.Entry d → ℂ}
    (hy : eval y (framedDeterminant ℂ Q d) ≠ 0) :
    ∃ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, coordinates x = y := by
  let f : Localization.Away (framedDeterminant ℂ Q d) →ₐ[ℂ] ℂ :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (framedDeterminant ℂ Q d)) (f := aeval y)
      fun s => by
        obtain ⟨n, hn⟩ := s.2
        rw [← hn, map_pow]
        exact (isUnit_iff_ne_zero.2 hy).pow n
  have hf : ∀ P, f (algebraMap (MvPolynomial (Q.Entry d) ℂ)
      (Localization.Away (framedDeterminant ℂ Q d)) P) = aeval y P := fun P =>
    IsLocalization.lift_eq _ P
  exact ⟨f, funext fun e => (hf (X e)).trans (aeval_X y e)⟩

/-- The functions on the locus are quotients of polynomials by powers of the determinant. -/
theorem exists_apply_eq_div (z : FramedCoordinateRing ℂ Q d) :
    ∃ P : MvPolynomial (Q.Entry d) ℂ × ℕ, ∀ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ,
      x z = eval (coordinates x) P.1 / eval (coordinates x) (framedDeterminant ℂ Q d) ^ P.2 := by
  obtain ⟨⟨P, s, n, hn⟩, h⟩ := IsLocalization.surj
    (M := Submonoid.powers (framedDeterminant ℂ Q d))
    (S := Localization.Away (framedDeterminant ℂ Q d)) z
  subst hn
  refine ⟨(P, n), fun x => (eq_div_iff (pow_ne_zero _ (eval_framedDeterminant_ne_zero x))).2 ?_⟩
  rw [← map_pow, ← apply_toFramed, ← apply_toFramed, ← map_mul]
  exact congrArg x h

/-- A function on the locus as a function of the coordinates. -/
def evaluation (z : FramedCoordinateRing ℂ Q d) (y : Q.Entry d → ℂ) : ℂ :=
  eval y (exists_apply_eq_div z).choose.1 /
    eval y (framedDeterminant ℂ Q d) ^ (exists_apply_eq_div z).choose.2

theorem evaluation_coordinates (z : FramedCoordinateRing ℂ Q d)
    (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) : evaluation z (coordinates x) = x z :=
  ((exists_apply_eq_div z).choose_spec x).symm

/-- Near a point all tables are points. -/
theorem eventually_exists_coordinates_eq (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) :
    ∀ᶠ y in 𝓝 (coordinates x), ∃ x' : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, coordinates x' = y :=
  ((MvPolynomial.continuous_eval _).continuousAt.eventually_ne
    (eval_framedDeterminant_ne_zero x)).mono fun _ => exists_coordinates_eq

/-- The functions on the locus are analytic in the coordinates. -/
theorem analyticAt_evaluation (z : FramedCoordinateRing ℂ Q d)
    (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) : AnalyticAt ℂ (evaluation z) (coordinates x) :=
  (AnalyticOnNhd.eval_mvPolynomial _ _ (Set.mem_univ _)).div
    ((AnalyticOnNhd.eval_mvPolynomial _ _ (Set.mem_univ _)).pow _)
    (pow_ne_zero _ (eval_framedDeterminant_ne_zero x))

section Derivation

variable (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ)

theorem evaluation_add_eventuallyEq (z w : FramedCoordinateRing ℂ Q d) :
    evaluation (z + w) =ᶠ[𝓝 (coordinates x)] evaluation z + evaluation w :=
  (eventually_exists_coordinates_eq x).mono fun y ⟨x', hx'⟩ => by
    simp only [← hx', Pi.add_apply, evaluation_coordinates, map_add]

theorem evaluation_mul_eventuallyEq (z w : FramedCoordinateRing ℂ Q d) :
    evaluation (z * w) =ᶠ[𝓝 (coordinates x)] evaluation z * evaluation w :=
  (eventually_exists_coordinates_eq x).mono fun y ⟨x', hx'⟩ => by
    simp only [← hx', Pi.mul_apply, evaluation_coordinates, map_mul]

/-- The derivative in the direction `Y` at a point of the functions on the locus. -/
def partialDerivation (Y : Q.Entry d → ℂ) : FramedCoordinateRing ℂ Q d →+ ℂ :=
  AddMonoidHom.mk' (fun z => fderiv ℂ (evaluation z) (coordinates x) Y) fun z w => by
    rw [(evaluation_add_eventuallyEq x z w).fderiv_eq,
      fderiv_add (analyticAt_evaluation z x).differentiableAt
        (analyticAt_evaluation w x).differentiableAt]
    rfl

theorem partialDerivation_zero (z : FramedCoordinateRing ℂ Q d) :
    partialDerivation x 0 z = 0 :=
  map_zero (fderiv ℂ (evaluation z) (coordinates x))

theorem partialDerivation_mul (Y : Q.Entry d → ℂ) (z w : FramedCoordinateRing ℂ Q d) :
    partialDerivation x Y (z * w) =
      x z * partialDerivation x Y w + partialDerivation x Y z * x w := by
  have h := (evaluation_mul_eventuallyEq x z w).fderiv_eq (𝕜 := ℂ)
  rw [fderiv_mul (analyticAt_evaluation z x).differentiableAt
    (analyticAt_evaluation w x).differentiableAt, evaluation_coordinates,
    evaluation_coordinates] at h
  refine (congrArg (fun L : (Q.Entry d → ℂ) →L[ℂ] ℂ => L Y) h).trans ?_
  exact congrArg (x z * partialDerivation x Y w + ·) (mul_comm _ _)

theorem partialDerivation_gen (Y : Q.Entry d → ℂ) (a : Q.I₁ ⊕ Q.I₁)
    (i : Fin (d (Q.doubledSource a))) (j : Fin (d (Q.doubledTarget a))) :
    partialDerivation x Y (FramedCoordinateRing.gen ℂ Q d a i j) = Y ⟨a, (i, j)⟩ := by
  have h : evaluation (FramedCoordinateRing.gen ℂ Q d a i j) =ᶠ[𝓝 (coordinates x)]
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Q.Entry d => ℂ) ⟨a, (i, j)⟩ :=
    (eventually_exists_coordinates_eq x).mono fun y ⟨x', hx'⟩ => by
      rw [← hx', evaluation_coordinates]
      rfl
  refine (congrArg (fun L : (Q.Entry d → ℂ) →L[ℂ] ℂ => L Y) (h.fderiv_eq (𝕜 := ℂ))).trans ?_
  rw [ContinuousLinearMap.fderiv]
  rfl

end Derivation

end FurtherProofs.QuiverAzumaya

end
