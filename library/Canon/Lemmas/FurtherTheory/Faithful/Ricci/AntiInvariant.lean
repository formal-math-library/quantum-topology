/-
One-forms whose derivative is of mixed type, in holomorphic coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Wirtinger
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# The components of type `(0, 1)` of a real one-form

A real one-form `β` is determined by its component `k` of type `(0, 1)`, and the mixed part of `dβ`
is the difference of `∂k` and of its conjugate transpose: multiplication by `√-1` changes the sign
of `dβ` when `∂k` is a Hermitian form.

## Main definitions and results

* `FurtherTheory.Faithful.barPart`: the component of type `(0, 1)`.
* `FurtherTheory.Faithful.extDeriv_smul_I`: the sign of `dβ`.
* `FurtherTheory.Faithful.barPart_of_mfderiv`: the components of a differential.
-/

open Manifold Filter
open scoped Manifold ContDiff ComplexConjugate Topology
open Complex (I)

noncomputable section

namespace FurtherTheory.Faithful

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The component of type `(0, 1)` along the vector `v` of a real one-form `b`. -/
def barPart (b : F → F [⋀^Fin 1]→L[ℝ] ℝ) (v z : F) : ℂ :=
  (2 : ℂ)⁻¹ * (b z ![v] + I * b z ![I • v])

/-- The derivative of the component of type `(0, 1)`. -/
theorem dHol_barPart {b : F → F [⋀^Fin 1]→L[ℝ] ℝ} {z : F} (hb : DifferentiableAt ℝ b z) (u v : F) :
    dHol u (barPart b v) z = (4 : ℂ)⁻¹ *
      ((fderiv ℝ (fun y => b y ![v]) z u + fderiv ℝ (fun y => b y ![I • v]) z (I • u) : ℝ) +
        I * (fderiv ℝ (fun y => b y ![I • v]) z u -
          fderiv ℝ (fun y => b y ![v]) z (I • u) : ℝ)) := by
  have h0 (w : Fin 1 → F) : DifferentiableAt ℝ (fun y => b y w) z :=
    (ContinuousAlternatingMap.apply ℝ F ℝ w).differentiableAt.comp z hb
  have h1 (w : Fin 1 → F) : HasFDerivAt (fun y => (b y w : ℂ))
      (Complex.ofRealCLM ∘L fderiv ℝ (fun y => b y w) z) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (h0 w).hasFDerivAt
  have h2 (w : F) : fderiv ℝ (barPart b v) z w =
      (2 : ℂ)⁻¹ * (fderiv ℝ (fun y => b y ![v]) z w +
        I * fderiv ℝ (fun y => b y ![I • v]) z w) := by
    have h : HasFDerivAt (barPart b v) _ z :=
      ((h1 ![v]).add ((h1 ![I • v]).const_mul I)).const_mul (2 : ℂ)⁻¹
    rw [h.fderiv]
    rfl
  rw [dHol, wirtinger, h2, h2]
  push_cast
  simp only [smul_eq_mul]
  linear_combination
    (-(4 : ℂ)⁻¹ * fderiv ℝ (fun y => b y ![I • v]) z (I • u)) * Complex.I_mul_I

/-- If the derivatives of type `(1, 0)` of the components of type `(0, 1)` of a real one-form are a
Hermitian form, then multiplication by `√-1` changes the sign of the exterior derivative. -/
theorem extDeriv_smul_I {b : F → F [⋀^Fin 1]→L[ℝ] ℝ} {z : F} (hb : DifferentiableAt ℝ b z)
    (h : ∀ u v, dHol u (barPart b v) z = conj (dHol v (barPart b u) z)) (u v : F) :
    Manifold.extDeriv 𝓘(ℝ, F) (M := F) b z ![I • u, I • v] =
      -Manifold.extDeriv 𝓘(ℝ, F) (M := F) b z ![u, v] := by
  have h1 := congrArg Complex.re (h u v)
  rw [dHol_barPart hb, dHol_barPart hb] at h1
  simp at h1
  rw [extDeriv_oneForm_apply hb, extDeriv_oneForm_apply hb]
  linarith

section Coordinates

variable {m : ℕ} {b : (Fin m → ℂ) → (Fin m → ℂ) [⋀^Fin 1]→L[ℝ] ℝ} {z : Fin m → ℂ}

/-- The component of type `(0, 1)` in coordinates. -/
theorem barPart_eq_sum (b : (Fin m → ℂ) → (Fin m → ℂ) [⋀^Fin 1]→L[ℝ] ℝ) (v z : Fin m → ℂ) :
    barPart b v z = ∑ c, conj (v c) * barPart b (Pi.single c 1) z := by
  let L : (Fin m → ℂ) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin m → ℂ) ℝ (0 : Fin 1)).symm (b z)
  have e (y : Fin m → ℂ) : L y = b z ![y] := congrArg (b z) (by ext i; fin_cases i; rfl)
  have h (w : Fin m → ℂ) : barPart b w z = dBar w (fun y => (L y : ℂ)) 0 := by
    rw [dBar, wirtinger, show fderiv ℝ (fun y => (L y : ℂ)) 0 = Complex.ofRealCLM ∘L L from
      (Complex.ofRealCLM ∘L L).fderiv]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, e, barPart]
  simp only [h]
  exact dBar_eq_sum _ _ _

/-- The components of type `(0, 1)` of a smooth one-form are smooth. -/
theorem differentiableAt_barPart (hb : DifferentiableAt ℝ b z) (v : Fin m → ℂ) :
    DifferentiableAt ℝ (barPart b v) z := by
  have h (w : Fin 1 → Fin m → ℂ) : DifferentiableAt ℝ (fun y => (b y w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z
      ((ContinuousAlternatingMap.apply ℝ (Fin m → ℂ) ℝ w).differentiableAt.comp z hb)
  exact ((h ![v]).add ((h ![I • v]).const_mul I)).const_mul (2 : ℂ)⁻¹

/-- The derivatives of type `(1, 0)` of the components of type `(0, 1)` are a Hermitian form when
their matrix is Hermitian. -/
theorem dHol_barPart_hermitian (hb : DifferentiableAt ℝ b z)
    (h : ∀ a c : Fin m, dHol (Pi.single a 1) (barPart b (Pi.single c 1)) z =
      conj (dHol (Pi.single c 1) (barPart b (Pi.single a 1)) z)) (u v : Fin m → ℂ) :
    dHol u (barPart b v) z = conj (dHol v (barPart b u) z) := by
  have key (u v : Fin m → ℂ) : dHol u (barPart b v) z =
      ∑ c, ∑ a, conj (v c) * u a * dHol (Pi.single a 1) (barPart b (Pi.single c 1)) z := by
    have hd (c : Fin m) := (differentiableAt_barPart hb (Pi.single c 1)).const_mul (conj (v c))
    rw [funext (barPart_eq_sum b v), dHol, wirtinger_sum fun c _ => hd c]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h1 := wirtinger_const_smul (c := -I) (e := u) (conj (v c))
      (differentiableAt_barPart hb (Pi.single c 1))
    simp only [smul_eq_mul] at h1
    rw [h1, show wirtinger (-I) u (barPart b (Pi.single c 1)) z = _ from dHol_eq_sum _ _ _,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_eq_mul, mul_assoc]
  rw [key u v, key v u, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, map_mul, Complex.conj_conj, ← h a c]
  ring

end Coordinates

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {τ : F → M} {z : F}

/-- The pull-back of a smooth form along a smooth map is smooth. -/
theorem contDiffAt_pullback {k : ℕ} {β : (x : M) → TangentSpace J x [⋀^Fin k]→L[ℝ] ℝ}
    (hβ : IsSmoothForm J β) (hτ : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, F) J ∞ τ y) :
    ContDiffAt (F := F [⋀^Fin k]→L[ℝ] ℝ) ℝ ∞ (pullback 𝓘(ℝ, F) J τ β) z := by
  have h := contDiffWithinAt_formInChart_pullback hτ (hβ.contDiffWithinAt (τ z))
  rw [formInChart_modelSpace, extChartAt_model_space_eq_id, modelWithCornersSelf_coe, Set.range_id,
    contDiffWithinAt_univ] at h
  exact h

omit [IsManifold J ∞ M] in
/-- The components of type `(0, 1)` of the differential of a function. -/
theorem barPart_of_mfderiv {f : M → ℝ} {β : (x : M) → TangentSpace J x [⋀^Fin 1]→L[ℝ] ℝ}
    (hf : MDifferentiableAt J 𝓘(ℝ) f (τ z)) (hτ : MDifferentiableAt 𝓘(ℝ, F) J τ z)
    (hfβ : ∀ w, mfderiv J 𝓘(ℝ) f (τ z) w = β (τ z) ![w]) (v : F) :
    barPart (pullback 𝓘(ℝ, F) J τ β) v z = dBar v (fun y => (f (τ y) : ℂ)) z := by
  have h1 : HasFDerivAt (fun y => f (τ y)) _ z :=
    (hf.hasMFDerivAt.comp z hτ.hasMFDerivAt).hasFDerivAt
  have h2 : HasFDerivAt (fun y => (f (τ y) : ℂ)) _ z := Complex.ofRealCLM.hasFDerivAt.comp z h1
  have h3 (w : F) : ((pullback 𝓘(ℝ, F) J τ β z ![w] : ℝ) : ℂ) =
      fderiv ℝ (fun y => (f (τ y) : ℂ)) z w := by
    rw [h2.fderiv, pullback_apply]
    refine congrArg Complex.ofReal (Eq.trans ?_ (hfβ (mfderiv 𝓘(ℝ, F) J τ z w)).symm)
    congr 1
    funext i
    fin_cases i
    rfl
  rw [dBar, wirtinger, ← h3, ← h3]
  rfl

end Manifold

end FurtherTheory.Faithful
