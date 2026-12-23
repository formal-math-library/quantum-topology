/-
One-forms that are closed, in complex coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.AntiInvariant

/-!
# Closed one-forms in complex coordinates

A real one-form is determined by its component of type `(0, 1)`.  It is closed if the derivatives of
this component are Hermitian along the coordinate vectors and symmetric along their conjugates.

## Main result

* `FurtherTheory.Faithful.extDeriv_eq_zero_of_barPart`
-/

open Manifold Filter
open scoped Manifold ContDiff ComplexConjugate Topology
open Complex (I)

noncomputable section

namespace FurtherTheory.Faithful

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The antilinear derivative of the component of type `(0, 1)`. -/
theorem dBar_barPart {b : F → F [⋀^Fin 1]→L[ℝ] ℝ} {z : F} (hb : DifferentiableAt ℝ b z) (u v : F) :
    dBar u (barPart b v) z = (4 : ℂ)⁻¹ *
      ((fderiv ℝ (fun y => b y ![v]) z u - fderiv ℝ (fun y => b y ![I • v]) z (I • u) : ℝ) +
        I * (fderiv ℝ (fun y => b y ![I • v]) z u +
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
  rw [dBar, wirtinger, h2, h2]
  push_cast
  simp only [smul_eq_mul]
  linear_combination
    ((4 : ℂ)⁻¹ * fderiv ℝ (fun y => b y ![I • v]) z (I • u)) * Complex.I_mul_I

/-- If the antilinear derivatives of the components of type `(0, 1)` of a real one-form are
symmetric, then its exterior derivative is invariant under multiplication by `√-1`. -/
theorem extDeriv_smul_I_of_symm {b : F → F [⋀^Fin 1]→L[ℝ] ℝ} {z : F} (hb : DifferentiableAt ℝ b z)
    (h : ∀ u v, dBar u (barPart b v) z = dBar v (barPart b u) z) (u v : F) :
    Manifold.extDeriv 𝓘(ℝ, F) (M := F) b z ![I • u, I • v] =
      Manifold.extDeriv 𝓘(ℝ, F) (M := F) b z ![u, v] := by
  have h1 := congrArg Complex.re (h u v)
  rw [dBar_barPart hb, dBar_barPart hb] at h1
  simp at h1
  rw [extDeriv_oneForm_apply hb, extDeriv_oneForm_apply hb]
  linarith

/-- The antilinear derivatives of the components of type `(0, 1)` are symmetric when they are so
along the coordinate vectors. -/
theorem dBar_barPart_symm {m : ℕ} {b : (Fin m → ℂ) → (Fin m → ℂ) [⋀^Fin 1]→L[ℝ] ℝ} {z : Fin m → ℂ}
    (hb : DifferentiableAt ℝ b z)
    (h : ∀ a c : Fin m, dBar (Pi.single a 1) (barPart b (Pi.single c 1)) z =
      dBar (Pi.single c 1) (barPart b (Pi.single a 1)) z) (u v : Fin m → ℂ) :
    dBar u (barPart b v) z = dBar v (barPart b u) z := by
  have key (u v : Fin m → ℂ) : dBar u (barPart b v) z =
      ∑ c, ∑ a, conj (v c) * conj (u a) * dBar (Pi.single a 1) (barPart b (Pi.single c 1)) z := by
    have hd (c : Fin m) := (differentiableAt_barPart hb (Pi.single c 1)).const_mul (conj (v c))
    rw [funext (barPart_eq_sum b v), dBar, wirtinger_sum fun c _ => hd c]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h1 := wirtinger_const_smul (c := I) (e := u) (conj (v c))
      (differentiableAt_barPart hb (Pi.single c 1))
    simp only [smul_eq_mul] at h1
    rw [h1, show wirtinger I u (barPart b (Pi.single c 1)) z = _ from dBar_eq_sum _ _ _,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_eq_mul, mul_assoc]
  rw [key u v, key v u, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [h a c]
  ring

/-- **A one-form on a manifold is closed** at a point if, along complex coordinates, the derivatives
of its components of type `(0, 1)` are Hermitian along the coordinate vectors and symmetric along
their conjugates. -/
theorem extDeriv_eq_zero_of_barPart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold J ∞ M] {m : ℕ} {τ : (Fin m → ℂ) → M} {z : Fin m → ℂ}
    {β : (x : M) → TangentSpace J x [⋀^Fin 1]→L[ℝ] ℝ} (hβ : IsSmoothForm J β)
    (hτ : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, Fin m → ℂ) J ∞ τ y)
    (hs : Function.Surjective (mfderiv 𝓘(ℝ, Fin m → ℂ) J τ z))
    (h1 : ∀ a c : Fin m, dHol (Pi.single a 1)
      (barPart (pullback 𝓘(ℝ, Fin m → ℂ) J τ β) (Pi.single c 1)) z = conj (dHol (Pi.single c 1)
        (barPart (pullback 𝓘(ℝ, Fin m → ℂ) J τ β) (Pi.single a 1)) z))
    (h2 : ∀ a c : Fin m, dBar (Pi.single a 1)
      (barPart (pullback 𝓘(ℝ, Fin m → ℂ) J τ β) (Pi.single c 1)) z = dBar (Pi.single c 1)
        (barPart (pullback 𝓘(ℝ, Fin m → ℂ) J τ β) (Pi.single a 1)) z) :
    Manifold.extDeriv J β (τ z) = 0 := by
  have hd := (contDiffAt_pullback hβ hτ).differentiableAt (by simp)
  have h3 : ∀ u v, Manifold.extDeriv 𝓘(ℝ, Fin m → ℂ) (M := Fin m → ℂ)
      (pullback 𝓘(ℝ, Fin m → ℂ) J τ β) z ![u, v] = 0 := fun u v => by
    have e1 := extDeriv_smul_I hd (dHol_barPart_hermitian hd h1) u v
    have e2 := extDeriv_smul_I_of_symm hd (dBar_barPart_symm hd h2) u v
    linarith
  refine ContinuousAlternatingMap.ext fun w => ?_
  obtain ⟨u, hu⟩ := hs (w 0)
  obtain ⟨v, hv⟩ := hs (w 1)
  have h4 := h3 u v
  rw [extDeriv_pullback_apply hτ (hβ.differentiableWithinAt (τ z)), pullback_apply] at h4
  refine Eq.trans (congrArg _ ?_) h4
  funext i
  fin_cases i
  exacts [hu.symm, hv.symm]

end FurtherTheory.Faithful
