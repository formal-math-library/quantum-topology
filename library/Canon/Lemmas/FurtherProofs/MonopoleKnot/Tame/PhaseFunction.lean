/-
Functions of pairs of a one-form and a spinor that are affine in the spinor.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.BoundedFunction
import Canon.MonopoleFloer.Configuration

/-!
# Phase functions

Tame perturbations are made from cosines of functions of a pair `(a, Φ)` that are affine in the
spinor `Φ` and depend on the form `a` through an integral of `a` and through bounded functions of
smoothing operators applied to `a`.  The functions depend smoothly on a parameter.

## Main definition

* `FurtherProofs.MonopoleKnot.IsPhaseFunction e c G`: the functions `c`, with their gradients `G`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MeasureTheory Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- The scalar product of smooth families is smooth. -/
theorem IsSmoothFunctionFamily.inner {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v : L → Y → H}
    (hu : IsSmoothFunctionFamily u) (hv : IsSmoothFunctionFamily v) :
    IsSmoothFunctionFamily fun s y => ⟪u s y, v s y⟫ :=
  contDiff_inner.contMDiff.comp (hu.prodMk_space hv)

/-- The functions of pairs with a parameter that are affine in the spinor, with coefficients made
from bounded functions of smoothing operators on the form; and their gradients. -/
inductive IsPhaseFunction (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) :
    (L → MonopoleFloer.Field Y → ℝ) → (L → MonopoleFloer.Field Y → MonopoleFloer.Field Y) → Prop
  | const {r : L → ℝ} (hr : ContDiff ℝ ∞ r) : IsPhaseFunction e (fun s _ => r s) fun _ _ => 0
  | form {ν : L → Y → Fin 3 → ℝ} (hν : IsSmoothFunctionFamily ν) :
      IsPhaseFunction e (fun s x => ∫ y, ∑ k, x.1 y k * ν s y k ∂frameVolume e)
        fun s _ => (fun y k => 4 * ν s y k, 0)
  | affine {A : (Y → Fin 3 → ℝ) → Y → ℝ} {B : Fin 3 → (Y → ℝ) → Y → ℝ} {φ : ℝ → ℝ}
      {U : L → Y → ℍ[ℝ]} {β : L → Y → ℝ} (hA : IsSmoothing e A) (hB : ∀ k, IsSmoothing e (B k))
      (hAB : ∀ (a : Y → Fin 3 → ℝ) (g : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
        ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g →
          ∫ y, A a y * g y ∂frameVolume e = ∫ y, ∑ k, a y k * B k g y ∂frameVolume e)
      (hφ : IsBoundedSmooth φ) (hU : IsSmoothFunctionFamily U) (hβ : IsSmoothFunctionFamily β) :
      IsPhaseFunction e (fun s x => ∫ y, φ (A x.1 y) * (⟪U s y, x.2 y⟫ + β s y) ∂frameVolume e)
        fun s x => (fun y k => 4 * B k (fun y => deriv φ (A x.1 y) * (⟪U s y, x.2 y⟫ + β s y)) y,
          fun y => φ (A x.1 y) • U s y)
  | add {c c' : L → MonopoleFloer.Field Y → ℝ}
      {G G' : L → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hc : IsPhaseFunction e c G)
      (hc' : IsPhaseFunction e c' G') :
      IsPhaseFunction e (fun s x => c s x + c' s x) fun s x => G s x + G' s x
  | congr {c c' : L → MonopoleFloer.Field Y → ℝ}
      {G G' : L → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hc : IsPhaseFunction e c G)
      (h : ∀ s x, IsSmoothField x → c' s x = c s x ∧ G' s x = G s x) : IsPhaseFunction e c' G'

namespace IsPhaseFunction

variable {L' : Type*} [NormedAddCommGroup L'] [NormedSpace ℝ L']
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {c : L → MonopoleFloer.Field Y → ℝ}
  {G : L → MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- A smooth change of parameters. -/
theorem comp_left (hc : IsPhaseFunction e c G) {g : L' → L} (hg : ContDiff ℝ ∞ g) :
    IsPhaseFunction e (fun s => c (g s)) fun s => G (g s) := by
  induction hc with
  | const hr => exact const (hr.comp hg)
  | form hν => exact form (hν.comp_left hg)
  | affine hA hB hAB hφ hU hβ => exact affine hA hB hAB hφ (hU.comp_left hg) (hβ.comp_left hg)
  | add _ _ ihc ihc' => exact ihc.add ihc'
  | congr _ h ih => exact ih.congr fun s => h (g s)

/-- Multiples by functions of the parameter. -/
theorem mul [CompactSpace Y] (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) (hc : IsPhaseFunction e c G)
    {r : L → ℝ} (hr : ContDiff ℝ ∞ r) :
    IsPhaseFunction e (fun s x => r s * c s x) fun s x => r s • G s x := by
  have hr' : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : L → Y → V},
      IsSmoothFunctionFamily u → IsSmoothFunctionFamily fun s y => r s • u s y := fun hu =>
    (hr.contMDiff.comp contMDiff_fst).smul hu
  induction hc with
  | const hr₀ => exact (const (hr.mul hr₀)).congr fun s x _ => ⟨rfl, smul_zero _⟩
  | @form ν hν =>
    refine (form (hr' hν)).congr fun s x _ => ⟨?_, Prod.ext (funext fun y => funext fun k => ?_)
      (smul_zero _)⟩
    · rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      ring
  | @affine A B φ U β hA hB hAB hφ hU hβ =>
    refine (affine hA hB hAB hφ (hr' hU) (hr' hβ)).congr fun s x hx => ⟨?_,
      Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)⟩
    · rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [inner_smul_left, smul_eq_mul, RCLike.conj_to_real]
      ring
    · have h := (hB k).map_smul he (u := fun y => deriv φ (A x.1 y) * (⟪U s y, x.2 y⟫ + β s y))
        ((hφ.deriv.contDiff.contMDiff.comp (hA.contMDiff he hx.1)).mul
          (((hU.inner (isSmoothFunctionFamily_const hx.2)).add hβ).contMDiff s)) (r s)
      simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm, ← congrFun h y]
      refine congrArg (4 * B k · y) (funext fun y => ?_)
      simp only [inner_smul_left, smul_eq_mul, RCLike.conj_to_real]
      ring
    · exact smul_comm (r s) (φ (A x.1 y)) (U s y)
  | add _ _ ihc ihc' =>
    exact (ihc.add ihc').congr fun s x _ => ⟨mul_add _ _ _, smul_add _ _ _⟩
  | congr _ h ih => exact ih.congr fun s x hx => by rw [(h s x hx).1, (h s x hx).2]; exact ⟨rfl, rfl⟩

end IsPhaseFunction

end FurtherProofs.MonopoleKnot
