/-
Velocities of maps to a Lie group translated to the identity from the right.
-/
import Canon.Goldman.RepresentationSpace
import Canon.Lemmas.Goldman.LieGroup.CycleForm
import Canon.Lemmas.Goldman.LieGroup.LieAlgebraLink
import Canon.Lemmas.Goldman.Symplectic.SmoothLocus
import Mathlib.Analysis.RCLike.Basic

/-!
# Velocities and the right logarithmic derivative

The velocity of a curve of representations is the right logarithmic derivative, the adjoint
representation is the adjoint action in the chart and the centre of the Lie algebra is the kernel
of the structure form.

## Main results

* `LieGroup.ChartCalculus.mfderiv_mul_inv_eq_rightLogDeriv`
* `LieGroup.ChartCalculus.rightLogDeriv_comp`, `rightLogDeriv_eq_zero_iff`
* `Goldman.velocity_eq_rightLogDeriv`, `Goldman.mem_centerSubmodule_iff_bracket`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace LieGroup.ChartCalculus

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]

/-- The chain rule for the logarithmic derivative. -/
theorem logDeriv_comp {y : P → G} {f : Q → P} {q : Q}
    (hy : ContMDiffAt 𝓘(𝕜, P) I ∞ y (f q)) (hf : DifferentiableAt 𝕜 f q) :
    logDeriv I (fun r => y (f r)) q = logDeriv I y (f q) ∘L fderiv 𝕜 f q :=
  fderiv_comp q (g := fun p => chart I G ((y (f q))⁻¹ * y p))
    ((contDiffAt_chart_comp_of_eq_one I (contMDiffAt_const.mul hy)
      (inv_mul_cancel _)).differentiableAt (by simp)) hf

/-- The chain rule for the right logarithmic derivative. -/
theorem rightLogDeriv_comp {y : P → G} {f : Q → P} {q : Q}
    (hy : ContMDiffAt 𝓘(𝕜, P) I ∞ y (f q)) (hf : DifferentiableAt 𝕜 f q) :
    rightLogDeriv I (fun r => y (f r)) q = rightLogDeriv I y (f q) ∘L fderiv 𝕜 f q := by
  rw [rightLogDeriv, rightLogDeriv, logDeriv_comp I hy hf, ← ContinuousLinearMap.comp_assoc]

omit [LieGroup I ∞ G] in
/-- The right logarithmic derivative only depends on the map near the point. -/
theorem rightLogDeriv_congr {x y : P → G} {p : P} (h : x =ᶠ[𝓝 p] y) :
    rightLogDeriv I x p = rightLogDeriv I y p := by
  rw [rightLogDeriv, rightLogDeriv, logDeriv, logDeriv, h.eq_of_nhds]
  congr 1
  exact (h.fun_comp fun z => chart I G ((y p)⁻¹ * z)).fderiv_eq

omit [LieGroup I ∞ G] in
/-- A constant map has right logarithmic derivative zero. -/
@[simp] theorem rightLogDeriv_const (k : G) (p : P) : rightLogDeriv I (fun _ : P => k) p = 0 := by
  simp [rightLogDeriv]

variable [I.Boundaryless]

/-- A constant right translation leaves the right logarithmic derivative unchanged. -/
theorem rightLogDeriv_mul_const {x : P → G} {p : P} (hx : ContMDiffAt 𝓘(𝕜, P) I ∞ x p) (k : G) :
    rightLogDeriv I (fun q => x q * k) p = rightLogDeriv I x p := by
  rw [rightLogDeriv_mul I hx contMDiffAt_const, rightLogDeriv_const, ContinuousLinearMap.comp_zero,
    add_zero]

/-- The derivative of a map translated from the right to the identity is its right logarithmic
derivative. -/
theorem mfderiv_mul_inv_eq_rightLogDeriv {x : P → G} {p : P}
    (hx : ContMDiffAt 𝓘(𝕜, P) I ∞ x p) :
    @id (P →L[𝕜] E) (mfderiv 𝓘(𝕜, P) I (fun q => x q * (x p)⁻¹) p) = rightLogDeriv I x p := by
  have hd : ContMDiffAt 𝓘(𝕜, P) I ∞ (fun q => x q * (x p)⁻¹) p := hx.mul contMDiffAt_const
  rw [mfderiv_eq_fderiv_chart I (hd.mdifferentiableAt (by simp)) (mul_inv_cancel _),
    ← rightLogDeriv_mul_const I hx (x p)⁻¹, rightLogDeriv, mul_inv_cancel, chartAd_one,
    ContinuousLinearMap.id_comp,
    logDeriv_of_eq_one I (x := fun q => x q * (x p)⁻¹) (mul_inv_cancel _)]

/-- A map is stationary along a vector exactly when its right logarithmic derivative is zero
there. -/
theorem rightLogDeriv_eq_zero_iff {x : P → G} {p : P} (hx : ContMDiffAt 𝓘(𝕜, P) I ∞ x p) (v : P) :
    rightLogDeriv I x p v = 0 ↔ mfderiv 𝓘(𝕜, P) I x p v = 0 := by
  have hR : ∀ k z : G, MDifferentiableAt I I (fun h => h * k) z := fun k z =>
    (contMDiffAt_id.mul contMDiffAt_const).mdifferentiableAt (n := ∞) (by simp)
  have hxd : MDifferentiableAt 𝓘(𝕜, P) I x p := hx.mdifferentiableAt (by simp)
  have hyd : MDifferentiableAt 𝓘(𝕜, P) I (fun q => x q * (x p)⁻¹) p :=
    (hx.mul contMDiffAt_const).mdifferentiableAt (by simp)
  rw [← mfderiv_mul_inv_eq_rightLogDeriv I hx]
  constructor <;> intro h
  · have hc := mfderiv_comp_apply p (hR (x p) _) hyd v
    rw [show (fun z => z * x p) ∘ (fun q => x q * (x p)⁻¹) = x from
      funext fun q => inv_mul_cancel_right _ _] at hc
    rw [hc]
    exact (congrArg _ h).trans (map_zero _)
  · refine Eq.trans ?_ (map_zero (mfderiv I I (fun z => z * (x p)⁻¹) (x p)))
    rw [← h]
    exact mfderiv_comp_apply p (hR (x p)⁻¹ _) hxd v

end LieGroup.ChartCalculus

namespace Goldman

open LieGroup.ChartCalculus

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(𝕜, E) ∞ G]
  {π : Type*} [Group π]

/-- The adjoint representation is the adjoint action in the chart at the identity. -/
theorem adRepresentation_apply (k : G) (X : GroupLieAlgebra 𝓘(𝕜, E) G) :
    LieGroup.adRepresentation 𝓘(𝕜, E) G k X = chartAd 𝓘(𝕜, E) k X :=
  DFunLike.congr_fun (mfderiv_conj_eq_chartAd 𝓘(𝕜, E) k) X

/-- The centre of the Lie algebra is the kernel of the structure form. -/
theorem mem_centerSubmodule_iff_bracket [CompleteSpace E] (z : GroupLieAlgebra 𝓘(𝕜, E) G) :
    @id E z ∈ centerSubmodule 𝓘(𝕜, E) G ↔ ∀ Y : GroupLieAlgebra 𝓘(𝕜, E) G, ⁅z, Y⁆ = 0 := by
  have key : ∀ Y : GroupLieAlgebra 𝓘(𝕜, E) G,
      @id E (⁅z, Y⁆ : GroupLieAlgebra 𝓘(𝕜, E) G) =
        structureForm 𝓘(𝕜, E) G (@id E Y) (@id E z) := fun Y =>
    (bracket_eq_neg_structureForm 𝓘(𝕜, E) z Y).trans
      (structureForm_swap 𝓘(𝕜, E) G (@id E Y) (@id E z)).symm
  exact (mem_centerSubmodule (z := @id E z) 𝓘(𝕜, E)).trans
    ⟨fun h Y => (key Y).trans (h _), fun h Y => (key Y).symm.trans (h Y)⟩

/-- The velocity of a smooth curve is its right logarithmic derivative. -/
theorem velocity_eq_rightLogDeriv {c : 𝕜 → (π →* G)} (γ : π)
    (hc : ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, E) ∞ (fun t => c t γ) 0) :
    velocity 𝓘(𝕜, E) c γ = rightLogDeriv 𝓘(𝕜, E) (fun t => c t γ) 0 1 :=
  DFunLike.congr_fun (mfderiv_mul_inv_eq_rightLogDeriv 𝓘(𝕜, E) hc) 1

end Goldman
