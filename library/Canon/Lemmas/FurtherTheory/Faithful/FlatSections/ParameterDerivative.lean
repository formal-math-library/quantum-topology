/-
The derivative in a parameter of a smooth family of functions on a manifold.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Derivatives in a parameter

A function smooth in a parameter and in a point of a manifold together has derivatives in the
parameter that are again smooth in both, and these commute with the differential on the manifold.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : ℕ} {P : Type*}
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin N)) P] [IsManifold (𝓡 N) ∞ P]
  {F : V × P → ℂ}

/-- The derivative in the parameter is smooth in the parameter and the point together. -/
theorem contMDiffAt_fderiv_fst {q₀ : V × P}
    (hF : ContMDiffAt (𝓘(ℝ, V).prod (𝓡 N)) 𝓘(ℝ, ℂ) ∞ F q₀) (v : V) :
    ContMDiffAt (𝓘(ℝ, V).prod (𝓡 N)) 𝓘(ℝ, ℂ) ∞
      (fun q : V × P => fderiv ℝ (fun z => F (z, q.2)) q.1 v) q₀ := by
  have h := ContMDiffAt.mfderiv (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, ℂ)) (x₀ := q₀)
    (fun (q : V × P) (z : V) => F (z, q.2)) (fun q => q.1)
    (ContMDiffAt.comp (q₀, q₀.1) (g := F) (f := fun x : (V × P) × V => (x.2, x.1.2)) hF
      (contMDiffAt_snd.prodMk (contMDiff_snd.comp contMDiff_fst).contMDiffAt))
    (contMDiff_fst.contMDiffAt (n := ∞)) (m := ∞) (n := ∞) (by simp)
  have h' : ContMDiffAt (𝓘(ℝ, V).prod (𝓡 N)) 𝓘(ℝ, V →L[ℝ] ℂ) ∞
      (fun q : V × P => fderiv ℝ (fun z => F (z, q.2)) q.1) q₀ := by
    refine h.congr_of_eventuallyEq (.of_forall fun q => ?_)
    have e := congrFun (inTangentCoordinates_model_space (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, ℂ))
      (fun q : V × P => q.1) (fun q : V × P => F (q.1, q.2))
      (fun q => fderiv ℝ (fun z => F (z, q.2)) q.1) q₀) q
    exact e.symm.trans (congrArg (fun ϕ : V × P → V →L[ℝ] ℂ => inTangentCoordinates 𝓘(ℝ, V)
      𝓘(ℝ, ℂ) (fun q : V × P => q.1) (fun q : V × P => F (q.1, q.2)) ϕ q₀ q)
      (funext fun q => (mfderiv_eq_fderiv (f := fun z => F (z, q.2)) (x := q.1)).symm))
  exact ContMDiffAt.clm_apply h' contMDiffAt_const

/-- The derivative in the parameter of a smooth family is smooth. -/
theorem contMDiff_fderiv_param (hF : ContMDiff (𝓘(ℝ, V).prod (𝓡 N)) 𝓘(ℝ, ℂ) ∞ F) (v : V) :
    ContMDiff (𝓘(ℝ, V).prod (𝓡 N)) 𝓘(ℝ, ℂ) ∞
      fun q : V × P => fderiv ℝ (fun z => F (z, q.2)) q.1 v :=
  fun q => contMDiffAt_fderiv_fst (hF q) v

/-- The derivative in a real parameter commutes with the differential on the manifold. -/
theorem hasDerivAt_mfderiv_param {F : ℝ × P → ℂ} {t : ℝ} {p : P}
    (hF : ContMDiffAt (𝓘(ℝ).prod (𝓡 N)) 𝓘(ℝ, ℂ) ∞ F (t, p)) (w : EuclideanSpace ℝ (Fin N)) :
    HasDerivAt (fun τ => (id (mfderiv (𝓡 N) 𝓘(ℝ, ℂ) (fun q => F (τ, q)) p w) : ℂ))
      (id (mfderiv (𝓡 N) 𝓘(ℝ, ℂ) (fun q => deriv (fun τ => F (τ, q)) t) p w)) t := by
  set φ := extChartAt (𝓡 N) p with hφ
  set x₀ := φ p with hx₀
  have hφp : φ.symm x₀ = p := extChartAt_to_inv p
  -- differentials in the chart
  have hm : ∀ {f : P → ℂ} {D : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ},
      HasFDerivAt (fun x => f (φ.symm x)) D x₀ →
        (id (mfderiv (𝓡 N) 𝓘(ℝ, ℂ) f p w) : ℂ) = D w := fun {f D} hD => by
    have h : HasMFDerivAt (𝓡 N) 𝓘(ℝ, ℂ) f p D := by
      refine ⟨(ContinuousAt.comp (f := φ) hD.continuousAt (continuousAt_extChartAt p)).congr ?_,
        hD.hasFDerivWithinAt⟩
      filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 N) p] with q hq
      exact congrArg f (φ.left_inv hq)
    exact congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ => L w) h.mfderiv
  let G : ℝ × EuclideanSpace ℝ (Fin N) → ℂ := fun z => F (z.1, φ.symm z.2)
  have hG : ContDiffAt ℝ 2 G (t, x₀) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) (𝓘(ℝ).prod (𝓡 N)) ∞
        (fun z : ℝ × EuclideanSpace ℝ (Fin N) => (z.1, φ.symm z.2)) (t, x₀) :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk (ContMDiffAt.comp (t, x₀)
        ((contMDiffOn_extChartAt_symm p).contMDiffAt
          ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)))
        contDiff_snd.contMDiff.contMDiffAt)
    exact (ContMDiffAt.comp (t, x₀) (by rw [hφp]; exact hF) h1).contDiffAt.of_le
      (WithTop.coe_le_coe.2 le_top)
  have hfd : ∀ᶠ z in 𝓝 (t, x₀), HasFDerivAt G (fderiv ℝ G z) z :=
    (hG.eventually (by simp)).mono fun z hz => (hz.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (t, x₀)) (t, x₀) :=
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hl : (fun τ => (id (mfderiv (𝓡 N) 𝓘(ℝ, ℂ) (fun q => F (τ, q)) p w) : ℂ)) =ᶠ[𝓝 t]
      fun τ => fderiv ℝ G (τ, x₀) (0, w) := by
    filter_upwards [(Continuous.prodMk_left x₀).continuousAt.eventually hfd] with τ hτ
    exact (hm (HasFDerivAt.comp (f := fun x => (τ, x)) x₀ hτ
      ((hasFDerivAt_const τ x₀).prodMk (hasFDerivAt_id x₀)))).trans rfl
  have he : (fun x => deriv (fun τ => F (τ, φ.symm x)) t) =ᶠ[𝓝 x₀]
      fun x => fderiv ℝ G (t, x) (1, 0) := by
    filter_upwards [(Continuous.prodMk_right t).continuousAt.eventually hfd] with x hx
    exact (HasFDerivAt.comp_hasDerivAt (f := fun τ => (τ, x)) t hx
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
  have hr : (id (mfderiv (𝓡 N) 𝓘(ℝ, ℂ) (fun q => deriv (fun τ => F (τ, q)) t) p w) : ℂ) =
      fderiv ℝ (fderiv ℝ G) (t, x₀) (0, w) (1, 0) :=
    (hm (((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N)))).hasFDerivAt.comp
      x₀ (HasFDerivAt.comp (f := fun x => (t, x)) x₀ h2
        ((hasFDerivAt_const t x₀).prodMk (hasFDerivAt_id x₀)))).congr_of_eventuallyEq he)).trans rfl
  rw [hr, (hG.isSymmSndFDerivAt (by simp)).eq (0, w) (1, 0)]
  exact ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), w)).hasFDerivAt.comp_hasDerivAt t
    (HasFDerivAt.comp_hasDerivAt (f := fun τ => (τ, x₀)) t h2
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x₀)))).congr_of_eventuallyEq hl

end FurtherTheory.Faithful

end
