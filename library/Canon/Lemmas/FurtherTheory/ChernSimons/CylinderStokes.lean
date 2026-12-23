/-
Stokes' formula for a closed form on a cylinder integrated along the line.
-/
import Canon.Lemmas.Geometry.Manifold.ChainStokesTop
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.TimeIntegral

/-!
# Integration of a closed form along a cylinder

For a closed form `W` of degree `n + 1` on `ℝ × N` the form `η` of degree `n` on `N` that is its
integral along `[0, 1]` satisfies `∫_{∂B} η = ∫_B W_1 - ∫_B W_0` for every chain `B`, in every
degree and on manifolds of any dimension.

## Main results

* `FurtherTheory.chainIntegral_chainBoundary_of_closed`: the formula.
-/

open Manifold Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N] {n : ℕ}

/-- The boundary of a chain under the integral along `[0, 1]` of a closed form on `ℝ × N`. -/
theorem chainIntegral_chainBoundary_of_closed
    {W : (z : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod J) z [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hW : IsSmoothForm (𝓘(ℝ, ℝ).prod J) W) (hd : extDeriv (𝓘(ℝ, ℝ).prod J) W = 0)
    {η : (x : N) → TangentSpace J x [⋀^Fin n]→L[ℝ] ℝ}
    (hη : ∀ (x : N) (v : Fin n → E), (show E [⋀^Fin n]→L[ℝ] ℝ from η x) v =
      ∫ t in (0 : ℝ)..1, (show (ℝ × E) [⋀^Fin (n + 1)]→L[ℝ] ℝ from W (t, x))
        (Matrix.vecCons ((1, 0) : ℝ × E) fun i => (0, v i)))
    (B : SmoothSimplex J N (n + 1) →₀ ℤ) :
    chainIntegral J η (chainBoundary n B) =
      chainIntegral J (pullback J (𝓘(ℝ, ℝ).prod J) (fun x : N => ((1 : ℝ), x)) W) B -
        chainIntegral J (pullback J (𝓘(ℝ, ℝ).prod J) (fun x : N => ((0 : ℝ), x)) W) B := by
  induction B using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]; ring
  | single σ a =>
    rw [← Finsupp.smul_single_one σ a]
    simp only [map_smul, ← smul_sub]
    refine congrArg (a • ·) ?_
    obtain ⟨f, hf, rfl⟩ := σ.exists_eq_map_standard
    let K := 𝓘(ℝ, Fin (n + 1) → ℝ)
    let g : (Fin (n + 1) → ℝ) × ℝ → ℝ × N := fun p => (p.2, f p.1)
    have hg : ContMDiff (K.prod 𝓘(ℝ)) (𝓘(ℝ, ℝ).prod J) ∞ g :=
      contMDiff_snd.prodMk (hf.comp contMDiff_fst)
    have hgt : ∀ (y : Fin (n + 1) → ℝ) (t : ℝ) (w : (Fin (n + 1) → ℝ) × ℝ),
        (mfderiv (K.prod 𝓘(ℝ)) (𝓘(ℝ, ℝ).prod J) g (y, t) w : ℝ × E) =
          (w.2, mfderiv K J f y w.1) := fun y t w =>
      congrArg (fun L : (Fin (n + 1) → ℝ) × ℝ →L[ℝ] ℝ × E => L w)
        ((hasMFDerivAt_snd (I := K) (I' := 𝓘(ℝ)) (y, t)).prodMk
          ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp (y, t)
            (hasMFDerivAt_fst (y, t)))).mfderiv
    let V := pullback (K.prod 𝓘(ℝ)) (𝓘(ℝ, ℝ).prod J) g W
    have hV : IsSmoothForm (K.prod 𝓘(ℝ)) V := hW.pullback hg
    have hVd : extDeriv (K.prod 𝓘(ℝ)) V = 0 := by
      rw [extDeriv_pullback hW hg, hd]
      exact pullback_zero _
    have hslice : ∀ b : ℝ, pullback K (K.prod 𝓘(ℝ)) (fun y => (y, b)) V =
        pullback K J f (pullback J (𝓘(ℝ, ℝ).prod J) (fun x : N => (b, x)) W) := fun b => by
      rw [← pullback_comp (hg.mdifferentiable (by simp))
          ((contMDiff_slice b).mdifferentiable (by simp)),
        ← pullback_comp ((contMDiff_const.prodMk contMDiff_id : ContMDiff J (𝓘(ℝ, ℝ).prod J) ∞
          fun x : N => (b, x)).mdifferentiable (by simp)) (hf.mdifferentiable (by simp))]
      rfl
    have hfη : pullback K J f η = timeIntegral V 0 1 := by
      funext y
      refine ContinuousAlternatingMap.ext fun v => ?_
      refine (hη (f y) _).trans (Eq.trans ?_
        (timeIntegral_apply (E := Fin (n + 1) → ℝ) (hV.isSmoothFormOn (univ ×ˢ univ)) (mem_univ y)
          v).symm)
      refine intervalIntegral.integral_congr fun t _ => ?_
      refine congrArg (show (ℝ × E) [⋀^Fin (n + 1)]→L[ℝ] ℝ from W (t, f y)) (funext fun i => ?_)
      refine Eq.trans ?_ (hgt y t _).symm
      refine Fin.cases ?_ (fun j => rfl) i
      exact Prod.ext rfl (map_zero (mfderiv K J f y)).symm
    rw [← pushChain_single hf, chainBoundary_pushChain, chainIntegral_pushChain,
      chainIntegral_pushChain, chainIntegral_pushChain, hfη]
    have hs : IsSmoothForm K (timeIntegral V 0 1) :=
      isSmoothForm_of_forall_contDiffWithinAt fun y =>
        (hV.isSmoothFormOn (univ ×ˢ univ)).timeIntegral isOpen_univ 0 1 y (mem_univ y)
    have hc : ∀ b : ℝ, IsSmoothForm K
        (pullback K J f (pullback J (𝓘(ℝ, ℝ).prod J) (fun x : N => (b, x)) W)) := fun b =>
      (hW.pullback (contMDiff_const.prodMk contMDiff_id)).pullback hf
    have he : extDeriv K (timeIntegral V 0 1) =
        pullback K J f (pullback J (𝓘(ℝ, ℝ).prod J) (fun x : N => ((1 : ℝ), x)) W) +
          -pullback K J f (pullback J (𝓘(ℝ, ℝ).prod J) (fun x : N => ((0 : ℝ), x)) W) := by
      funext y
      rw [extDeriv_timeIntegral isOpen_univ (hV.isSmoothFormOn (univ ×ˢ univ))
        (fun p _ => congrFun hVd p) (mem_univ y), hslice, hslice]
      exact sub_eq_add_neg _ _
    rw [← chainIntegral_extDeriv hs, he, chainIntegral_add (hc 1) (hc 0).neg, chainIntegral_neg]
    rfl

end FurtherTheory

end
