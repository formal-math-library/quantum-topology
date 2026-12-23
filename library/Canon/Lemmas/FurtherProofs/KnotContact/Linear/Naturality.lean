/-
Linearised equations of the images of a holomorphic map under a diffeomorphism.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ZeroTerm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Naturality of linearised equations

A diffeomorphism that carries an almost complex structure and its frame to others carries the
linearised equation of a holomorphic map to that of its image.

## Main results

* `KnotContact.FramedTarget.termOn_comp`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.FramedTarget

variable {T T' : FramedTarget} {L : Phase → Phase}

/-- The terms of order zero at a point where the derivative is complex linear. -/
theorem zeroTerm_comp (hT : T.IsComplex) (hT' : T'.IsComplex) {y : Phase} (hy : y.2 ≠ 0)
    (hy' : (L y).2 ≠ 0) (hL : ContDiffAt ℝ ∞ L y)
    (hJ : ∀ᶠ x in 𝓝 y, (T'.acs (L x)).comp (fderiv ℝ L x) = (fderiv ℝ L x).comp (T.acs x))
    (hF : ∀ᶠ x in 𝓝 y, T'.frame (L x) = (fderiv ℝ L x).comp (T.frame x)) {A : ℂ →L[ℝ] Phase}
    (hA : A 1 + T.acs y (A Complex.I) = 0) :
    T'.zeroTerm (L y) ((fderiv ℝ L y).comp A) (fderiv ℝ L y (A Complex.I)) =
      T.zeroTerm y A (A Complex.I) := by
  have h1 : HasFDerivAt L (fderiv ℝ L y) y := (hL.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) y) y :=
    ((hL.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hs : ∀ v w, fderiv ℝ (fderiv ℝ L) y v w = fderiv ℝ (fderiv ℝ L) y w v := fun v w =>
    (hL.isSymmSndFDerivAt (by simp; norm_cast)) v w
  have h3 : ∀ v ζ, fderiv ℝ T'.frame (L y) (fderiv ℝ L y v) ζ =
      fderiv ℝ L y (fderiv ℝ T.frame y v ζ) + fderiv ℝ (fderiv ℝ L) y v (T.frame y ζ) :=
    fun v ζ => by
      have h := (((hT'.contDiffAt_frame hy').differentiableAt (by simp)).hasFDerivAt.comp y
        h1).unique ((h2.clm_comp ((hT.contDiffAt_frame hy).differentiableAt
          (by simp)).hasFDerivAt).congr_of_eventuallyEq hF)
      exact DFunLike.congr_fun (DFunLike.congr_fun h v) ζ
  have h4 : ∀ v w, fderiv ℝ T'.acs (L y) (fderiv ℝ L y v) (fderiv ℝ L y w) =
      fderiv ℝ L y (fderiv ℝ T.acs y v w) + fderiv ℝ (fderiv ℝ L) y v (T.acs y w) -
        T'.acs (L y) (fderiv ℝ (fderiv ℝ L) y v w) := fun v w => by
    have h := ((((hT'.contDiffAt_acs hy').differentiableAt (by simp)).hasFDerivAt.comp y
      h1).clm_comp h2).unique ((h2.clm_comp ((hT.contDiffAt_acs hy).differentiableAt
        (by simp)).hasFDerivAt).congr_of_eventuallyEq hJ)
    have h' := DFunLike.congr_fun (DFunLike.congr_fun h v) w
    refine eq_sub_of_add_eq' ?_
    exact h'
  refine ContinuousLinearMap.ext fun ζ => (hT'.isInvertible hy').inverse_apply_eq.2 ?_
  have h5 : T.frame y (T.zeroTerm y A (A Complex.I) ζ) = fderiv ℝ T.frame y (A 1) ζ +
      T.acs y (fderiv ℝ T.frame y (A Complex.I) ζ) +
        fderiv ℝ T.acs y (T.frame y ζ) (A Complex.I) := (hT.isInvertible hy).self_apply_inverse _
  have h6 : T'.frame (L y) (T.zeroTerm y A (A Complex.I) ζ) =
      fderiv ℝ L y (T.frame y (T.zeroTerm y A (A Complex.I) ζ)) :=
    DFunLike.congr_fun hF.self_of_nhds _
  have h7 : ∀ v, T'.acs (L y) (fderiv ℝ L y v) = fderiv ℝ L y (T.acs y v) := fun v =>
    DFunLike.congr_fun hJ.self_of_nhds v
  have h8 : T'.frame (L y) ζ = fderiv ℝ L y (T.frame y ζ) := DFunLike.congr_fun hF.self_of_nhds ζ
  have h9 : fderiv ℝ (fderiv ℝ L) y (A 1) (T.frame y ζ) +
      fderiv ℝ (fderiv ℝ L) y (T.frame y ζ) (T.acs y (A Complex.I)) = 0 := by
    rw [hs, ← map_add, hA, map_zero]
  rw [h6, h5]
  change fderiv ℝ T'.frame (L y) (fderiv ℝ L y (A 1)) ζ + T'.acs (L y)
    (fderiv ℝ T'.frame (L y) (fderiv ℝ L y (A Complex.I)) ζ) +
      fderiv ℝ T'.acs (L y) (T'.frame (L y) ζ) (fderiv ℝ L y (A Complex.I)) = _
  rw [h3, h3, h8, h4, map_add (T'.acs (L y)), h7, hs (A Complex.I), map_add, map_add, ← sub_eq_zero,
    ← h9]
  abel

/-- **Naturality.**  The linearised equation of the image of a holomorphic map. -/
theorem termOn_comp (hT : T.IsComplex) (hT' : T'.IsComplex) {S : Set ℂ} {u : ℂ → Phase} {z : ℂ}
    (hS : UniqueDiffWithinAt ℝ S z) (hu : DifferentiableWithinAt ℝ u S z) (h0 : (u z).2 ≠ 0)
    (h0' : (L (u z)).2 ≠ 0) (hL : ContDiffAt ℝ ∞ L (u z))
    (hJ : ∀ᶠ x in 𝓝 (u z), (T'.acs (L x)).comp (fderiv ℝ L x) = (fderiv ℝ L x).comp (T.acs x))
    (hF : ∀ᶠ x in 𝓝 (u z), T'.frame (L x) = (fderiv ℝ L x).comp (T.frame x))
    (hz : fderivWithin ℝ u S z 1 + T.acs (u z) (fderivWithin ℝ u S z Complex.I) = 0) :
    T'.termOn S (fun w => L (u w)) z = T.termOn S u z := by
  have h1 : HasFDerivWithinAt (fun w => L (u w)) ((fderiv ℝ L (u z)).comp (fderivWithin ℝ u S z))
      S z := (hL.differentiableAt (by simp)).hasFDerivAt.comp_hasFDerivWithinAt z
        hu.hasFDerivWithinAt
  rw [hT.termOn_eq hS hu h0, hT'.termOn_eq hS h1.differentiableWithinAt h0', h1.fderivWithin hS,
    ← zeroTerm_comp hT hT' h0 h0' hL hJ hF hz]
  rfl

end KnotContact.FramedTarget

end
