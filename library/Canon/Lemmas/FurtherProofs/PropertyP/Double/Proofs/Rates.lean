/-
The rates of functions along the field of a double.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Data
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Basic

/-!
# Rates on a double

The field of a double turns its map to the circle exactly as the field of the manifold turns the map
to the circle there, and changes a function of the manifold at the old rate times the height.

## Main results

* `FurtherProofs.PropertyP.IsFold.turnRate_field`
* `FurtherProofs.PropertyP.IsFold.rateAlong_field`
-/

noncomputable section

open Set Filter Topology Complex Canon.Sutured
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP.IsFold

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {E : N → ℂ} {r : ℝ} (H : IsFold 3 E r)
  {X : N → EuclideanSpace ℝ (Fin 3)}
  (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
include H

/-- The rate of a function of the manifold along the field of the double. -/
theorem rateAlong_field {g : N → ℝ} {p : H.Double}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (H.proj p)) :
    rateAlong (N := H.Double) (H.field hX) (fun q => g (H.proj q)) p =
      H.height p * rateAlong X g (H.proj p) := by
  have h1 := mfderiv_comp p hg
    (H.regularZero.contMDiff_proj.mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ p)
  let G : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (H.proj p)
  exact ((DFunLike.congr_fun h1 (H.field hX p)).trans
    (congrArg G (H.mfderiv_proj_field hX p))).trans (G.map_smul _ _)

omit [IsManifold (𝓡 3) ∞ N] in
/-- The rate of the angle from `-1` is the turn rate. -/
theorem rateAlong_arg {x : N} (hx : |arg (-E x)| ≤ r) :
    rateAlong X (fun y => arg (-E y)) x = turnRate X E x := by
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) E x := H.contMDiff.mdifferentiableAt (by simp)
  have h1 := hasMFDerivAt_arg_neg hd.hasMFDerivAt (H.norm_eq_one x) (H.ne_one hx)
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x
  have hre : rateAlong X (fun y => (E y).re) x = (L (X x)).re :=
    DFunLike.congr_fun (reCLM.hasMFDerivAt.comp x hd.hasMFDerivAt).mfderiv (X x)
  have him : rateAlong X (fun y => (E y).im) x = (L (X x)).im :=
    DFunLike.congr_fun (imCLM.hasMFDerivAt.comp x hd.hasMFDerivAt).mfderiv (X x)
  rw [turnRate, hre, him, rateAlong, h1.mfderiv]
  show (conj (E x) * L (X x)).im = _
  rw [mul_im, conj_re, conj_im]
  ring

/-- **The turn rate on the double** is that on the manifold. -/
theorem turnRate_field (p : H.Double) :
    turnRate (N := H.Double) (H.field hX) H.angle p = turnRate X E (H.proj p) := by
  have hr := H.mem_Ioo.1.ne'
  have hx := H.abs_arg_le p
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) E (H.proj p) :=
    H.contMDiff.mdifferentiableAt (by simp)
  have h1 := H.rateAlong_field hX (hasMFDerivAt_arg_neg hd.hasMFDerivAt (H.norm_eq_one _)
    (H.ne_one hx)).mdifferentiableAt
  have h2 : rateAlong (N := H.Double) (H.field hX) H.height p =
      -(arg (-E (H.proj p)) * turnRate X E (H.proj p)) := by
    rw [← H.rateAlong_arg hx]
    exact H.mvfderiv_height_field hX p
  rw [H.rateAlong_arg hx] at h1
  have hdiv : ∀ {g : H.Double → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g p →
      rateAlong (N := H.Double) (H.field hX) (fun q => g q / r) p =
        rateAlong (N := H.Double) (H.field hX) g p / r := fun {g} hg => by
    have h3 := ((hasDerivAt_id (g p)).div_const r).hasFDerivAt.hasMFDerivAt.comp p hg.hasMFDerivAt
    refine (DFunLike.congr_fun h3.mfderiv (H.field hX p)).trans ?_
    exact (mul_one_div (rateAlong (N := H.Double) (H.field hX) g p) r)
  have h3 : rateAlong (N := H.Double) (H.field hX) (fun q => (H.angle q).re) p = _ :=
    hdiv (H.regularZero.contMDiff_height.mdifferentiableAt (by simp))
  have h4 : rateAlong (N := H.Double) (H.field hX) (fun q => (H.angle q).im) p = _ :=
    hdiv (H.contMDiff_arg.mdifferentiableAt (by simp))
  rw [h2] at h3
  rw [h1] at h4
  refine (congrArg₂ (fun a b => (H.angle p).re * a - (H.angle p).im * b) h4 h3).trans ?_
  have h5 := H.height_sq p
  simp only [angle]
  field_simp
  linear_combination turnRate X E (H.proj p) * h5

end FurtherProofs.PropertyP.IsFold
