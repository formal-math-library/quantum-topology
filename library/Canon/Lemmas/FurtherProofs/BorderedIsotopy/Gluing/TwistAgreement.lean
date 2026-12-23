/-
Two twists that agree near two points of the strip.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.TwistedLead

/-!
# Twists that agree near two points

The equation of a twisted curve at a point of the strip only depends on the twist near that point.
So the curves of two twists that agree there up to a translation solve the same equation.

## Main results

* `BorderedFloer.Isotopy.Twist.pull_eq_of_eq`: such twists pull structures back alike.
* `BorderedFloer.Isotopy.Twist.drift_eq_of_agree`: and they drift alike.
-/

open scoped Manifold ContDiff Topology
open Set Filter FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy.Twist

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {T T' : Twist H}
  {z w : ℂ}

/-- Where two twists are the same so are their inverses. -/
theorem inv_eq_of_eq (h : T' w = T z) : T'.inv w = T.inv z := funext fun a => by
  rw [← T.inv_toFun z (T'.inv w a), ← h, T'.toFun_inv]

/-- **Where two twists are the same** so are the structures that they pull back and the derivatives
of the inverses. -/
theorem pull_eq_of_eq (h : T' w = T z) :
    (∀ a, T'.derivInv w a = T.derivInv z a) ∧ ∀ J, T'.pull w J = T.pull z J := by
  have h1 := inv_eq_of_eq h
  have h2 : ∀ {f g : H.Surface → H.Surface} {f' g' : H.Surface → H.Surface}, f = g → f' = g' →
      ∀ a, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f' (f a) : ℂ →L[ℝ] ℂ) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g' (g a) : ℂ →L[ℝ] ℂ) := by
    rintro f _ f' _ rfl rfl a
    rfl
  have h3 : ∀ {f g : H.Surface → H.Surface} {f' g' : H.Surface → H.Surface}, f = g → f' = g' →
      ∀ (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) s a,
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f' (f a) : ℂ →L[ℝ] ℂ).comp
          ((show ℂ →L[ℝ] ℂ from J s (f a)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f a : ℂ →L[ℝ] ℂ)) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g' (g a) : ℂ →L[ℝ] ℂ).comp
          ((show ℂ →L[ℝ] ℂ from J s (g a)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g a : ℂ →L[ℝ] ℂ)) := by
    rintro f _ f' _ rfl rfl J s a
    rfl
  exact ⟨h2 h h1, fun J => funext fun s => funext fun a => h3 h h1 J s a⟩

/-- **Twists that agree near two points** up to a translation drift alike there. -/
theorem drift_eq_of_agree (h : ∀ᶠ y in 𝓝 z, T' (y + (w - z)) = T y) (a : H.Surface) :
    T'.drift w a = T.drift z a := by
  have hs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => T' y a) (z + (w - z)) :=
    (T'.contMDiff_toFun.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) _
  have hadd : HasFDerivAt (fun y : ℂ => y + (w - z)) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).add_const _
  have hev : (fun y => T y a) =ᶠ[𝓝 z] (fun y => T' y a) ∘ fun y => y + (w - z) :=
    h.mono fun y hy => (congrFun hy a).symm
  have key : ∀ y, y = w → ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => T' y a) y v : ℂ) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => T' y a) w v : ℂ) := by
    rintro y rfl v
    rfl
  have hvel : T.velocity z a = T'.velocity w a := by
    refine ContinuousLinearMap.ext fun v => ?_
    show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => T y a) z v : ℂ) = _
    rw [hev.mfderiv_eq, mfderiv_comp z hs hadd.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hadd.fderiv]
    exact key _ (by ring) v
  have h0 : T' w = T z := by simpa using h.self_of_nhds
  rw [drift, drift, hvel, (pull_eq_of_eq h0).1 a]

end BorderedFloer.Isotopy.Twist
