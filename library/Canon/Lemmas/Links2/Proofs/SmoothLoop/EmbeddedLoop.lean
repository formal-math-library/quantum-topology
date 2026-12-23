import Canon.Bridge.Proofs.Kirby.FlatArcs
import Canon.Bridge.Proofs.Knot.Link
import Canon.Lemmas.Surface.SmoothLoop

/-!
# Embedded loops of period one in space

The proofs of the Kirby calculus use embedded loops in space, smooth curves `γ : ℝ → ℝ³` of period
one.  They are the parametrisations of the official loops of `ℝ³`: a subset of space is a loop
(`Surface.IsSmoothLoop`) exactly when it is the image of an embedded loop, and a curve is an
embedded loop exactly when it is `t ↦ c (exp (2π i t))` for a smooth embedding `c` of the circle.
In the language of links they are the parametrised knots (`Knot.Link` with one component), run
through in time one instead of `2π`.

## Main results

* `Published2.Links.SmoothLoop.isSmoothLoop_iff`
* `Published2.Links.SmoothLoop.isEmbeddedLoop_iff_circle`
* `Published2.Links.SmoothLoop.isEmbeddedLoop_iff_knot`
-/

open Set Function Real
open scoped Manifold ContDiff

namespace Published2.Links.SmoothLoop

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **Embedded loops are parametrised knots.** A curve in space is an embedded loop of period one
exactly when it is a parametrised knot, run through in time one instead of `2π`. -/
theorem isEmbeddedLoop_iff_knot :
    Kirby.IsEmbeddedLoop γ ↔
      ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, ∀ t, γ t = K 0 (2 * π * t) := by
  constructor
  · intro h
    refine ⟨Knot.Link.ofPeriodOne h.toLink (Equiv.refl (Fin 1)), fun t => ?_⟩
    change γ t = γ ((2 * π)⁻¹ * (2 * π * t))
    rw [inv_mul_cancel_left₀ (by positivity)]
  · rintro ⟨K, hK⟩
    obtain rfl : γ = K.toPeriodOne.curve (0 : Fin 1) := funext hK
    exact ⟨K.toPeriodOne.smooth _, K.toPeriodOne.periodic _, K.toPeriodOne.deriv_ne_zero _,
      fun s t h => (K.toPeriodOne.eq_imp _ _ s t h).2⟩

/-- **Embedded loops are the smooth embeddings of the circle.** A curve in space is an embedded loop
of period one exactly when it is `t ↦ c (exp (2π i t))` for an injective smooth immersion `c` of the
circle. -/
theorem isEmbeddedLoop_iff_circle :
    Kirby.IsEmbeddedLoop γ ↔
      ∃ c : Circle → EuclideanSpace ℝ (Fin 3), ContMDiff (𝓡 1) (𝓡 3) ∞ c ∧ Injective c ∧
        (∀ z, Injective (mfderiv (𝓡 1) (𝓡 3) c z)) ∧ ∀ t, γ t = c (Circle.exp (2 * π * t)) := by
  rw [isEmbeddedLoop_iff_knot]
  constructor
  · rintro ⟨K, hK⟩
    obtain ⟨c, hc, hd, -, hexp⟩ := Surface.CircleImmersion.exists_of_periodic (K.contMDiff 0)
      (K.periodic 0) (K.mfderiv_ne_zero 0)
    refine ⟨c, hc, fun z w hzw => ?_, hd, fun t => (hK t).trans (hexp _).symm⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    rw [hexp, hexp] at hzw
    obtain ⟨-, k, hk⟩ := K.injective hzw
    exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
  · rintro ⟨c, hc, hinj, hd, hγ⟩
    refine ⟨{ toFun := fun _ => c ∘ Circle.exp
              contMDiff' := fun _ => hc.comp contMDiff_circleExp
              periodic' := fun _ => Circle.periodic_exp.comp c
              mfderiv_ne_zero' := fun _ t => Manifold.mfderiv_comp_circleExp_ne_zero
                (hc.mdifferentiableAt (by simp)) (hd _)
              injective' := fun i j s t hst => ⟨Subsingleton.elim i j, ?_⟩ }, hγ⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj hst)
    exact ⟨m, by linarith⟩

/-- **The images of the embedded loops are the official loops of space.** A subset of `ℝ³` is a
smooth simple closed curve exactly when it is the image of an embedded loop of period one. -/
theorem isSmoothLoop_iff {C : Set (EuclideanSpace ℝ (Fin 3))} :
    Surface.IsSmoothLoop (𝓡 3) C ↔ ∃ γ, Kirby.IsEmbeddedLoop γ ∧ range γ = C := by
  have hsurj : Surjective fun t : ℝ => Circle.exp (2 * π * t) := fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨(2 * π)⁻¹ * t, congrArg Circle.exp (mul_inv_cancel_left₀ (by positivity) t)⟩
  constructor
  · rintro ⟨c, hc, hinj, hd, rfl⟩
    exact ⟨_, isEmbeddedLoop_iff_circle.2 ⟨c, hc, hinj, hd, fun _ => rfl⟩, hsurj.range_comp c⟩
  · rintro ⟨γ, h, rfl⟩
    obtain ⟨c, hc, hinj, hd, hγ⟩ := isEmbeddedLoop_iff_circle.1 h
    refine ⟨c, hc, hinj, hd, ?_⟩
    rw [← hsurj.range_comp c]
    exact congrArg range (funext hγ).symm

end Published2.Links.SmoothLoop
