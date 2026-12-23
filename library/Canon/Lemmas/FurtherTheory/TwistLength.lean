/-
The twist along a curve of a pants decomposition as a length.
-/
import Canon.Lemmas.FurtherTheory.TwistMovement
import Canon.Lemmas.FurtherNotions.ClosedTwist

/-!
# The twist as a length

Every curve of a pants decomposition has halves with exactly one twist.  It is the difference of
the distances through which the feet of the halves move along the closed geodesic when the curves
are straightened.

## Main statements

* `Teichmuller.exists_existsUnique_isTwistFunction`: existence and uniqueness.
* `Teichmuller.IsTwistFunction.eq_sub_movement`: the distances.
-/

open UpperHalfPlane unitInterval
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S Sbar κ : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {c : κ → C(Circle, S)} {i : κ}

/-- **Every curve of every pants decomposition has halves with exactly one twist.** -/
theorem exists_existsUnique_isTwistFunction {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n)
    (hc : IsPantsSystem c) (i : κ) : ∃ aR aL, ∃! τ, IsTwistFunction ι c i aR aL τ := by
  obtain ⟨aR, aL, θ, h⟩ := FurtherNotions.ClosedTwist.exists_isTwistAngle hS hc i
  refine ⟨aR, aL, _, ⟨θ, h, rfl⟩, ?_⟩
  rintro _ ⟨θ', h', rfl⟩
  rw [FurtherTheory.IsTwistAngle.unique h h']

/-- **The twist as a length** is the difference of the distances through which the feet of the
halves move along the closed geodesic.  The curves of the pants decomposition move to closed
geodesics `γ k`, and with them the halves `α true`, `α false` of a curve across `c i`, until they
are perpendicular to the geodesics, as in
`Teichmuller.FurtherTheory.IsTwistAngle.eq_sub_movement`. -/
theorem IsTwistFunction.eq_sub_movement {p : ℍ → S} {a : Bool → C(Circle, S)}
    {τ : FiniteAreaSpace S → ℝ} (h : IsTwistFunction ι c i (a true) (a false) τ)
    (hp : IsFiniteAreaUniformization p)
    {γ : κ → C(Circle, S)} (G : ∀ k, (c k).Homotopy (γ k)) {α β : Bool → C(I, S)}
    (F : ∀ e, (α e).Homotopy (β e)) {j : Bool → κ} {r s : Bool → C(I, ℝ)} (hr : ∀ e, r e 0 = 0)
    (hF : ∀ e t, F e (t, 0) = G i (t, Circle.exp (r e t)) ∧
      F e (t, 1) = G (j e) (t, Circle.exp (s e t)))
    {b : Bool → C(Circle, S)} (A : ∀ e, (a e).Homotopy (b e)) (hA : ∀ e t, A e (t, 1) = α e t)
    (hb : ∀ e, ∃ ε : ℤˣ, ∀ x : ℝ, b e (Circle.exp x) = c (j e) (Circle.exp (s e 0 + (ε : ℤ) * x)))
    {g : SL(2, ℝ)} {l : ℝ} (hl : 0 < l)
    (hg : ∀ x : ℝ, γ i (Circle.exp x) = p (g • radialPoint ⟨Real.exp (l * x), Real.exp_pos _⟩ 0))
    (hβ : ∀ e, ∃ (k : SL(2, ℝ)) (m d : ℝ), m ≠ 0 ∧ d ≠ 0 ∧
      (∀ x : I, β e x = p (g • radialPoint ⟨Real.exp (l * r e 1), Real.exp_pos _⟩ (d * x))) ∧
      (∀ x, g • radialPoint ⟨Real.exp (l * r e 1), Real.exp_pos _⟩ (d + x) =
        k • radialPoint ⟨1, one_pos⟩ x) ∧
      ∀ x : ℝ, γ (j e) (Circle.exp (s e 1 + x)) =
        p (k • radialPoint ⟨Real.exp (m * x), Real.exp_pos _⟩ 0)) :
    τ (FiniteAreaSpace.mk p hp) = l * r false 1 - l * r true 1 := by
  obtain ⟨θ, h, rfl⟩ := h
  have : T2Space S := h.2.1.choose_spec.choose_spec.isOfType.t2Space
  rw [twistLength, FurtherTheory.IsTwistAngle.eq_sub_movement h hp G F hr hF A hA hb hl hg hβ,
    Checks.GeodesicLength.lengthFunction_eq hp ⟨(G i).symm⟩ (FurtherTheory.isometry_axis g)
      (a := l * (2 * Real.pi)) (by positivity) fun x => by
        rw [hg]
        ring_nf]
  field_simp

end Teichmuller
