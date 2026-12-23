import Canon.Lemmas.Links2.Proofs.SurfaceKnot.Colouring

/-!
# Triple points and the state sum of a surface in four-space

`SurfaceKnot.Family.tripleSign` and `SurfaceKnot.Family.stateSum` are the sign of a triple point
and the state sum of the member of a family in the proof of the invariance;
`SurfaceKnot.TriplePoint.sign` and `SurfaceKnot.stateSum` are the official ones. They agree at
every time at which the projection is generic, the signs without this condition.
-/

noncomputable section

open Set Quandles
open scoped Manifold ContDiff

namespace Published2.Links.SurfaceKnot

open _root_.SurfaceKnot (Atlas Family E2 E3 E4)

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A : Atlas M}
  (e : Family A) {t R : ℝ}

/-- **The signs of a triple point agree**, for every family of surfaces, every time and every
official triple point of the member: the three points over it, ordered by height, have in the
family the sign of the triple point. -/
theorem tripleSign_eq_sign (τ : (member e t).TriplePoint) :
    e.tripleSign t ![τ.bottom, τ.middle, τ.top] = τ.sign := by
  have h : (member e t).normal = fun a : Surface A => e.normal t a := funext (normal_member e t)
  rw [_root_.SurfaceKnot.TriplePoint.sign, h]
  rfl

variable (hgen : (member e t).HasGenericProjection)

/-- At a time at which the projection is generic the triple points of the family are the official
triple points of the member. -/
def triplesEquiv : (member e t).TriplePoint ≃ e.triples t :=
  (member e t).triplePointEquiv (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) (s := 0) contDiff_snd
    hgen

/-- The correspondence of the triple points lists the three points by height. -/
theorem coe_triplesEquiv (τ : (member e t).TriplePoint) :
    (triplesEquiv e hgen τ : Fin 3 → M) = ![τ.bottom, τ.middle, τ.top] := rfl

include hgen in
/-- **The state sums agree.** For every family of surfaces, every time at which the projection is
generic and every bound `R` of the heights, the state sum over the colourings of the legs is the
official state sum of the diagram of the member. -/
theorem stateSum_eq (hR : ∀ a, e.level t a ≤ R) {X : Type*} [Quandle X] [Nonempty X]
    {G : Type*} [CommGroup G] (θ : X → X → X → G) :
    e.stateSum θ t R = (member e t).stateSum θ := by
  refine (Family.stateSum_congr (e := e) (e' := rest e t) (t' := 0) rfl θ).trans ?_
  refine ((isReparam_rest e t).stateSum_eq θ (restAmbient e t)
    ((member e t).movingAmbient contDiff_snd) (isRegularAt_rest e hgen) (finite_branch_rest e hgen)
    hR).trans ?_
  exact (member e t).stateSum_movingFamily (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) (s := 0)
    contDiff_snd θ hgen hR

end Published2.Links.SurfaceKnot
