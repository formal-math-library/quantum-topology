import Canon.Knot.SelfLinking
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Knot.CircleMap
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Topology.FramedKnotLinking

/-!
# Self-linking numbers

For a knot `K`, a map of the unit circle into space, with a smooth field `f` along it that is
nowhere tangent to it, the limit `ParametrizedKnot.limPushLinking` of the linking integrals of `K`
with its push-offs along `f` is `4π` times the official self-linking number of the framed knot.

## Main results

* `Published2.Links.SelfLinking.isSelfLinkingNumber_iff`
-/

open Real
open scoped ContDiff Manifold

namespace Published2.Links.SelfLinking

variable {K : ParametrizedKnot} {f : Circle → EuclideanSpace ℝ (Fin 3)}

/-- A knot with a smooth field that is nowhere tangent to it, as an official framed knot: the
curve `t ↦ K (e^{it})` with the field `t ↦ f (e^{it})`. -/
noncomputable def framedKnot (hf : ContDiff ℝ ∞ fun t => f (Circle.exp t))
    (hn : ∀ t c : ℝ, f (Circle.exp t) ≠ c • deriv (fun s => K (Circle.exp s)) t) :
    Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  .withFraming K.toLink (fun _ t => f (Circle.exp t)) (fun _ => hf)
    (fun _ t => congrArg f (Circle.periodic_exp t)) fun _ => hn

/-- The linking integral of a knot with its push-off does not depend on the period of the
parameter. -/
theorem linkingIntegral_eq_pushLinking (ε : ℝ) :
    Knot.linkingIntegral (fun t => K (Circle.exp t))
      (fun t => K (Circle.exp t) + ε • f (Circle.exp t)) = K.pushLinking f ε := by
  rw [Knot.linkingIntegral, ← GaussLinking.gaussLinking_comp_mul_left two_pi_pos.ne',
    div_self two_pi_pos.ne']
  simp only [map_add, map_smul]
  rfl

/-- An integer `z` is the official self-linking number of the knot `K` framed by the field `f`
exactly when the limit of the linking integrals of `K` with its push-offs along `f` is `4πz`. -/
theorem isSelfLinkingNumber_iff (hf : ContDiff ℝ ∞ fun t => f (Circle.exp t))
    (hn : ∀ t c : ℝ, f (Circle.exp t) ≠ c • deriv (fun s => K (Circle.exp s)) t) (z : ℤ) :
    (framedKnot hf hn).IsSelfLinkingNumber z ↔ K.limPushLinking f = 4 * π * z := by
  have key : ∀ z : ℤ, (framedKnot hf hn).IsSelfLinkingNumber z → K.limPushLinking f = 4 * π * z := by
    rintro z ⟨ε₀, hε₀, h⟩
    refine ParametrizedKnot.limPushLinking_eq_of_forall ⟨ε₀, hε₀, fun ε hε => ?_⟩
    obtain ⟨P, hP0, hP1, hz⟩ := h ε hε.1 hε.2
    rw [← hz, ← P.linkingIntegral_eq_four_pi_mul_linkingNumber zero_ne_one, hP0, hP1]
    exact (linkingIntegral_eq_pushLinking ε).symm
  refine ⟨key z, fun h => ?_⟩
  obtain ⟨k, ε₀, hε₀, hk⟩ := (framedKnot hf hn).exists_int_forall_linkingIntegral_pushoff
  have h' : (framedKnot hf hn).IsSelfLinkingNumber (k 0) :=
    (framedKnot hf hn).exists_pos_forall_link_pushoff 0 hε₀ fun ε h0 h1 => (hk ε h0 h1 0).1
  have := h.symm.trans (key _ h')
  rwa [Int.cast_injective (mul_left_cancel₀ (by positivity) this)]

end Published2.Links.SelfLinking
