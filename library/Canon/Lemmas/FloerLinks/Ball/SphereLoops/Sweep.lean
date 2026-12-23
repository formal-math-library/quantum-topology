/-
Sweep-around loops have the value one.
-/
import Canon.FoamCategories.SweepAround
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.UnknottedArc

/-!
# Sweep-around loops have the value one

A sweep-around loop moves one unknotted arc outside a ball, and everything else rests in the ball.
Values of isotopies that do not see the point at infinity and forget the loops of plane arcs in a
ball forget such loops, whether or not the arc passes every point of the sphere.

## Main results

* `FloerLinks.SphereLoops.map_eq_id_of_isSweepAround`.
-/

open scoped Manifold ContDiff
open Knot Set CategoryTheory Metric FoamCat

noncomputable section

namespace FloerLinks.SphereLoops

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {C : Type*} [Category C]
  {Ψ : Link.IsotopyFunctor (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n C}

/-- The points off an arc are no points of the arc. -/
theorem OffArc.notMem_image {i j : Fin n} {a b θ : ℝ} (h : OffArc i a b j θ) :
    L j θ ∉ L i '' Ioo a b := by
  rintro ⟨θ', hθ', e⟩
  obtain ⟨rfl, k, hk⟩ := L.injective e
  have hθ := h.resolve_left (· rfl)
  have hpi := Real.two_pi_pos
  have h1 : (k : ℝ) < 0 := by nlinarith [hθ'.2, hθ.1]
  have h2 : (-1 : ℝ) < k := by nlinarith [hθ'.1, hθ.2]
  have h3 : k < 0 := by exact_mod_cast h1
  have h4 : -1 < k := by exact_mod_cast h2
  omega

/-- **The values send every sweep-around loop to the identity**, if they do not see the point at
infinity and forget the loops of plane arcs in a ball. -/
theorem map_eq_id_of_isSweepAround (hS : Lasagna.SphereBlind Ψ) (hB : HasBallLoops Ψ)
    (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) (f : Link.Isotopy L L) (hf : IsSweepAround c R f) :
    Ψ.map f = 𝟙 _ := by
  obtain ⟨hR, hf1, i, a, b, hab, hinj, ⟨φ, v, hφ, hv, hplane⟩, hout, hoff, -⟩ := hf
  have hb : b < a + 2 * Real.pi := by
    by_contra h
    have := hinj (left_mem_Icc.2 hab.le) ⟨by linarith [Real.two_pi_pos], not_lt.1 h⟩
      (L.periodic i a).symm
    linarith [Real.two_pi_pos]
  exact MovesOuterArc.map_eq_id hR ⟨hab, hb, hf1, fun t θ hθ => by simpa using hout t θ hθ,
    fun j θ hj => (hoff j θ hj.notMem_image).1, fun t j θ hj => (hoff j θ hj.notMem_image).2 t⟩
    hS hB φ hφ hv fun θ hθ => hplane _ (mem_image_of_mem _ hθ)

end FloerLinks.SphereLoops

end
