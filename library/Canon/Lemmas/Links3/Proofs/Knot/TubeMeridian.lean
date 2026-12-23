/-
Meridians of tubes about a knot of the 3-sphere.
-/
import Canon.Geometry.Hyperbolic.KnotComplement
import Canon.Other.Proofs.Lemmas.Knot.Tube.Meridian

/-!
# Meridians of tubes about a knot

A proof on skein modules uses open smooth tubes `f : S¹ × ℂ → S³` about a knot and the meridian at
radius `1 / 2` of such a tube. The official tubes `KnotTube` are closed, and their meridian runs
along the boundary torus. The meridian of the proof is the official meridian of the closed tube of
radius `1 / 2`.

## Main results

* `Published3.Links.exists_knotTube_meridian_eq`
-/

open Topology

namespace Published3.Links

/-- **Meridians of tubes.** For every smooth tube `f` about a knot, the map `(z, w) ↦ f (z, w / 2)`
is an official closed tube about the knot. Its official meridian is the meridian of `f` in the sense
of the proofs, run through once. -/
theorem exists_knotTube_meridian_eq {K : Canon.Knot} {f : Circle × ℂ → Canon.SphereThree}
    (hf : K.IsSmoothTube f) :
    ∃ T : KnotTube fun z => f (z, 0), (∀ z w, T.toFun (z, w) = f (z, w / 2)) ∧
      ∀ t : unitInterval, (T.meridian t : Canon.SphereThree) = hf.meridianCurve t := by
  have he : IsEmbedding fun x : Circle × Metric.closedBall (0 : ℂ) 1 => (x.1, (x.2 : ℂ) / 2) := by
    simp only [div_eq_mul_inv]
    exact IsEmbedding.id.prodMap ((Homeomorph.mulRight₀ (2⁻¹ : ℂ) (by simp)).isEmbedding.comp
      IsEmbedding.subtypeVal)
  refine ⟨⟨fun x => f (x.1, x.2 / 2), hf.1.isEmbedding.comp he, fun z => by simp⟩,
    fun z w => rfl, fun t => ?_⟩
  exact congrArg (fun w : ℂ => f (1, w)) ((div_eq_inv_mul _ _).trans
    (congrArg (· * (Circle.exp (2 * Real.pi * t) : ℂ)) (by simp)))

end Published3.Links
