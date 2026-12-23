import Canon.Geometry.Hyperbolic.KnotComplement
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MeridianClasses
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling

/-!
# Meridians of open tubes

The proofs attach to a family of open tubes around a link of `ℝ³` the circles of the unit discs at
the starting points of the tubes, `Canon.Link.IsOpenTubeFamily.discCircle`.  The closed unit tube
around a component is a tubular neighbourhood of this component in the 3-sphere, and the circle is
the meridian `KnotTube.meridian` of this neighbourhood.

## Main results

* `Published2.Links.DiscCircle.knotTube`: the closed unit tube around a component.
* `Published2.Links.DiscCircle.meridian_knotTube`: its meridian is the circle of the unit disc.
-/

noncomputable section

open Topology Real
open Canon (toSphereThree)
open Canon.Link.IsOpenTubeFamily (sphereTube)

namespace Published2.Links.DiscCircle

variable {L : Canon.Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The closed unit tube around a component of a link of `ℝ³`, as a tubular neighbourhood of this
component in the 3-sphere. -/
def knotTube (h : L.IsOpenTubeFamily τ) (j : Fin L.numComponents) :
    KnotTube fun z => toSphereThree (L.curve j (Complex.arg z / (2 * π))) where
  toFun p := sphereTube τ j (p.1, p.2)
  isEmbedding := (h.isOpenEmbedding_sphereTube j).isEmbedding.comp
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  toFun_zero _ := congrArg toSphereThree (h.core j _)

/-- The points of the closed unit tube: at the time `t` it is the given open tube. -/
theorem knotTube_exp (h : L.IsOpenTubeFamily τ) (j : Fin L.numComponents) (t : ℝ)
    (w : Metric.closedBall (0 : ℂ) 1) :
    (knotTube h j).toFun (Circle.exp (2 * π * t), w) = toSphereThree (τ j (t, w)) :=
  congrArg toSphereThree (Canon.Link.onSolidTorus_tubeCover (h.periodic j) (t, (w : ℂ)))

/-- **Meridians agree.**  For every family of open tubes around a link of `ℝ³` and every component
the meridian of the closed unit tube is the circle of the unit disc at the starting point, seen in
the 3-sphere. -/
theorem meridian_knotTube (h : L.IsOpenTubeFamily τ) (j : Fin L.numComponents) (t : unitInterval) :
    ((knotTube h j).meridian t).1 = toSphereThree (h.discCircle j (Circle.exp (2 * π * t))).1 := by
  have := knotTube_exp h j 0 ⟨Circle.exp (2 * π * t),
    mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩
  rw [mul_zero, Circle.exp_zero] at this
  exact this

end Published2.Links.DiscCircle
