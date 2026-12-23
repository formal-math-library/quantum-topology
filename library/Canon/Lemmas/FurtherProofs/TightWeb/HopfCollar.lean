/-
Neighbourhoods of the circles of the Hopf link.
-/
import Canon.Lemmas.FurtherProofs.TightWeb.HopfFilling
import Canon.Lemmas.FurtherProofs.TightWeb.HopfTubes

/-!
# The solid tori round the Hopf link

Neighbourhoods of the circles of the Hopf link are solid tori.  Without their cores they are parts
of the collar of tori between the circles.

## Main results

* `FurtherProofs.TightWeb.isLocalDiffeomorph_hopfTube`: the neighbourhoods are solid tori.
* `FurtherProofs.TightWeb.hopfTube_mul`: the solid tori in terms of the collar.
-/

open Function Topology
open scoped Manifold ContDiff
open Knot.SphereTube (zCoord wCoord)
open SeibergWitten.TorsionSide (isLocalDiffeomorph_apply_arg)
open SeibergWitten.TorsionSide.Unknot

namespace FurtherProofs.TightWeb

/-- The neighbourhood of the first circle is the standard tube of the unknot. -/
theorem hopfTube_false :
    hopfTube false = fun p => Knot.SphereTube.tube 0 0 (Complex.arg p.1, p.2) := by
  funext ⟨a, v⟩
  refine ext_coord ((?_ : _ = _).trans (zCoord_tubeMap _ _).symm)
    ((?_ : _ = _).trans (wCoord_tubeMap _ _).symm)
  · rw [← Circle.coe_exp, Circle.exp_arg]
    apply Complex.ext <;> simp [hopfTube, zCoord]
  · apply Complex.ext <;> simp [hopfTube, wCoord]

/-- The exchange of the coordinates exchanges the circles. -/
theorem hopfTube_true : hopfTube true = exchange ∘ hopfTube false := by
  funext p
  refine ext_coord ((?_ : _ = _).trans (zCoord_exchange _).symm)
    ((?_ : _ = _).trans (wCoord_exchange _).symm)
  all_goals simp [hopfTube, zCoord, wCoord]

theorem isLocalDiffeomorph_hopfTube (s : Bool) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (hopfTube s) := by
  have h : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (hopfTube false) :=
    hopfTube_false ▸ isLocalDiffeomorph_apply_arg (Knot.SphereTube.tube 0) 0
  cases s
  exacts [h, hopfTube_true ▸ exchange.isLocalDiffeomorph.comp' h]

theorem injective_hopfTube (s : Bool) : Injective (hopfTube s) := by
  have h : Injective (hopfTube false) := fun p q h => by
    rw [hopfTube_false] at h
    obtain ⟨-, hw, m, hm⟩ := (Knot.SphereTube.tube 0).injective h
    refine Prod.ext ?_ hw
    rw [← Circle.exp_arg p.1, ← Circle.exp_arg q.1]
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  cases s
  exacts [h, hopfTube_true ▸ exchange.injective.comp h]

theorem isOpenEmbedding_hopfTube (s : Bool) : IsOpenEmbedding (hopfTube s) :=
  .of_continuous_injective_isOpenMap (isLocalDiffeomorph_hopfTube s).contMDiff.continuous
    (injective_hopfTube s) (isLocalDiffeomorph_hopfTube s).isOpenMap

theorem isOpenEmbedding_hopfCollar : IsOpenEmbedding hopfCollar :=
  .of_continuous_injective_isOpenMap isLocalDiffeomorph_hopfCollar.contMDiff.continuous
    injective_hopfCollar isLocalDiffeomorph_hopfCollar.isOpenMap

/-- The tubes in terms of the collar. -/
theorem hopfTube_mul (s : Bool) (a b : Circle) {r : ℝ} (hr : 0 < r) :
    hopfTube s (a, r * b) =
      hopfCollar (if s then ((b, a), Real.log r) else ((a, b), -Real.log r)) := by
  have h : hopfTube false (a, r * b) = linePoint ((a, b), -Real.log r) := by
    rw [hopfTube_false]
    refine congrArg (fun z => Knot.SphereTube.tube 0 0 (Complex.arg a, z)) ?_
    simp [Real.exp_log hr]
  rw [hopfCollar_eq_linePoint]
  cases s
  · exact h
  · rw [hopfTube_true, comp_apply, h, exchange_punctMap, neg_neg]
    rfl

end FurtherProofs.TightWeb
