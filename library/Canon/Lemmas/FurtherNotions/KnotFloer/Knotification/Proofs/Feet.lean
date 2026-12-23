/-
The feet of a one-handle on the surface of a diagram of a link.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Placed
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.LinkNeck
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Tubed

/-!
# The feet of a one-handle

A one-handle which joins two components of a link is attached at two balls about points at which the
link crosses the surface of a diagram.  The surface is flat there, and the handle puts a tube on it.

## Main definitions

* `FurtherNotions.KnotFloer.HasFlatFeet P U e b m`: the side of a diagram is a half-space in the balls.
* `FurtherNotions.KnotFloer.IsNeckSurface i G f ν U e V e'`: the surface with the tube in the manifold
  with the neck.
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

open Canon FloerAnalysis FloerAnalysis.Link

variable {M N : Canon.ClosedOrientedManifold 3} {k : ℕ}

/-- The side `U` of the diagram `P`, placed by `e`, is a half-space in the balls of the neck, whose
centres are the basepoint of the pair `m true` and the further point of the pair `m false`. -/
structure HasFlatFeet (P : LinkPointed k) (U : Set M.carrier) (e : P.D.Surface → M.carrier)
    (b : Bool → EuclideanSpace ℝ (Fin 3) → M.carrier) (m : Bool → Fin k) : Prop where
  apply_w : e (P.w (m true)) = b true 0
  apply_z : e (P.z (m false)) = b false 0
  ball_mem : ∀ j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, b j y ∈ U ↔ y 0 < 0

/-- The surface of a manifold with a neck is that of the manifold with a tube, by `f`. -/
structure IsNeckSurface (i : N.carrier → M.carrier)
    (G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N.carrier)
    {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S'] [ChartedSpace ℂ S']
    (f : OpenPartialHomeomorph S S') (ν : ℝ × Circle → S') (U : Set M.carrier) (e : S → M.carrier)
    (V : Set N.carrier) (e' : S' → N.carrier) : Prop where
  mem_iff : ∀ x ∉ G '' ({0} ×ˢ univ), x ∈ V ↔ i x ∈ U
  middle_mem_iff : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, G (0, v) ∈ V ↔ v.1 0 < 0
  apply_source : ∀ x ∈ f.source, e' (f x) ∉ G '' ({0} ×ˢ univ) ∧ i (e' (f x)) = e x
  apply_tube : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ (u : Circle) (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
    v.1 = !₂[0, (u : ℂ).re, (u : ℂ).im] → e' (ν (t, u)) = G (t, v)

end FurtherNotions.KnotFloer

end
