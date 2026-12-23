/-
Regular bands over a part of a surface and the official regular projections.
-/
import Canon.Lemmas.Links2.Proofs.Skein.ShadowDiagram

/-!
# Regular bands and regular projections

The proofs call a system of bands along closed curves and arcs regular over a subset of the surface
when the shadows of its centre lines are regular there and the bands are vertical at simple zeros of
the twist function only. For a family of closed bands that sweeps out a framed link, being regular
over the members of a covering of the surface means that the projection is an official regular
projection and that the vertical points are simple.

## Main statement

* `Published2.Links.ShadowDiagram.forall_isRegularGermOnOver_iff`
-/

open scoped Manifold ContDiff Topology
open Set Skein.Fibred Skein.RelFibred

namespace Published2.Links.ShadowDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}
  {b : Fin n → ℝ × ℝ → M} {ι : Type*} {U : ι → Set F}

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Closed curves have official regular shadows exactly when they are regular over every member of a
covering of the surface. -/
theorem hasRegularShadows_iff {c : Fin n → ℝ → M} (hU : ⋃ i, U i = univ) :
    Export.HasRegularShadows o p c ↔ ∀ k, IsRegularOverOn o p c (fun _ => true) (U k) := by
  have hmem : ∀ y, ∃ k, y ∈ U k := fun y => mem_iUnion.1 (hU ▸ mem_univ y)
  simp only [Export.HasRegularShadows, IsRegularOverOn, isVerticalChart_iff, sameParam_true_iff,
    window, if_true, mem_univ, forall_true_left]
  refine ⟨fun ⟨h1, h2, h3⟩ k => ⟨fun e ψ h i s _ => h1 e ψ h i s, fun e ψ h i j s s' _ =>
    h2 e ψ h i j s s', fun i j l s s' s'' _ => h3 i j l s s' s''⟩, fun h => ⟨fun e ψ he i s => ?_,
    fun e ψ he i j s s' => ?_, fun i j l s s' s'' => ?_⟩⟩ <;>
  obtain ⟨k, hk⟩ := hmem (p (c i s))
  exacts [(h k).1 e ψ he i s hk, (h k).2.1 e ψ he i j s s' hk, (h k).2.2 i j l s s' s'' hk]

/-- **Regular bands are official regular projections.** Let the subsets `U i` cover the surface, and
let the family of bands `b` sweep out the framed link `L`. The bands are regular over every `U i`
exactly when they present `L` with an official regular projection and the twist function has simple
zeros. -/
theorem forall_isRegularGermOnOver_iff (hU : ⋃ i, U i = univ) (hp : Export.IsVerticallyFibred o p)
    (hb : Skein.IsBandFamily I b) {L : Skein.FramedLink I M} (hL : (L : Set M) = Skein.bandSet b) :
    (∀ k, IsRegularGermOnOver o p b (fun _ => true) (U k)) ↔
      Export.IsRegularProjection o p L b ∧
        ∀ e ψ, Export.IsVerticalChart o p e ψ → ∀ i s, p (b i (s, 0)) ∈ e.source →
          twistDet p e b i s = 0 → deriv (twistDet p e b i) s ≠ 0 := by
  have hmem : ∀ y, ∃ k, y ∈ U k := fun y => mem_iUnion.1 (hU ▸ mem_univ y)
  simp only [IsRegularGermOnOver, forall_and, ← hasRegularShadows_iff hU, Export.IsRegularProjection,
    hp, hb, hL, true_and, isVerticalChart_iff, window, if_true, mem_univ, forall_true_left]
  refine and_congr_right fun _ => ⟨fun h e ψ he i s => ?_, fun h k e ψ he i s _ => h e ψ he i s⟩
  obtain ⟨k, hk⟩ := hmem (p (b i (s, 0)))
  exact h k e ψ he i s hk

end Published2.Links.ShadowDiagram
