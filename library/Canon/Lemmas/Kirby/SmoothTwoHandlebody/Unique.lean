/-
The 2-handlebody of a framed link with smooth corners is unique up to oriented diffeomorphism.
-/
import Canon.Lemmas.Kirby.DottedBasic
import Canon.Lemmas.Kirby.SmoothTwoHandlebody.SameTube
import Canon.Lemmas.Kirby.SmoothTwoHandlebody.Transfer

/-!
# Uniqueness of the 2-handlebody

Any two 2-handlebodies of a framed link with their corners rounded smoothly are diffeomorphic by a
map that preserves the orientations, and so are those of isotopic framed links.

## Main results

* `Kirby.IsSmoothTwoHandlebody.of_diffeomorphic`: the relation passes to diffeomorphic manifolds.
* `Kirby.IsSmoothTwoHandlebody.of_isotopicB`: it passes to isotopic framed links.
* `Kirby.IsSmoothTwoHandlebody.orientedDiffeomorphic`: uniqueness.
-/

open Metric Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby

section Diffeomorphic

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [IsManifold I 1 W] {o : Manifold.Orientation I W}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W']
  [IsManifold I' ∞ W'] [IsManifold I' 1 W'] {o' : Manifold.Orientation I' W'}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The relation passes to oriented diffeomorphic manifolds. -/
theorem IsSmoothTwoHandlebody.of_diffeomorphic (h : IsSmoothTwoHandlebody L W o)
    (hd : o.Diffeomorphic o') : IsSmoothTwoHandlebody L W' o' := by
  obtain ⟨-, T, hlk, φ, g, h, ⟨hg, hη, -, hηs, hor⟩, hgs, hhs⟩ := h
  obtain ⟨F, hF⟩ := hd
  refine ⟨inferInstance, T, hlk, φ.trans F.toHomeomorph, F ∘ g, fun i => F ∘ h i,
    ⟨fun p => congrArg F (hg p), fun i q => congrArg F (hη i q),
      fun p hp => (hgs p hp.1).comp_diffeomorph F, fun i q hq => (hηs i q hq).comp_diffeomorph F,
      fun p hp => ?_⟩, fun p hp => (hgs p hp).comp_diffeomorph F, fun i q hq => ?_⟩
  · exact (hF (g p)).comp (hor p hp) (F.contMDiff.mdifferentiableAt (by simp))
      (((hgs p (ball_subset_closedBall hp)).1.contMDiffAt
        (mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall)).mdifferentiableAt
          (by simp))
  · filter_upwards [hhs i q hq] with p hp
    refine ⟨hp.1.comp_diffeomorph F, ?_⟩
    rw [← Filter.map_map, hp.2]
    exact F.toHomeomorph.map_nhds_eq _

end Diffeomorphic

variable {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **Isotopic framed links have the same 2-handlebodies**, with smooth corners. -/
theorem IsSmoothTwoHandlebody.of_isotopicB
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I 1 W] {o : Manifold.Orientation I W} (h : IsSmoothTwoHandlebody L W o)
    (hL : L.IsotopicB L') : IsSmoothTwoHandlebody L' W o := by
  obtain ⟨hW, T, hlk, φ, g, h, hd⟩ := h
  obtain ⟨e, ε, hiso, hfr⟩ := hL
  obtain ⟨T', -, hlk'⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L'.toLink L'.framing
  exact ⟨hW, T', hlk', hd.exists_of_isotopicB T' e ε hiso fun k => by rw [hlk, hlk', hfr]⟩

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  [IsManifold (𝓡∂ 4) ∞ W'] {o' : Manifold.Orientation (𝓡∂ 4) W'}

/-- **The 2-handlebody of a framed link is unique**: any two, their corners rounded smoothly, are
diffeomorphic by a map that preserves the orientations. -/
theorem IsSmoothTwoHandlebody.orientedDiffeomorphic (h : IsSmoothTwoHandlebody L W o)
    (h' : IsSmoothTwoHandlebody L W' o') : o.Diffeomorphic o' := by
  obtain ⟨-, T, hlk, φ, g, h, hd⟩ := h
  obtain ⟨-, T', hlk', φ', g', h', hd'⟩ := h'
  obtain ⟨_, _, _, hd₁⟩ := hd.exists_of_isotopicB T' (Equiv.refl _) (fun _ => false)
    (Knot.Link.IsotopicB.refl L.toLink) fun k => (hlk' k).trans (hlk k).symm
  exact hd₁.diffeomorphic hd'

end Kirby

end
