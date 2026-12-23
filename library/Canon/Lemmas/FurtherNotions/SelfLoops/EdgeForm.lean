/-
The form carried by an edge from a vertex to itself.
-/
import Canon.Lemmas.FurtherNotions.SelfLoops.Alternation
import Canon.Lemmas.StatementNotions.AxelrodSinger.PolarSmoothPart
import Canon.Lemmas.StatementNotions.AxelrodSinger.SmoothPartLimit

/-!
# The form carried by an edge from a vertex to itself

An edge from a vertex to itself carries the smooth part `ρ` of the propagator on the diagonal, made
antisymmetric in the two indices of the Lie algebra.  This form is a limit of the propagator at two
points that come together, so it is determined by the propagator, and it turns with the point of the
fibre.

## Main results

* `FurtherNotions.SelfLoops.exists_isSelfLoopContraction`: the form of a smooth part.
* `FurtherNotions.SelfLoops.tendsto_sub_swap`: the form is a limit.
* `FurtherNotions.SelfLoops.isSelfLoopContraction_unique`: it is determined by the propagator.
* `FurtherNotions.SelfLoops.isSelfLoopContraction_smul`: it turns with the point of the fibre.
-/

open MulOpposite Filter Gauge Gauge.AxelrodSinger StatementNotions StatementNotions.AxelrodSinger
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.SelfLoops

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {J J' : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)}

/-- **The form of a smooth part**: a propagator with a smooth part on the diagonal has a self-loop
contraction. -/
theorem exists_isSelfLoopContraction (h : HasSmoothPartOnDiagonal Θ B L ρ) :
    ∃ J, IsSelfLoopContraction Θ B L J ∧ ∀ p v ξ ζ, J p v ![ξ, ζ] = ρ p v ξ ζ - ρ p v ζ ξ := by
  obtain ⟨T, hT⟩ := exists_alternation E
  exact ⟨fun p => T.compContinuousAlternatingMap (ρ p), ⟨ρ, h, fun p v => hT _⟩, fun p v => hT _⟩

/-- **The self-loop contraction is a limit**: it is the limit of the part of the propagator
antisymmetric in the indices, which are compared along a parallel section. -/
theorem tendsto_sub_swap (hJ : IsSelfLoopContraction Θ B L J) {U : Set M} {s : M → P.E}
    (hs : IsParallelSection Θ U s) {x : M} (hx : x ∈ U) (v w : EuclideanSpace ℝ (Fin 3))
    (ξ ζ : E) :
    Tendsto (fun y =>
        L (s x) (s y) ![(v, tangentCoordChange (𝓡 3) x y y v),
            (w, tangentCoordChange (𝓡 3) x y y w)] ξ ζ -
          L (s x) (s y) ![(v, tangentCoordChange (𝓡 3) x y y v),
            (w, tangentCoordChange (𝓡 3) x y y w)] ζ ξ)
      (𝓝[≠] x) (𝓝 (J (s x) ![v, w] ![ξ, ζ])) := by
  obtain ⟨ρ, hρ, h⟩ := hJ
  obtain ⟨_, _, g, o, hL⟩ := hρ.1
  have h1 := (tendsto_antisymm_smoothPart hρ hL.1.1.eq hs hx v w ξ ζ).const_mul 2
  simpa only [mul_div_cancel₀ _ (two_ne_zero (α := ℝ)), h] using h1

/-- **The self-loop contraction turns with the point of the fibre.** -/
theorem isSelfLoopContraction_smul (hJ : IsSelfLoopContraction Θ B L J) (a : G) (p : P.E)
    (v : Fin 2 → EuclideanSpace ℝ (Fin 3)) (ξ ζ : E) :
    J (op a • p) v ![ξ, ζ] = J p v ![LieGroup.adjoint I G a ξ, LieGroup.adjoint I G a ζ] := by
  obtain ⟨ρ, hρ, h⟩ := hJ
  rw [h, hρ.2.1, hρ.2.1]
  exact (h p v _ _).symm

/-- **The self-loop contraction is determined by the propagator.** -/
theorem isSelfLoopContraction_unique [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G]
    (hJ : IsSelfLoopContraction Θ B L J) (hJ' : IsSelfLoopContraction Θ B L J') : J = J' := by
  obtain ⟨ρ, hρ, h⟩ := hJ
  obtain ⟨ρ', hρ', h'⟩ := hJ'
  obtain ⟨_, _, g, o, hL⟩ := hρ.1
  refine funext fun p => ContinuousAlternatingMap.ext fun v => ContinuousAlternatingMap.ext fun w => ?_
  obtain ⟨c, hc⟩ := exists_eq_mul_add_of_hasSmoothPartOnDiagonal hρ hρ' p v
  have hw : w = ![w 0, w 1] := funext fun i => by fin_cases i <;> rfl
  rw [hw, h, h', hc, hc, show B (w 0) (w 1) = B (w 1) (w 0) from hL.1.1.eq _ _]
  exact add_sub_add_left_eq_sub _ _ _

end FurtherNotions.SelfLoops

end
