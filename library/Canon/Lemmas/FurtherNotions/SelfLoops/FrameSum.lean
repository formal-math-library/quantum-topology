/-
The form carried by an edge from a vertex to itself, in an orthonormal basis of the Lie algebra.
-/
import Canon.Lemmas.FurtherNotions.SelfLoops.EdgeForm

/-!
# Self-loops in an orthonormal basis

Let `ρ` be a smooth part of the propagator on the diagonal and `T` an orthonormal basis of the Lie
algebra.  The form on an edge from a vertex to itself is the sum of the components `ρ_ab` times the
wedge products `T_a ∧ T_b`, and this does not depend on the smooth part.

## Main results

* `FurtherNotions.SelfLoops.isSelfLoopContraction_iff_frame_sum`: the sum over the components.
-/

open Gauge StatementNotions Module
open scoped Manifold ContDiff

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
  {J : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)}

/-- **The self-loop contraction in components**: it is the sum of the `ρ_ab` times `T_a ∧ T_b`, for
every smooth part `ρ` of the propagator and every orthonormal basis `T` of the Lie algebra. -/
theorem isSelfLoopContraction_iff_frame_sum [T2Space G] [CompactSpace G]
    (hρ : HasSmoothPartOnDiagonal Θ B L ρ) {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Basis ι ℝ E}
    (hT : ∀ a b, B (T a) (T b) = if a = b then 1 else 0) :
    IsSelfLoopContraction Θ B L J ↔ ∀ p v ξ ζ, J p v ![ξ, ζ] =
      ∑ a, ∑ b, ρ p v (T a) (T b) * (B (T a) ξ * B (T b) ζ - B (T b) ξ * B (T a) ζ) := by
  have := Module.Finite.of_basis T
  have hvec : ∀ ξ, ξ = ∑ a, B (T a) ξ • T a := fun ξ => by
    refine (T.sum_repr ξ).symm.trans (Finset.sum_congr rfl fun a _ => congrArg (· • T a) ?_)
    nth_rw 2 [← T.sum_repr ξ]
    rw [map_sum, Finset.sum_eq_single a (fun b _ hb => by simp [hT, hb.symm]) (by simp)]
    simp [hT]
  have hsum : ∀ (A : E →L[ℝ] E →L[ℝ] ℝ) ξ ζ, A ξ ζ - A ζ ξ =
      ∑ a, ∑ b, A (T a) (T b) * (B (T a) ξ * B (T b) ζ - B (T b) ξ * B (T a) ζ) := by
    intro A ξ ζ
    have h2 : ∀ ξ ζ, A ξ ζ = ∑ a, ∑ b, A (T a) (T b) * (B (T a) ξ * B (T b) ζ) := by
      intro ξ ζ
      nth_rw 1 [hvec ξ, hvec ζ]
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [h2 ξ, h2 ζ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  obtain ⟨J₀, hJ₀, h₀⟩ := exists_isSelfLoopContraction hρ
  refine ⟨fun hJ p v ξ ζ => ?_,
    fun h => ⟨ρ, hρ, fun p v ξ ζ => (h p v ξ ζ).trans (hsum _ ξ ζ).symm⟩⟩
  rw [isSelfLoopContraction_unique hJ hJ₀, h₀, hsum]

end FurtherNotions.SelfLoops

end
