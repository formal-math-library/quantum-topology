/-
A diffeomorphism which moves points only inside a chart ball keeps every Spin^c structure.
-/
import Canon.Lemmas.EulerStructure.BallChange
import Canon.Lemmas.HeegaardFloer.SpinClassPushforward

/-!
# Diffeomorphisms supported in a ball

A diffeomorphism of a three-manifold which is the identity off a closed ball of a chart carries a
field without zeros to one that agrees with it off the ball.  Two such fields are homologous, so
the diffeomorphism carries every `Spin^c` structure to itself; no isotopy to the identity is
needed.

## Main results

* `FurtherProofs.CrossingClass.isCarriedBy_self_of_eqOn_compl_ball`: the identity off a ball.
* `FurtherProofs.CrossingClass.isCarriedBy_self_of_eqOn_compl_isCompact`: the identity off a
  compact part of a chart onto the whole space.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter
open Manifold (pushField)

namespace FurtherProofs.CrossingClass

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- **A diffeomorphism which is the identity off a chart ball carries every `Spin^c` structure to
itself.** -/
theorem isCarriedBy_self_of_eqOn_compl_ball {φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    {e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ Y) {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hr : 0 < r) (hball : closedBall c r ⊆ e.target)
    (h : ∀ q ∉ e.symm '' closedBall c r, φ q = q) (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    FloerAnalysis.IsCarriedBy φ s s := by
  obtain ⟨t, ht⟩ := FloerAnalysis.exists_isCarriedBy φ s
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quotient.exists_rep s
  have ht' := FloerAnalysis.mk_pushField_eq_of_isCarriedBy φ ht hu rfl
  have hcl : IsClosed (e.symm '' closedBall c r) :=
    ((isCompact_closedBall c r).image_of_continuousOn (e.continuousOn_symm.mono hball)).isClosed
  suffices t = Manifold.VectorFieldClass.mk u hu by rwa [this] at ht
  rw [← ht']
  refine Quotient.sound (SmoothEulerStructure.homologous_of_eqOn_compl_ball
    (FloerAnalysis.isRelativeVectorField_pushField φ hu) hu he hr hball fun q hq => ?_)
  have hd : mfderiv (𝓡 3) (𝓡 3) φ q = ContinuousLinearMap.id ℝ _ :=
    (Filter.EventuallyEq.mfderiv_eq (eventually_of_mem (hcl.isOpen_compl.mem_nhds hq) h)).trans
      mfderiv_id
  have hp := FloerAnalysis.pushField_diffeomorph_apply φ u q
  rw [hd] at hp
  exact (congrArg (fun p => (pushField (𝓡 3) (𝓡 3) φ u p : EuclideanSpace ℝ (Fin 3)))
    (h q hq)).symm.trans hp

/-- A diffeomorphism which is the identity off a compact set in the domain of a chart onto the whole
space carries every `Spin^c` structure to itself. -/
theorem isCarriedBy_self_of_eqOn_compl_isCompact {φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    {e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ Y) (het : e.target = univ) {L : Set Y}
    (hL : IsCompact L) (hLe : L ⊆ e.source) (h : ∀ q ∉ L, φ q = q)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) : FloerAnalysis.IsCarriedBy φ s s := by
  obtain ⟨r, hr, hsub⟩ := (hL.image_of_continuousOn
    (e.continuousOn.mono hLe)).isBounded.subset_closedBall_lt 0 0
  exact isCarriedBy_self_of_eqOn_compl_ball he hr (het ▸ subset_univ _)
    (fun q hq => h q fun hqL => hq ⟨e q, hsub ⟨q, hqL, rfl⟩, e.left_inv (hLe hqL)⟩) s

end FurtherProofs.CrossingClass
