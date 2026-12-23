/-
Bundles over the orbifold of a web as bundles of marked connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.HopfRoots
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OfBundle
import Canon.Lemmas.FurtherProofs.WebHomology.MarkedFrames
import Canon.Lemmas.FurtherProofs.WebHomology.MarkedTwisted

/-!
# Marked connections with a given bundle

A Hopf link is added to a web in a ball.  A bundle over the orbifold of this larger web, which is
twisted along the web and that of the Hopf link on the ball, is the bundle of a marked connection.

## Main results

* `FurtherProofs.WebHomology.exists_markedConnection_of_sq`: the marked connection, when the ball
  and the orbifold belong to other charts than the marking.
* `FurtherProofs.WebHomology.exists_markedConnection`: the marked connection.
-/

open scoped Manifold ContDiff Quaternion
open Set Metric
open InstantonWeb hiding Space

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.Official TightWeb

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space M] [T2Space M] [CompactSpace M]
  {S K V U w : Set M} {A : BifoldAtlas 3 (𝓡 3) M S} {T : MetricFrame (𝓡 3) (Bifold A) 3}
  {F : QuaternionBundle T}

/-- **Marked connections** exist on each bundle which is twisted along the web and marked on the
ball.  The ball `φ` and the orbifold of the web may belong to other charts of the bifold than the
marking: the chart `φ₀` of the marking has the same ball with the same link, and its functions
differ from those of `φ` by squares. -/
theorem exists_markedConnection_of_sq [c : ChartedSpace Space (Bifold A)]
    [IsManifold (𝓡 3) ∞ (Bifold A)] {φ : OpenPartialHomeomorph (Bifold A) Space}
    {o : Manifold.Orientation (𝓡 3) (Bifold A)} (hφ : IsHopfBall o K φ)
    (hS : S = K ∪ φ.symm '' hopfLink 1) (hK : IsWeb (N := Bifold A) S V)
    (hB : IsBifold (N := Bifold A) S V) (ht : ∀ x ∈ K \ V, F.toMetricBundle.IsTwistedAt x)
    (hm : IsMarked (N := Bifold A) F φ) {φ₀ : OpenPartialHomeomorph M Space}
    (hφ₀ : closedBall 0 1 ⊆ φ₀.target) (hU : φ₀.symm '' ball 0 1 = φ.symm '' ball 0 1)
    (hL : φ₀.symm '' hopfLink 1 = φ.symm '' hopfLink 1) {ρ : M → ℂ × ℂ}
    (hρ : ContinuousOn ρ (φ₀.symm '' ball 0 1 \ S))
    (hρφ : ∀ m ∈ φ₀.symm '' ball 0 1 \ S, hopfFunctions (φ m) =
      ((ρ m).1 ^ 2 * (hopfFunctions (φ₀ m)).1, (ρ m).2 ^ 2 * (hopfFunctions (φ₀ m)).2))
    (g : BifoldMetric A) (ho : A.IsOriented) (hc : ∀ i, Convex ℝ (A.domain i)) :
    ∃ (c : MarkedConnection A (φ₀.symm '' ball 0 1) (φ₀.symm '' hopfSegment 1))
      (Φ : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), (∀ x p q, Φ x (p * q) = Φ x p * Φ x q) ∧
        (quaternionBundle g ho hc c.isConnection).IsCovered F.toMetricBundle (.refl _) Φ := by
  have hb : ball 0 1 ⊆ φ.target := ball_subset_closedBall.trans hφ.closedBall_subset
  have hb₀ : ball 0 1 ⊆ φ₀.target := ball_subset_closedBall.trans hφ₀
  have hu₀ := φ₀.symm_image_eq_source_inter_preimage hb₀
  have hu : φ.source ∩ φ ⁻¹' ball 0 1 = φ₀.symm '' ball 0 1 :=
    (φ.symm_image_eq_source_inter_preimage hb).symm.trans hU.symm
  have hl {x : Space} (hx : x ∈ hopfLink 1) : x ∈ ball 0 1 :=
    mem_ball_zero_iff.2 ((norm_lt_of_mem_hopfLink hx).trans (by norm_num))
  choose W hW using fun i => exists_isChartFrame F (hc i)
  obtain ⟨P, hP⟩ := exists_bifoldBundle_of_isChartFrame hW fun i x hx s hs hs1 hsx hs' =>
    isTwistedAt_of_stabiliser hφ hS hK hB ht hm hx hs hs1 hsx hs'
  obtain ⟨B, hB⟩ := exists_isConnection_of_isChartFrame hW hP
  obtain ⟨G, hG⟩ := hm.exists_isHopfFrame hW hP
  obtain ⟨G', hG'⟩ := ((congrArg (IsHopfFrame P · (hopfFunctions ∘ φ) G) hu).mp
    hG).exists_of_sq_mul_eq
    (h := fun m => hopfFunctions (φ₀ m))
    ((φ₀.isOpen_image_symm_of_subset_target isOpen_ball hb₀).sdiff hK.isClosed) hρ fun m hm => by
      have h1 := hu.superset hm.1
      have h2 : φ m ∉ hopfLink 1 := fun h => hm.2 (hS.superset (.inr ⟨φ m, h, φ.left_inv h1.1⟩))
      rw [WebHomology.mem_hopfLink_iff, not_or] at h2
      exact ⟨h2.1, h2.2, hρφ m hm⟩
  rw [hu₀] at hG'
  obtain ⟨L, hL⟩ := hG'.exists_isMarking hb₀ fun m hm => by
    have h1 := hu.superset (hu₀.superset hm)
    have h2 : m ∉ K := hφ.disjoint.notMem_of_mem_left
      ⟨φ m, ball_subset_closedBall h1.2, φ.left_inv h1.1⟩
    refine ⟨fun h => ?_, fun h => hS.superset (.inr (hL.subset ⟨φ₀ m, h, φ₀.left_inv hm.1⟩))⟩
    obtain ⟨z, hz, rfl⟩ := hL.superset ((hS.subset h).resolve_left h2)
    rwa [φ₀.right_inv (hb₀ (hl hz))]
  rw [hu₀]
  exact ⟨⟨P, B, hB, L, hL⟩,
    (exists_isCovered_of_isChartFrame hW hP g ho hc hB).imp fun _ h => ⟨h.1, h.2.1⟩⟩

variable [IsManifold (𝓡 3) ∞ M] {φ : OpenPartialHomeomorph M Space}
  {o : Manifold.Orientation (𝓡 3) M}

/-- **Marked connections** exist on each bundle which is twisted along the web and marked on the
ball. -/
theorem exists_markedConnection (hφ : IsHopfBall o K φ) (hS : S = K ∪ φ.symm '' hopfLink 1)
    (hK : IsWeb S V) (hA : ∀ p ∈ S, A.IsConicalAt p)
    (ht : ∀ x ∈ K \ V, F.toMetricBundle.IsTwistedAt x) (hm : IsMarked (N := Bifold A) F φ)
    (hU : U = φ.symm '' ball 0 1) (hw : w = φ.symm '' hopfSegment 1)
    (g : BifoldMetric A) (ho : A.IsOriented) (hc : ∀ i, Convex ℝ (A.domain i)) :
    ∃ (c : MarkedConnection A U w) (Φ : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      (∀ x p q, Φ x (p * q) = Φ x p * Φ x q) ∧
        (quaternionBundle g ho hc c.isConnection).IsCovered F.toMetricBundle (.refl _) Φ := by
  subst hU hw
  have : IsManifold (𝓡 3) ∞ (Bifold A) := ‹IsManifold (𝓡 3) ∞ M›
  have h1 (v : ℂ × ℂ) : v = ((1 : ℂ × ℂ).1 ^ 2 * v.1, (1 : ℂ × ℂ).2 ^ 2 * v.2) := by simp
  exact exists_markedConnection_of_sq (c := inferInstance) (ρ := 1) hφ hS hK
    (isBifold_official hK A hA) ht hm hφ.closedBall_subset rfl rfl continuousOn_const
      (fun m _ => h1 _) g ho hc

end FurtherProofs.WebHomology
