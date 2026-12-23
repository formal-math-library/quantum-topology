/-
The bundle of the Hopf link on a ball, along maps of the ball.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FramedTwisted
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Pullback
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Twisted
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Agree
import Canon.Lemmas.FurtherProofs.WebHomology.HopfMap
import Canon.Lemmas.FurtherProofs.WebHomology.Marked

/-!
# Marks along maps

A bundle which is that of a Hopf link on a ball is twisted along the link, and remains such a bundle
when the ball is carried to another orbifold.

## Main results

* `FurtherProofs.WebHomology.IsMarked.of_isCoveredAt`: marks are carried along maps.
* `FurtherProofs.WebHomology.IsMarked.isTwistedAt`: marked bundles are twisted along the link.
-/

open scoped Manifold ContDiff Quaternion
open Set Metric

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace TightWeb
open InstantonWeb (hopfLink)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] [OrbifoldSpace (𝓡 3) N]
  {T : MetricFrame (𝓡 3) N 3} {F : QuaternionBundle T} {φ : OpenPartialHomeomorph N Space}

/-- **Marks are carried** along maps which respect the charts. -/
theorem IsMarked.of_isCoveredAt {N' : Type*} [TopologicalSpace N'] [ChartedSpace Space N']
    [OrbifoldSpace (𝓡 3) N'] {T' : MetricFrame (𝓡 3) N' 3} {F' : QuaternionBundle T'}
    {φ' : OpenPartialHomeomorph N' Space} (h : IsMarked F' φ') {q : N → N'}
    {R : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hR : ∀ x p q, R x (p * q) = R x p * R x q)
    (hφ : ∀ x ∈ unitPart φ, q x ∈ φ'.source ∧ φ' (q x) = φ x)
    (hq : ∀ x ∈ unitPart φ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ q x)
    (hF : ∀ x ∈ unitPart φ, F.IsCoveredAt F'.toMetricBundle q R x) : IsMarked F φ := by
  obtain ⟨ψ, hψ, hn, U, hU⟩ := h
  let q₀ (x : unitPart φ) : unitPart φ' := ⟨q x, (hφ x x.2).1, by
    rw [mem_preimage, (hφ x x.2).2]
    exact x.2.2⟩
  have hq₀ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q₀ := fun x =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val _ _)
      (IsLocalDiffeomorphAt.comp (𝓡 3) N' (Manifold.isLocalDiffeomorph_subtype_val _ x) (hq x x.2))
  refine ⟨fun x => ψ (q₀ x), hψ.comp hq₀, ⟨fun x => ?_, fun x => ?_⟩, ?_⟩
  · rw [← (hφ x x.2).2]
    exact hn.1 (q₀ x)
  · rw [← (hφ x x.2).2]
    exact hn.2 (q₀ x)
  cases isEmpty_or_nonempty (unitPart φ)
  · exact ⟨isEmptyElim, ⟨isEmptyElim, isEmptyElim⟩⟩
  have hinj : Function.Injective q₀ := fun x y e => Subtype.ext (φ.injOn x.2.1 y.2.1 (by
    rw [← (hφ x x.2).2, ← (hφ y y.2).2]
    exact congrArg (fun z : unitPart φ' => φ' z) e))
  obtain ⟨j, hj, hjq, -, hj'⟩ := MetricBundle.exists_isCovered_of_isCoveredAt
    (F' := (F.onPart (unitPart φ)).toMetricBundle) (F := (F'.onPart (unitPart φ')).toMetricBundle)
    (f := q₀) (U := fun x => R x) isOpen_univ hinj.injOn fun x _ => by
      obtain ⟨j, hx, hjq, hj, hj'⟩ := hF x x.2
      let i := (unitPart φ).openPartialHomeomorphSubtypeCoe ⟨x⟩
      let i' := (unitPart φ').openPartialHomeomorphSubtypeCoe ⟨q₀ x⟩
      have hi := (F.isIdentification_onPart (j := i) fun _ _ => rfl).agreesAlong
      have hi' := (F'.isIdentification_onPart (j := i') fun _ _ => rfl).agreesAlong.symm
      have h1 {z : unitPart φ} (hz : j z = q z) : j z = i' (q₀ z) := hz
      refine ⟨(i.trans j).trans i'.symm, ⟨⟨trivial, hx⟩, ?_⟩, ?_,
        (hi.isPositive.trans hj).trans hi'.isPositive, ?_⟩
      · show j x ∈ i'.target
        rw [h1 hjq.eq_of_nhds]
        exact i'.map_source trivial
      · filter_upwards [continuous_subtype_val.continuousAt.eventually hjq] with z hz
        exact (congrArg i'.symm (h1 hz)).trans (i'.left_inv (x := q₀ z) trivial)
      · have h2 := (hi.isCovered.trans hj').trans hi'.isCovered
        simp only [LinearIsometryEquiv.trans_refl, LinearIsometryEquiv.refl_trans] at h2
        exact h2
  rw [← funext fun x => congrArg ψ (hjq x)]
  exact ⟨_, hU.comp (fun x => hR x) hj' hj⟩

/-- **Marked bundles are twisted** along the link. -/
theorem IsMarked.isTwistedAt [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) N} {K V : Set N} (h : IsMarked F φ) (hφ : IsHopfBall o K φ)
    (hV : V ⊆ K) (hK : IsBifold (K ∪ φ.symm '' hopfLink 1) V) {x : N}
    (hx : x ∈ φ.symm '' hopfLink 1) : F.toMetricBundle.IsTwistedAt x := by
  obtain ⟨ψ, hψ, hψ', hn, -⟩ := hK.exists_hopfMap hφ hV
  obtain ⟨U, hU⟩ := h.exists_isHopfBy hφ.closedBall_subset hψ hψ' hn
  obtain ⟨u, hu, rfl⟩ := hx
  have hu1 : u ∈ ball (0 : Space) 1 :=
    mem_ball_zero_iff.2 ((norm_lt_of_mem_hopfLink hu).trans (by norm_num))
  have hut := hφ.closedBall_subset (ball_subset_closedBall hu1)
  let x : unitPart φ := ⟨φ.symm u, φ.map_target hut, by rwa [mem_preimage, φ.right_inv hut]⟩
  have hx : φ x = u := φ.right_inv hut
  let i := (unitPart φ).openPartialHomeomorphSubtypeCoe ⟨x⟩
  have hi := (F.isIdentification_onPart (j := i) fun _ _ => rfl).agreesAlong.symm
  have h0 : i.symm (φ.symm u) = x := i.left_inv (x := x) trivial
  refine hi.isCovered.isTwistedAt (i.map_source (x := x) trivial) ?_
  rw [h0]
  refine hU.isTwistedAt hψ hψ' ?_
  rw [eq_zero_iff (hn.1 x), eq_zero_iff (hn.2 x), hx]
  exact mem_hopfLink_iff.1 hu

end FurtherProofs.WebHomology
