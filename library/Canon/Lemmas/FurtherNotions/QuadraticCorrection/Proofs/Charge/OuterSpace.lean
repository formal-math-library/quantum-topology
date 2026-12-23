/-
The part of space outside open tubes of a link, and its retraction.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Charge

/-!
# Outside the tubes of a link

The complement of a link in space retracts along the radii of open tubes onto the part outside the
tubes of a given radius.  The points inside go to the boundary circles of that radius.

## Main definitions

* `FurtherNotions.QuadraticCorrection.outerSpace τ r`

## Main results

* `FurtherNotions.QuadraticCorrection.exists_outerRetraction`
-/

noncomputable section

open scoped Manifold ContDiff Real Topology
open Set Function Metric Filter Canon

namespace FurtherNotions.QuadraticCorrection

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The points of space outside the open tubes of radius `r`. -/
def outerSpace {n : ℕ} (τ : Fin n → ℝ × ℂ → E3) (r : ℝ) : Set E3 :=
  {x | ∀ i (p : ℝ × ℂ), ‖p.2‖ < r → τ i p ≠ x}

variable {L : Canon.Link} {τ : Fin L.numComponents → ℝ × ℂ → E3}

/-- The circles of the tubes of radius at least `r` are outside the open tubes of radius `r`. -/
theorem apply_mem_outerSpace (hτ : L.IsOpenTubeFamily τ) {r : ℝ} {i : Fin L.numComponents}
    {p : ℝ × ℂ} (hp : r ≤ ‖p.2‖) : τ i p ∈ outerSpace τ r := fun j q hq e => by
  rw [(hτ.eq_imp j i _ _ e).2.1] at hq
  exact hq.not_ge hp

/-- The points outside the tubes of positive radius are off the link. -/
theorem outerSpace_subset_complement (hτ : L.IsOpenTubeFamily τ) {r : ℝ} (hr : 0 < r) :
    outerSpace τ r ⊆ L.complement := fun x hx h => by
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
  exact hx i (t, 0) (by simpa using hr) (hτ.core i t)

/-- The points outside the tubes are near every point off the closed tubes. -/
theorem outerSpace_mem_nhds (hτ : L.IsOpenTubeFamily τ) {r : ℝ} {x : E3}
    (hx : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ r → τ i p ≠ x) : outerSpace τ r ∈ 𝓝 x := by
  have hK : IsClosed (⋃ i, τ i '' (Icc 0 1 ×ˢ closedBall (0 : ℂ) r)) :=
    isClosed_iUnion_of_finite fun i =>
      ((isCompact_Icc.prod (isCompact_closedBall _ _)).image (hτ.smooth i).continuous).isClosed
  refine mem_of_superset (hK.isOpen_compl.mem_nhds fun h => ?_) fun y hy i p hp e => hy ?_
  · obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 h
    exact hx i p (mem_closedBall_zero_iff.1 hp.2) e
  · obtain ⟨t, ht, et⟩ := Periodic.exists_mem_Ico₀ (f := fun t => τ i (t, p.2))
      (fun t => hτ.periodic i t p.2) one_pos p.1
    exact mem_iUnion.2 ⟨i, (t, p.2), ⟨Ico_subset_Icc_self ht, mem_closedBall_zero_iff.2 hp.le⟩,
      et.symm.trans e⟩

/-- The complement of the link retracts onto the points outside the open tubes of radius `r`, the
points inside moving along the radii. -/
theorem exists_outerRetraction (hτ : L.IsOpenTubeFamily τ) {r : ℝ} (hr : 0 < r) :
    ∃ R : C(↥L.complement, E3), (∀ x, R x ∈ outerSpace τ r) ∧
      (∀ x : L.complement, x.1 ∈ outerSpace τ r → R x = x.1) ∧
      ∀ x : L.complement, R x ≠ x.1 → ∃ i p, ‖p.2‖ = r ∧ R x = τ i p := by
  let A : Fin L.numComponents → ℝ × ℂ → E3 :=
    fun i p => τ i (p.1, max (r / ‖p.2‖) 1 • p.2) - τ i p
  have hA : ∀ i t z, A i (t + 1, z) = A i (t, z) := fun i t z => by simp [A, hτ.periodic]
  have hAR : ∀ i (p : ℝ × ℂ), r ≤ ‖p.2‖ → A i p = 0 := fun i p hp => by
    simp [A, max_eq_right ((div_le_one (hr.trans_le hp)).2 hp)]
  let F : E3 → E3 := fun x => x + Link.tubeExtend τ A 0 x
  have hz : ∀ i (p : ℝ × ℂ), τ i p ∈ L.complement → p.2 ≠ 0 := fun i p hp h0 =>
    hp (mem_iUnion.2 ⟨i, p.1, by rw [← hτ.core, show p = (p.1, 0) from Prod.ext rfl h0]⟩)
  have hFτ : ∀ i p, F (τ i p) = τ i (p.1, max (r / ‖p.2‖) 1 • p.2) := fun i p => by
    simp only [F, hτ.tubeExtend_apply hA, A, add_sub_cancel]
  have hcont : ∀ x : L.complement, ContinuousAt F x.1 := fun x => by
    refine continuousAt_id.add ?_
    by_cases hx : ∃ i p, τ i p = x.1
    · obtain ⟨i, p, hp⟩ := hx
      have h0 : p.2 ≠ 0 := hz i p (by rw [hp]; exact x.2)
      rw [← hp]
      have hm : ContinuousAt (fun q : ℝ × ℂ => max (r / ‖q.2‖) 1) p :=
        (continuousAt_const.div continuousAt_snd.norm (norm_ne_zero_iff.2 h0)).max
          continuousAt_const
      exact hτ.continuousAt_tubeExtend hA (((hτ.smooth i).continuous.continuousAt.comp
        (f := fun q : ℝ × ℂ => (q.1, max (r / ‖q.2‖) 1 • q.2))
        (continuousAt_fst.prodMk (hm.smul continuousAt_snd))).sub
          (hτ.smooth i).continuous.continuousAt)
    · push Not at hx
      exact continuousAt_const.congr ((hτ.eventually_tubeExtend_eq hA hAR fun i p _ => hx i p).mono
        fun y hy => hy.symm)
  have hoff : ∀ x : E3, (∀ i p, τ i p ≠ x) → F x = x := fun x hx => by
    simp only [F, Link.tubeExtend_of_notMem hx, add_zero]
  refine ⟨⟨fun x => F x, continuous_iff_continuousAt.2 fun x =>
    (hcont x).comp continuousAt_subtype_val⟩, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · show F x.1 ∈ _
    by_cases hx : ∃ i p, τ i p = x.1
    · obtain ⟨i, p, hp⟩ := hx
      have h0 : 0 < ‖p.2‖ := norm_pos_iff.2 (hz i p (by rw [hp]; exact x.2))
      rw [← hp, hFτ]
      refine apply_mem_outerSpace hτ ?_
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_max_right _ _))]
      have := mul_le_mul_of_nonneg_right (le_max_left (r / ‖p.2‖) 1) h0.le
      rwa [div_mul_cancel₀ _ h0.ne'] at this
    · push Not at hx
      rw [hoff _ hx]
      exact fun i p _ => hx i p
  · show F x.1 = x.1
    by_cases hx' : ∃ i p, τ i p = x.1
    · obtain ⟨i, p, hp⟩ := hx'
      have h0 : r ≤ ‖p.2‖ := le_of_not_gt fun h => hx i p h hp
      rw [← hp, hFτ, max_eq_right ((div_le_one (hr.trans_le h0)).2 h0), one_smul]
    · push Not at hx'
      exact hoff _ hx'
  · change F x.1 ≠ x.1 at hx
    by_cases hx' : ∃ i p, τ i p = x.1
    · obtain ⟨i, p, hp⟩ := hx'
      have h0 : 0 < ‖p.2‖ := norm_pos_iff.2 (hz i p (by rw [hp]; exact x.2))
      have hlt : ‖p.2‖ < r := lt_of_not_ge fun h => hx (by
        rw [← hp, hFτ, max_eq_right ((div_le_one h0).2 h), one_smul])
      refine ⟨i, (p.1, max (r / ‖p.2‖) 1 • p.2), ?_, by rw [← hFτ, hp]; rfl⟩
      rw [max_eq_left ((one_le_div h0).2 hlt.le), norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ h0.ne']
    · push Not at hx'
      exact absurd (hoff _ hx') hx

end FurtherNotions.QuadraticCorrection

end
