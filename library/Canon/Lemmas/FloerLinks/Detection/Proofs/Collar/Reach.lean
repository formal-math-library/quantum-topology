/-
The rim of a parallel sheet reaches the sutures.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.ReachingRim
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band

/-!
# The rim of a parallel sheet

The rim of a parallel sheet is the level `-1 / 2` of the part function on the edge.  Its side
towards the piece's part of sign `a` runs along the band to the sutures without meeting the rim
again, so the rim reaches the sutures.

## Main results

* `FloerLinks.Detection.Collar.part_eq_of_mem_rim`
* `FloerLinks.Detection.Collar.hasReachingRim`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection.Collar

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {a η : ℝ}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- On the rim the part function is `-1 / 2`. -/
theorem part_eq_of_mem_rim (ha : a ^ 2 = 1) {x : N} (hx : x ∈ P.rim (collarSheet P a η)) :
    part P a x = -1 / 2 := by
  have h := (turn_eq_one_iff ha).1 hx.2
  rw [dist, show P.height x = 0 from hx.1, zero_div, zero_sub, neg_eq_zero] at h
  exact ledge_eq_zero_iff.1 h

/-- The rim of a parallel sheet reaches the sutures. -/
theorem hasReachingRim (ha : a ^ 2 = 1) : P.HasReachingRim (collarSheet P a η) := by
  intro b hb W hW hne hpos
  have hpa : ∀ x, P.sign x = a * part P a x := fun x => by
    rw [part, ← mul_assoc, ← sq, ha, one_mul]
  obtain ⟨x, hx⟩ := hne
  have hxs : part P a x = -1 / 2 := part_eq_of_mem_rim ha (hW.1 hx)
  have hba : b * a = -1 := by
    have h := hpos x hx
    rw [hpa, hxs] at h
    rcases sq_eq_one_iff.1 ha with rfl | rfl <;> rcases hb with rfl | rfl <;> linarith
  obtain ⟨ℰ, hℰs, hℰ0⟩ := P.exists_band
  refine ⟨x, hx, ?_⟩
  have hnear : ∀ᶠ y in 𝓝 x, part P a y < 0 :=
    contMDiff_part.continuous.continuousAt.eventually (gt_mem_nhds (by rw [hxs]; norm_num))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hnear, self_mem_nhdsWithin] with y hy hyA
  obtain ⟨hye, hyim⟩ := hyA
  have hy0 : P.height y = 0 := hye
  have hys : -1 / 2 < part P a y := by
    rw [collarSheet, turn_im, show b * -(a * lift (dist P a η y)) =
      -(b * a * lift (dist P a η y)) by ring, hba, dist, hy0, zero_div, zero_sub, lift] at hyim
    refine ledge_pos_iff.1 ?_
    by_contra hle
    rw [not_lt] at hle
    have : 0 ≤ 4 * -ledge (part P a y) / (1 + 4 * (-ledge (part P a y)) ^ 2) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have habs : |P.sign y| ≤ 1 := by
    rw [hpa, abs_mul, show |a| = 1 by rcases sq_eq_one_iff.1 ha with rfl | rfl <;> simp, one_mul]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨⟨p, u⟩, hpu⟩ := ℰ.surjective ⟨y, hy0, habs⟩
  have hu : (u : ℝ) = P.sign y := by rw [← hℰs (p, u), hpu]
  refine ⟨p, p.2, ?_⟩
  let f : ℝ → N := fun t => (ℰ (p, projIcc (-1) 1 (by norm_num) ((1 - t) * u)) : N)
  have hf : Continuous f := continuous_subtype_val.comp (ℰ.continuous.comp
    (continuous_const.prodMk (continuous_projIcc.comp
      ((continuous_const.sub continuous_id).mul continuous_const))))
  have hval : ∀ t ∈ Icc (0 : ℝ) 1,
      (projIcc (-1 : ℝ) 1 (by norm_num) ((1 - t) * u) : ℝ) = (1 - t) * u := fun t ht => by
    rw [projIcc_of_mem]
    constructor <;> nlinarith [u.2.1, u.2.2, ht.1, ht.2]
  refine JoinedIn.ofLine (f := f) hf.continuousOn ?_ ?_ ?_
  · show (ℰ (p, projIcc (-1) 1 _ ((1 - 0) * u)) : N) = y
    rw [sub_zero, one_mul, projIcc_of_mem _ u.2]
    exact congrArg Subtype.val hpu
  · show (ℰ (p, projIcc (-1) 1 _ ((1 - 1) * u)) : N) = p
    rw [sub_self, zero_mul, projIcc_of_mem _ (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)]
    exact hℰ0 p
  · rintro _ ⟨t, ht, rfl⟩
    have hs : P.sign (f t) = (1 - t) * P.sign y := by
      show P.sign (ℰ (p, _) : N) = _
      rw [hℰs, hval t ht, hu]
    have hpart : part P a (f t) = (1 - t) * part P a y := by
      rw [part, hs, part]
      ring
    refine ⟨⟨(ℰ _).2.1, ?_⟩, fun hW' => ?_⟩
    · rw [hpa, ← mul_assoc, hba, hpart]
      nlinarith [ht.2]
    · have := part_eq_of_mem_rim ha (hW.1 hW')
      rw [hpart] at this
      nlinarith [ht.1, ht.2]

end FloerLinks.Detection.Collar

end
