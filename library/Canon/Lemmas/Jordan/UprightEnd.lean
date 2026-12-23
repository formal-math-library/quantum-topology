/-
An arc that ends on the real axis is made vertical near its end.
-/
import Canon.Lemmas.Jordan.ConvexCrosscut
import Canon.Lemmas.MarkedSurface.GeneralPosition.TransverseArc
import Mathlib.Analysis.Complex.Convex

/-!
# Upright ends

An arc in the lower half plane that ends on the real axis becomes vertical near its end by a
homeomorphism of the plane that moves only points of the lower half plane close to the end.

## Main results

* `Jordan.exists_homeomorph_upright`
-/

open Set Metric

namespace Jordan

/-- **Upright ends.** -/
theorem exists_homeomorph_upright {A B : Set ℂ} {c k : ℂ} (hA : IsArc A c k) (hk : k.im = 0)
    (hneg : ∀ z ∈ A, z ≠ k → z.im < 0) (hB : IsClosed B) (hkB : k ∉ B) :
    ∃ φ : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.im → φ z = z) ∧ (∀ z ∈ B, φ z = z) ∧
      ∃ η > 0, ∀ z ∈ φ '' A, -η ≤ z.im → z.re = k.re := by
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, closedBall k r ⊆ (B ∪ {c})ᶜ :=
    nhds_basis_closedBall.mem_iff.1 ((hB.union isClosed_singleton).isOpen_compl.mem_nhds
      fun h => h.elim hkB hA.ne.symm)
  -- the first point of the arc on the circle about its end
  obtain ⟨u, hu, A₁, A₂, hA₁, hA₁u, hun, hA₂, hint, hui⟩ := hA.symm.exists_first_mem_union
    (F := (ball k r)ᶜ) isOpen_ball.isClosed_compl (fun h => h (mem_ball_self hr))
    ⟨c, hA.left_mem, fun h => hball (ball_subset_closedBall h) (Or.inr rfl)⟩
  have hur : dist u k = r := by
    rw [interior_compl, closure_ball k hr.ne', notMem_compl_iff] at hui
    exact le_antisymm hui (not_lt.1 hu)
  have huk : u ≠ k := fun h => by rw [h, dist_self] at hur; exact hr.ne hur
  have huA : u ∈ A := hun ▸ Or.inl hA₁.right_mem
  have hum : u.im < 0 := hneg u huA huk
  set C : Set ℂ := closedBall k r ∩ {z | z.im ≤ 0} with hC
  have hCc : Convex ℝ C := (convex_closedBall k r).inter (convex_halfSpace_im_le 0)
  have hCk : IsCompact C := (isCompact_closedBall k r).inter_right
    (isClosed_le Complex.continuous_im continuous_const)
  have hCi : ball k r ∩ {z | z.im < 0} ⊆ interior C := interior_maximal
    (inter_subset_inter ball_subset_closedBall fun z (hz : z.im < 0) => hz.le)
    (isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const))
  have hCi' : interior C ⊆ ball k r ∩ {z | z.im < 0} := by
    rw [hC, interior_inter, interior_closedBall _ hr.ne', Complex.interior_setOfPred_im_le]
  have hkC : k ∈ C := ⟨mem_closedBall_self hr.le, hk.le⟩
  have huC : u ∈ C := ⟨hur.le, hum.le⟩
  have hfr : ∀ z ∈ C, z ∉ interior C → z ∈ frontier C := fun z hz hzi =>
    ⟨subset_closure hz, hzi⟩
  have hkf : k ∈ frontier C := hfr k hkC fun h => (hCi' h).2.ne hk
  have huf : u ∈ frontier C := hfr u huC fun h => (mem_ball.1 (hCi' h).1).ne hur
  have hA₁C : A₁ ⊆ interior C ∪ {k, u} := by
    intro z hz
    by_cases hzk : z = k
    · exact Or.inr (Or.inl hzk)
    by_cases hzu : z = u
    · exact Or.inr (Or.inr hzu)
    refine Or.inl (hCi ⟨by_contra fun h => hzu ?_, hneg z (hun ▸ Or.inl hz) hzk⟩)
    have : z ∈ A₁ ∩ (ball k r)ᶜ := ⟨hz, h⟩
    rwa [hA₁u] at this
  -- the new arc starts vertically
  set m : ℂ := ⟨k.re, -(r / 2)⟩ with hm
  have hmk : m - k = ⟨0, -(r / 2)⟩ := Complex.ext (by simp [hm]) (by simp [hm, hk])
  have hmC : m ∈ interior C := by
    refine hCi ⟨?_, by simp [hm, hr]⟩
    rw [mem_ball, dist_eq_norm, hmk]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [abs_zero, zero_add, abs_neg, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hkm : k ≠ m := fun h => (hCi' (h ▸ hmC)).2.ne hk
  have hmu : m ≠ u := fun h => (mem_ball.1 (hCi' (h ▸ hmC)).1).ne hur
  have hvert : ∀ z ∈ segment ℝ k m, z.re = k.re ∧ -(r / 2) ≤ z.im := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    obtain rfl : a = 1 - b := by linarith
    simp only [hm, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      hk]
    constructor
    · ring
    · nlinarith
  have hL : IsArc (segment ℝ k m ∪ segment ℝ m u) k u := by
    refine (isArc_segment hkm).union (isArc_segment hmu) (Subset.antisymm ?_
      (singleton_subset_iff.2 ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩))
    rintro z ⟨hz, hz'⟩
    obtain ⟨h1, h2⟩ := hvert z hz
    rw [segment_eq_image'] at hz'
    obtain ⟨t, ⟨ht, -⟩, rfl⟩ := hz'
    simp only [hm, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      Complex.sub_re, Complex.sub_im, add_eq_left, mul_eq_zero, sub_eq_zero] at h1 h2
    rcases h1 with rfl | h1
    · simp
    have h3 : u.im = -r := by
      rw [dist_eq_norm, ← Complex.abs_im_eq_norm.2 (by simp [h1]), Complex.sub_im, hk, sub_zero,
        abs_of_neg hum] at hur
      linarith
    rcases ht.eq_or_lt with rfl | ht
    · simp
    · exact absurd h2 (by rw [h3]; nlinarith)
  have hLC : segment ℝ k m ∪ segment ℝ m u ⊆ interior C ∪ {k, u} := by
    rintro z (hz | hz) <;> rw [← insert_endpoints_openSegment] at hz
    · rcases hz with rfl | rfl | hz
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hmC
      · exact Or.inl (hCc.openSegment_closure_interior_subset_interior (subset_closure hkC) hmC hz)
    · rcases hz with rfl | rfl | hz
      · exact Or.inl hmC
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (hCc.openSegment_interior_closure_subset_interior hmC (subset_closure huC) hz)
  obtain ⟨φ, hφ, hφA⟩ := exists_homeomorph_crosscut_of_convex hCc hCk hA₁ hL hkf huf hA₁C hLC
  refine ⟨φ, fun z hz => hφ z fun h => (hCi' h).2.not_ge hz, fun z hz => hφ z fun h =>
    hball (ball_subset_closedBall (hCi' h).1) (Or.inl hz), ?_⟩
  have hφneg : ∀ z : ℂ, z.im < 0 → (φ z).im < 0 := fun z hz => by
    by_contra h
    have h1 := φ.injective (hφ (φ z) fun h' => h (hCi' h').2)
    rw [h1] at h
    exact h hz
  -- the rest of the arc stays away from the real axis
  have hW : IsCompact (φ '' A₂ ∪ segment ℝ m u) := by
    refine ((hA.isCompact.of_isClosed_subset hA₂ (hun ▸ subset_union_right)).image
      φ.continuous).union ?_
    exact (isArc_segment hmu).isCompact
  obtain ⟨w, hw, hmax⟩ := hW.exists_isMaxOn ⟨m, Or.inr (left_mem_segment ℝ _ _)⟩
    Complex.continuous_im.continuousOn
  have hwneg : w.im < 0 := by
    rcases hw with ⟨z, hz, rfl⟩ | hw
    · refine hφneg z (hneg z (hun ▸ Or.inr hz) fun h => huk ?_)
      have : k ∈ A₁ ∩ A₂ := ⟨hA₁.left_mem, h ▸ hz⟩
      rw [hint] at this
      exact this.symm
    · exact (convex_halfSpace_im_lt 0).segment_subset (hCi' hmC).2 hum hw
  refine ⟨-w.im / 2, by linarith, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ hzη
  rw [← hun] at hz
  have hzW : φ z ∉ φ '' A₂ ∪ segment ℝ m u := fun h => by
    have : (φ z).im ≤ w.im := hmax h
    linarith
  rcases hz with hz | hz
  · have : φ z ∈ segment ℝ k m ∪ segment ℝ m u := hφA ▸ mem_image_of_mem φ hz
    exact (hvert _ (this.resolve_right fun h => hzW (Or.inr h))).1
  · exact absurd (Or.inl (mem_image_of_mem φ hz)) hzW

end Jordan
