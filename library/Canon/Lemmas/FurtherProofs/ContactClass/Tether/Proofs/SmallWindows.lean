/-
Frames with small windows whose connected set shrinks.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.ThinFrame
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.ShrinkingSet
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.TetherShrinks

/-!
# Small windows

The windows of a frame are scaled down until they miss its connected set, and the corners of the
small windows are joined to this set by segments of the diagonals of the large ones.  The connected
set of the new frame meets the small squares in the two corners only, and it shrinks to that of the
old frame.

## Main results

* `FurtherProofs.ContactClass.IsWindow.exists_scaled`: windows are scaled down.
* `FurtherProofs.ContactClass.IsFrame.exists_shrinksTo`: the frame with small windows.
-/

open Set Filter Function Metric Topology FloerAnalysis HeegaardFloer
open Complex (I)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **A smooth window is scaled down.** -/
theorem IsWindow.exists_scaled {Ψ : OpenPartialHomeomorph S ℂ} (h : IsWindow Ψ)
    (hd : BP.IsDisc Ψ.symm (ball 0 1)) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ∃ Ψ' : OpenPartialHomeomorph S ℂ, IsWindow Ψ' ∧ BP.IsDisc Ψ'.symm (ball 0 1) ∧
      ∀ w, Ψ'.symm w = Ψ.symm (r * w) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.1.ne'
  set Ψ' : OpenPartialHomeomorph S ℂ :=
    (Ψ.symm.restrOpen (ball 0 r) isOpen_ball).symm.transHomeomorph
      (Homeomorph.mulLeft₀ ((r : ℂ)⁻¹) (inv_ne_zero hr0)) with hΨ'
  have hs : ∀ w, Ψ'.symm w = Ψ.symm (r * w) := fun w => by simp [hΨ']
  have hv : ∀ p, Ψ' p = (r : ℂ)⁻¹ * Ψ p := fun p => by simp [hΨ']
  have hball : ∀ w ∈ ball (0 : ℂ) 1, (r : ℂ) * w ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    nlinarith [norm_nonneg w, hr.1, hr.2]
  have ht : Ψ'.target = ball 0 1 := by
    have h1 : Ψ'.target = {w | (r : ℂ) * w ∈ ball (0 : ℂ) 1 ∩ ball 0 r} := by
      ext w
      simp [hΨ', h.target_eq]
    ext w
    rw [h1]
    refine ⟨fun h => ?_, fun h => ⟨hball w h, ?_⟩⟩
    · have h2 := mem_ball_zero_iff.1 h.2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le] at h2
      exact mem_ball_zero_iff.2 ((mul_lt_iff_lt_one_right hr.1).1 h2)
    · rw [mem_ball_zero_iff] at h ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact mul_lt_of_lt_one_right hr.1 h
  have hm : ContDiff ℝ ∞ fun w : ℂ => (r : ℂ) * w := contDiff_const.mul contDiff_id
  have hd' : BP.IsDisc Ψ'.symm (ball 0 1) := by
    refine ⟨isOpen_ball, ?_, ?_, fun w hw => ?_⟩
    · exact (hd.contMDiffOn.comp hm.contMDiff.contMDiffOn hball).congr fun w _ => hs w
    · exact ht ▸ Ψ'.symm.injOn
    · rw [show (Ψ'.symm : ℂ → S) = Ψ.symm ∘ fun w : ℂ => (r : ℂ) * w from funext hs]
      have h1 : HasFDerivAt (fun w : ℂ => (r : ℂ) * w) ((r : ℂ) • ContinuousLinearMap.id ℂ ℂ) w :=
        (hasFDerivAt_id w).const_mul (r : ℂ)
      refine BP.det_mfderiv_comp_pos (hm.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        (hd.mdifferentiableAt (hball w hw)) (BP.det_mfderiv_pos_of_complex
          h1.differentiableAt.mdifferentiableAt ?_) (hd.det_pos _ (hball w hw))
      have h2 : Injective (fderiv ℂ (fun w : ℂ => (r : ℂ) * w) w) := fun u v huv => by
        simpa [h1.fderiv, hr.1.ne'] using huv
      rw [mfderiv_eq_fderiv]
      exact h2
  refine ⟨Ψ', ⟨ht, ?_, hd'.contMDiffOn.of_le (by simp), hd'.det_pos⟩, hd', hs⟩
  have h1 : Ψ'.source ⊆ Ψ.source := fun p hp => by
    simp only [hΨ', OpenPartialHomeomorph.transHomeomorph_source] at hp
    exact hp.1
  exact ((contDiff_const.mul contDiff_id).contMDiff.comp_contMDiffOn
    (h.contMDiffOn.mono h1)).congr fun p _ => hv p

variable [RiemannSurface S] {κ : Type*} {L : Set S} {Ψ : κ → OpenPartialHomeomorph S ℂ}

/-- **The frame with small windows.**  The windows, which are smooth and disjoint and have their
centres off the connected set `L`, are scaled by `r`.  Segments in the windows that miss their axes
join the corners of the new squares to `L`. -/
theorem IsFrame.exists_shrinksTo [Finite κ] (hF : IsFrame L Ψ)
    (hd : ∀ k, BP.IsDisc (Ψ k).symm (ball 0 1))
    (hΨ : Pairwise fun k l => Disjoint (Ψ k).source (Ψ l).source) (h0 : ∀ k, (Ψ k).symm 0 ∉ L) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∃ (Z : Set S) (Ψ' : κ → OpenPartialHomeomorph S ℂ), IsFrame Z Ψ' ∧
      (∀ k, BP.IsDisc (Ψ' k).symm (ball 0 1)) ∧ (∀ k w, (Ψ' k).symm w = (Ψ k).symm (r * w)) ∧
      L ⊆ Z ∧ ShrinksTo Z L ∧
      (∀ p ∈ Z, p ∈ L ∨ ∃ k, p ∈ (Ψ k).source ∧ (Ψ k p).re ≠ 0 ∧ (Ψ k p).im ≠ 0) ∧
      (∀ k, Z ∩ square (Ψ' k) ⊆ {corner (Ψ' k) 1, corner (Ψ' k) (-1)}) ∧
      Pairwise fun k l => Disjoint (square (Ψ' k)) (square (Ψ' l)) := by
  -- the small windows miss the connected set
  obtain ⟨δ, hδ, hδL⟩ : ∃ δ > 0, ∀ w : ℂ, ‖w‖ < δ → ∀ k, (Ψ k).symm w ∉ L := by
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ k, (Ψ k).symm w ∉ L := eventually_all.2 fun k =>
      ((hd k).contMDiffOn.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).eventually
        (hF.isClosed.isOpen_compl.mem_nhds (h0 k))
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨δ, hδ, fun w hw => h2 (by simpa using hw)⟩
  set r := min δ 1
  have hr : r ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hδ one_pos, min_le_right _ _⟩
  choose Ψ' hwin hdisc hsymm using fun k => (hF.isWindow k).exists_scaled (hd k) hr
  -- the halves of the diagonals
  set v : Bool → ℂ := fun b => cond b 1 (-1) * ((1 + I) / 2) with hv
  set s : Bool → ℝ := fun b => cond b (1 / 2) (-(1 / 2)) with hs
  have hvs : ∀ b, v b = ⟨s b, s b⟩ := by
    rintro (_ | _) <;> apply Complex.ext <;> simp [hv, hs]
  have hs2 : ∀ b, |s b| = 1 / 2 := by rintro (_ | _) <;> norm_num [hs]
  have hre : ∀ b (t : ℝ), ((t : ℂ) * v b).re = t * s b ∧ ((t : ℂ) * v b).im = t * s b :=
    fun b t => by simp [hvs]
  have hseg : ∀ b, ∀ z ∈ segment ℝ (r * v b) (v b), ∃ t ∈ Icc r 1, z = (t : ℂ) * v b := by
    rintro b _ ⟨x, y, hx, hy, hxy, rfl⟩
    refine ⟨x * r + y, ⟨?_, ?_⟩, ?_⟩
    · nlinarith [hr.2]
    · nlinarith [hr.2]
    · simp only [Complex.real_smul]
      push_cast
      ring
  have hvb : ∀ b, ∀ t ∈ Icc r 1, (t : ℂ) * v b ∈ ball (0 : ℂ) 1 := fun b t ht => by
    have h1 : |t * s b| ≤ 7 / 10 := by
      rw [abs_mul, hs2, abs_of_pos (hr.1.trans_le ht.1)]
      linarith [ht.2]
    have h2 := mem_ball_of_abs_le norm_one h1 h1
    rwa [one_mul, show ((t * s b : ℝ) + (t * s b : ℝ) * I : ℂ) = t * v b by
      rw [hvs]; apply Complex.ext <;> simp] at h2
  have hsub : ∀ b, segment ℝ (r * v b) (v b) ⊆ ball 0 1 := fun b z hz => by
    obtain ⟨t, ht, rfl⟩ := hseg b z hz
    exact hvb b t ht
  choose c hc hcL hcf using fun i : κ × Bool => exists_segment_first
    ((hd i.1).contMDiffOn.continuousOn.mono (hsub i.2)) hF.isClosed (by
      rcases i with ⟨k, _ | _⟩
      exacts [(hF.corner_mem k).2, (hF.corner_mem k).1])
  have hcs : ∀ i, segment ℝ (c i) (r * v i.2) ⊆ segment ℝ (r * v i.2) (v i.2) := fun i =>
    (convex_segment _ _).segment_subset (hc i) (left_mem_segment ℝ _ _)
  have hcont : ∀ i, ContinuousOn (Ψ i.1).symm (segment ℝ (c i) (r * v i.2)) := fun i =>
    (hd i.1).contMDiffOn.continuousOn.mono ((hcs i).trans (hsub i.2))
  have hmem : ∀ i, ∀ p ∈ (Ψ i.1).symm '' segment ℝ (c i) (r * v i.2),
      p ∈ (Ψ i.1).source ∧ ∃ t ∈ Icc r 1, Ψ i.1 p = (t : ℂ) * v i.2 := by
    rintro i _ ⟨z, hz, rfl⟩
    have h1 : z ∈ (Ψ i.1).target := (hF.isWindow i.1).target_eq ▸ hsub i.2 (hcs i hz)
    rw [(Ψ i.1).right_inv h1]
    exact ⟨(Ψ i.1).map_target h1, hseg _ _ (hcs i hz)⟩
  have hsq : ∀ k, ∀ p ∈ square (Ψ' k), p ∈ (Ψ k).source ∧ p ∉ L ∧ |(Ψ k p).re| ≤ r / 2 := by
    rintro k _ ⟨w, ⟨hw, hw'⟩, rfl⟩
    have h1 : ‖w‖ < 1 := mem_ball_zero_iff.1 (by
      simpa using mem_ball_of_abs_le norm_one (hw.trans (by norm_num)) (hw'.trans (by norm_num)))
    have h2 : ‖(r : ℂ) * w‖ < r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact mul_lt_of_lt_one_right hr.1 h1
    have h3 : (r : ℂ) * w ∈ (Ψ k).target :=
      (hF.isWindow k).target_eq ▸ mem_ball_zero_iff.2 (h2.trans_le hr.2)
    rw [hsymm, (Ψ k).right_inv h3, Complex.re_ofReal_mul, abs_mul, abs_of_pos hr.1]
    exact ⟨(Ψ k).map_target h3, hδL _ (h2.trans_le (min_le_left _ _)) k, by nlinarith [hr.1]⟩
  refine ⟨r, hr, L ∪ ⋃ i : κ × Bool, (Ψ i.1).symm '' segment ℝ (c i) (r * v i.2), Ψ',
    ⟨hF.isClosed.union (isClosed_iUnion_of_finite fun i => ?_), isPathConnected_union_iUnion
      hF.isPathConnected (fun i => ?_) fun i => ⟨_, hcL i, mem_image_of_mem _
        (left_mem_segment ℝ _ _)⟩, hwin, fun k => ⟨Or.inr (mem_iUnion.2 ⟨(k, true), _,
          right_mem_segment ℝ _ _, (hsymm k _).symm⟩), Or.inr (mem_iUnion.2 ⟨(k, false), _,
          right_mem_segment ℝ _ _, (hsymm k _).symm⟩)⟩⟩, hdisc, hsymm, subset_union_left,
    shrinksTo_union_segments (ψ := fun i : κ × Bool => (Ψ i.1).symm) (O := fun _ => ball (0 : ℂ) 1)
      (p := c) (q := fun i => r * v i.2) hF.isClosed (fun i => hd i.1)
      (fun i => (hcs i).trans (hsub i.2)) (fun i => ?_) ?_, ?_, ?_, ?_⟩
  · refine (IsCompact.image_of_continuousOn ?_ (hcont i)).isClosed
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  · exact ((convex_segment _ _).isPathConnected ⟨_, left_mem_segment ℝ _ _⟩).image' (hcont i)
  · refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨hcL i, mem_image_of_mem _
      (left_mem_segment ℝ _ _)⟩)
    rintro _ ⟨hp, z, hz, rfl⟩
    rw [hcf i z (segment_symm ℝ (c i) _ ▸ hz) hp, mem_singleton_iff]
  · rintro ⟨k, b⟩ ⟨l, b'⟩ hne
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨h1, t, ht, h2⟩ := hmem _ p hp
    obtain ⟨h1', t', ht', h2'⟩ := hmem _ p hp'
    obtain rfl : k = l := by_contra fun h => disjoint_left.1 (hΨ h) h1 h1'
    have h3 := congrArg Complex.re (h2.symm.trans h2')
    rw [(hre b t).1, (hre b' t').1] at h3
    rcases b with _ | _ <;> rcases b' with _ | _
    · exact hne rfl
    · simp only [hs, cond_true, cond_false] at h3
      linarith [hr.1, ht.1, ht'.1]
    · simp only [hs, cond_true, cond_false] at h3
      linarith [hr.1, ht.1, ht'.1]
    · exact hne rfl
  · rintro p (hp | hp)
    · exact Or.inl hp
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      obtain ⟨h1, t, ht, h2⟩ := hmem i p hi
      have h3 : t * s i.2 ≠ 0 := mul_ne_zero (hr.1.trans_le ht.1).ne' fun h => by
        simpa [h] using hs2 i.2
      exact Or.inr ⟨i.1, h1, by rwa [h2, (hre _ _).1], by rwa [h2, (hre _ _).2]⟩
  · rintro k p ⟨hp | hp, hps⟩
    · exact absurd hp (hsq k p hps).2.1
    · obtain ⟨⟨l, b⟩, hi⟩ := mem_iUnion.1 hp
      obtain ⟨h1, t, ht, h2⟩ := hmem _ p hi
      obtain ⟨h3, -, h4⟩ := hsq k p hps
      obtain rfl : k = l := by_contra fun h => disjoint_left.1 (hΨ h) h3 h1
      rw [h2, (hre _ _).1, abs_mul, hs2, abs_of_pos (hr.1.trans_le ht.1)] at h4
      obtain rfl : t = r := by linarith [ht.1]
      have h5 : p = corner (Ψ' k) (cond b 1 (-1)) := by
        rw [corner, hsymm, ← (Ψ k).left_inv h1, h2]
      rcases b with _ | _
      exacts [Or.inr h5, Or.inl h5]
  · exact fun k l hkl => (hΨ hkl).mono (fun p hp => (hsq k p hp).1) fun p hp => (hsq l p hp).1

end FurtherProofs.ContactClass

end
