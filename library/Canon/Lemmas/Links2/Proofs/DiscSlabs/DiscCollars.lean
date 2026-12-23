/-
Disjoint discs in the plane and in the sphere have disjoint collars.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.AnnulusFilling
import Canon.Lemmas.Jordan.LineGerm
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Other.Proofs.Lemmas.Topology.DisjointNeighbourhoods

/-!
# Collars of disjoint discs

Finitely many disjoint closed discs are embedded in a surface, inside an open subset homeomorphic to
the plane.  By the Schoenflies theorem each of them is a round disc in suitable coordinates of the
plane, so the circles around it form a collar outside the disc, and thin collars are disjoint.

## Main results

* `Published2.Links.DiscSlabs.exists_homeomorph_discs`: disjoint discs of the plane are round discs
  that can be enlarged.
* `Published2.Links.DiscSlabs.exists_disc_collars`: disjoint discs have disjoint collars.
-/

open Set Metric Topology Function

noncomputable section

namespace Published2.Links.DiscSlabs

/-- Disjoint discs in the plane are images of the unit disc under homeomorphisms of the plane, which
prolong the given parameters of the boundary circles, and slightly larger discs are still
disjoint. -/
theorem exists_homeomorph_discs {ι : Type*} [Finite ι] {g : ι → ℂ → ℂ}
    (hg : ∀ i, ContinuousOn (g i) (closedBall 0 1)) (hi : ∀ i, InjOn (g i) (closedBall 0 1))
    (hd : Pairwise fun i j => Disjoint (g i '' closedBall 0 1) (g j '' closedBall 0 1)) :
    ∃ (H : ι → ℂ ≃ₜ ℂ) (r : ι → ℝ), (∀ i, 1 < r i) ∧ (∀ i, ∀ z ∈ sphere (0 : ℂ) 1, H i z = g i z) ∧
      (∀ i, H i '' ball 0 1 = g i '' ball 0 1) ∧
      Pairwise fun i j => Disjoint (H i '' closedBall 0 (r i)) (H j '' closedBall 0 (r j)) := by
  have hJ : Jordan.IsJordanCurve (sphere (0 : ℂ) 1) := Jordan.isJordanCurve_sphere one_pos
  have hcell : Jordan.cell (sphere (0 : ℂ) 1) = closedBall 0 1 := Jordan.cell_sphere one_pos
  have hH (i : ι) : ∃ H : ℂ ≃ₜ ℂ, EqOn H (g i) (sphere 0 1) ∧ H '' ball 0 1 = g i '' ball 0 1 := by
    have hJi := Jordan.image_cell_eq hJ (hcell ▸ hg i) (hcell ▸ hi i)
    obtain ⟨H, hH⟩ := Jordan.exists_homeomorph_plane hJ hJi.1 ((hg i).mono sphere_subset_closedBall)
      ((hi i).mono sphere_subset_closedBall) rfl
    refine ⟨H, hH, ?_⟩
    have h1 : H '' closedBall 0 1 = g i '' closedBall 0 1 := by
      rw [← hcell, hJi.2, ← hH.image_eq, Jordan.cell_image]
    have h2 : H '' sphere 0 1 = g i '' sphere 0 1 := hH.image_eq
    rw [← closedBall_sdiff_sphere, image_sdiff H.injective, h1, h2,
      (hi i).image_sdiff_subset sphere_subset_closedBall]
  choose H hHs hHb using hH
  have hHc (i : ι) : H i '' closedBall 0 1 = g i '' closedBall 0 1 := by
    rw [← ball_union_sphere, image_union, image_union, hHb, (hHs i).image_eq]
  obtain ⟨O, hO, hOd⟩ := Canon.exists_pairwise_disjoint_open
    (fun i => (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hg i)) hd
  have hr (i : ι) : ∃ r, 1 < r ∧ H i '' closedBall 0 r ⊆ O i := by
    obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
      ((hO i).1.preimage (H i).continuous) (image_subset_iff.1 ((hHc i).trans_subset (hO i).2))
    rw [cthickening_closedBall hδ.le zero_le_one] at h
    exact ⟨δ + 1, lt_add_of_pos_left 1 hδ, image_subset_iff.2 h⟩
  choose r hr hrO using hr
  exact ⟨H, r, hr, hHs, hHb, fun i j hij => (hOd hij).mono (hrO i) (hrO j)⟩

/-- **Collars of discs.** Finitely many disjoint closed discs `f i` lie in an open subset of a space
that is homeomorphic to the plane.  Then their boundary circles have disjoint collars `c i` that
start at the circles, avoid the open discs, and are open, without their outer circles, in the
complement of the open discs. -/
theorem exists_disc_collars {S ι : Type*} [TopologicalSpace S] [Finite ι] {q : ℂ → S}
    (hq : IsOpenEmbedding q) {f : ι → ℂ → S} (hf : ∀ i, ContinuousOn (f i) (closedBall 0 1))
    (hfq : ∀ i, MapsTo (f i) (closedBall 0 1) (range q))
    (hinj : ∀ {i j z w}, z ∈ closedBall (0 : ℂ) 1 → w ∈ closedBall (0 : ℂ) 1 → f i z = f j w →
      i = j ∧ z = w) :
    ∃ c : ι → ℂ × ℝ → S, (∀ i, Continuous (c i)) ∧
      (∀ {i j a b}, a ∈ sphere (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 → b ∈ sphere (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 →
        c i a = c j b → i = j ∧ a = b) ∧
      (∀ i, ∀ θ ∈ sphere (0 : ℂ) 1, c i (θ, 0) = f i θ) ∧
      (∀ i, MapsTo (c i) (sphere 0 1 ×ˢ Icc 0 1) (⋃ j, f j '' ball 0 1)ᶜ) ∧
      ∀ i, ∃ W, IsOpen W ∧ c i '' (sphere 0 1 ×ˢ Ico 0 1) = W \ ⋃ j, f j '' ball 0 1 := by
  -- the discs in the coordinates of the plane
  have hg (i : ι) : ∃ g : ℂ → ℂ, ∀ z ∈ closedBall (0 : ℂ) 1, q (g z) = f i z :=
    ⟨fun z => invFun q (f i z), fun z hz => invFun_eq (hfq i hz)⟩
  choose g hg using hg
  obtain ⟨H, r, hr, hHs, hHb, hd⟩ := exists_homeomorph_discs (g := g)
    (fun i => hq.isInducing.continuousOn_iff.2 ((hf i).congr (hg i)))
    (fun i z hz w hw h =>
      (hinj hz hw ((hg i z hz).symm.trans ((congrArg q h).trans (hg i w hw)))).2)
    fun i j hij => Set.disjoint_left.2 <| by
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
      exact hij (hinj hz hw ((hg i z hz).symm.trans ((congrArg q h.symm).trans (hg j w hw)))).1
  have hball (i : ι) : f i '' ball 0 1 = q '' (H i '' ball 0 1) := by
    rw [hHb, ← image_comp]
    exact image_congr fun z hz => (hg i z (ball_subset_closedBall hz)).symm
  let s (i : ι) (a : ℂ × ℝ) : ℂ := (1 + (r i - 1) * a.2 : ℝ) • a.1
  have hs {i : ι} {a : ℂ × ℝ} (ha : a ∈ sphere (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) :
      ‖s i a‖ = 1 + (r i - 1) * a.2 := by
    have h0 : 0 ≤ (r i - 1) * a.2 := mul_nonneg (sub_nonneg.2 (hr i).le) ha.2.1
    rw [norm_smul, mem_sphere_zero_iff_norm.1 ha.1, mul_one, Real.norm_of_nonneg (by linarith)]
  have hsr {i : ι} {a : ℂ × ℝ} (ha : a ∈ sphere (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) :
      s i a ∈ closedBall 0 (r i) := by
    rw [mem_closedBall_zero_iff, hs ha]
    nlinarith [hr i, ha.2.2]
  have hoff (i : ι) : MapsTo (fun a => q (H i (s i a))) (sphere 0 1 ×ˢ Icc 0 1)
      (⋃ j, f j '' ball 0 1)ᶜ := by
    intro a ha
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    intro j hj
    rw [hball] at hj
    obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := hj
    have h := hq.injective h
    obtain rfl : i = j := by_contra fun hij => Set.disjoint_left.1 (hd hij) ⟨_, hsr ha, rfl⟩
      ⟨w, ball_subset_closedBall (ball_subset_ball (hr j).le hw), h⟩
    rw [(H i).injective h, mem_ball_zero_iff, hs ha] at hw
    nlinarith [hr i, ha.2.1]
  refine ⟨fun i a => q (H i (s i a)), fun i => ?_, fun {i j a b} ha hb h => ?_, fun i θ hθ => ?_,
    hoff, fun i => ⟨q '' (H i '' ball 0 (r i)), ?_, Subset.antisymm ?_ ?_⟩⟩
  · exact hq.continuous.comp ((H i).continuous.comp (by fun_prop))
  · have h := hq.injective h
    obtain rfl : i = j := by_contra fun hij =>
      Set.disjoint_left.1 (hd hij) ⟨_, hsr ha, rfl⟩ ⟨_, hsr hb, h.symm⟩
    have h := (H i).injective h
    have h2 : a.2 = b.2 := by
      have := congrArg norm h
      rw [hs ha, hs hb, add_right_inj] at this
      exact mul_left_cancel₀ (sub_pos.2 (hr i)).ne' this
    refine ⟨rfl, Prod.ext ?_ h2⟩
    have h0 : 0 ≤ (r i - 1) * b.2 := mul_nonneg (sub_nonneg.2 (hr i).le) hb.2.1
    simp only [s, h2] at h
    exact smul_right_injective ℂ (by linarith : (1 + (r i - 1) * b.2 : ℝ) ≠ 0) h
  · simp only [s, mul_zero, add_zero, one_smul, hHs i θ hθ]
    exact hg i θ (sphere_subset_closedBall hθ)
  · exact hq.isOpenMap _ ((H i).isOpenMap _ isOpen_ball)
  · rintro _ ⟨a, ha, rfl⟩
    have ha' : a ∈ sphere (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨ha.1, Ico_subset_Icc_self ha.2⟩
    refine ⟨⟨_, ⟨_, ?_, rfl⟩, rfl⟩, hoff i ha'⟩
    rw [mem_ball_zero_iff, hs ha']
    nlinarith [hr i, ha.2.2]
  · rintro _ ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, hn⟩
    have h1 : 1 ≤ ‖z‖ := not_lt.1 fun h => hn (mem_iUnion.2 ⟨i, (hball i).superset
      ⟨_, ⟨z, mem_ball_zero_iff.2 h, rfl⟩, rfl⟩⟩)
    have hr' : 0 < r i - 1 := sub_pos.2 (hr i)
    refine ⟨((‖z‖⁻¹ : ℝ) • z, (‖z‖ - 1) / (r i - 1)), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
    · exact div_nonneg (sub_nonneg.2 h1) hr'.le
    · rw [div_lt_one hr']
      linarith [mem_ball_zero_iff.1 hz]
    · have : s i ((‖z‖⁻¹ : ℝ) • z, (‖z‖ - 1) / (r i - 1)) = z := by
        simp only [s]
        rw [mul_div_cancel₀ _ hr'.ne', add_sub_cancel, smul_smul, mul_inv_cancel₀ (by linarith),
          one_smul]
      simp only [this]

end Published2.Links.DiscSlabs
