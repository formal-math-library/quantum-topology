/-
Lemmas only: a map to the circle of the complement of a link that is the angle in the tubes gives a
link exterior.
-/
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceExists
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.EulerBound
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Sheet

/-!
# Link exteriors from angle maps

A smooth map to the circle of the complement of a link, the angle of the discs inside radius two
and regular at its value one in the exterior, continues over the cores to a sheet of the exterior
of the tubes, with the same level one.

## Main results

* `FloerLinks.GrigsbyNi.exists_isLinkExterior_of_angle`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Canon.Sutured Manifold3.DoubleSum
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

variable {m : ℕ} {L : Link (𝓡 3) SphereThree m}

/-- **An angle map gives a link exterior with its Euler bound.** -/
theorem exists_isLinkExterior_of_angle (T : Tube L) {φ : SphereThree → ℂ}
    (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ (L.complement : Set SphereThree))
    (hn : ∀ x ∈ (L.complement : Set SphereThree), ‖φ x‖ = 1)
    (hang : ∀ i θ, ∀ w : ℂ, w ≠ 0 → ‖w‖ < 2 → φ (T i (θ, w)) = w / (‖w‖ : ℂ))
    (hreg : ∀ x ∈ (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ, φ x = 1 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0)
    {a : ℕ} (ha : EulerBound {x | x ∈ (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ ∧ φ x = 1} a) :
    ∃ (P : Piece SphereThree) (φ' : SphereThree → ℂ),
      Detection.IsLinkExterior L T.circleTube P φ' ∧ EulerBound (sheet P.height φ') a := by
  classical
  obtain ⟨g, hg, hgv⟩ := Detection.exists_contDiff_angle
  obtain ⟨P, hside, hh, hfar, hsign, hfill⟩ := Detection.exists_exteriorPiece T
  let ι : {q : Fin m × Circle × ℂ // ‖q.2.2‖ < 1} → SphereThree := fun q =>
    T.circleTube q.1.1 q.1.2
  have hι : Injective ι := by
    rintro ⟨⟨i, p⟩, -⟩ ⟨⟨j, q⟩, -⟩ (h : T.circleTube i p = T.circleTube j q)
    rcases eq_or_ne i j with rfl | hij
    · obtain rfl := T.injective_circleTube i h
      rfl
    · exact absurd ⟨q, h.symm⟩ (disjoint_left.1 (T.disjoint_range_circleTube hij) ⟨p, rfl⟩)
  set φ' : SphereThree → ℂ := extend ι (fun q => g q.1.2.2) φ with hφ'
  have hin : ∀ i p, ‖p.2‖ < 1 → φ' (T.circleTube i p) = g p.2 := fun i p hp =>
    hι.extend_apply _ φ ⟨(i, p), hp⟩
  have hangc : ∀ i z, ∀ w : ℂ, w ≠ 0 → ‖w‖ < 2 → φ (T.circleTube i (z, w)) = w / (‖w‖ : ℂ) :=
    fun i z w h0 h2 => hang i _ w h0 h2
  set U := (⋃ i, T.circleTube i '' (univ ×ˢ closedBall 0 (1 / 2)))ᶜ
  have hU : IsOpen U := (isClosed_iUnion_of_finite fun i => ((isCompact_univ.prod
    (isCompact_closedBall (0 : ℂ) _)).image
      (T.isOpenEmbedding_circleTube i).continuous).isClosed).isOpen_compl
  have hUc : U ⊆ (L.complement : Set SphereThree) := fun x hx =>
    (L.mem_complement x).2 fun i θ h => hx (mem_iUnion.2 ⟨i, (Circle.exp θ, 0),
      ⟨trivial, mem_closedBall_self (by norm_num)⟩, by rw [T.circleTube_exp, T.core, h]⟩)
  have hout : ∀ x ∈ U, φ' x = φ x := fun x hx => by
    by_cases h : x ∈ range ι
    · obtain ⟨⟨⟨i, z, w⟩, hw⟩, rfl⟩ := h
      have hw2 : 1 / 2 < ‖w‖ := not_le.1 fun hle => hx (mem_iUnion.2
        ⟨i, (z, w), ⟨trivial, mem_closedBall_zero_iff.2 hle⟩, rfl⟩)
      exact (hin i (z, w) hw).trans <| (hgv w hw2.le).trans
        (hangc i z w (norm_pos_iff.1 (by linarith)) (lt_trans hw one_lt_two)).symm
    · exact extend_apply' _ _ _ h
  have hXU : (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ ⊆ U := compl_subset_compl.2
    (iUnion_mono fun i => image_mono (prod_mono subset_rfl
      (closedBall_subset_ball (by norm_num))))
  have hsub : P.side ⊆ U := hside.trans_subset hXU
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ' := fun x => by
    by_cases hxU : x ∈ U
    · exact (hφ.contMDiffAt ((L.complement).isOpen.mem_nhds (hUc hxU))).congr_of_eventuallyEq
        (eventually_of_mem (hU.mem_nhds hxU) hout)
    obtain ⟨i, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 (not_notMem.1 hxU)
    rw [mem_closedBall_zero_iff] at hw
    have hl := T.isLocalDiffeomorph_circleTube i (z, w)
    have hinv : hl.localInverse (T.circleTube i (z, w)) = (z, w) :=
      hl.localInverse_left_inv hl.localInverse_mem_target
    have hc : ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ hl.localInverse
        (T.circleTube i (z, w)) :=
      hl.contmdiffOn_localInverse.contMDiffAt
        (hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source)
    refine ContMDiffAt.congr_of_eventuallyEq (f := fun y => g (hl.localInverse y).2)
      (hg.contMDiff.contMDiffAt.comp _ (contMDiffAt_snd.comp _ hc)) ?_
    filter_upwards [hl.localInverse_eventuallyEq_right,
      hc.continuousAt.snd.norm.eventually (gt_mem_nhds
        (show ‖(hl.localInverse (T.circleTube i (z, w))).2‖ < (1 : ℝ) by
          rw [hinv]; linarith))] with y hy hy1
    exact (congrArg φ' hy).symm.trans (hin i _ hy1)
  have hband : ∀ i z, ∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ < 2 →
      φ' (T.circleTube i (z, w)) = w / (‖w‖ : ℂ) := fun i z w h1 h2 => by
    rcases lt_or_ge ‖w‖ 1 with h | h
    · exact (hin i (z, w) h).trans (hgv w h1.le)
    · refine (hout _ fun hx => ?_).trans (hangc i z w (norm_pos_iff.1 (by linarith)) h2)
      obtain ⟨j, ⟨y, v⟩, ⟨-, hv⟩, hjv⟩ := mem_iUnion.1 hx
      rcases eq_or_ne j i with rfl | hji
      · obtain rfl : v = w := congrArg Prod.snd (T.injective_circleTube j hjv)
        linarith [mem_closedBall_zero_iff.1 hv]
      · exact disjoint_left.1 (T.disjoint_range_circleTube hji) ⟨_, rfl⟩ ⟨_, hjv.symm⟩
  refine ⟨P, φ', ⟨fun i => T.isOpenEmbedding_circleTube i,
    fun i => T.isLocalDiffeomorph_circleTube i, fun i j h => T.disjoint_range_circleTube h,
    T.range_circleTube_core, hside, hh, hfar, hsign, hfill,
    ⟨hsm, fun x hx => by rw [hout x (hsub hx)]; exact hn x (hUc (hsub hx)), fun x hx h1 => ?_,
      fun x hx h1 => ?_, fun x _ h => absurd ((hsign x).symm.trans h) two_ne_zero,
      fun x h => absurd (hfill ▸ h) (notMem_empty x)⟩, hband⟩, ?_⟩
  · rw [Filter.EventuallyEq.mfderiv_eq ((eventually_of_mem (hU.mem_nhds (hsub hx)) hout).mono
      fun y hy => by simp only [hy] : (fun y => (φ' y).im) =ᶠ[𝓝 x] fun y => (φ y).im)]
    exact hreg x (hside ▸ hx) ((hout x (hsub hx)).symm.trans h1)
  · obtain ⟨i, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ : ∃ i, x ∈ T.circleTube i '' (univ ×ˢ ball 0 2) := by
      by_contra! h
      linarith [hfar x h]
    rw [mem_ball_zero_iff] at hw
    rw [hh i z w hw] at hx
    have hw1 : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
    obtain rfl : w = 1 := by
      rwa [hband i z w (by linarith) hw, hw1, Complex.ofReal_one, div_one] at h1
    refine Detection.surjective_mfderiv_height_im T hsm hh ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show (1 / 2 : ℝ) < ‖(1 : ℂ)‖ by norm_num), (isOpen_lt continuous_norm
        continuous_const).mem_nhds (show ‖(1 : ℂ)‖ < 2 by norm_num)] with u h1 h2
    exact hband i z u h1 h2
  · convert ha using 1
    ext x
    show x ∈ P.side ∧ φ' x = 1 ↔ _
    rw [hside]
    exact and_congr_right fun hx => by rw [hout x (hXU hx)]

end FloerLinks.GrigsbyNi

end
