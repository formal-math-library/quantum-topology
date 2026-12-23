/-
Strips dual to a bouquet of loops in a page.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.ArcBasis
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.GraphCut
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.Proofs.PageCut
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.DualLoops
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.LoopSlide
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.ArcStrips
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.ConnectedOff

/-!
# Strips dual to loops

Loops through a point of a page off which the page is joined to the binding are crossed by strips
that run to the binding.  The middle lines of the strips do not separate the page.

## Main definitions

* `FurtherProofs.ContactClass.IsCrossingStrip π T Γ γ F`: the strip `F` crosses the curve `γ`.

## Main results

* `FurtherProofs.ContactClass.isPreconnected_sdiff_lines`: the complement of the middle lines.
* `FurtherProofs.ContactClass.IsPageBouquet.exists_isStripSystem`: the strips.
-/

open Set Function Filter Topology ContactClass
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {π : M → ℂ} {T : Knot.Tube L} {κ : Type} [Finite κ] {w : M} {g : κ → ℝ → M}

/-- **The middle lines of strips do not separate** the page if loops are dual to the strips. -/
theorem isPreconnected_sdiff_lines (o : Manifold.Orientation (𝓡 3) M)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hc : IsPreconnected (openPage L π)) {δ : ℝ} {F : κ → ℝ × ℝ → M} (hF : IsStripSystem π T δ F)
    (hD : IsDualLoops π L F w g) :
    IsPreconnected (openPage L π \ ⋃ i, F i '' (Icc 0 1 ×ˢ {0})) := by
  have hline : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono subset_rfl (by norm_num)
  have hbox : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hO : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := isOpen_Ioo.prod isOpen_Ioo
  have hC : IsClosed (⋃ i, F i '' (Icc 0 1 ×ˢ {0})) := isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
      ((hF.continuousOn i).mono hline)).isClosed
  have hpage := fun (i : κ) (p : ℝ × ℝ) (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) =>
    hF.mem_page i p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
  choose W hW hFW using fun i => exists_isOpen_image_eq o hsm hπ hO (hF.contMDiffOn i)
    (hF.mfderiv_injective i) (hpage i)
  -- the points off the middle lines
  have hg0 : ∀ i, F i (1 / 2, 0) = g i (1 / 2) := fun i => by
    obtain ⟨c, -, h⟩ := hD.exists_crossing i
    have h1 := h.self_of_nhds
    rw [add_zero, mul_zero] at h1
    exact h1.symm
  have hgC : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, u ≠ 1 / 2 →
      g i u ∈ openPage L π \ ⋃ i, F i '' (Icc 0 1 ×ˢ {0}) := fun i u hu hu' => by
    refine ⟨hD.mem_page i u, fun h => ?_⟩
    obtain ⟨k, ⟨s, v⟩, ⟨hs, hv⟩, he⟩ := mem_iUnion.1 h
    obtain rfl : v = 0 := hv
    obtain ⟨rfl, hs' : s = 1 / 2⟩ := hD.eq_of_mem_strip i k u hu (s, 0) ⟨hs, by norm_num⟩ he.symm
    rw [hs', hg0] at he
    exact hu' (hD.eq_of_eq k k (1 / 2) ⟨by norm_num, by norm_num⟩ u hu he).2.symm
  have hFC : ∀ i, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, p.2 ≠ 0 →
      F i p ∈ openPage L π \ ⋃ i, F i '' (Icc 0 1 ×ˢ {0}) := fun i p hp hp' => by
    refine ⟨hpage i p hp, fun h => ?_⟩
    obtain ⟨k, q, hq, he⟩ := mem_iUnion.1 h
    exact hp' ((hF.eq_of_apply_eq (hline hq) (hbox hp) he).2 ▸ hq.2)
  -- half a loop and a side of its strip
  let S : κ × Bool → Set M := fun i => bif i.2 then
    g i.1 '' Ioc (1 / 2) 1 ∪ F i.1 '' (Ioo 0 1 ×ˢ Ioo 0 1) else
      g i.1 '' Ico 0 (1 / 2) ∪ F i.1 '' (Ioo 0 1 ×ˢ Ioo (-1) 0)
  have hS : ∀ i, w ∈ S i ∧ IsPreconnected (S i) ∧
      S i ⊆ openPage L π \ ⋃ i, F i '' (Icc 0 1 ×ˢ {0}) := by
    rintro ⟨i, b⟩
    have hside : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → IsPreconnected (F i '' (Ioo 0 1 ×ˢ Ioo a b)) :=
      fun a b ha hb => (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
        ((hF.continuousOn i).mono (prod_mono Ioo_subset_Icc_self
          ((Ioo_subset_Ioo ha hb).trans Ioo_subset_Icc_self)))
    obtain ⟨c, hc, hcr⟩ := hD.exists_crossing i
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hcr
    obtain ⟨v, hv, hvr, hv2, hvc⟩ : ∃ v > 0, v < r ∧ v < 1 / 2 ∧ c * v < 1 := by
      obtain ⟨v, hv, hv'⟩ := exists_between (lt_min hr (lt_min (show (0 : ℝ) < 1 / 2 by norm_num)
        (inv_pos.2 hc)))
      rw [lt_min_iff, lt_min_iff] at hv'
      refine ⟨v, hv, hv'.1, hv'.2.1, ?_⟩
      rw [← lt_inv_mul_iff₀ hc, mul_one]
      exact hv'.2.2
    cases b
    · refine ⟨Or.inl ⟨0, ⟨le_rfl, by norm_num⟩, hD.apply_zero i⟩,
        (isPreconnected_Ico.image _ (hD.contMDiff i).continuous.continuousOn).union'
          ⟨g i (1 / 2 + -v), ⟨_, ⟨by linarith, add_lt_of_le_of_neg (by norm_num)
              (neg_lt_zero.2 hv)⟩, rfl⟩, (1 / 2, c * -v),
            ⟨by norm_num, by linarith, mul_neg_of_pos_of_neg hc (neg_lt_zero.2 hv)⟩,
                (hball (by simpa [abs_of_pos hv])).symm⟩
          (hside _ _ le_rfl zero_le_one), union_subset ?_ ?_⟩
      · rintro _ ⟨u, hu, rfl⟩
        exact hgC i u ⟨hu.1, hu.2.le.trans (by norm_num)⟩ hu.2.ne
      · rintro _ ⟨p, hp, rfl⟩
        exact hFC i p ⟨hp.1, hp.2.1, hp.2.2.trans_le zero_le_one⟩ hp.2.2.ne
    · refine ⟨Or.inl ⟨1, ⟨by norm_num, le_rfl⟩, hD.apply_one i⟩,
        (isPreconnected_Ioc.image _ (hD.contMDiff i).continuous.continuousOn).union'
          ⟨g i (1 / 2 + v), ⟨_,
              ⟨lt_add_of_pos_right _ hv, le_sub_iff_add_le'.1 (hv2.le.trans (by norm_num))⟩,
              rfl⟩, (1 / 2, c * v),
            ⟨by norm_num, by positivity, hvc⟩, (hball (by simpa [abs_of_pos hv])).symm⟩
          (hside _ _ (by norm_num) le_rfl), union_subset ?_ ?_⟩
      · rintro _ ⟨u, hu, rfl⟩
        exact hgC i u ⟨le_trans (by norm_num) hu.1.le, hu.2⟩ hu.1.ne'
      · rintro _ ⟨p, hp, rfl⟩
        exact hFC i p ⟨hp.1, lt_of_le_of_lt (by norm_num) hp.2.1, hp.2.2⟩ hp.2.1.ne'
  have hT : IsPreconnected (⋃ i, S i) :=
    isPreconnected_iUnion ⟨w, mem_iInter.2 fun i => (hS i).1⟩ fun i => (hS i).2.1
  refine isPreconnected_sdiff_of_sides (O := ⋃ i, W i) hc hC (isOpen_iUnion hW) ?_ hT
    (iUnion_subset fun i => (hS i).2.2) ?_
  · rintro x ⟨hx, hxC⟩
    obtain ⟨i, ⟨s, u⟩, ⟨hs, hu⟩, rfl⟩ := mem_iUnion.1 hxC
    obtain rfl : u = 0 := hu
    have h := fun h => hx.2 ((strip_mem_binding_iff hF i (hline ⟨hs, rfl⟩)).2 h)
    exact mem_iUnion.2 ⟨i, ((hFW i).le ⟨(s, 0), ⟨⟨lt_of_le_of_ne hs.1 fun h' => h (Or.inl h'.symm),
      lt_of_le_of_ne hs.2 fun h' => h (Or.inr h')⟩, by norm_num⟩, rfl⟩).1⟩
  · rintro x ⟨⟨hx, hxW⟩, hxC⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxW
    obtain ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩ := (hFW i).ge ⟨hi, hx⟩
    rcases lt_trichotomy u 0 with h | rfl | h
    · exact mem_iUnion.2 ⟨(i, false), Or.inr ⟨_, ⟨hs, hu.1, h⟩, rfl⟩⟩
    · exact (hxC (mem_iUnion.2 ⟨i, (s, 0), ⟨Ioo_subset_Icc_self hs, rfl⟩, rfl⟩)).elim
    · exact mem_iUnion.2 ⟨(i, true), Or.inr ⟨_, ⟨hs, h, hu.2⟩, rfl⟩⟩

omit [CompactSpace M] in
/-- Near its middle a loop of a bouquet is the axis of a square, off which there are no loops. -/
theorem IsPageBouquet.exists_isPageSquare (hg : IsPageBouquet π L w g)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0) (a : κ) {N : Set M} (hN : IsOpen N) (ha : g a (1 / 2) ∈ N) :
    ∃ (E : ℝ × ℝ → M) (η : ℝ), η ≤ 1 / 2 ∧ IsPageSquare π L E η ∧
      (∀ u ∈ Ioo (-η) η, E (0, u) = g a (1 / 2 + u)) ∧
      ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η, E p ∈ N ∧ (E p ∈ ⋃ i, g i '' Icc 0 1 ↔ p.1 = 0) := by
  obtain ⟨f, r, hr, hf, hf', hfi, hfp, hfg⟩ := exists_pagePatch_of_curve L.isClosed_carrier hsm
    (hg.contMDiff a) (hg.mem_page a) (hg.mfderiv_ne_zero a (1 / 2))
  -- the other parts of the loops
  let K : Set M := (⋃ i : {i // i ≠ a}, g i '' Icc 0 1) ∪
    g a '' (Icc 0 1 \ Ioo (1 / 2 - r) (1 / 2 + r))
  have hK : IsClosed K := by
    refine (isClosed_iUnion_of_finite fun i => ?_).union ?_
    · exact (isCompact_Icc.image (hg.contMDiff i).continuous).isClosed
    · exact ((isCompact_Icc.diff isOpen_Ioo).image (hg.contMDiff a).continuous).isClosed
  have haK : g a (1 / 2) ∉ K := by
    have h1 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    rintro (h | ⟨v, ⟨hv, hv'⟩, h⟩)
    · obtain ⟨⟨i, hi⟩, v, hv, h⟩ := mem_iUnion.1 h
      exact hi (hg.eq_of_eq a i _ h1 v hv h.symm).1.symm
    · exact hv' ((hg.eq_of_eq a a _ h1 v hv h.symm).2 ▸ ⟨sub_lt_self _ hr, by linarith⟩)
  have hf0 : f 0 = g a (1 / 2) :=
    (hfg 0 ⟨neg_lt_zero.2 hr, hr⟩).trans (congrArg (g a) (add_zero _))
  obtain ⟨r', hr', hball⟩ := Metric.mem_nhds_iff.1
    ((hf.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hr)).preimage_mem_nhds
      ((hN.inter hK.isOpen_compl).mem_nhds (hf0 ▸ ⟨ha, haK⟩)))
  obtain ⟨η, hη, hηr, hηr', hη2⟩ : ∃ η > 0, η ≤ r ∧ η ≤ r' ∧ η ≤ 1 / 2 :=
    ⟨min r (min r' (1 / 2)), lt_min hr (lt_min hr' (by norm_num)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hm : ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η, ∀ ρ, η ≤ ρ → ((p.2, p.1) : ℝ × ℝ) ∈ Metric.ball 0 ρ :=
    fun p hp ρ hρ => by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      exact ⟨(abs_lt.2 hp.2).trans_le hρ, (abs_lt.2 hp.1).trans_le hρ⟩
  have hs := fun p hp => hf.contMDiffAt (Metric.isOpen_ball.mem_nhds (hm p hp r hηr))
  refine ⟨fun p => f (p.2, p.1), η, hη2, ⟨hη, fun p hp => ?_, fun p hp q hq h => ?_,
    fun p hp => ?_, fun p hp => hfp _ (hm p hp r hηr)⟩, fun u hu => ?_, fun p hp => ⟨?_, ?_, ?_⟩⟩
  · exact ((hs p hp).comp (f := fun p : ℝ × ℝ => ((p.2, p.1) : ℝ × ℝ)) p
      (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffAt).contMDiffWithinAt
  · exact Prod.swap_injective (hfi (hm p hp r hηr) (hm q hq r hηr) h)
  · have h1 : HasFDerivAt (fun p : ℝ × ℝ => ((p.2, p.1) : ℝ × ℝ))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      hasFDerivAt_snd.prodMk hasFDerivAt_fst
    have h2 := (((hs p hp).mdifferentiableAt (by simp)).hasMFDerivAt.comp p h1.hasMFDerivAt).mfderiv
    exact (congrArg (fun f : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => Injective f) h2).mpr
      ((hf' _ (hm p hp r hηr)).comp Prod.swap_injective)
  · exact hfg u ⟨(neg_le_neg hηr).trans_lt hu.1, hu.2.trans_le hηr⟩
  · exact (hball (hm p hp r' hηr')).1
  · intro h
    obtain ⟨i, v, hv, h⟩ := mem_iUnion.1 h
    have h1 : g i v ∉ K := h ▸ (hball (hm p hp r' hηr')).2
    obtain rfl : i = a := by
      by_contra hi
      exact h1 (Or.inl (mem_iUnion.2 ⟨⟨i, hi⟩, v, hv, rfl⟩))
    have h2 : v ∈ Ioo (1 / 2 - r) (1 / 2 + r) := by
      by_contra h2
      exact h1 (Or.inr ⟨v, ⟨hv, h2⟩, rfl⟩)
    have h3 := hfg (v - 1 / 2) ⟨lt_sub_iff_add_lt'.2 h2.1, sub_lt_iff_lt_add'.2 h2.2⟩
    rw [add_sub_cancel, h] at h3
    refine (Prod.ext_iff.1 (hfi ?_ (hm p hp r hηr) h3)).2.symm
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨abs_lt.2 ⟨lt_sub_iff_add_lt'.2 h2.1, by linarith [h2.2]⟩, by simpa using hr⟩
  · intro h
    rw [show p = (0, p.2) from Prod.ext h rfl]
    exact mem_iUnion.2 ⟨a, 1 / 2 + p.2,
        ⟨neg_le_iff_add_nonneg.1 ((neg_le.2 hp.2.1.le).trans hη2), le_sub_iff_add_le'.1
        (hp.2.2.le.trans (hη2.trans (by norm_num)))⟩,
      (hfg p.2 ⟨(neg_le_neg hηr).trans_lt hp.2.1, hp.2.2.trans_le hηr⟩).symm⟩

/-- The strip `F` crosses the curve `γ` in its middle line and meets `Γ` nowhere else. -/
def IsCrossingStrip (π : M → ℂ) (T : Knot.Tube L) (Γ : Set M) (γ : ℝ → M) (F : ℝ × ℝ → M) : Prop :=
  ∃ δ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ IsStripSystem π T δ (fun _ : Unit => F) ∧
    (∀ u ∈ Icc (-1 : ℝ) 1, F (1 / 2, u) = γ (1 / 2 + ε * u)) ∧
    ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, p.1 ≠ 1 / 2 → F p ∉ Γ

/-- Disjoint strips across some of the loops. -/
theorem IsPageBouquet.exists_strips (hg : IsPageBouquet π L w g) {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hr : ReachesBinding π L (⋃ i, g i '' Icc 0 1)) (s : Finset κ) :
    ∃ F : κ → ℝ × ℝ → M,
      (∀ i ∈ s, IsCrossingStrip π T (⋃ i, g i '' Icc 0 1) (g i) (F i)) ∧
      (∀ i ∈ s, ∀ k ∈ s, i ≠ k →
        Disjoint (F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) (F k '' (Icc 0 1 ×ˢ Icc (-1) 1))) ∧
      IsPageCut π T ((⋃ i, g i '' Icc 0 1) ∪ ⋃ i ∈ s, F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  classical
  set Γ : Set M := ⋃ i, g i '' Icc 0 1
  have hΓp : Γ ⊆ openPage L π := iUnion_subset fun i => by
    rintro _ ⟨u, -, rfl⟩
    exact hg.mem_page i u
  have hΓ : IsClosed Γ := isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image (hg.contMDiff i).continuous).isClosed
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => w, by simp, by simp, ?_⟩
    simp only [Finset.notMem_empty, iUnion_false, iUnion_empty, union_empty]
    exact ⟨hΓ, fun x hx => subset_withFeet ⟨hx, hΓp hx⟩, hr.reachesEnd hsm hπ hΓ
      (disjoint_left.2 fun x hx hx' => (hΓp hx).2 hx')⟩
  | insert a s ha ih =>
    obtain ⟨F, hF, hFd, hZ⟩ := ih
    have hK : IsClosed (⋃ i ∈ s, F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) :=
      isClosed_biUnion_finset fun i hi => by
        obtain ⟨δ, ε, -, -, h, -⟩ := hF i hi
        exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
          (h.continuousOn ())).isClosed
    have haK : g a (1 / 2) ∉ ⋃ i ∈ s, F i '' (Icc 0 1 ×ˢ Icc (-1) 1) := fun h => by
      obtain ⟨i, hi, p, hp, h⟩ := mem_iUnion₂.1 h
      obtain ⟨δ, ε, hε, hε2, -, hFm, hFΓ⟩ := hF i hi
      have hp1 : p.1 = 1 / 2 := by
        by_contra h1
        exact hFΓ p hp h1 (h ▸ mem_iUnion.2 ⟨a, 1 / 2, by norm_num, rfl⟩)
      rw [show p = (1 / 2, p.2) from Prod.ext hp1 rfl, hFm _ hp.2] at h
      exact ha ((hg.eq_of_eq a i (1 / 2) (by norm_num) _ ⟨by nlinarith [hp.2.1], by
        nlinarith [hp.2.2]⟩ h.symm).1 ▸ hi)
    obtain ⟨E, η, hη2, hE, hEg, hEN⟩ := hg.exists_isPageSquare hsm a hK.isOpen_compl haK
    obtain ⟨G, δ, ε, hε, hεη, hG, hGm, hGZ, hGc⟩ := hZ.exists_strip hsm hπ hT hE fun p hp =>
      ⟨fun h => (hEN p hp).2.1 (h.resolve_right (hEN p hp).1), fun h => Or.inl ((hEN p hp).2.2 h)⟩
    have hI : ∀ u ∈ Icc (-1 : ℝ) 1, ε * u ∈ Ioo (-η) η := fun u hu =>
      ⟨by nlinarith [hu.1], (mul_le_of_le_one_right hε.le hu.2).trans_lt hεη⟩
    have hFa : update F a G a = G := update_self ..
    have hFi : ∀ i ∈ s, update F a G i = F i := fun i hi =>
      update_of_ne (ne_of_mem_of_not_mem hi ha) _ _
    have hGK : ∀ i ∈ s, Disjoint (G '' (Icc 0 1 ×ˢ Icc (-1) 1)) (F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) :=
      fun i hi => by
        refine disjoint_left.2 ?_
        rintro _ ⟨p, hp, rfl⟩ h
        have h1 : G p ∈ ⋃ i ∈ s, F i '' (Icc 0 1 ×ˢ Icc (-1) 1) := mem_iUnion₂.2 ⟨i, hi, h⟩
        have hp1 : p.1 = 1 / 2 := by
          by_contra h2
          exact hGZ p hp h2 (Or.inr h1)
        rw [show p = (1 / 2, p.2) from Prod.ext hp1 rfl, hGm _ hp.2] at h1
        exact (hEN (0, ε * p.2) ⟨⟨neg_lt_zero.2 hE.pos, hE.pos⟩, hI _ hp.2⟩).1 h1
    refine ⟨update F a G, fun i hi => ?_, fun i hi k hk hik => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hFa]
        exact ⟨δ, ε, hε, hεη.trans_le hη2, hG, fun u hu => (hGm u hu).trans (hEg _ (hI u hu)),
          fun p hp h h' => hGZ p hp h (Or.inl h')⟩
      · rw [hFi i hi]
        exact hF i hi
    · rcases Finset.mem_insert.1 hi with rfl | hi' <;> rcases Finset.mem_insert.1 hk with rfl | hk'
      · exact absurd rfl hik
      · rw [hFa, hFi k hk']
        exact hGK k hk'
      · rw [hFa, hFi i hi']
        exact (hGK i hi').symm
      · rw [hFi i hi', hFi k hk']
        exact hFd i hi' k hk' hik
    · rw [Finset.set_biUnion_insert, hFa, iUnion₂_congr fun i hi => by rw [hFi i hi],
        union_comm (G '' _), ← union_assoc]
      exact hGc

/-- **Strips dual to loops.**  Loops through a point of a page off which the page is joined to the
binding are dual to strips whose middle lines do not separate the page. -/
theorem IsPageBouquet.exists_isStripSystem (hg : IsPageBouquet π L w g)
    {o : Manifold.Orientation (𝓡 3) M} (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π)
    (hT : T.PreservesOrientation o) (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hr : ReachesBinding π L (⋃ i, g i '' Icc 0 1)) (hc : IsPreconnected (openPage L π)) :
    ∃ (δ : ℝ) (F : κ → ℝ × ℝ → M), IsStripSystem π T δ F ∧ IsDualLoops π L F w g ∧
      (∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∧
      IsPreconnected (openPage L π \ ⋃ i, F i '' (Icc 0 1 ×ˢ {0})) := by
  have := Fintype.ofFinite κ
  obtain ⟨F, hF, hFd, -⟩ := hg.exists_strips hT hB.1 hπ hr Finset.univ
  choose δ ε hε hε2 hFs hFm hFΓ using fun i => hF i (Finset.mem_univ i)
  obtain ⟨δ', hδ', hδ4, hδδ⟩ := exists_pos_le_forall (fun i => (hFs i).pos)
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have hS : IsStripSystem π T δ' F := .of_unit hδ' hδ4
    (fun i => by simpa using (hFs i).thin () hδ' (hδδ i) one_pos le_rfl)
    fun i k hik => hFd i (Finset.mem_univ i) k (Finset.mem_univ k) hik
  have hmem : ∀ i k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      g i u = F k p → k = i ∧ p.1 = 1 / 2 ∧ 1 / 2 + ε k * p.2 = u := fun i k u hu p hp h => by
    have hp1 : p.1 = 1 / 2 := by
      by_contra h1
      exact hFΓ k p hp h1 (h ▸ mem_iUnion.2 ⟨i, u, hu, rfl⟩)
    rw [show p = (1 / 2, p.2) from Prod.ext hp1 rfl, hFm k _ hp.2] at h
    have h1 := hg.eq_of_eq k i _ ⟨by nlinarith [hp.2.1, hε k, hε2 k],
      by nlinarith [hp.2.2, hε k, hε2 k]⟩ u hu h.symm
    exact ⟨h1.1, hp1, h1.2⟩
  have hD : IsDualLoops π L F w g :=
    { contMDiff := hg.contMDiff
      mfderiv_ne_zero := hg.mfderiv_ne_zero
      mem_page := hg.mem_page
      apply_zero := hg.apply_zero
      apply_one := hg.apply_one
      eq_of_eq := hg.eq_of_eq
      exists_star := by
        obtain ⟨χ, a, h, hp⟩ := hg.exists_star
        exact ⟨χ, a, h.contMDiffAt, h.injective_mfderiv, hp, h.injective, h.norm_eq, h.eq_ray⟩
      eq_of_mem_strip := fun i k u hu p hp h => by
        obtain ⟨h1, h2, -⟩ := hmem i k u hu p ⟨hp.1, le_trans (by norm_num) hp.2.1, hp.2.2.trans
            (by norm_num)⟩ h
        exact ⟨h1, h2⟩
      exists_crossing := fun i => by
        refine ⟨(ε i)⁻¹, inv_pos.2 (hε i), ?_⟩
        filter_upwards [Icc_mem_nhds (neg_lt_zero.2 (hε i)) (hε i)] with u hu
        have h1 : (ε i)⁻¹ * u ∈ Icc (-1 : ℝ) 1 := by
          rw [inv_mul_eq_div]
          exact ⟨(le_div_iff₀ (hε i)).2 (by linarith [hu.1]), (div_le_one (hε i)).2 hu.2⟩
        rw [hFm i _ h1, mul_inv_cancel_left₀ (hε i).ne']
      exists_reaching := fun x h1 h2 h3 => by
        obtain ⟨C, hC, hCp, hx, hCL⟩ := hr x ⟨⟨h1, h2⟩, h3⟩
        exact ⟨C, hCp, hx, hCL, hC⟩ }
  refine ⟨δ', F, hS, hD, fun i => ?_, isPreconnected_sdiff_lines o hB.1 hπ hc hS hD⟩
  rintro ⟨p, hp, h⟩
  have h1 := (hmem i i 0 ⟨le_rfl, zero_le_one⟩ p hp ((hg.apply_zero i).trans h.symm)).2.2
  nlinarith [hp.2.1, hε i, hε2 i]

end FurtherProofs.ContactClass

end
