/-
Lemmas only: the lower circles of a page with tunnels.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.PageHandlebody
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.TopShift

/-!
# The lower circles of a page with tunnels

Let tunnels be swept by strips of a page of an open book of a knot.  The exterior of the tube with
the tunnels is swept by the page off the tube, and the middle lines of the strips sweep discs in
it, whose tops are moved off the part of the page that belongs to the exterior.  Their edges run
along the tops of the tunnels over the middle lines, go half a turn around the tube from there and
come back on the bottoms of the tunnels.

## Main results

* `FurtherProofs.ContactClass.exists_lowerCircles`: the circles.
-/

open Set Metric Function Topology Manifold3 Manifold3.TunnelFilling FloerAnalysis.Surgery
open FarFloer.LensSpace
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Nonempty M]
  {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {T : Knot.Tube K} {θ : M → ℂ} {H : ℝ → M ≃ₜ M}
  {G : Fin d → ℝ × ℝ → M} {Q : ℂ → M} {a : Fin d × Bool → ℝ → ℂ} {c : M × ℝ → M}
  {δ₀ δ₁ δ₂ : ℂ → M}

/-- The walls over the middle lines miss the disc that is glued: there is a map of the product of
the page with the interval that does this. -/
theorem exists_wallShift (h : IsPageTunnels θ H T G) (hD : IsPageDiscs θ H T G Q a c δ₀ δ₁ δ₂) :
    ∃ Ξ : M × ℝ → M × ℝ, ContinuousOn Ξ (cutPage θ T ×ˢ Icc 0 1) ∧
      BijOn Ξ (cutPage θ T ×ˢ Icc 0 1) (cutPage θ T ×ˢ Icc 0 1) ∧
      (∀ q ∈ cutPage θ T, Ξ (q, 0) = (q, 0)) ∧
      (∀ q ∈ pageRim T, ∀ t ∈ Icc (0 : ℝ) 1, Ξ (q, t) = (q, t / 2)) ∧
      (∀ p ∈ cutPage θ T ×ˢ Icc (0 : ℝ) 1, p.1 ∈ pageRim T ∨ p.2 = 0 ∨ p.2 = 1 →
        (Ξ p).1 ∈ pageRim T ∨ (Ξ p).2 = 0 ∨ (Ξ p).2 = 1) ∧
      ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, Ξ (G i (0, s), t) = (q, 1) →
        H (2 * π) q ∈ pageProfile G := by
  have hcl : ∀ {U S : Set M}, IsOpen U → U ∩ cutPage θ T = S → IsClosed (cutPage θ T \ S) :=
    fun {U S} hU e => by
      rw [← e, sdiff_inter_self_eq_sdiff]
      exact hD.isCompact.isClosed.sdiff hU
  obtain ⟨V, hV, hVc⟩ := hD.isOpen_collar
  obtain ⟨W, hW, hWc⟩ := hD.isOpen_two
  have hc : IsRimCollar (cutPage θ T) (pageRim T) c :=
    ⟨hD.isCompact, isCompact_pageRim, hD.continuousOn_collar, hD.injOn_collar, hD.mapsTo_collar,
      hD.collar_zero, hcl hV hVc⟩
  have hQ := hD.isPageCut
  have hQY : MapsTo Q (closedBall 0 1) (cutPage θ T) := fun z hz => by
    rcases hQ.image_eq.le (mem_image_of_mem Q hz) with hm | hm
    · exact (h.rim_subset hm).1
    · by_contra hn
      rw [mem_ofPred_eq, indicator_of_notMem hn] at hm
      norm_num at hm
  set A : Set M := ⋃ i, (fun s => G i (0, s)) '' Icc (-1) 1
  have hAc : IsClosed A := isClosed_iUnion_of_finite fun i => by
    have : ContinuousOn (fun s => G i (0, s)) (Icc (-1) 1) :=
      (hQ.continuousOn.comp (hQ.continuousOn_side (i, true)) fun s hs =>
        hQ.side_mem_closedBall _ hs).congr fun s hs => (hQ.apply_side i true s hs).symm
    exact (isCompact_Icc.image_of_continuousOn this).isClosed
  -- the arcs do not fill the disc
  have hne : ∃ z ∈ ball (0 : ℂ) 1, δ₂ z ∉ A := by
    have h0 : δ₂ 0 ∈ W ∩ cutPage θ T :=
      hWc.ge (mem_image_of_mem δ₂ (mem_ball_self one_pos))
    obtain ⟨z₀, hz₀, he₀⟩ : δ₂ 0 ∈ Q '' closedBall 0 1 := by
      rw [hQ.image_eq]
      exact Or.inr (indicator_of_mem h0.2 _)
    obtain ⟨U, hU, hUe⟩ := continuousOn_iff'.1 hQ.continuousOn W hW
    have hz₀U : z₀ ∈ U := (hUe.le ⟨(he₀.symm ▸ h0.1 : Q z₀ ∈ W), hz₀⟩).1
    obtain ⟨z, hzU, hz⟩ := mem_closure_iff.1
      (show z₀ ∈ closure (ball (0 : ℂ) 1) by rwa [closure_ball _ one_ne_zero]) U hU hz₀U
    have hzb := ball_subset_closedBall hz
    obtain ⟨w, hw, hwe⟩ := hWc.le ⟨(hUe.ge ⟨hzU, hzb⟩).1, hQY hzb⟩
    refine ⟨w, hw, fun hm => ?_⟩
    obtain ⟨i, s, hs, he⟩ := mem_iUnion.1 hm
    obtain ⟨b, rfl⟩ := hQ.exists_eq_side hzb hs (hwe.symm.trans he.symm)
    exact (mem_ball_zero_iff.1 hz).ne (hQ.norm_side _ s hs)
  obtain ⟨Ξ, h1, h2, h3, h4, h5, h6⟩ := exists_topShift_rim hc hD.continuousOn_two hD.injOn_two
    hD.mapsTo_two (hcl hW hWc) hD.disjoint_two.symm
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hD.continuousOn_one)
    hD.mapsTo_one.image_subset (forall_mem_image.2 fun z hz => by
      rw [collarPush]
      split_ifs with hm
      · have hs := invFunOn_mem hm
        exact hD.pushed_mem _ hs.1 _ hs.2 ⟨z, hz, (invFunOn_eq hm).symm⟩
      · exact hD.fixed_mem z hz hm) hAc hne
  refine ⟨Ξ, h1, h2, h3, h4, h5, fun i s hs t ht q he => ?_⟩
  have hiY : G i (0, s) ∈ cutPage θ T := (h.strip_mem_cutPage_iff i _).1.2 (abs_le.2 hs)
  have hqY : q ∈ cutPage θ T := (he ▸ h2.mapsTo (mk_mem_prod hiY ht) :
    (q, (1 : ℝ)) ∈ cutPage θ T ×ˢ Icc (0 : ℝ) 1).1
  by_contra hn
  obtain ⟨z, hz, hze⟩ := hD.image_zero.ge ⟨h.turn_two_pi_mem hqY, hn⟩
  rw [← hD.turn_one] at hze
  exact h6 _ ⟨mem_iUnion.2 ⟨i, s, hs, rfl⟩, hiY⟩ t ht q ⟨z, hz, (H _).injective hze⟩ he

/-- An angle of one closed turn whose direction is that of the zero angle is one of the ends. -/
theorem eq_zero_or_two_pi_of_exp_eq_one {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (2 * π))
    (he : Circle.exp u = 1) : u = 0 ∨ u = 2 * π := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 he
  have hπ := Real.pi_pos
  have h0 : (0 : ℝ) ≤ k := by
    by_contra! hlt
    nlinarith [hu.1]
  have h1 : (k : ℝ) ≤ 1 := by
    by_contra! hlt
    nlinarith [hu.2]
  have h0' : (0 : ℤ) ≤ k := by exact_mod_cast h0
  have h1' : k ≤ 1 := by exact_mod_cast h1
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact Or.inl (by simpa using hk)
  · exact Or.inr (by simpa using hk)

/-- **The lower circles.**  Disjoint circles of the surface of a tube with tunnels in a page bound
discs in the exterior and miss the page.  On the top of the tunnels they are the middle lines, and
in the first half turn over the page they stand over the ends of these. -/
theorem exists_lowerCircles (h : IsPageTunnels θ H T G)
    (hD : IsPageDiscs θ H T G Q a c δ₀ δ₁ δ₂) :
    ∃ α : Fin d → Circle → M, (∀ i, IsEmbedding (α i)) ∧
      (Pairwise fun i j => Disjoint (range (α i)) (range (α j))) ∧
      (∀ i, range (α i) ⊆ frontier (tunnelBody T (pageTunnel H G))) ∧
      (∀ i u, θ (α i u) ≠ -1) ∧
      (∀ i, Bridge.BoundsSingularDisc (tunnelExterior T (pageTunnel H G)) (range (α i))) ∧
      (∀ i j (q : EuclideanSpace ℝ (Fin 3)), 0 < q 0 → |q 2| ≤ 1 →
        q 0 ^ 2 + q 1 ^ 2 = sideSq (q 2) →
        (pageTunnel H G j q ∈ range (α i) ↔ i = j ∧ q 1 = 0)) ∧
      ∀ i t, ∀ u ∈ Ioc (0 : ℝ) π, T 0 (t, -(Circle.exp u : ℂ)) ∈ range (α i) →
        ∃ r : ℝ, |r| = 1 ∧ T 0 (t, -1) = G i (0, r) := by
  set Y := cutPage θ T
  obtain ⟨Ξ, hΞc, hΞb, hΞ0, hΞR, hΞbd, hΞ1⟩ := exists_wallShift h hD
  -- the disc as a square
  obtain ⟨g, hg⟩ := exists_homeomorph_norm_eq Complex.equivRealProdCLM
  set wall : Fin d → ℂ → M × ℝ := fun i z => (G i (0, (g z).1), ((g z).2 + 1) / 2) with hwall
  have hgm : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 →
      (g z).1 ∈ Icc (-1 : ℝ) 1 ∧ ((g z).2 + 1) / 2 ∈ Icc (0 : ℝ) 1 := fun {z} hz => by
    rw [mem_closedBall_zero_iff, ← hg, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_le, abs_le] at hz
    exact ⟨hz.1, div_nonneg (neg_le_iff_add_nonneg.1 hz.2.1) zero_le_two, by linarith [hz.2.2]⟩
  have hwY : ∀ i, MapsTo (wall i) (closedBall 0 1) (Y ×ˢ Icc 0 1) := fun i z hz =>
    ⟨(h.strip_mem_cutPage_iff i _).1.2 (abs_le.2 (hgm hz).1), (hgm hz).2⟩
  have hΞw : ∀ i, MapsTo (fun z => Ξ (wall i z)) (closedBall 0 1) (Y ×ˢ Icc 0 1) := fun i =>
    hΞb.mapsTo.comp (hwY i)
  have htop : ∀ {i z q}, z ∈ closedBall (0 : ℂ) 1 → Ξ (wall i z) = (q, 1) →
      H (2 * π) q ∈ pageProfile G := fun {i z q} hz => hΞ1 i _ (hgm hz).1 _ (hgm hz).2 q
  have hwall_eq : ∀ {i j z z'}, wall i z = wall j z' → i = j ∧ z = z' := fun {i j z z'} e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    obtain ⟨rfl, e3⟩ := h.strip_eq_strip e1
    exact ⟨rfl, g.injective (Prod.ext (Prod.ext_iff.1 e3).2 (by simp only [hwall] at e2; linarith))⟩
  set W : Fin d → ℂ → M := fun i z => pageSweep H G (Ξ (wall i z)) with hW
  have hWi : ∀ {i j z z'}, z ∈ closedBall (0 : ℂ) 1 → z' ∈ closedBall (0 : ℂ) 1 →
      W i z = W j z' → i = j ∧ z = z' := fun {i j z z'} hz hz' e => by
    have hp := hΞw i hz
    have hp' := hΞw j hz'
    rcases (h.pageSweep_eq_iff hp.1 hp'.1 hp.2 hp'.2).1 e with
      ⟨e1, e2⟩ | ⟨e1, -, e3, e4⟩ | ⟨-, e1, e3, e4⟩
    · exact hwall_eq (hΞb.injOn (hwY i hz) (hwY j hz') (Prod.ext e1 e2))
    · exact absurd (e3 ▸ htop hz (Prod.ext rfl e1)) e4
    · exact absurd (e3 ▸ htop hz' (Prod.ext rfl e1)) e4
  have hWc : ∀ i, ContinuousOn (W i) (closedBall 0 1) := fun i => by
    have hcl : ContinuousOn (fun s => G i (0, s)) (Icc (-1) 1) :=
      (hD.isPageCut.continuousOn.comp (hD.isPageCut.continuousOn_side (i, true)) fun s hs =>
        hD.isPageCut.side_mem_closedBall _ hs).congr fun s hs =>
          (hD.isPageCut.apply_side i true s hs).symm
    refine h.continuousOn_pageSweep.comp (hΞc.comp ?_ (hwY i)) (hΞw i)
    exact (hcl.comp g.continuous.fst.continuousOn fun z hz => (hgm hz).1).prodMk (by fun_prop)
  have hcirc : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe u).le
  set α : Fin d → Circle → M := fun i u => W i u with hα
  have hαc : ∀ i, Continuous (α i) := fun i =>
    (hWc i).comp_continuous continuous_subtype_val hcirc
  have hαe : ∀ i, IsEmbedding (α i) := fun i => ((hαc i).isClosedEmbedding fun u v e =>
    Subtype.ext (hWi (hcirc u) (hcirc v) e).2).toIsEmbedding
  have hbd : ∀ i (u : Circle), (Ξ (wall i u)).1 ∈ pageRim T ∨ (Ξ (wall i u)).2 = 0 ∨
      (Ξ (wall i u)).2 = 1 := fun i u => by
    refine hΞbd _ (hwY i (hcirc u)) ?_
    have hu : max |(g u).1| |(g u).2| = 1 := by
      rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Prod.norm_def, hg, Circle.norm_coe]
    rcases max_choice |(g u).1| |(g u).2| with hm | hm <;> rw [hm] at hu
    · left
      exact (h.mem_rim_iff (hwY i (hcirc u)).1).1 ((h.strip_mem_cutPage_iff i _).2.2 hu.ge)
    · rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hu with h' | h'
      · exact Or.inr (Or.inr (by simp only [hwall, h']; norm_num))
      · exact Or.inr (Or.inl (by simp only [hwall, h']; norm_num))
  have hzero : ∀ {i} {u : Circle}, (Ξ (wall i u)).2 = 0 → (Ξ (wall i u)).1 ∈ pageProfile G :=
      fun {i u} h0 => by
    have hp := hΞw i (hcirc u)
    have e := hΞb.injOn (hwY i (hcirc u)) (mk_mem_prod hp.1 (left_mem_Icc.2 zero_le_one))
      ((Prod.ext rfl h0 : Ξ (wall i u) = ((Ξ (wall i u)).1, 0)).trans (hΞ0 _ hp.1).symm)
    rw [← (Prod.ext_iff.1 e).1]
    exact mem_iUnion.2 ⟨i, (0, (g u).1), ⟨abs_le.2 (hgm (hcirc u)).1, by
      simpa using sideSq_pos (abs_le.2 (hgm (hcirc u)).1)⟩, rfl⟩
  refine ⟨α, hαe, fun i j hij => disjoint_left.2 ?_, fun i => range_subset_iff.2 fun u => ?_,
    fun i u e => ?_, fun i => ?_, fun i j q hq hq2 hqs => ?_, fun i t u hu hm => ?_⟩
  · rintro _ ⟨u, rfl⟩ ⟨v, e⟩
    exact hij (hWi (hcirc v) (hcirc u) e).1.symm
  · -- the circles lie on the surface
    have hp := hΞw i (hcirc u)
    have hcl : pageProfile G ⊆ pageProfileClosure G := iUnion_mono fun i =>
      image_mono fun p hp => ⟨hp.1, hp.2.le⟩
    exact (h.pageSweep_mem_frontier_iff hp.1 hp.2).2 ((hbd i u).imp_right (Or.imp
      (fun h0 => ⟨h0, hcl (hzero h0)⟩)
      fun h1 => ⟨h1, hcl (htop (hcirc u) (Prod.ext rfl h1))⟩))
  · -- they miss the page
    have hp := hΞw i (hcirc u)
    have e' : θ (pageSweep H G (Ξ (wall i u))) = -1 := e
    obtain ⟨hu, ha, hb, ha', hb'⟩ := h.sweepAngle_mem (Ξ (wall i u)).1 hp.2
    rw [pageSweep, h.angle_turn hp.1.1 (notMem_binding hp.1.2), neg_inj] at e'
    have h0 := (h.pageOffset_mem (Ξ (wall i u)).1).1
    have h1 := (h.pageOffset_mem (H (2 * π) (Ξ (wall i u)).1)).1
    rcases eq_zero_or_two_pi_of_exp_eq_one hu (Subtype.ext e') with h2 | h2
    · have hs : (Ξ (wall i u)).2 = 0 := hp.2.1.antisymm' (not_lt.1 fun hlt =>
        (ha' hlt).not_ge (h2.le.trans h0))
      exact ((h.pageOffset_pos_iff hp.1).2 (hzero hs)).not_ge (ha.trans h2.le)
    · have hs : (Ξ (wall i u)).2 = 1 := hp.2.2.antisymm (not_lt.1 fun hlt =>
        (hb' hlt).not_ge (sub_le_iff_le_add.2 (le_add_of_le_of_nonneg h2.ge h1)))
      linarith [(h.pageOffset_pos_iff (h.turn_two_pi_mem hp.1)).2
        (htop (hcirc u) (Prod.ext rfl hs))]
  · -- they bound discs
    refine Bridge.BoundsSingularDisc.of_disc (hαe i) rfl (F := fun z => W i z)
      ((hWc i).comp_continuous continuous_subtype_val fun z => z.2) (fun z => ?_) fun z u e => ?_
    · exact h.image_pageSweep.le (mem_image_of_mem _ (hΞw i z.2))
    · simp only [hα, e]
  · -- the tops of the tunnels
    have hpY : G j (q 1, q 2) ∈ Y := (h.strip_mem_cutPage_iff j _).1.2 hq2
    have hw : profileWidth (q 1, q 2) = q 0 := by
      rw [profileWidth, ← hqs, add_sub_cancel_right, max_eq_left (sq_nonneg _), Real.sqrt_sq hq.le]
    have htun : pageTunnel H G j q = pageSweep H G (G j (q 1, q 2), 0) := by
      rw [pageTunnel, pageSweep, h.pageOffset_strip, hw]
      simp
    rw [htun]
    constructor
    · rintro ⟨u, e⟩
      have hp := hΞw i (hcirc u)
      rcases (h.pageSweep_eq_iff hp.1 hpY hp.2 (left_mem_Icc.2 zero_le_one)).1 e with
        ⟨e1, e2⟩ | ⟨-, -, -, e4⟩ | ⟨-, e1, -, -⟩
      · have e3 := hΞb.injOn (hwY i (hcirc u)) (mk_mem_prod hpY (left_mem_Icc.2 zero_le_one))
          ((Prod.ext e1 e2 : Ξ (wall i u) = (G j (q 1, q 2), 0)).trans (hΞ0 _ hpY).symm)
        obtain ⟨rfl, e4⟩ := h.strip_eq_strip (Prod.ext_iff.1 e3).1
        exact ⟨rfl, (Prod.ext_iff.1 e4).1.symm⟩
      · have hlt : q 1 ^ 2 < sideSq (q 2) := hqs ▸ lt_add_of_pos_left _ (by positivity)
        have hm : G j (q 1, q 2) ∈ pageProfile G := mem_iUnion.2 ⟨j, _, ⟨hq2, hlt⟩, rfl⟩
        exact absurd hm e4
      · exact absurd e1 zero_ne_one
    · rintro ⟨rfl, h0⟩
      have hz : ‖g.symm (q 2, -1)‖ = 1 := by
        rw [← hg, g.apply_symm_apply, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        simpa using hq2
      refine ⟨⟨g.symm (q 2, -1), mem_sphere_zero_iff_norm.2 hz⟩, ?_⟩
      have e : wall i (g.symm (q 2, -1)) = (G i (q 1, q 2), 0) := by
        simp [hwall, h0]
      show pageSweep H G (Ξ (wall i (g.symm (q 2, -1)))) = _
      rw [e, hΞ0 _ hpY]
  · -- the first half turn over the page
    obtain ⟨v, e⟩ := hm
    have hr : T 0 (t, -1) ∈ pageRim T := ⟨(t, -1), ⟨mem_univ _, rfl⟩, rfl⟩
    have hp := hΞw i (hcirc v)
    obtain ⟨hv, -⟩ := h.sweepAngle_mem (Ξ (wall i v)).1 hp.2
    have hturn : T 0 (t, -(Circle.exp u : ℂ)) = H u (T 0 (t, -1)) := by
      rw [h.turn_tube u t (-1) (by simp), mul_neg_one]
    rcases h.turn_eq_turn hp.1 (h.rim_subset hr).1 hv ⟨hu.1.le,
        (le_add_of_le_of_nonneg hu.2 Real.pi_pos.le).trans_eq (two_mul _).symm⟩
      (e.trans hturn) with ⟨e1, e2⟩ | ⟨-, e1, -⟩ | ⟨-, e1, -⟩
    · rw [e2, (h.rim_subset hr).2.2] at e1
      have ha := h.pageOffset_mem (G := G) (T 0 (t, -1))
      have hs : (Ξ (wall i v)).2 ≤ 1 / 2 := by
        by_contra! hs
        nlinarith [hu.2, ha.2, Real.pi_pos]
      have hs' : 2 * (Ξ (wall i v)).2 ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg zero_le_two hp.2.1, by linarith⟩
      have e3 := hΞb.injOn (hwY i (hcirc v)) (mk_mem_prod (h.rim_subset hr).1 hs')
        ((Prod.ext e2 (by dsimp only; ring) : Ξ (wall i v) =
          (T 0 (t, -1), 2 * (Ξ (wall i v)).2 / 2)).trans (hΞR _ hr _ hs').symm)
      have e4 : G i (0, (g v).1) = T 0 (t, -1) := (Prod.ext_iff.1 e3).1
      exact ⟨(g v).1, (abs_le.2 (hgm (hcirc v)).1).antisymm ((h.strip_mem_cutPage_iff i _).2.1
        (e4.symm ▸ (h.rim_subset hr).2.1)), e4.symm⟩
    · exact absurd e1 hu.1.ne'
    · linarith [hu.2, Real.pi_pos]

end FurtherProofs.ContactClass
