/-
A straight band of a filling gives one of the piece.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CoreMap

/-!
# The band of a filling on the edge of the piece

When the suture functions of a piece and of its filling differ by a factor near the sutures that are
not filled, a map on the filling that is constant on the fibres of a band and minus one on the two
discs gives one on the edge of the piece.

## Main definitions

* `FurtherTheorems.ZeroSurgery.IsMatched`

## Main results

* `FurtherTheorems.ZeroSurgery.isStraight_edgeMap`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {c : Circle × ℝ → N} {f : Bool → ℂ → M}
  {α : M → ℂ} {C δ : ℝ}

/-- In the bands of the sutures that are not filled the suture function of the filling is `C` times
that of the piece, and on the two discs it is above one. -/
structure IsMatched (ι : N → M) (P : Piece N) (Q : Piece M) (c : Circle × ℝ → N)
    (f : Bool → ℂ → M) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  eventually_eq : ∀ y ∈ coreEdge P c, |Q.sign (ι y)| ≤ 1 ∨ C * |P.sign y| ≤ 1 →
    ∀ᶠ z in 𝓝 y, Q.sign (ι z) = C * P.sign z
  one_lt : ∀ b, ∀ w ∈ closedBall (0 : ℂ) 1, 1 < |Q.sign (f b w)|

/-- A point of the band of the filling is one of the piece. -/
theorem IsMatched.exists_eq (hm : IsMatched ι P Q c f C) (hc : IsOneCap ι P Q c f) {x : M}
    (hx : x ∈ Q.edge) (hs : |Q.sign x| ≤ 1) :
    ∃ y ∈ coreEdge P c, ι y = x ∧ Q.sign x = C * P.sign y := by
  rcases hc.cover x hx with ⟨y, hy, rfl⟩ | ⟨b, w, hw, rfl⟩
  · exact ⟨y, hy, rfl, (hm.eventually_eq y hy (.inl hs)).self_of_nhds⟩
  · exact absurd hs (hm.one_lt b w (ball_subset_closedBall hw)).not_ge

/-- The ends of the annulus are off the band. -/
theorem IsMatched.one_lt_end (hm : IsMatched ι P Q c f C) (hc : IsOneCap ι P Q c f) (z : Circle)
    (b : Bool) : 1 < C * |P.sign (c (z, Piece.sideSign b))| := by
  by_contra! h
  have h1 := (hm.eventually_eq _ (hc.mem_coreEdge z b) (.inr h)).self_of_nhds
  obtain ⟨w, hw, hwx⟩ := (hc.rim_cap b).ge ⟨_, ⟨(z, Piece.sideSign b), ⟨trivial, rfl⟩, rfl⟩, rfl⟩
  have h2 := hm.one_lt b w (sphere_subset_closedBall hw)
  rw [hwx, h1, abs_mul, abs_of_nonneg (zero_le_one.trans hm.one_le)] at h2
  exact h2.not_ge h

/-- A point of the piece on the edge is in the core or inside the annulus. -/
theorem mem_coreEdge_or {y : N} (hy : y ∈ P.edge) :
    y ∈ coreEdge P c ∨ ∃ z, ∃ t ∈ Ioo (-1 : ℝ) 1, c (z, t) = y := by
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨⟨z, t⟩, ⟨-, ht⟩, hy'⟩ := not_not.1 fun h' => h ⟨hy, h'⟩
  exact ⟨z, t, ht, hy'⟩

variable [T2Space N]

/-- A connected part of the band of the piece that meets the inside of the annulus is in it. -/
theorem IsMatched.subset_annulus (hm : IsMatched ι P Q c f C) (hc : IsOneCap ι P Q c f)
    {S : Set N} (hS : IsPreconnected S) (hSE : S ⊆ {y | y ∈ P.edge ∧ C * |P.sign y| ≤ 1})
    (hne : (S ∩ c '' (univ ×ˢ Ioo (-1) 1)).Nonempty) : S ⊆ c '' (univ ×ˢ Ioo (-1) 1) := by
  have hcl : IsClosed (c '' (univ ×ˢ Icc (-1) 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn (hc.continuousOn.mono
      (prod_mono_right (Icc_subset_Icc (by norm_num) (by norm_num))))).isClosed
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 hc.isOpen_annulus
  have hOS (y) (hy : y ∈ S) : y ∈ O ↔ y ∈ c '' (univ ×ˢ Ioo (-1) 1) :=
    Set.ext_iff.1 hOeq ⟨y, (hSE hy).1⟩
  have hIc (y) (hy : y ∈ S) (hyc : y ∈ c '' (univ ×ˢ Icc (-1) 1)) :
      y ∈ c '' (univ ×ˢ Ioo (-1) 1) := by
    obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hyc
    refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
    by_contra hn
    obtain ⟨b, rfl⟩ : ∃ b, Piece.sideSign b = t := by
      rcases ht.1.eq_or_lt with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, (not_lt.1 fun h' => hn ⟨h, h'⟩).antisymm ht.2⟩
    exact (hm.one_lt_end hc z b).not_ge (hSE hy).2
  by_contra hn
  obtain ⟨y, hy, hyn⟩ := not_subset.1 hn
  obtain ⟨x, hx, hxO, hxc⟩ := hS O (c '' (univ ×ˢ Icc (-1) 1))ᶜ hO hcl.isOpen_compl
    (fun x hx => by_cases (fun h => .inl ((hOS x hx).2 (hIc x hx h))) fun h => .inr h)
    (hne.mono fun x hx => ⟨hx.1, (hOS x hx.1).2 hx.2⟩) ⟨y, hy, fun h => hyn (hIc y hy h)⟩
  exact hxc (image_mono (prod_mono_right Ioo_subset_Icc_self) ((hOS x hx).1 hxO))

/-- The band inside the annulus is the band about the filled suture. -/
theorem IsMatched.mem_filledBand {r : ℝ} {e : N × ℝ → N} (hm : IsMatched ι P Q c f C)
    (hc : IsOneCap ι P Q c f) (he : P.IsBandChart r e) (hr : C * r ≤ 1) {y : N}
    (hy : y ∈ c '' (univ ×ˢ Ioo (-1) 1)) (hs : |P.sign y| ≤ r) : y ∈ P.filledBand r := by
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hs
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr0⟩
  have hyE : y ∈ P.edge := by
    obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hy
    exact hc.mapsTo ⟨mem_univ _, by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨x, hx, hxy⟩ := he.exists_eq hyE hs
  have hS := he.isPreconnected_image (singleton_subset_iff.2 hx) le_rfl isPreconnected_singleton
    isPreconnected_Icc
  have hsub : e '' {x} ×ˢ Icc (-r) r ⊆ {z | z ∈ P.edge ∧ |P.sign z| ≤ r} := by
    rintro _ ⟨⟨x', t⟩, ⟨rfl, ht⟩, rfl⟩
    exact he.bijOn.mapsTo ⟨hx, ht⟩
  have hyS : y ∈ e '' {x} ×ˢ Icc (-r) r :=
    ⟨(x, P.sign y), ⟨mem_singleton x, abs_le.1 hs⟩, hxy.symm⟩
  have hxS : x ∈ e '' {x} ×ˢ Icc (-r) r := ⟨(x, 0), ⟨mem_singleton x, h0⟩, he.zero x hx⟩
  refine ⟨x, ?_, hS.subset_connectedComponentIn hxS hsub hyS⟩
  have hC : 0 ≤ C := zero_le_one.trans hm.one_le
  obtain ⟨⟨z, t⟩, ⟨-, ht⟩, hzx⟩ := hm.subset_annulus hc hS (fun z hz => ⟨(hsub hz).1,
    (mul_le_mul_of_nonneg_left (hsub hz).2 hC).trans hr⟩) ⟨y, hyS, hy⟩ hxS
  obtain rfl : t = 0 := (hc.sign z t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.1 (hzx ▸ hx.2)
  exact hzx ▸ hc.zero ▸ mem_image_of_mem c ⟨mem_univ _, rfl⟩

variable [IsManifold (𝓡 3) ∞ N]

/-- A map constant on the fibres of a band of the filling is so on one of the piece. -/
theorem isStraight_edgeMap (hQ : IsFilling ι γ P Q) (hc : IsOneCap ι P Q c f)
    (hm : IsMatched ι P Q c f C) (hs : Q.IsStraight α δ) :
    P.IsStraight (edgeMap ι c α) (δ / (2 * C)) := by
  classical
  obtain ⟨hδ, hδ1, W, e, hW, hSW, he, hbij, hfib⟩ := hs
  obtain ⟨Φ, V, h0, hadd, hΦ, -, hBV, hlin⟩ := P.exists_bandFlow
  obtain ⟨U, hU, hPU, hιo, hιs, hιd⟩ := hQ.exists_nhds
  have hC : 0 < C := one_pos.trans_le hm.one_le
  have : Nonempty N := ⟨c (1, 0)⟩
  have hιi : InjOn ι U := fun x hx y hy h => congrArg Subtype.val
    (hιo.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)
  obtain ⟨g, hg, hgo, hgs, -⟩ := exists_leftInverse_mvfderiv hU hιs hιi hιd
  set r := δ / (2 * C)
  have hr : 0 < r := by positivity
  have hCr : C * (2 * r) = δ := by simp only [r]; field_simp
  have hr1 : r ≤ 1 := by nlinarith [hm.one_le]
  -- the sutures that are not filled and the filled one
  set S := {y ∈ coreEdge P c | P.sign y = 0}
  have hS : IsCompact S := hc.isCompact_coreEdge.inter_right
    (isClosed_eq P.continuous_sign continuous_const)
  have hF : IsCompact P.filled := by
    rw [← hc.zero]
    exact (isCompact_univ.prod isCompact_singleton).image_of_continuousOn
      (hc.continuousOn.mono (prod_mono_right (by simp)))
  have hSF : Disjoint S P.filled := by
    rw [← hc.zero, disjoint_left]
    rintro y hy ⟨p, ⟨-, hp⟩, rfl⟩
    exact hy.1.2 ⟨p, ⟨trivial, by rw [mem_singleton_iff.1 hp]; norm_num⟩, rfl⟩
  have hsut (x) (hx : x ∈ P.sutures) : x ∈ S ∨ x ∈ P.filled := by
    rcases mem_coreEdge_or (c := c) hx.1 with h | ⟨z, t, ht, rfl⟩
    · exact .inl ⟨h, hx.2⟩
    · refine .inr (hc.zero.le ⟨(z, t), ⟨trivial, ?_⟩, rfl⟩)
      exact (hc.sign z t (by constructor <;> linarith [ht.1, ht.2])).2.1 hx.2
  have hιS (y) (hy : y ∈ S) : ι y ∈ Q.sutures :=
    ⟨(hc.core y hy.1).1, (hQ.sign y hy.1.1 (hc.core y hy.1).1).2.1 hy.2⟩
  obtain ⟨V₁, V₂, hV₁, hV₂, hSV, hFV, hVd⟩ := SeparatedNhds.of_isCompact_isCompact hS hF hSF
  -- near the sutures that are not filled the fibres are read in the piece
  set A := U ∩ ι ⁻¹' W
  have hA : IsOpen A := hιs.continuousOn.isOpen_inter_preimage hU hW
  have hFs : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (fun p : N × ℝ => e (ι p.1, p.2))
      (A ×ˢ univ) :=
    he.comp (((hιs.mono inter_subset_left).comp contMDiff_fst.contMDiffOn fun p hp => hp.1).prodMk
      contMDiff_snd.contMDiffOn) fun p hp => ⟨hp.1.2, trivial⟩
  obtain ⟨u, v, hu, -, hSu, hIv, huv⟩ := generalized_tube_lemma hS
    (isCompact_Icc (a := -δ) (b := δ))
    (hFs.continuousOn.isOpen_inter_preimage (hA.prod isOpen_univ) hgo) (by
      rintro ⟨y, s⟩ ⟨hy, hs⟩
      have hm' := hbij.mapsTo (mk_mem_prod (hιS y hy) hs)
      obtain ⟨z, hz, hze, -⟩ := hm.exists_eq hc hm'.1 (hm'.2.trans hδ1)
      exact ⟨⟨⟨hPU (Piece.edge_subset_side hy.1.1), hSW (hιS y hy)⟩, trivial⟩,
        z, hPU (Piece.edge_subset_side hz.1), hze⟩)
  -- a cutoff of the parameter
  let χ : ContDiffBump (0 : ℝ) := ⟨r, 2 * r, hr, by linarith⟩
  have hχ (t : ℝ) : C * (t * χ t) ∈ Icc (-δ) δ := by
    refine abs_le.1 ?_
    rw [abs_mul, abs_of_pos hC, ← hCr]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    rw [abs_mul, abs_of_nonneg χ.nonneg]
    rcases lt_or_ge |t| (2 * r) with h | h
    · nlinarith [χ.le_one (x := t), χ.nonneg (x := t), abs_nonneg t]
    · rw [χ.zero_of_le_dist (by simpa [Real.dist_eq] using h), mul_zero]
      positivity
  have hχ1 {t : ℝ} (ht : t ∈ Icc (-r) r) : t * χ t = t := by
    rw [χ.one_of_mem_closedBall (by simpa [Real.dist_eq] using abs_le.2 ht), mul_one]
  have hχs : ContDiff ℝ ∞ fun t : ℝ => C * (t * χ t) :=
    contDiff_const.mul (contDiff_id.mul χ.contDiff)
  set E : N × ℝ → N := fun p =>
    if p.1 ∈ V₁ then g (e (ι p.1, C * (p.2 * χ p.2))) else Φ p.2 p.1
  have hES (x) (hx : x ∈ S) (t) (ht : t ∈ Icc (-r) r) : E (x, t) ∈ coreEdge P c ∧
      P.sign (E (x, t)) = t ∧ ι (E (x, t)) = e (ι x, C * t) := by
    have hCt : C * t ∈ Icc (-δ) δ := hχ1 ht ▸ hχ t
    have hm' := hbij.mapsTo (mk_mem_prod (hιS x hx) hCt)
    obtain ⟨y, hy, hye, hys⟩ := hm.exists_eq hc hm'.1 (hm'.2.trans hδ1)
    have hE : E (x, t) = y := by
      simp only [E, if_pos (hSV hx), hχ1 ht]
      rw [← hye, hg y (hPU (Piece.edge_subset_side hy.1))]
    rw [hE]
    refine ⟨hy, ?_, hye⟩
    rw [(hfib _ (hιS x hx) _ hCt).1] at hys
    exact (mul_left_cancel₀ hC.ne' hys).symm
  have hline (y) (hy : y ∈ P.edge) (hys : |P.sign y| ≤ r) (t) (ht : |P.sign y + t| ≤ r) :
      Φ t y ∈ P.edge ∧ P.sign (Φ t y) = P.sign y + t := by
    obtain ⟨h1, h2⟩ := abs_le.1 (hys.trans hr1)
    obtain ⟨h3, h4⟩ := abs_le.1 (ht.trans hr1)
    obtain ⟨h5, h6⟩ := hlin y (-1 - P.sign y) (1 - P.sign y) ⟨by linarith, by linarith⟩
      (fun s hs ⟨he₁, he₂⟩ => hBV ⟨he₁.trans hy, abs_le.2
        ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩) t ⟨by linarith, by linarith⟩
    exact ⟨h5.trans hy, h6⟩
  have hannulus (y) (hy : y ∈ P.edge) (hys : |P.sign y| ≤ r) (t) (ht : |P.sign y + t| ≤ r)
      (hyc : y ∈ c '' (univ ×ˢ Ioo (-1) 1)) : Φ t y ∈ c '' (univ ×ˢ Ioo (-1) 1) := by
    have hI : IsPreconnected ((fun s => Φ s y) '' Icc (min 0 t) (max 0 t)) :=
      isPreconnected_Icc.image _
        (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    refine hm.subset_annulus hc hI ?_ ⟨y, ⟨0, ⟨min_le_left _ _, le_max_left _ _⟩, h0 y⟩, hyc⟩
      ⟨t, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
    rintro _ ⟨s, hs, rfl⟩
    have hs' : |P.sign y + s| ≤ r := by
      obtain ⟨h1, h2⟩ := abs_le.1 hys
      obtain ⟨h3, h4⟩ := abs_le.1 ht
      obtain ⟨h5, h6⟩ := hs
      refine abs_le.2 ⟨?_, ?_⟩
      · rcases min_le_iff.1 h5 with h | h <;> linarith
      · rcases le_max_iff.1 h6 with h | h <;> linarith
    obtain ⟨h1, h2⟩ := hline y hy hys s hs'
    exact ⟨h1, by rw [h2]; nlinarith⟩
  have hEF (x) (hx : x ∈ P.filled) (t) (ht : t ∈ Icc (-r) r) :
      E (x, t) = Φ t x ∧ E (x, t) ∈ c '' (univ ×ˢ Ioo (-1) 1) ∧ E (x, t) ∈ P.edge ∧
        P.sign (E (x, t)) = t := by
    have hE : E (x, t) = Φ t x := if_neg fun h => disjoint_left.1 hVd h (hFV hx)
    obtain ⟨hx1, hx2⟩ := P.filled_subset hx
    have hx0 : |P.sign x| ≤ r := by rw [hx2, abs_zero]; exact hr.le
    have ht' : |P.sign x + t| ≤ r := by rw [hx2, zero_add]; exact abs_le.2 ht
    obtain ⟨h1, h2⟩ := hline x hx1 hx0 t ht'
    rw [hE]
    refine ⟨rfl, hannulus x hx1 hx0 t ht' ?_, h1, by rw [h2, hx2, zero_add]⟩
    rw [← hc.zero] at hx
    exact image_mono (prod_mono_right (by norm_num)) hx
  refine ⟨hr, by linarith, (A ∩ u ∩ V₁) ∪ V₂, E, ((hA.inter hu).inter hV₁).union hV₂,
    fun x hx => (hsut x hx).imp (fun h => ⟨⟨⟨hPU (Piece.edge_subset_side hx.1), hSW (hιS x h)⟩,
      hSu h⟩, hSV h⟩) fun h => hFV h, ?_, ⟨?_, ?_, ?_⟩, fun x hx t ht => ?_⟩
  · rw [union_prod]
    refine ContMDiffOn.union_of_isOpen ?_ ?_ (((hA.inter hu).inter hV₁).prod isOpen_univ)
      (hV₂.prod isOpen_univ)
    · have h1 : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : N × ℝ => (p.1, C * (p.2 * χ p.2))) ((A ∩ u ∩ V₁) ×ˢ univ) :=
        (contMDiff_fst.prodMk (hχs.contMDiff.comp contMDiff_snd)).contMDiffOn
      refine (hgs.comp (hFs.comp h1 fun p hp => ⟨hp.1.1.1, trivial⟩) fun p hp =>
        (huv (mk_mem_prod hp.1.1.2 (hIv (hχ p.2)))).2).congr fun p hp => ?_
      exact if_pos hp.1.2
    · exact (hΦ.comp (contMDiff_snd.prodMk contMDiff_fst)).contMDiffOn.congr fun p hp =>
        if_neg fun h => disjoint_left.1 hVd h hp.1
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    rcases hsut x hx with h | h
    · obtain ⟨h1, h2, -⟩ := hES x h t ht
      exact ⟨h1.1, by rw [h2]; exact abs_le.2 ht⟩
    · obtain ⟨-, -, h1, h2⟩ := hEF x h t ht
      exact ⟨h1, by rw [h2]; exact abs_le.2 ht⟩
  · have hsgn (x) (hx : x ∈ P.sutures) (t) (ht : t ∈ Icc (-r) r) : P.sign (E (x, t)) = t :=
      (hsut x hx).elim (fun h => (hES x h t ht).2.1) fun h => (hEF x h t ht).2.2.2
    rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨x', t'⟩ ⟨hx', ht'⟩ hxt
    obtain rfl : t = t' := by rw [← hsgn x hx t ht, ← hsgn x' hx' t' ht', hxt]
    rcases hsut x hx with h | h <;> rcases hsut x' hx' with h' | h'
    · have h1 := (hES x h t ht).2.2
      rw [hxt, (hES x' h' t ht).2.2] at h1
      have hCt : C * t ∈ Icc (-δ) δ := hχ1 (t := t) ht ▸ hχ t
      have h2 := congrArg Prod.fst (hbij.injOn (mk_mem_prod (hιS x' h') hCt)
        (mk_mem_prod (hιS x h) hCt) h1)
      exact Prod.ext (hιi (hPU (Piece.edge_subset_side hx.1)) (hPU (Piece.edge_subset_side hx'.1))
        h2.symm) rfl
    · exact absurd (hxt ▸ (hEF x' h' t ht).2.1) (hES x h t ht).1.2
    · exact absurd (hxt ▸ (hEF x h t ht).2.1) (hES x' h' t ht).1.2
    · rw [(hEF x h t ht).1, (hEF x' h' t ht).1] at hxt
      have := congrArg (Φ (-t)) hxt
      rw [← hadd, ← hadd, neg_add_cancel, h0, h0] at this
      rw [this]
  · rintro y ⟨hy, hys⟩
    have hyI : P.sign y ∈ Icc (-r) r := abs_le.1 hys
    by_cases hyc : y ∈ c '' (univ ×ˢ Ioo (-1) 1)
    · have h1 : |P.sign y + -P.sign y| ≤ r := by rw [add_neg_cancel, abs_zero]; exact hr.le
      obtain ⟨h2, h3⟩ := hline y hy hys _ h1
      have hx : Φ (-P.sign y) y ∈ P.filled := by
        refine (hsut _ ⟨h2, by rw [h3, add_neg_cancel]⟩).resolve_left fun h => ?_
        exact h.1.2 (hannulus y hy hys _ h1 hyc)
      refine ⟨(Φ (-P.sign y) y, P.sign y), ⟨P.filled_subset hx, hyI⟩, ?_⟩
      rw [(hEF _ hx _ hyI).1, ← hadd, add_neg_cancel, h0]
    · have hyC : y ∈ coreEdge P c := ⟨hy, hyc⟩
      have h1 := (hm.eventually_eq y hyC (.inr (by nlinarith))).self_of_nhds
      obtain ⟨⟨x', s⟩, ⟨hx', hs⟩, hxs⟩ := hbij.surjOn (show ι y ∈ {x | Q.height x = 0 ∧
        |Q.sign x| ≤ δ} from ⟨(hc.core y hyC).1, by
          rw [h1, abs_mul, abs_of_pos hC]; nlinarith⟩)
      have hs' : s = C * P.sign y := by rw [← h1, ← hxs, (hfib x' hx' s hs).1]
      obtain ⟨x, hx, rfl, hxs'⟩ := hm.exists_eq hc hx'.1 (by rw [hx'.2, abs_zero]; norm_num)
      rw [hx'.2] at hxs'
      have hxS : x ∈ S := ⟨hx, ((mul_eq_zero.1 hxs'.symm).resolve_left hC.ne')⟩
      refine ⟨(x, P.sign y), ⟨⟨hx.1, hxS.2⟩, hyI⟩, ?_⟩
      obtain ⟨h2, -, h3⟩ := hES x hxS _ hyI
      rw [← hs', hxs] at h3
      exact hιi (hPU (Piece.edge_subset_side h2.1)) (hPU (Piece.edge_subset_side hy)) h3
  · rcases hsut x hx with h | h
    · obtain ⟨h1, h2, h3⟩ := hES x h t ht
      have hCt : C * t ∈ Icc (-δ) δ := hχ1 ht ▸ hχ t
      exact ⟨h2, by rw [edgeMap_of_mem h1, edgeMap_of_mem h.1, h3, (hfib _ (hιS x h) _ hCt).2]⟩
    · obtain ⟨-, ⟨⟨z, s⟩, ⟨-, hs⟩, hzs⟩, -, h2⟩ := hEF x h t ht
      refine ⟨h2, ?_⟩
      rw [← hc.zero] at h
      obtain ⟨⟨w, q⟩, ⟨-, rfl : q = 0⟩, rfl⟩ := h
      rw [← hzs, edgeMap_annulus hs, edgeMap_annulus (by norm_num)]

end FurtherTheorems.ZeroSurgery
