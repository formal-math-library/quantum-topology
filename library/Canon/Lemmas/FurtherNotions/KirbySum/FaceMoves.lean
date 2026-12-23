/-
Isotopies of the front face of one of two handlebodies side by side.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FurtherNotions.KirbyFullness.Feet
import Canon.Lemmas.FurtherNotions.KirbySum.Moves
import Canon.Lemmas.FurtherNotions.KirbyValue.HeightChange
import Canon.Lemmas.Skein.BallExistence

/-!
# The boundary connected sum respects 2-equivalence

An isotopy of the front face of a relative 2-handlebody moves points far away, and on its way the
face may have any height.  After a correction of the heights it is cut off outside a large ball.  So
it can take place on one side of the wall between two handlebodies side by side.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsFaceIsotopy.exists_isSupportedFamily`: isotopies of
  the front face are cut off.
* `FurtherNotions.RelativeHandlebody.Handlebody.IsIsotopic.beside_right`,
  `FurtherNotions.RelativeHandlebody.Handlebody.IsIsotopic.beside_left`
* `FurtherNotions.RelativeHandlebody.Handlebody.TwoEquivalent.beside`: the boundary connected sums of
  2-equivalent handlebodies are 2-equivalent.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

open KirbySum

/-- The part of a compact subset of the front boundary drawn outside the feet is bounded. -/
theorem Region.exists_isCompact_trace (R : Region) {A : Set R.Front} (hA : IsCompact A) :
    ∃ K, IsCompact K ∧ R.trace A ⊆ K ∧ balls R.feet ⊆ K := by
  have hB : IsCompact (balls R.feet) := by
    have e : balls R.feet = ⋃ φ ∈ R.feet, ⋃ b, φ b '' closedBall 0 2 := by
      ext p
      simp [balls]
    rw [e]
    exact R.isFeet.finite.isCompact_biUnion fun φ hφ => isCompact_iUnion fun b =>
      (isCompact_closedBall 0 2).image (R.isFeet.contDiff φ hφ b).continuous
  have ho : ∀ n : ℕ, IsOpen (R.toFront '' {p | ‖(p : Space)‖ < n}) := fun n =>
    Region.isOpenQuotientMap_toFront.isOpenMap _
      (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
  obtain ⟨n, hn⟩ := hA.elim_directed_cover _ ho (fun x _ => by
    obtain ⟨p, rfl⟩ := R.surjective_toFront x
    obtain ⟨n, hn⟩ := exists_nat_gt ‖(p : Space)‖
    exact mem_iUnion.2 ⟨n, p, hn, rfl⟩) (directed_of_isDirected_le fun m n hmn =>
      image_mono fun p (hp : ‖(p : Space)‖ < m) => hp.trans_le (Nat.cast_le.2 hmn))
  refine ⟨closedBall 0 n ∪ balls R.feet, (isCompact_closedBall _ _).union hB, ?_,
    subset_union_right⟩
  rintro p ⟨hp, hpA⟩
  obtain ⟨q, hq, e⟩ := hn hpA
  obtain e | ⟨φ, hφ, b, v, hv, -, e⟩ := Region.toFront_eq_toFront_iff.1 e
  · have hq : ‖(q : Space)‖ < n := hq
    rw [e] at hq
    exact Or.inl (mem_closedBall_zero_iff.2 hq.le)
  · exact Or.inr ⟨φ, hφ, !b, _, mem_closedBall_of_mem_shell (invert_mem_shell hv), e.symm⟩

namespace Handlebody

variable {s t : ℕ} {h h' : ℝ} {F : ℝ → Space → Space}

/-- The ball of the first standard foot contains a piece of the vertical line through its centre. -/
theorem mem_balls_standardFeet {n : ℕ} (hn : 0 < n) {z z' : ℝ} (hz : |z' - z| ≤ 1 / 4) :
    !₂[1 / 2, 0, z'] ∈ balls (standardFeet n z) := by
  refine ⟨_, ⟨0, hn, rfl⟩, false, EuclideanSpace.single 2 (8 * (z' - z)), ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num)]
    linarith
  · ext i
    fin_cases i <;> simp [standardFoot]

/-- The parts of the picture that do not move relative to the floor and to the ceiling stay apart
during an isotopy of the front face. -/
theorem IsFaceIsotopy.exists_gap (hF : IsFaceIsotopy s t h h' F) (hh : 1 ≤ h) :
    ∃ (c : ℝ → ℝ) (a b : ℝ), ContDiff ℝ ∞ c ∧ c 0 = 0 ∧ c 1 = h' - h ∧ a + b ≤ 1 / 2 ∧
      (∀ u, a + b < h + c u) ∧
      (∀ p ∈ {p | p 2 ≤ 0} ∪ balls (standardFeet s 0), p 2 ≤ a) ∧
      ∀ p ∈ {p | h ≤ p 2} ∪ balls (standardFeet t h), h - b ≤ p 2 ∧ ∀ u, F u p = raise (c u) p := by
  obtain ⟨c, hc, hcF⟩ := hF.ceiling
  have hcr : ∀ u, F u (EuclideanSpace.single 2 h) 2 = h + c u := fun u => by
    rw [hcF u _ (Or.inl (by simp)), raise_apply_two]
    simp
  refine ⟨c, if s = 0 then 0 else 1 / 4, if t = 0 then 0 else 1 / 4, ?_, ?_, hc, ?_, fun u => ?_,
    fun p hp => ?_, fun p hp => ⟨?_, fun u => hcF u p hp⟩⟩
  · rw [show c = fun u => F u (EuclideanSpace.single 2 h) 2 - h from funext fun u => by
      rw [hcr, add_sub_cancel_left]]
    exact (contDiff_euclidean.1 (hF.contDiff.comp (contDiff_id.prodMk contDiff_const)) 2).sub
      contDiff_const
  · have e := hcr 0
    rw [hF.zero] at e
    simpa using e
  · split_ifs <;> norm_num
  · set a : ℝ := if s = 0 then 0 else 1 / 4 with ha
    set b : ℝ := if t = 0 then 0 else 1 / 4 with hb
    by_contra! hle
    have h1 : F u !₂[1 / 2, 0, a] = !₂[1 / 2, 0, a] := by
      refine hF.floor u _ ?_
      rcases s.eq_zero_or_pos with hs | hs
      · exact Or.inl (show a ≤ 0 by rw [ha, if_pos hs])
      · exact Or.inr (mem_balls_standardFeet hs (by rw [ha, if_neg hs.ne']; norm_num))
    have h2 : F u !₂[1 / 2, 0, a - c u] = !₂[1 / 2, 0, a] := by
      rw [hcF u]
      · ext i
        fin_cases i <;> simp
      rcases t.eq_zero_or_pos with ht | ht
      · refine Or.inl (show h ≤ a - c u from ?_)
        rw [hb, if_pos ht] at hle
        linarith
      rcases le_or_gt h (a - c u) with h3 | h3
      · exact Or.inl h3
      rw [hb, if_neg ht.ne'] at hle
      exact Or.inr (mem_balls_standardFeet ht (abs_le.2 ⟨by linarith, by linarith⟩))
    have h3 := congrArg (fun p : Space => p 2) ((hF.bijective u).1 (h1.trans h2.symm))
    have h3 : a = a - c u := h3
    have h4 : a + b ≤ 1 / 2 := by
      rw [ha, hb]
      split_ifs <;> norm_num
    linarith
  · split_ifs with hs
    · obtain hp | ⟨φ, ⟨i, hi, -⟩, -⟩ := hp
      · exact hp
      · omega
    · obtain hp | hp := hp
      · exact (show p 2 ≤ 0 from hp).trans (by norm_num)
      · linarith [(abs_le.1 (abs_sub_le_of_mem_balls hp)).2]
  · split_ifs with ht
    · obtain hp | ⟨φ, ⟨i, hi, -⟩, -⟩ := hp
      · exact (sub_zero h).trans_le hp
      · omega
    · obtain hp | hp := hp
      · linarith [show h ≤ p 2 from hp]
      · linarith [(abs_le.1 (abs_sub_le_of_mem_balls hp)).1]

/-- **Isotopies of the front face are cut off.**  For an isotopy of the front face that ends at the
old height there is one with compact support which moves the points of a given compact set to the
same places. -/
theorem IsFaceIsotopy.exists_isSupportedFamily (hF : IsFaceIsotopy s t h h F) (hh : 1 ≤ h)
    {K : Set Space} (hK : IsCompact K) : ∃ Θ, Manifold.IsSupportedFamily univ Θ ∧
      (∀ u, ∀ p ∉ freePart s t h, Θ u p = p) ∧ EqOn (Θ 1) (F 1) K := by
  obtain ⟨c, a, b, hc, hc0, hc1, hab, hu, hfl, hce⟩ := hF.exists_gap hh
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hc.continuous.continuousOn
  obtain ⟨q, ε, hε, hq, hqd, hq0, hq1⟩ :=
    KirbyValue.exists_flat_step (δ := 1 / (2 * (1 + |M|))) (by positivity)
  set A : ℝ → ℝ → ℝ := fun u z => z - c u * q ((z - a) / (h + c u - (a + b))) with hA
  have hpos : ∀ u, 0 < h + c u - (a + b) := fun u => sub_pos.2 (hu u)
  have hAc : ContDiff ℝ ∞ fun z : ℝ × ℝ => A z.1 z.2 :=
    contDiff_snd.sub ((hc.comp contDiff_fst).mul (hq.comp ((contDiff_snd.sub contDiff_const).div
      ((contDiff_const.add (hc.comp contDiff_fst)).sub contDiff_const) fun z => (hpos z.1).ne')))
  have hAu : ∀ u, ContDiff ℝ ∞ (A u) := fun u => hAc.comp (contDiff_const.prodMk contDiff_id)
  have hAd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z, 0 < deriv (A u) z := fun u hu' z => by
    have hd := (hasDerivAt_id' z).fun_sub ((((hq.differentiable (by simp) _).hasDerivAt).comp z
      (((hasDerivAt_id' z).sub_const a).div_const (h + c u - (a + b)))).const_mul (c u))
    have e : deriv (A u) z = _ := hd.deriv
    obtain ⟨h1, h2⟩ := hqd ((z - a) / (h + c u - (a + b)))
    rw [e, sub_pos, mul_one_div, ← mul_div_assoc, div_lt_one (hpos u)]
    rcases le_total (c u) 0 with h3 | h3
    · exact (mul_nonpos_of_nonpos_of_nonneg h3 h1).trans_lt (hpos u)
    · have h4 : c u * (1 / (2 * (1 + |M|))) < 1 / 2 := by
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        linarith [hM (mem_image_of_mem c hu'), le_abs_self M]
      linarith [mul_le_mul_of_nonneg_left h2 h3]
  have hfix : ∀ u, ∀ p ∉ freePart s t h, warp (fun _ x => x) (A u) (F u p) = p := fun u p hp => by
    have key : ∀ {p' : Space}, p' 0 = p 0 → p' 1 = p 1 → A u (p' 2) = p 2 →
        warp (fun _ x => x) (A u) p' = p := fun h0 h1 h2 => by
      ext i
      fin_cases i
      exacts [h0, h1, h2]
    by_cases hp' : p ∈ {p | p 2 ≤ 0} ∪ balls (standardFeet s 0)
    · rw [hF.floor u p hp']
      refine key rfl rfl ?_
      simp only [hA]
      rw [hq0 _ ((div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hfl p hp')) (hpos u).le).trans
        hε.le), mul_zero, sub_zero]
    · have hp'' : p ∈ {p | h ≤ p 2} ∪ balls (standardFeet t h) := by
        by_contra h1
        exact hp ⟨⟨show 0 < p 2 from not_le.1 fun h2 => hp' (Or.inl h2),
          show p 2 < h from not_le.1 fun h2 => h1 (Or.inl h2)⟩,
          fun h2 => h2.elim (fun h2 => hp' (Or.inr h2)) fun h2 => h1 (Or.inr h2)⟩
      obtain ⟨h1, h2⟩ := hce p hp''
      rw [h2 u]
      refine key (by simp) (by simp) ?_
      simp only [hA]
      rw [raise_apply_two, hq1, mul_one, add_sub_cancel_right]
      refine le_trans (by linarith) ((one_le_div (hpos u)).2 ?_)
      linarith
  have hN : ∀ u ∈ Icc (0 : ℝ) 1, IsPositiveEmbedding (warp (fun _ x => x) (A u)) := fun u hu' =>
    isPositiveEmbedding_warp contDiff_snd (fun z x => by simp) (hAu u) (hAd u hu')
  have hi : ∀ u ∈ Icc (0 : ℝ) 1, Injective (warp (fun _ x => x) (A u) ∘ F u) := fun u hu' =>
    (hN u hu').injective.comp (hF.bijective u).1
  have hend : ∀ u p, c u = 0 → warp (fun _ x => x) (A u) p = p := fun u p hc => by
    ext i
    fin_cases i <;> simp [warp, hA, hc]
  have hNF : ContDiff ℝ ∞ (uncurry fun u => warp (fun _ x => x) (A u) ∘ F u) := by
    have hp := contDiff_euclidean.1 hF.contDiff
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [hp 0, hp 1, hAc.comp (contDiff_fst.prodMk (hp 2))]
  have hNd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p,
      Bijective (fderiv ℝ (warp (fun _ x => x) (A u) ∘ F u) p) := fun u hu' p => by
    rw [fderiv_comp p ((hN u hu').contDiff.differentiable (by simp) _)
      ((hF.contDiff_apply u).differentiable (by simp) p)]
    exact ((fderiv ℝ (warp (fun _ x => x) (A u)) (F u p)).toContinuousLinearEquivOfDetNeZero
      ((hN u hu').det_pos _).ne').bijective.comp (hF.bijective_fderiv u p)
  obtain ⟨Θ, τ, hΘ, -, -, hfixΘ, -, -, hτ1, -, hΘK⟩ :=
    Manifold.exists_supportedFamily_extending_fixing hK isOpen_univ (subset_univ K)
      hNF.contDiffOn (fun p _ => (hend 0 _ hc0).trans (congrFun hF.zero p)) (O := univ) isOpen_univ
      isOpen_empty (by simp) (fun u hu' => (hi u hu').injOn) (fun u hu' p _ => hNd u hu' p)
      (by simp) (isOpen_freePart s t h).isClosed_compl (fun u _ p hp => hfix u p hp.1)
      fun u hu' p _ hp => by rwa [hi u hu' (hfix u _ hp)] at hp
  refine ⟨Θ, hΘ, hfixΘ, fun p hp => ?_⟩
  rw [hΘK.self_of_nhdsSet p hp 1, hτ1]
  exact hend 1 _ (hc1.trans (sub_self h))

/-- An isotopy of the front face takes place inside the image of the front face under an embedding
of space. -/
theorem IsFaceIsotopy.exists_image (hF : IsFaceIsotopy s t h h F) (hh : 1 ≤ h) {S T : ℕ} {k : ℝ}
    {g : Space → Space} (hg : IsPositiveEmbedding g)
    (hgf : ∀ p ∈ freePart s t h, g p ∈ freePart S T k) {K : Set Space} (hK : IsCompact K) :
    ∃ G, IsFaceIsotopy S T k k G ∧ (∀ p ∈ K, G 1 (g p) = g (F 1 p)) ∧
      ∀ p ∉ range g, G 1 p = p := by
  obtain ⟨Θ, hΘ, hfix, hΘK⟩ := hF.exists_isSupportedFamily hh hK
  obtain ⟨G, hG, hGg⟩ := hΘ.exists_conj isOpen_univ hg.contDiff.contDiffOn hg.injective.injOn
    fun p _ => ((fderiv ℝ g p).toContinuousLinearEquivOfDetNeZero (hg.det_pos p).ne').bijective
  have hout : ∀ u, ∀ p ∉ range g, G u p = p := fun u p hp =>
    hG.eq_of_notMem u (by rwa [image_univ])
  have hfixG : ∀ u, ∀ p ∉ freePart S T k, G u p = p := fun u p hp => by
    by_cases hpg : p ∈ range g
    · obtain ⟨q, rfl⟩ := hpg
      rw [hGg u q trivial, hfix u q fun hq => hp (hgf q hq)]
    · exact hout u p hpg
  obtain ⟨G', hG', hinv⟩ := hG.exists_inverse
  refine ⟨G, ⟨hG.1, funext hG.2.1, fun u => ⟨G' u, hG'.contDiff u, fun p => (hinv u p).1,
    fun p => (hinv u p).2⟩, fun u p hp => hfixG u p fun hf => ?_, fun _ => 0, by simp,
    fun u p hp => ?_⟩, fun p hp => by rw [hGg 1 p trivial, hΘK hp], hout 1⟩
  · exact hp.elim (fun hp => (not_lt.2 hp : ¬ 0 < p 2) hf.1.1) fun hp => hf.2 (Or.inl hp)
  · rw [raise_zero, id]
    exact hfixG u p fun hf => hp.elim (fun hp => (not_lt.2 hp : ¬ p 2 < k) hf.1.2)
      fun hp => hf.2 (Or.inr hp)

variable {s' t' S T : ℕ} {W W₁ : Handlebody s t} {W' W₁' : Handlebody s' t'}

/-- An isotopy of the front face of one handlebody is an isotopy of another one in which it is
embedded, when the rest of the other handlebody lies outside the range. -/
theorem IsFaceIsotopy.isIsotopic_image_union {V V₁ : Handlebody S T}
    (hF : IsFaceIsotopy s t W.height W₁.height F)
    (h1 : ∀ φ ∈ W.handles, ∃ φ' ∈ W₁.handles, ∀ b, EqOn (φ' b) (F 1 ∘ φ b) (closedBall 0 2))
    (h2 : ∀ φ' ∈ W₁.handles, ∃ φ ∈ W.handles, ∀ b, EqOn (φ' b) (F 1 ∘ φ b) (closedBall 0 2))
    (h3 : W₁.trace = F 1 '' W.trace) (hV : V₁.height = V.height) {f : ℝ → ℝ → ℝ}
    (hg : ∀ h, 1 ≤ h → IsPositiveEmbedding (warp f (compress h)))
    (hgf : ∀ p ∈ freePart s t W.height, warp f (compress W.height) p ∈ freePart S T V.height)
    {E : Set AttachingMap} (hE : ∀ φ ∈ E, ∀ b v, φ b v ∉ range (warp f (compress W.height)))
    (hVW : V.handles = mapFeet (warp f (compress W.height)) W.handles ∪ E)
    (hVW₁ : V₁.handles = mapFeet (warp f (compress W₁.height)) W₁.handles ∪ E) {K : Set Space}
    (hK : Disjoint (range (warp f (compress W.height))) K)
    (ht : V.trace = warp f (compress W.height) '' W.trace ∪ K)
    (ht₁ : V₁.trace = warp f (compress W₁.height) '' W₁.trace ∪ K) : V.IsIsotopic V₁ := by
  obtain ⟨hc, -, hr⟩ := contDiff_compress W₁.one_le_height
  obtain ⟨S, hS, hS1⟩ := exists_isFaceIsotopy_stretch s t (h := W₁.height) (h' := W.height)
    (σ := stretch W.height ∘ compress W₁.height) (m := fun _ => 1)
    ((contDiff_stretch _).comp hc) (fun z => by
      rw [deriv_comp z ((contDiff_stretch _).differentiable (by simp) _)
        (hc.differentiable (by simp) z)]
      exact mul_pos (deriv_stretch_pos W.one_le_height _) (deriv_compress_pos W₁.one_le_height z))
    (fun z hz => by
      rw [comp_apply, compress_of_le W₁.one_le_height hz, stretch_of_le _ hz])
    (fun z hz => by
      rw [comp_apply, compress_of_ge W₁.one_le_height hz, stretch_of_ge _ (by linarith)]
      ring) contDiff_const (fun _ => one_pos) fun _ _ => rfl
  obtain ⟨H, hH, hH1⟩ := hF.exists_trans hS
  obtain ⟨K₀, hK₀, hWK₀, hfK₀⟩ := W.region.exists_isCompact_trace W.link.isCompact_coe
  obtain ⟨G, hG, hGg, hGout⟩ := hH.exists_image W.one_le_height (hg _ W.one_le_height) hgf hK₀
  have key : ∀ p ∈ K₀, G 1 (warp f (compress W.height) p) = warp f (compress W₁.height) (F 1 p) :=
    fun p hp => by
      have e : compress W.height (stretch W.height (compress W₁.height (F 1 p 2))) =
        compress W₁.height (F 1 p 2) := (contDiff_compress W.one_le_height).2.1 _
      rw [hGg p hp, hH1, comp_apply, hS1]
      simp [warp, e]
  refine Or.inl ⟨G, by rwa [hV], fun φ hφ => ?_, fun φ hφ => ?_, ?_⟩
  · rw [hVW] at hφ
    rw [hVW₁]
    obtain ⟨φ, hφ, rfl⟩ | hφ := hφ
    · obtain ⟨φ', hφ', e⟩ := h1 φ hφ
      refine ⟨_, Or.inl ⟨φ', hφ', rfl⟩, fun b v hv => ?_⟩
      beta_reduce
      rw [e b hv, comp_apply, comp_apply, key _ (hfK₀ ⟨φ, W.mem_feet hφ, b, v, hv, rfl⟩)]
    · exact ⟨φ, Or.inr hφ, fun b v _ => (hGout _ (hE φ hφ b v)).symm⟩
  · rw [hVW₁] at hφ
    rw [hVW]
    obtain ⟨φ', hφ', rfl⟩ | hφ := hφ
    · obtain ⟨φ, hφ, e⟩ := h2 φ' hφ'
      refine ⟨_, Or.inl ⟨φ, hφ, rfl⟩, fun b v hv => ?_⟩
      beta_reduce
      rw [e b hv, comp_apply, comp_apply, key _ (hfK₀ ⟨φ, W.mem_feet hφ, b, v, hv, rfl⟩)]
    · exact ⟨φ, Or.inr hφ, fun b v _ => (hGout _ (hE φ hφ b v)).symm⟩
  · rw [ht₁, ht, Set.image_union, h3, image_image, image_image]
    refine congrArg₂ _ (image_congr fun p hp => (key p (hWK₀ hp)).symm) ?_
    conv_lhs => rw [← image_id K]
    exact image_congr fun p hp => (hGout p fun h => disjoint_left.1 hK h hp).symm

/-- The balls of the feet of two families. -/
theorem balls_union (A B : Set AttachingMap) : balls (A ∪ B) = balls A ∪ balls B := by
  ext p
  simp only [balls, mem_ofPred_eq, mem_union, or_and_right, exists_or]

/-- The free part of the slab lies in the free part of the sum, to the left of the wall. -/
theorem putLeft_mem_freePart (hh : 1 ≤ h) {p : Space} (hp : p ∈ freePart s t h) :
    putLeft s t h p ∈ freePart (s + s') (t + t') 1 := by
  refine ⟨compress_mem_Ioo hh hp.1, fun hb => hp.2 ?_⟩
  rw [← balls_union] at hb ⊢
  obtain ⟨φ', hφ', b, v, hv, e⟩ := hb
  obtain ⟨φ, hφ, hc⟩ | ⟨φ, -, hc⟩ := exists_carriesFeet_of_mem_standardFeet hh le_rfl hφ' <;>
    rw [hc b hv] at e
  · exact ⟨φ, hφ, b, v, hv, (isPositiveEmbedding_putLeft s t hh).injective e⟩
  · exact absurd e.symm (putLeft_ne_putRight _ _)

/-- The free part of the slab lies in the free part of the sum, to the right of the wall. -/
theorem putRight_mem_freePart (hh : 1 ≤ h) {p : Space} (hp : p ∈ freePart s' t' h) :
    putRight s t h p ∈ freePart (s + s') (t + t') 1 := by
  refine ⟨compress_mem_Ioo hh hp.1, fun hb => hp.2 ?_⟩
  rw [← balls_union] at hb ⊢
  obtain ⟨φ', hφ', b, v, hv, e⟩ := hb
  obtain ⟨φ, -, hc⟩ | ⟨φ, hφ, hc⟩ := exists_carriesFeet_of_mem_standardFeet le_rfl hh hφ' <;>
    rw [hc b hv] at e
  · exact absurd e (putLeft_ne_putRight _ _)
  · exact ⟨φ, hφ, b, v, hv, (isPositiveEmbedding_putRight s t hh).injective e⟩

/-- Isotopies of the attaching maps of the first handlebody are isotopies of the sum. -/
theorem IsIsotopic.beside_right (h : W.IsIsotopic W₁) (W' : Handlebody s' t') :
    (W.beside W').IsIsotopic (W₁.beside W') := by
  obtain ⟨F, hF, h1, h2, h3⟩ | ⟨L, hL, rfl⟩ := h
  · refine hF.isIsotopic_image_union h1 h2 h3 rfl (fun _ => isPositiveEmbedding_putLeft s t)
      (fun p => putLeft_mem_freePart W.one_le_height)
      (E := mapFeet (putRight s t W'.height) W'.handles) ?_ rfl rfl
      (K := putRight s t W'.height '' W'.trace) ?_ (W.trace_beside W') (W₁.trace_beside W')
    · rintro _ ⟨φ, -, rfl⟩ b v ⟨p, e⟩
      exact putLeft_ne_putRight _ _ e
    · rw [disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, -, e⟩
      exact putLeft_ne_putRight _ _ e.symm
  · exact W.isIsotopic_beside_right_of_isotopicB hL W'

/-- Isotopies of the attaching maps of the second handlebody are isotopies of the sum. -/
theorem IsIsotopic.beside_left (W : Handlebody s t) (h : W'.IsIsotopic W₁') :
    (W.beside W').IsIsotopic (W.beside W₁') := by
  obtain ⟨F, hF, h1, h2, h3⟩ | ⟨L, hL, rfl⟩ := h
  · refine hF.isIsotopic_image_union h1 h2 h3 rfl (fun _ => isPositiveEmbedding_putRight s t)
      (fun p => putRight_mem_freePart W'.one_le_height)
      (E := mapFeet (putLeft s t W.height) W.handles) ?_ (union_comm _ _) (union_comm _ _)
      (K := putLeft s t W.height '' W.trace) ?_ ((W.trace_beside W').trans (union_comm _ _))
      ((W.trace_beside W₁').trans (union_comm _ _))
    · rintro _ ⟨φ, -, rfl⟩ b v ⟨p, e⟩
      exact putLeft_ne_putRight _ _ e.symm
    · rw [disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, -, e⟩
      exact putLeft_ne_putRight _ _ e
  · exact W.isIsotopic_beside_left_of_isotopicB W' hL

/-- A 2-deformation of the first handlebody is one of the sum. -/
theorem TwoEquivalent.beside_right (h : W.TwoEquivalent W₁) (W' : Handlebody s' t') :
    (W.beside W').TwoEquivalent (W₁.beside W') := by
  induction h with
  | rel W W₁ h =>
    exact .rel _ _ (h.imp (·.beside_right W') (Or.imp (·.beside_right W') (·.beside_right W')))
  | refl W => exact .refl _
  | symm W W₁ _ ih => exact ih.symm
  | trans W W₁ W₂ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- A 2-deformation of the second handlebody is one of the sum. -/
theorem TwoEquivalent.beside_left (W : Handlebody s t) (h : W'.TwoEquivalent W₁') :
    (W.beside W').TwoEquivalent (W.beside W₁') := by
  induction h with
  | rel W' W₁' h =>
    exact .rel _ _ (h.imp (·.beside_left W) (Or.imp (·.beside_left W) (·.beside_left W)))
  | refl W' => exact .refl _
  | symm W' W₁' _ ih => exact ih.symm
  | trans W' W₁' W₂' _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- **Boundary connected sums respect 2-equivalence.** -/
theorem TwoEquivalent.beside (h : W.TwoEquivalent W₁) (h' : W'.TwoEquivalent W₁') :
    (W.beside W').TwoEquivalent (W₁.beside W₁') :=
  (h.beside_right W').trans _ _ _ (h'.beside_left W₁)

end Handlebody

end FurtherNotions.RelativeHandlebody

end
