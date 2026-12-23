/-
A handleslide realised in a disc keeps the Spin^c structures of the crossings outside the disc.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.Slide.FieldChange
import Canon.Lemmas.FloerTheory.SuturedRefined.Slide.PlanarFit
import Canon.Lemmas.Sutured.Slides.LowerKilled
import Canon.Lemmas.Sutured.Slides.Realise.SideChange
import Canon.Lemmas.Sutured.Slides.Realise.SideSlide

/-!
# Slides in a disc

Let a map embed a round disc with one hole in the surface of a diagram, the hole bounded by one
lower circle and the disc meeting no lower circle but this and a second one, and move the second
inside the disc by an isotopy of the plane, across the hole if need be, so that it ends off the
hole.  Lower the zero of the second circle below a level in which the hole is capped off; the
field pushed there along the isotopy has the moved circle.  The trajectories through the crossings
outside the disc pass that level outside the support, and those through the rim of the hole do
not reach it, so they and the structures of these crossings stay.

## Main results

* `FarFloer.Sutured.exists_discSlide`: the slid diagram and the classes.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric FloerAnalysis Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {or : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold or} (D : BalancedDiagram γ)

set_option maxHeartbeats 800000 in
-- the level, the capped disc and the pushed field are built in one proof
/-- **A slide in a disc.**  The lower circle `j` is moved inside a disc with one hole, bounded by
the lower circle `i`, by an isotopy of the plane that ends off the hole.  A diagram with the moved
circle has, at every tuple of crossings outside the disc or on the rim of its hole, the class
that the diagram has there. -/
theorem exists_discSlide {i j : Fin D.size} (hij : i ≠ j) {U : Set ℂ} {P : ℂ → D.Surface}
    (hU : IsOpen U) (hinj : InjOn P U) (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hPd : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
    {o c : ℂ} {R ρ : ℝ} (hρ : 0 < ρ) (hin : ‖c - o‖ + ρ < R)
    (hsub : closedBall o R \ ball c ρ ⊆ U) (hi : P '' sphere c ρ = range (D.lower i))
    (hmiss : ∀ l, l ≠ i → l ≠ j →
      Disjoint (P '' (closedBall o R \ ball c ρ)) (range (D.lower l)))
    {S₀ : Set ℂ} (hS₀ : IsCompact S₀) (hS₀R : S₀ ⊆ ball o R)
    (G : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) S₀ᶜ)
    (hG : ∀ z ∈ closedBall o R \ ball c ρ, P z ∈ range (D.lower j) →
      G.map 1 z ∉ closedBall c ρ)
    {δ : Circle → D.Surface}
    (hδ : range δ = range (D.lower j) \ P '' (closedBall o R \ ball c ρ) ∪
      P '' (G.map 1 '' {z | z ∈ closedBall o R \ ball c ρ ∧ P z ∈ range (D.lower j)}))
    (hsys : _root_.Sutured.Slides.IsCompleteSystem (update D.lower j δ))
    (hcr : HeegaardFloer.CurveFamily.Crosses (update D.lower j δ) D.upper) :
    ∃ (E : BalancedDiagram γ) (h : E.size = D.size), range E.inclusion = range D.inclusion ∧
      (∀ l, E.lowerInM l = D.inclusion ∘ update D.lower j δ (Fin.cast h l)) ∧
      (∀ l, E.upperInM l = D.upperInM (Fin.cast h l)) ∧
      ∀ T s, Disjoint T (D.inclusion '' (P '' (closedBall o R \ closedBall c ρ))) →
        D.HasClassAt T s → E.HasClassAt T s := by
  classical
  have := D.t2Space_surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  set Δ := closedBall o R \ ball c ρ
  set J := {z | z ∈ Δ ∧ P z ∈ range (D.lower j)}
  -- the moved circle misses the other circles
  have hhole : ∀ z ∈ Δ, P z ∈ range (D.lower i) → z ∈ closedBall c ρ := fun z hz hm => by
    obtain ⟨y, hy, hyz⟩ := hi.symm.subset hm
    have hyΔ : y ∈ Δ := ⟨mem_closedBall_iff_norm.2 (by
      linarith [norm_sub_le_norm_sub_add_norm_sub y c o, mem_sphere_iff_norm.1 hy]),
      fun h => (mem_ball.1 h).ne (mem_sphere.1 hy)⟩
    exact hinj (hsub hyΔ) (hsub hz) hyz ▸ sphere_subset_closedBall hy
  have hJc : ∀ z ∈ J, z ∉ closedBall c ρ := fun z hz hzc => by
    have hzs : z ∈ sphere c ρ :=
      mem_sphere.2 (le_antisymm (mem_closedBall.1 hzc) (not_lt.1 hz.1.2))
    exact disjoint_left.1 (D.lower_pairwise_disjoint hij)
      (hi.subset (mem_image_of_mem P hzs)) hz.2
  have hGR : ∀ t, ∀ z ∈ closedBall o R, G.map t z ∈ closedBall o R := fun t z hz => by
    by_contra hn
    have h := G.map_eq_self t _ fun h => hn (ball_subset_closedBall (hS₀R h))
    exact hn (((G.map t).injective h).symm ▸ hz)
  have hGJ : ∀ z ∈ J, G.map 1 z ∈ Δ := fun z hz =>
    ⟨hGR 1 z hz.1.1, fun h => hG z hz.1 hz.2 (ball_subset_closedBall h)⟩
  have hgood : ∀ x ∈ Δ, x ∉ closedBall c ρ → ∀ l, l ≠ j → P x ∉ range (D.lower l) :=
    fun x hx hxc l hl hm => by
      rcases eq_or_ne l i with rfl | hli
      · exact hxc (hhole x hx hm)
      · exact disjoint_left.1 (hmiss l hli hl) (mem_image_of_mem P hx) hm
  have hδgood : ∀ z ∈ range δ, ∀ l, l ≠ j → z ∉ range (D.lower l) := fun z hz l hl hm => by
    rcases hδ.subset hz with ⟨h, -⟩ | ⟨-, ⟨y, hy, rfl⟩, rfl⟩
    · exact disjoint_left.1 (D.lower_pairwise_disjoint hl) hm h
    · exact hgood _ (hGJ y hy) (hG y hy.1 hy.2) l hl hm
  -- coordinates that fit the hole
  have hΔc : IsCompact Δ := (isCompact_closedBall o R).diff isOpen_ball
  have hJk : IsCompact J := hΔc.of_isClosed_subset
    ((hP.continuousOn.mono hsub).preimage_isClosed_of_isClosed hΔc.isClosed
      (isCompact_range (D.lower_isSmoothEmbedding j).isEmbedding.continuous).isClosed)
    fun z hz => hz.1
  obtain ⟨F, R', hR', hFs, hFb, hFN, hFR⟩ := exists_concentricCoordinates hρ hin
    (N := (J ∪ G.map 1 '' J)ᶜ) (hJk.union (hJk.image (G.map 1).continuous)).isClosed.isOpen_compl
    (by
      rintro z hz (h | ⟨y, hy, rfl⟩)
      exacts [hJc z h hz, hG y hy.1 hy.2 hz])
  set U' := F ⁻¹' U
  set P' : ℂ → D.Surface := P ∘ F
  have hU' : IsOpen U' := hU.preimage F.continuous
  have hPi' : InjOn P' U' := fun x hx y hy h => F.injective (hinj hx hy h)
  have hP' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P' U' :=
    hP.comp F.contMDiff.contMDiffOn subset_rfl
  have hPd' : ∀ z ∈ U', Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P' z) := fun z hz => by
    rw [mfderiv_comp z ((hP.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))
      ((F.contMDiff z).mdifferentiableAt (by simp))]
    exact (hPd _ hz).comp (F.mfderivToContinuousLinearEquiv (by simp) z).injective
  have hFΔ : ∀ x : ℂ, ‖x‖ ≤ R' → 1 / 4 ≤ ‖x‖ → F x ∈ Δ := fun x h1 h2 => by
    refine ⟨hFR.subset (mem_image_of_mem F (mem_closedBall_zero_iff.2 h1)), fun h => ?_⟩
    obtain ⟨y, hy, hyx⟩ := hFb.symm.subset (ball_subset_closedBall h)
    obtain rfl := F.injective hyx
    have hys : y ∈ sphere (0 : ℂ) (1 / 4) := mem_sphere_zero_iff_norm.2
      (le_antisymm (mem_closedBall_zero_iff.1 hy) h2)
    exact (mem_ball.1 h).ne (mem_sphere.1 (hFs.subset (mem_image_of_mem F hys)))
  -- heights and the level
  obtain ⟨v, Θ, s, hs0, hs1, hvw, has, H, -⟩ := D.exists_isSideFlow
  obtain ⟨-, -, -, hzero, hlz, huz, -, -, -⟩ := id D.isGradientLike
  have ha : ∀ l, |D.height (D.lowerZero l)| < s := fun l => has _ ((hzero _).2 (Or.inl ⟨l, rfl⟩))
  have hsad : ∀ l, ∃ k Φ, IsSaddleChart v (D.lowerZero l) k Φ := fun l => by
    obtain ⟨Φ, hΦ, -⟩ := (hlz l).1.exists_isSaddleChart (v := v)
      (isOpen_Iio.preimage D.isGradientLike.2.1.continuous.abs) (ha l)
      fun q (hq : |D.height q| < s) => hvw q hq.le
    exact ⟨0, Φ, hΦ⟩
  obtain ⟨lo, hlo1, hlo⟩ : ∃ lo, -s < lo ∧ ∀ l, lo < D.height (D.lowerZero l) :=
    (eventually_mem_nhdsWithin.and (eventually_all.2 fun l =>
      nhdsWithin_le_nhds (eventually_lt_nhds (abs_lt.1 (ha l)).1))).exists (f := 𝓝[>] (-s))
  obtain ⟨hi', hhi1, hhi⟩ : ∃ hi, hi < 0 ∧ ∀ l, D.height (D.lowerZero l) < hi :=
    (eventually_mem_nhdsWithin.and (eventually_all.2 fun l =>
      nhdsWithin_le_nhds (eventually_gt_nhds (H.height_neg l)))).exists (f := 𝓝[<] (0 : ℝ))
  have hlh : lo < hi' := (hlo i).trans (hhi i)
  set tj := (3 * lo + hi') / 4 with htj
  set th := (lo + 3 * hi') / 4 with hth
  set b := (lo + hi') / 2 with hbdef
  obtain ⟨g, K, h', hT, hK, hKsub, hKoff, hcases, -⟩ := H.exists_height hsad (lo := lo)
    (hi := hi') (by linarith) hhi1 (fun l => ⟨hlo l, hhi l⟩) (fun l => if l = j then tj else th)
    (fun l => by split_ifs <;> constructor <;> simp only [htj, hth] <;> linarith)
    isOpen_univ fun l => subset_univ _
  have hTj : g (D.lowerZero j) = tj := (hT j).trans (if_pos rfl)
  have hTl : ∀ l, l ≠ j → g (D.lowerZero l) = th := fun l hl => (hT l).trans (if_neg hl)
  have hlev : ∀ q, g q = 0 ↔ D.height q = 0 := fun q => by
    rcases hcases q with he | ⟨h1, h2⟩
    · rw [he]
    · exact ⟨fun h0 => absurd h0 (ne_of_lt (h2.2.trans hhi1)),
        fun h0 => absurd h0 (ne_of_lt (h1.2.trans hhi1))⟩
  have hle : ∀ q, -1 < g q → g q ≤ 0 → -1 < D.height q ∧ D.height q ≤ 0 := fun q h1 h2 => by
    rcases hcases q with he | ⟨h3, -⟩
    · rw [← he]; exact ⟨h1, h2⟩
    · exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hneg : ∀ l, g (D.lowerZero l) < 0 := fun l => by
    rw [hT l]; split_ifs <;> simp only [htj, hth] <;> linarith
  have H' := H.congr_height h' hlev hle hneg hsad
  have hvw' : ∀ q, |g q| ≤ s → v q = D.field q := fun q hq => hvw q <| by
    rcases hcases q with he | ⟨h3, -⟩
    · rwa [← he]
    · exact abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hb : b ∈ Ioo (-1 : ℝ) 0 :=
    ⟨by simp only [hbdef]; linarith, by simp only [hbdef]; linarith⟩
  have hjb : g (D.lowerZero j) < b := by rw [hTj]; simp only [htj, hbdef]; linarith
  have hhigh : ∀ l, l ≠ j → b < g (D.lowerZero l) := fun l hl => by
    rw [hTl l hl]; simp only [hth, hbdef]; linarith
  have hbne : ∀ q, g q = b → v q ≠ 0 := fun q hq h0 => by
    obtain ⟨l, rfl⟩ := H'.mem_range q h0 (hq ▸ hb.1) (hq ▸ hb.2.le)
    rcases eq_or_ne l j with rfl | hl
    · exact hjb.ne hq
    · exact (hhigh l hl).ne' hq
  obtain ⟨cs, hRS, hι', hd', -, hπ⟩ := exists_levelSurface (o := or) h'.contMDiff_height
    h'.contMDiff_field (c := b) fun q _ hq => h'.mfderiv_pos q (hbne q hq)
  set ι' : {q : M | q ∈ (𝓡∂ 3).interior M ∧ g q = b} → M := Subtype.val
  have hιe' : Topology.IsEmbedding ι' := Topology.IsEmbedding.subtypeVal
  have hιr' : range ι' = {q | q ∈ (𝓡∂ 3).interior M ∧ g q = b} := Subtype.range_coe_subtype
  have : IsManifold 𝓘(ℝ, ℂ) ∞ {q : M | q ∈ (𝓡∂ 3).interior M ∧ g q = b} :=
    HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨p', hp'⟩ := H'.exists_passage D.contMDiff D.injective_mfderiv hb hjb hι' hιe' hd' hιr'
  obtain ⟨e, -, he, heT⟩ := H'.exists_passageCircle hsad hb hjb
    (by rw [hTj]; simp only [htj]; linarith) hhigh hι' hιe' hd' hιr' (fun z hz => (hp' z hz).1)
    fun z hz => (hp' z fun l hl hm =>
      disjoint_left.1 (D.lower_pairwise_disjoint hl) hm hz).2.1.continuousAt.continuousWithinAt
  -- the capped disc
  have hwout : ∀ x : ℂ, ‖x‖ ≤ R' → (1 : ℝ) < ‖x - ((R' + 3 : ℝ) : ℂ)‖ := fun x hx => by
    have h1 := norm_sub_norm_le ((R' + 3 : ℝ) : ℂ) x
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_sub_rev] at h1
    linarith
  obtain ⟨Q, V, hV, hQi, hQs, hQd, hsubV, hQP, hQW⟩ := H'.exists_cappedMap D.contMDiff
    D.injective_mfderiv hsad hb (hhigh i hij) (fun l hl => by
      rcases eq_or_ne l j with rfl | hlj
      · exact hjb.not_ge hl.1
      · rw [hTl l hlj, hTl i hij] at hl; exact hl.2.false)
    hι' hιe' hd' hιr' hp' hU' hPi' hP' hPd' (o := 0) (w := ((R' + 3 : ℝ) : ℂ)) (R := R')
    (r := 1)
    (fun z hz => ⟨by rw [sub_zero]; linarith, hwout z (by linarith)⟩)
    (fun z hz => hsub (hFΔ z (by simpa using hz.1) hz.2.1))
    (fun x hx hx4 l hl => hgood _ (hFΔ x (by simpa using hx.1) hx.2.1) (fun h => by
      obtain ⟨y, hy, hyx⟩ := hFb.symm.subset h
      rw [F.injective hyx, mem_closedBall_zero_iff] at hy
      linarith) l hl)
    (by rw [image_comp, hFs]; exact hi)
  have hVball : closedBall (0 : ℂ) R' ⊆ V := fun x hx =>
    hsubV ⟨by simpa using mem_closedBall_zero_iff.1 hx,
      (hwout x (mem_closedBall_zero_iff.1 hx)).le⟩
  -- the isotopy in the disc
  set S₁ := F.symm '' S₀
  have hS₁ : IsCompact S₁ := hS₀.image F.symm.continuous
  have hS₁R : S₁ ⊆ closedBall 0 R' := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hFR.symm.subset (ball_subset_closedBall (hS₀R hz))
    simpa using hy
  let G' : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) S₁ᶜ :=
    { map := fun t => (F.trans (G.map t)).trans F.symm
      contMDiff_map := F.symm.contMDiff.comp
        (f := fun p : ℝ × ℂ => G.map p.1 (F p.2)) (G.contMDiff_map.comp
          (f := fun p : ℝ × ℂ => (p.1, F p.2))
          (contMDiff_fst.prodMk (F.contMDiff.comp contMDiff_snd)))
      contMDiff_symm := F.symm.contMDiff.comp
        (f := fun p : ℝ × ℂ => (G.map p.1).symm (F p.2)) (G.contMDiff_symm.comp
          (f := fun p : ℝ × ℂ => (p.1, F p.2))
          (contMDiff_fst.prodMk (F.contMDiff.comp contMDiff_snd)))
      map_zero := fun z => by simp [G.map_zero]
      map_eq_self := fun t z hz => by
        show F.symm (G.map t (F z)) = z
        rw [G.map_eq_self t _ fun h => hz ⟨_, h, F.symm_apply_apply z⟩, F.symm_apply_apply] }
  obtain ⟨A, hA⟩ := exists_imageIsotopy hV hQi hQs hQd hS₁ (hS₁R.trans hVball) G'
  have hL : IsCompact (Q '' S₁) :=
    hS₁.image_of_continuousOn (hQs.continuousOn.mono (hS₁R.trans hVball))
  -- orbits through the support start in the disc
  have hout : ∀ z, (∀ l, l ≠ j → z ∉ range (D.lower l)) → z ∉ P '' Δ → p' z ∉ Q '' S₁ := by
    rintro z hz hzΔ ⟨x, hx, hxz⟩
    have h1 : ι' (Q x) = levelPoint g Θ b (D.inclusion z) := by rw [hxz, (hp' z hz).1]
    obtain ⟨hzi, hz0⟩ := H'.range_eq.subset (mem_range_self z)
    have h2 : Θ (-levelTime g Θ b (D.inclusion z)) (ι' (Q x)) = D.inclusion z := by
      rw [h1, levelPoint, h'.flow_neg_flow]
    have h3 := hQW x ⟨by simpa using mem_closedBall_zero_iff.1 (hS₁R hx),
      (hwout x (mem_closedBall_zero_iff.1 (hS₁R hx))).le⟩ (-levelTime g Θ b (D.inclusion z))
      (by rw [h2, hz0])
    rw [h2] at h3
    obtain ⟨y, ⟨w, hw, rfl⟩, hy⟩ := h3
    exact hzΔ ⟨F w, hFΔ w (by simpa using hw.1) hw.2.1, D.isEmbedding.injective hy⟩
  -- the images of the two circles
  have hcirc : ∀ z ∈ J,
      p' (P z) ∈ p' '' range (D.lower j) ∧
        A.map 1 (p' (P z)) = p' (P (G.map 1 z)) := fun z hz => by
    refine ⟨mem_image_of_mem p' hz.2, ?_⟩
    obtain ⟨x, hx, rfl⟩ := hFR.symm.subset hz.1.1
    have hfar : ∀ w, F w ∈ J ∪ G.map 1 '' J → 1 / 2 ≤ ‖w‖ := fun w hw => not_lt.1 fun h =>
      hFN (mem_image_of_mem F (mem_closedBall_zero_iff.2 h.le)) hw
    have hGx : F (G'.map 1 x) = G.map 1 (F x) := F.apply_symm_apply _
    have hQx : Q x = p' (P (F x)) := hQP x (hfar x (Or.inl hz))
    rw [← hQx, hA 1 x (hVball hx), hQP _ (hfar _ (Or.inr (hGx ▸ mem_image_of_mem _ hz)))]
    exact congrArg (fun w => p' (P w)) hGx
  have hAδ : A.map 1 '' (p' '' range (D.lower j)) = p' '' range δ := by
    have hfix : ∀ z ∈ range (D.lower j), z ∉ P '' Δ → A.map 1 (p' z) = p' z := fun z hz hzΔ =>
      A.map_eq_self 1 _ (hout z (fun l hl hm =>
        disjoint_left.1 (D.lower_pairwise_disjoint hl) hm hz) hzΔ)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      by_cases hzΔ : z ∈ P '' Δ
      · obtain ⟨y, hy, rfl⟩ := hzΔ
        rw [(hcirc y ⟨hy, hz⟩).2, hδ]
        exact mem_image_of_mem p' (Or.inr (mem_image_of_mem P (mem_image_of_mem _ ⟨hy, hz⟩)))
      · rw [hfix z hz hzΔ, hδ]
        exact mem_image_of_mem p' (Or.inl ⟨hz, hzΔ⟩)
    · rintro _ ⟨z, hz, rfl⟩
      rcases hδ.subset hz with ⟨hzj, hzΔ⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      · exact ⟨p' z, mem_image_of_mem p' hzj, hfix z hzj hzΔ⟩
      · exact ⟨_, (hcirc y hy).1, (hcirc y hy).2⟩
  -- the pushed field
  obtain ⟨C₂, u, hC₂, hC₂sub, hC₂v, hC₂L, hu, huoff, hrate, hpush⟩ :=
    h'.exists_pushBelow D.isGradientLike.1 hs1 (by simp only [hbdef]; linarith : -s < b) hb.2.le
      hvw' hbne hι' hιe' hιr' hπ hL A
  have hC₂g : ∀ q ∈ C₂, |g q| ≤ s := fun q hq =>
    abs_le.2 ⟨(hC₂sub hq).2.1.le, by linarith [(hC₂sub hq).2.2, hb.2]⟩
  have hKneg : ∀ q ∈ K ∪ C₂, D.height q < 0 ∧ g q ∈ Ioo (-s) 0 := by
    rintro q (hq | hq)
    · obtain ⟨-, h2⟩ := hKsub hq
      refine ⟨by linarith [h2.2], ?_⟩
      rcases hcases q with he | ⟨-, h4⟩
      · rw [he]; exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      · exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
    · obtain ⟨-, h2⟩ := hC₂sub hq
      refine ⟨?_, h2.1, h2.2.trans hb.2⟩
      rcases hcases q with he | ⟨h3, -⟩
      · rw [← he]; exact h2.2.trans hb.2
      · linarith [h3.2]
  have hoff : ∀ q ∉ K ∪ C₂, g q = D.height q ∧ u q = D.field q := fun q hq =>
    ⟨hKoff q fun h => hq (Or.inl h), huoff q fun h => hq (Or.inr h)⟩
  have hnear : ∀ l, ∀ᶠ q in 𝓝 (D.lowerZero l), u q = D.field q := fun l => by
    obtain ⟨k, Φ, hΦ⟩ := hsad l
    exact eventually_of_mem (hC₂.isClosed.isOpen_compl.mem_nhds
      fun hq => hC₂v _ hq (hΦ.field_centre h')) huoff
  have hgl : IsGradientLike γ u g D.lowerZero D.upperZero := by
    refine D.isGradientLike.congr_on_compact (hK.union hC₂)
      (fun q hq => hq.elim (fun h => (hKsub h).1) fun h => (hC₂sub h).1) hu h'.contMDiff_height
      (fun q hq => (hoff q hq).symm) (fun q hq => ⟨by linarith [(hKneg q hq).2.1], by
        linarith [(hKneg q hq).2.2]⟩) (fun q h0 => ⟨?_, fun hn => ?_, fun hp => ?_⟩)
      fun q hq hwq => ?_
    · rcases (hzero q).1 h0 with ⟨l, rfl⟩ | ⟨k, rfl⟩
      · exact hnear l
      · filter_upwards [(hK.union hC₂).isClosed.isOpen_compl.mem_nhds
          fun hq => ((hKneg _ hq).1.trans (huz k).2).false] with y hy using (hoff y hy).2
    · by_cases hq : q ∈ K ∪ C₂
      exacts [(hKneg q hq).2.2, (hoff q hq).1 ▸ hn]
    · by_cases hq : q ∈ K ∪ C₂
      exacts [absurd (hKneg q hq).1 hp.not_gt, (hoff q hq).1 ▸ hp]
    · by_cases h2 : q ∈ C₂
      · rw [hrate q h2, ← hvw' q (hC₂g q h2)]
        exact h'.mfderiv_pos q (hC₂v q h2)
      · obtain ⟨-, h1⟩ := hKsub (hq.resolve_right h2)
        have he := hvw q (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩)
        rw [huoff q h2, ← he]
        exact h'.mfderiv_pos q (he.symm ▸ hwq)
  obtain ⟨E, hE, hEr, hEu, -, hlow, hupp⟩ := D.exists_lowerChanged (δ := update D.lower j δ) hgl
    (fun q => by
      by_cases hq : q ∈ K ∪ C₂
      exacts [Or.inl ⟨(hKneg q hq).1, (hKneg q hq).2.2⟩, Or.inr (hoff q hq)])
    hs0 hs1 (fun l => by
      rw [hT l]
      refine abs_le.2 ?_
      split_ifs <;> constructor <;> simp only [htj, hth] <;> linarith)
    hsys hcr (by
      intro v' Ξ hΞ hv' l
      obtain ⟨k, Φ, hΦ⟩ := hsad l
      have hkey := fun q hqi hq0 => hpush v' Ξ hΞ hv' q hqi hq0 (D.lowerZero l)
        (hΦ.field_centre h')
        (by rw [hT l]; split_ifs <;> simp only [htj, hth] <;> linarith) (hneg l)
      rcases eq_or_ne l j with rfl | hl
      swap
      · rw [update_of_ne hl, H'.image_range l]
        ext q
        exact and_congr_right fun hqi => and_congr_right fun hq0 =>
          ((hkey q hqi hq0).1 (hhigh l hl)).symm
      rw [update_self]
      ext q
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨hzi, hz0⟩ := H'.range_eq.subset (mem_range_self z)
        refine ⟨hzi, hz0, ((hkey _ hzi hz0).2 hjb).2 ?_⟩
        obtain ⟨x, hx, hxz⟩ := hAδ.symm.subset (mem_image_of_mem p' hz)
        refine ⟨levelTime g Θ b (D.inclusion z), x, ?_, ?_⟩
        · rw [hxz, (hp' z (hδgood z hz)).1]
          rfl
        · exact heT.subset (he.symm.subset hx)
      · rintro ⟨hqi, hq0, hlim⟩
        obtain ⟨τ, x, hτ, hx⟩ := ((hkey q hqi hq0).2 hjb).1 hlim
        obtain ⟨z, hz, hzx⟩ :=
          hAδ.subset (mem_image_of_mem (A.map 1) (he.subset (heT.symm.subset hx)))
        refine ⟨z, hz, ?_⟩
        rw [← hzx, (hp' z (hδgood z hz)).1] at hτ
        obtain ⟨hv, -⟩ := H'.exists_time_below hb hjb (hδgood z hz)
        obtain ⟨hzi, hz0⟩ := H'.range_eq.subset (mem_range_self z)
        have hvq : v q ≠ 0 := fun h0 => by
          obtain ⟨l', hl'⟩ := H'.mem_range q h0 (by rw [hq0]; norm_num) hq0.le
          exact (hneg l').ne (by rw [hl', hq0])
        have h1 : levelPoint g Θ 0 (Θ τ q) = levelPoint g Θ 0 (levelPoint g Θ b (D.inclusion z)) :=
          congrArg _ hτ
        rw [h'.levelPoint_flow hvq ⟨0, by rw [h'.map_zero, hq0]⟩, h'.levelPoint_self hvq hq0,
          h'.levelPoint_levelPoint hv ⟨0, by rw [h'.map_zero, hz0]⟩,
          h'.levelPoint_self hv hz0] at h1
        exact h1.symm)
  refine ⟨E, hE, hEr, hlow, hupp, fun T sp hTΔ hT' => ?_⟩
  -- the trajectories outside the disc miss the change
  obtain ⟨x, p, hp, hpT, hsp⟩ := hT'
  have hpΔ : ∀ k, p k ∈ range (D.lower j) → p k ∉ P '' Δ := fun k hk ⟨z, hz, hzp⟩ =>
    disjoint_left.1 hTΔ (hpT ▸ mem_range_self k) (mem_image_of_mem _
      ⟨z, ⟨hz.1, hJc z ⟨hz, hzp.symm ▸ hk⟩⟩, hzp⟩)
  obtain ⟨σ, τ, hσ, hτ, -⟩ := D.exists_perm_mem_circles hp
  choose cv hcv hcv0 hcva hcvb _ _ _ using fun k => D.exists_trajectory (hσ k) (hτ k)
  have hvzero : ∀ {q}, D.field q = 0 → q ∉ C₂ := fun {q} hq hqC =>
    hC₂v q hqC ((hvw q (has q hq).le).trans hq)
  have hcC : ∀ k, Disjoint (closure (range (cv k))) C₂ := fun k => by
    have hza : D.field (D.lowerZero (σ k)) = 0 := (hzero _).2 (Or.inl ⟨_, rfl⟩)
    have hzb : D.field (D.upperZero (τ k)) = 0 := (hzero _).2 (Or.inr ⟨_, rfl⟩)
    refine Disjoint.mono_left
      (Manifold.closure_range_subset_insert (hcv k).continuous (hcva k) (hcvb k))
      (disjoint_insert_left.2 ⟨hvzero hza, disjoint_insert_left.2 ⟨hvzero hzb, ?_⟩⟩)
    have hcurve : IsMIntegralCurve (cv k) v := fun r => by
      have hmono := D.monotone_height_comp (hcv k)
      have hf := D.isGradientLike.2.1.continuous
      have h1 : D.height (D.lowerZero (σ k)) ≤ D.height (cv k r) :=
        hmono.le_of_tendsto ((hf.tendsto _).comp (hcva k)) r
      have h2 : D.height (cv k r) ≤ D.height (D.upperZero (τ k)) :=
        hmono.ge_of_tendsto ((hf.tendsto _).comp (hcvb k)) r
      rw [hvw _ (abs_le.2 ⟨by linarith [(abs_lt.1 (ha (σ k))).1],
        by linarith [(abs_lt.1 (has _ hzb)).2]⟩)]
      exact hcv k r
    have horb : ∀ r, cv k r = Θ r (D.inclusion (p k)) := fun r => by
      have h := h'.eq_flow (hcurve.isMIntegralCurveOn _) (a := -(|r| + 1)) (b := |r| + 1)
        (s := 0) (t := r) ⟨by linarith [abs_nonneg r], by linarith [abs_nonneg r]⟩
        ⟨by linarith [neg_abs_le r], by linarith [le_abs_self r]⟩
      simpa [hcv0 k] using h
    rw [disjoint_left]
    rintro _ ⟨r, rfl⟩ hr
    obtain ⟨t, y, hy, hyt⟩ := hC₂L _ hr
    rw [horb, ← h'.map_add] at hyt
    have hgy : g (Θ (t + r) (D.inclusion (p k))) = b := hyt ▸ (hιr'.subset (mem_range_self y)).2
    rcases eq_or_ne (σ k) j with hkj | hkj
    · have hgd : ∀ l, l ≠ j → p k ∉ range (D.lower l) := fun l hl hm =>
        disjoint_left.1 (D.lower_pairwise_disjoint hl) hm (hkj ▸ hσ k)
      obtain ⟨hv, -⟩ := H'.exists_time_below hb hjb hgd
      refine hout (p k) hgd (hpΔ k (hkj ▸ hσ k)) ?_
      have hpy : p' (p k) = y := hιe'.injective (by
        rw [(hp' _ hgd).1, levelPoint, h'.levelTime_eq hv hgy, hyt])
      exact hpy ▸ hy
    · have h1 : g (D.lowerZero (σ k)) ≤ g (Θ (t + r) (D.inclusion (p k))) :=
        (h'.monotone_height _).le_of_tendsto ((h'.contMDiff_height.continuous.tendsto _).comp
          ((hcva k).congr horb)) _
      linarith [hhigh _ hkj]
  have hσ' : ∀ k, p k ∈ range (update D.lower j δ (σ k)) := fun k => by
    rcases eq_or_ne (σ k) j with hkj | hkj
    · rw [hkj, update_self, hδ]
      exact Or.inl ⟨hkj ▸ hσ k, hpΔ k (hkj ▸ hσ k)⟩
    · rw [update_of_ne hkj]
      exact hσ k
  obtain ⟨x', p'', hp'', hpp⟩ := exists_generator_of_points hE hEr hlow hupp hσ' hτ
  refine ⟨x', p'', hp'', ?_, isGeneratorSpinc_of_field_change hE hC₂.isClosed
    (fun q hq => hEu ▸ huoff q hq) (fun q hq t _ h0 => ?_) hp hcv hcv0 hcC hp'' hpp hsp⟩
  · rw [← hpT, show E.inclusion ∘ p'' = (D.inclusion ∘ p) ∘ Fin.cast hE from funext hpp]
    exact (finCongr hE).surjective.range_comp _
  · rw [hEu] at h0
    have h := congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q) h0
    rw [map_add, map_smul, map_smul, map_zero] at h
    have h2 : (1 - t) * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (D.field q)) +
        t * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (u q)) = 0 := h
    have h3 := h'.mfderiv_pos q (hC₂v q hq)
    rw [hrate q hq, ← hvw' q (hC₂g q hq)] at h2
    linarith

end FarFloer.Sutured

end
