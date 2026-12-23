/-
The band path of a slide in neck bands.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.BandSum
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.BandWindow
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.BridgeRegion
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.LevelBand
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.StripBands
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.RightSystems

/-!
# The band path of a slide

In the picture of a slide positive neck bands are adjusted so that the slid curve has the
coordinates of the bridge near its foot and the circle those of the levels.  The bridge is then a
band path between the two, in the picture.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_planePath`: the band path.
-/

open Set Function Filter Metric HeegaardFloer FloerAnalysis Manifold3 BorderedFloer
open BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBand IsPositiveAt)
open FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedUniqueness.Glue (fixedSide)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- The velocity of a plane curve read in a disc is the image of its velocity. -/
theorem curveVelocity_disc_comp {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {χ : ℂ → X}
    {O : Set ℂ} (hχ : BP.IsDisc χ O) {γ : ℝ → ℂ} {t : ℝ} {v : ℂ} (hγ : HasDerivAt γ v t)
    (ht : γ t ∈ O) :
    curveVelocity (χ ∘ γ) t = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ (γ t) : ℂ →L[ℝ] ℂ) v := by
  rw [curveVelocity, ((hχ.mdifferentiableAt ht).hasMFDerivAt.comp t
    hγ.hasFDerivAt.hasMFDerivAt).mfderiv]
  show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ (γ t) : ℂ →L[ℝ] ℂ) ((1 : ℝ) • v) = _
  rw [one_smul]

/-- Band coordinates that avoid a compact set on their middle avoid it near it. -/
theorem eventually_band_notMem {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {G : ℝ × ℝ → S} (hG : IsBand G) {M : Set S} (hM : IsClosed M)
    (h : ∀ u, G (u, 0) ∉ M) : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u, G (u, t) ∉ M := by
  have h' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) (2 * π), G (u, t) ∉ M := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => ?_
    exact (hG.contMDiff.continuous.comp continuous_swap).continuousAt.eventually
      (hM.isOpen_compl.eventually_mem (show (G ∘ Prod.swap) (0, u) ∈ Mᶜ from h u))
  filter_upwards [h'] with t ht u
  obtain ⟨v, hv, he⟩ := (show Periodic (fun u => G (u, t)) (2 * π) from
    fun u => hG.periodic u t).exists_mem_Ico₀ Real.two_pi_pos u
  exact fun hu => ht v ⟨hv.1, hv.2.le⟩ (he ▸ hu)

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {Q : Set (GluedSurface L H)}
  {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}

/-- **The band path** of a slide in neck bands adjusted to its picture. -/
theorem exists_planePath (hG : IsNeckBands L H Q G) (hpos : ∀ i, IsPositiveAt (G i) 0)
    {χ : ℂ → GluedSurface L H} {O C : Set ℂ} (hχ : BP.IsDisc χ O)
    {a q : ℝ → ℝ} {m r r₁ : ℝ} (hP : IsSlidePlane a q m r r₁ O C)
    {s j : Fin (L.genus + H.genus)} (hsj : s ≠ j) (hjarc : ∀ l, j ≠ arcPlace L H l)
    (hcurve : ∀ z ∈ O, χ z ∈ range (fun u => G s (u, 0)) ↔ z.im ^ 2 = a z.re)
    (hcirc : sphere (m : ℂ) r ⊆ O) (hcore : χ '' sphere (m : ℂ) r = range fun u => G j (u, 0))
    (hothers : ∀ i, i ≠ s → i ≠ j → Disjoint (χ '' O) (range fun u => G i (u, 0)))
    {u₀ k : ℝ} (hu₀ : u₀ ∈ Ioo π (2 * π)) (hk : 0 < k) (hfoot : G s (u₀, 0) = χ r₁)
    (hspeed : curveVelocity (fun u => G s (u, 0)) u₀ =
      curveVelocity (fun x : ℝ => χ ((r₁ : ℂ) - (k * x : ℝ) * Complex.I)) 0) :
    ∃ (G' : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H) (F : ℝ → ℝ) (κ c γ ζ δ : ℝ),
      IsBridge a F m r r₁ k κ c γ ζ ∧ IsNeckBands L H Q G' ∧
      G' j = χ ∘ roundLevel m r κ ∧ (∀ p, roundLevel m r κ p ∈ O) ∧
      IsBandPath G' ∅ s j (χ ∘ bridge F c m r κ k) u₀ π δ ∧
      ∀ x y : ℝ, |x| ≤ δ → y ∈ Icc 0 1 → bridge F c m r κ k (x, y) ∈ O ∧
        (0 < y → χ (bridge F c m r κ k (x, y)) ∉ range fun u => G' s (u, 0)) := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  have hband := hG.bands.isBand
  set N := G j '' {p : ℝ × ℝ | |p.2| < 1}
  have hN : IsOpen N := (hband j).isOpen_image
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const) fun p hp => hp
  have hNcore : χ '' sphere (m : ℂ) r ⊆ N := by
    rw [hcore]
    exact range_subset_iff.2 fun u => mem_image_of_mem _ (by simp)
  obtain ⟨κ, ⟨F, c, γ, ζ, hB⟩, hlband, hlpos, hlcore, hlmem⟩ :=
    ((hP.eventually_exists_isBridge hk).and
      (eventually_isBand_roundLevel hχ hP.pos hcirc hN hNcore)).exists
  obtain ⟨δ₁, hδ₁, hδ₁1, hwidth, hrect⟩ := hB.exists_rect_mem_region hP
  set b := bridge F c m r κ k
  have hbO : ∀ x y : ℝ, |x| ≤ δ₁ → y ∈ Icc 0 1 → b (x, y) ∈ O :=
    fun x y hx hy => hP.subset (hrect x y hx hy).1
  have hb0 : b (0, 0) = (r₁ : ℂ) := by
    apply Complex.ext <;> simp [b, bridge, IsBridge.bridgeX_of_le, hB.inv_zero]
  -- near the foot the bridge has the velocity of the slid curve
  have hbv : HasDerivAt (fun x : ℝ => b (x, 0)) (-(k : ℂ) * Complex.I) 0 := by
    have hs : HasDerivAt (fun x : ℝ => k * Real.sin x) k 0 := by
      simpa using (Real.hasDerivAt_sin 0).const_mul k
    have hFd : HasDerivAt F (deriv F 0) ((k * Real.sin 0) ^ 2) := by
      simpa using ((hB.contDiffOn_inv.contDiffAt (Ioo_mem_nhds (by linarith [hB.height_pos])
        hB.height_pos)).differentiableAt (by simp)).hasDerivAt
    have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hFd.comp (0 : ℝ) (hs.pow 2)).prodMk hs.neg)
    refine HasDerivAt.congr_of_eventuallyEq (h.congr_deriv ?_) (Eventually.of_forall fun x => ?_)
    · apply Complex.ext <;> simp
    · apply Complex.ext <;>
        simp [b, bridge, IsBridge.bridgeX_of_le, bridgeScale,
          IsBridge.blend_eq_zero (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
  have hlin : HasDerivAt (fun x : ℝ => (r₁ : ℂ) - (k * x : ℝ) * Complex.I) (-(k : ℂ) * Complex.I)
      0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul k).ofReal_comp.mul_const Complex.I).const_sub
      (r₁ : ℂ)
  have hr₁ : (r₁ : ℂ) ∈ O := hb0 ▸ hbO 0 0 (by simp [hδ₁.le]) ⟨le_rfl, zero_le_one⟩
  -- the window of the slid curve
  set V : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < δ₁} ∩ b ⁻¹' O
  have hstrip : IsOpen {p : ℝ × ℝ | |p.1| < δ₁} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hbc : ∀ p ∈ {p : ℝ × ℝ | |p.1| < δ₁}, ContDiffAt ℝ ∞ b p :=
    fun p hp => hB.contDiffAt_bridge hwidth (le_of_lt hp)
  have hV : IsOpen V := ContinuousOn.isOpen_inter_preimage
    (fun p hp => (hbc p hp).continuousAt.continuousWithinAt) hstrip hχ.isOpen
  have harea : ∀ p ∈ V, 0 < signedArea (fderiv ℝ b p (1, 0)) (fderiv ℝ b p (0, 1)) :=
    fun p hp => hB.signedArea_pos hδ₁1 hwidth (le_of_lt hp.1)
  have hloc : ∀ p ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (χ ∘ b) p := fun p hp =>
    isLocalDiffeomorphAt_disc_comp hχ (by
      filter_upwards [hV.mem_nhds hp] with y hy using ⟨hbc y hy.1, hy.2⟩) (harea p hp).ne'
  have h0V : (0 : ℝ × ℝ) ∈ V := ⟨by simpa using hδ₁, show b (0, 0) ∈ O by rw [hb0]; exact hr₁⟩
  obtain ⟨ρ, hρ, hρu, Φ, μ, hμ, hΦcd, hΦb, hΦp, hΦs, hΦ0, hΦm, hΦid, hΦf⟩ :
      ∃ ρ : ℝ, 0 < ρ ∧ (ρ ≤ u₀ - π ∧ ρ ≤ 2 * π - u₀) ∧
        ∃ (Φ : ℝ × ℝ → ℝ × ℝ) (μ : ℝ), 0 < μ ∧ ContDiff ℝ ∞ Φ ∧ IsBand (G s ∘ Φ) ∧
          IsPositiveAt (G s ∘ Φ) 0 ∧ (∀ p : ℝ × ℝ, |p.2| < 1 → |(Φ p).2| < 1) ∧
          (∀ u, (Φ (u, 0)).2 = 0) ∧ StrictMono (fun u => (Φ (u, 0)).1) ∧
          (∀ u, (∀ n : ℤ, ρ ≤ |u - u₀ - n * (2 * π)|) → Φ (u, 0) = (u, 0)) ∧
          ∀ x y, |x| ≤ μ → |y| ≤ μ → G s (Φ (u₀ + x, y)) = (χ ∘ b) (x, y) := by
    have hev := exists_band_window (hband s) (hpos s) hV h0V hloc (u₀ := u₀)
      (show χ (b (0, 0)) = G s (u₀, 0) by rw [hb0, hfoot])
      (fun x hx => (hcurve _ hx.2).2 (hB.bridge_start hwidth (le_of_lt hx.1)))
      (by
        rw [hspeed, show (fun x : ℝ => (χ ∘ b) (x, 0)) = χ ∘ fun x : ℝ => b (x, 0) from rfl,
          curveVelocity_disc_comp hχ hbv (by rw [hb0]; exact hr₁)]
        refine Eq.trans ?_ (curveVelocity_disc_comp hχ hlin (by simpa using hr₁)).symm
        rw [hb0, mul_zero, Complex.ofReal_zero, zero_mul, sub_zero])
      (bandArea_disc_comp_pos hχ ((hbc 0 h0V.1).differentiableAt (by simp)) h0V.2 (harea 0 h0V))
    obtain ⟨ρ, ⟨hρ, hρ'⟩, h⟩ := ((show ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧
      ρ ≤ min (u₀ - π) (2 * π - u₀) from (eventually_mem_nhdsWithin).and
        (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds
          (lt_min (by linarith [hu₀.1]) (by linarith [hu₀.2]))))).and hev).exists
    exact ⟨ρ, hρ, le_min_iff.1 hρ', h⟩
  set φ : ℝ → ℝ := fun u => (Φ (u, 0)).1
  have hΦeq : ∀ u, Φ (u, 0) = (φ u, 0) := fun u => Prod.ext rfl (hΦ0 u)
  have hfix : ∀ n : ℤ, φ (n * (2 * π)) = n * (2 * π) ∧ φ (π + n * (2 * π)) = π + n * (2 * π) := by
    refine fun n => ⟨congrArg Prod.fst (hΦid _ fun i => ?_), congrArg Prod.fst (hΦid _ fun i => ?_)⟩
    all_goals
      rcases le_or_gt n i with h | h
      · have : (n : ℝ) ≤ i := by exact_mod_cast h
        rw [le_abs]
        exact Or.inr (by nlinarith [Real.pi_pos, hu₀.1, hρu.1])
      · have : (i : ℝ) + 1 ≤ n := by exact_mod_cast h
        rw [le_abs]
        exact Or.inl (by nlinarith [Real.pi_pos, hu₀.2, hρu.1, hρu.2])
  have hφc : Continuous φ := continuous_fst.comp (hΦcd.continuous.comp (by fun_prop))
  have hφs : Surjective φ := fun v => by
    obtain ⟨n, hn, hn'⟩ : ∃ n : ℤ, n * (2 * π) ≤ v ∧ v ≤ (n + 1 : ℤ) * (2 * π) := by
      refine ⟨⌊v / (2 * π)⌋, (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le _),
        (div_le_iff₀ Real.two_pi_pos).1 ?_⟩
      push_cast
      exact (Int.lt_floor_add_one _).le
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc (hn.trans hn') hφc.continuousOn
      (show v ∈ Icc (φ (n * (2 * π))) (φ ((n + 1 : ℤ) * (2 * π))) by
        rw [(hfix n).1, (hfix (n + 1)).1]; exact ⟨hn, hn'⟩)
    exact ⟨u, hu⟩
  -- the adjusted bands
  set G' := update (update G s (G s ∘ Φ)) j (χ ∘ roundLevel m r κ)
  have hG's : G' s = G s ∘ Φ := by simp [G', hsj]
  have hG'j : G' j = χ ∘ roundLevel m r κ := by simp [G']
  have hG'o : ∀ i, i ≠ s → i ≠ j → G' i = G i := fun i h h' => by simp [G', h, h']
  have hband' : ∀ i, IsBand (G' i) ∧ IsPositiveAt (G' i) 0 := fun i => by
    rcases eq_or_ne i j with rfl | hij
    · rw [hG'j]; exact ⟨hlband, hlpos⟩
    rcases eq_or_ne i s with rfl | his
    · rw [hG's]; exact ⟨hΦb, hΦp⟩
    · rw [hG'o i his hij]; exact ⟨hband i, hpos i⟩
  have hcore' : ∀ i, (range fun u => G' i (u, 0)) = range fun u => G i (u, 0) := fun i => by
    rcases eq_or_ne i j with rfl | hij
    · simp only [hG'j, comp_apply]
      rw [hlcore, hcore]
    rcases eq_or_ne i s with rfl | his
    · simp only [hG's, comp_apply, hΦeq]
      exact hφs.range_comp fun u => G i (u, 0)
    · rw [hG'o i his hij]
  have hneck : IsNeckBands L H Q G' := by
    refine isNeckBands_of_strips hG (fun i => (hband' i).1) (fun i p hp => ?_) hcore' fun l => ?_
    · rcases eq_or_ne i j with rfl | hij
      · obtain ⟨p', hp', he⟩ := (hlmem p).2
        exact ⟨p', hp', by rw [hG'j, he]; rfl⟩
      rcases eq_or_ne i s with rfl | his
      · exact ⟨Φ p, hΦs p hp, by rw [hG's]; rfl⟩
      · exact ⟨p, hp, by rw [hG'o i his hij]⟩
    · have hl := (hjarc l).symm
      rcases eq_or_ne (arcPlace L H l) s with he | he
      · have h0 : φ 0 = 0 := by simpa using (hfix 0).1
        have hπ : φ π = π := by simpa using (hfix 0).2
        have h2π : φ (2 * π) = 2 * π := by simpa using (hfix 1).1
        obtain ⟨n, hn, hn0, hnπ⟩ := hG.crossing l
        refine ⟨⟨n, hn, ?_, ?_⟩, fun u hu => ?_, fun u hu => ?_⟩
        all_goals simp only [he, hG's, comp_apply, hΦeq]
        · rwa [h0, ← he]
        · rwa [hπ, ← he]
        · rw [← he]
          exact hG.mem_leftPart l _ ⟨h0 ▸ hΦm hu.1, hπ ▸ hΦm hu.2⟩
        · rw [← he]
          exact hG.mem_rightPart l _ ⟨hπ ▸ hΦm hu.1, h2π ▸ hΦm hu.2⟩
      · rw [hG'o _ he hl]
        exact ⟨hG.crossing l, hG.mem_leftPart l, hG.mem_rightPart l⟩
  -- between the ends the path is off thin bands
  obtain ⟨δ₀, hδ₀, hδ₀μ, hδ₀r, hδ₀4⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ μ ∧ δ₀ < δ₁ ∧ δ₀ ≤ 1 / 4 :=
    ⟨min (min μ (δ₁ / 2)) (1 / 4), lt_min (lt_min hμ (half_pos hδ₁)) (by norm_num),
      (min_le_left _ _).trans (min_le_left _ _),
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₁),
      min_le_right _ _⟩
  set R : Set (ℝ × ℝ) := Icc (-δ₀) δ₀ ×ˢ Icc δ₀ (1 - δ₀)
  have hR : ∀ p ∈ R, |p.1| ≤ δ₁ ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ 0 < p.2 ∧ p.2 < 1 := fun p hp =>
    ⟨(abs_le.2 hp.1).trans hδ₀r.le, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩,
      by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hMc : IsCompact ((χ ∘ b) '' R) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn fun p hp =>
      ((hχ.contMDiffOn.contMDiffAt (hχ.isOpen.mem_nhds (hbO _ _ (hR p hp).1 (hR p hp).2.1))).continuousAt.comp
        (hB.contDiffAt_bridge hwidth (hR p hp).1).continuousAt).continuousWithinAt
  have hMoff : ∀ i u, G' i (u, 0) ∉ (χ ∘ b) '' R := by
    rintro i u ⟨p, hp, he⟩
    obtain ⟨hp1, hp2, hp0, hp1'⟩ := hR p hp
    have hO := hbO _ _ hp1 hp2
    have hmem : χ (b p) ∈ range fun u => G i (u, 0) := hcore' i ▸ ⟨u, he.symm⟩
    rcases eq_or_ne i s with rfl | his
    · exact ((hrect _ _ hp1 hp2).2.1 hp0).ne ((hcurve _ hO).1 hmem).symm
    rcases eq_or_ne i j with rfl | hij
    · rw [← hcore] at hmem
      obtain ⟨z, hz, hze⟩ := hmem
      obtain rfl := hχ.injOn (hcirc hz) hO hze
      have hnorm : ((b p).re - m) ^ 2 + (b p).im ^ 2 = r ^ 2 := by
        rw [← mem_sphere_iff_norm.1 hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq]
      linarith [(hrect _ _ hp1 hp2).2.2 hp1']
    · exact disjoint_left.1 (hothers i his hij) ⟨_, hO, rfl⟩ hmem
  obtain ⟨δ', hδ', hthin⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 fun i =>
    eventually_band_notMem (hband' i).1 hMc.isClosed (hMoff i))
  set δ := min (min δ₀ (δ' / 2)) (min ((u₀ - π) / 2) ((2 * π - u₀) / 2))
  have hδ : 0 < δ := lt_min (lt_min hδ₀ (half_pos hδ'))
    (lt_min (by linarith [hu₀.1]) (by linarith [hu₀.2]))
  have hδ₀' : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδu : δ ≤ (u₀ - π) / 2 ∧ δ ≤ (2 * π - u₀) / 2 := le_min_iff.1 (min_le_right _ _)
  have hδt : δ < δ' :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ')
  have hend : ∀ x y : ℝ, |x| ≤ δ₀ → |y| ≤ δ₀ → (χ ∘ b) (x, 1 - y) = G' j (π - x, y) :=
    fun x y hx hy => by
      rw [hG'j, comp_apply, comp_apply]
      exact congrArg χ (hB.bridge_end (hx.trans (by linarith [Real.two_le_pi]))
        (by linarith [(abs_le.1 hy).2]))
  have hstart : ∀ x y : ℝ, |x| ≤ δ₀ → |y| ≤ δ₀ → (χ ∘ b) (x, y) = G' s (u₀ + x, y) :=
    fun x y hx hy => by
      rw [hG's]
      exact (hΦf x y (hx.trans hδ₀μ) (hy.trans hδ₀μ)).symm
  refine ⟨G', F, κ, c, γ, ζ, δ, hB, hneck, hG'j, fun p => (hlmem p).1, ⟨hsj, fun i => (hband' i).2, hδ,
    by linarith, ⟨?_, ?_⟩, ⟨V, hV, fun p hp => ?_, ?_, ?_, hloc⟩, ?_, ?_, ?_, disjoint_empty _,
    fun _ _ => notMem_empty _⟩, fun x y hx hy => ⟨hbO x y (hx.trans (hδ₀'.trans hδ₀r.le)) hy, ?_⟩⟩
  · linarith [hu₀.1, hδu.1]
  · linarith [hu₀.2, hδu.2]
  · have h := hδ₀'.trans_lt hδ₀r
    exact ⟨(abs_le.2 hp.1).trans_lt h, hbO _ _ ((abs_le.2 hp.1).trans h.le) hp.2⟩
  · exact hχ.contMDiffOn.comp (fun p hp => (hbc p hp.1).contMDiffAt.contMDiffWithinAt) fun p hp =>
      hp.2
  · exact fun p hp p' hp' he => hB.injOn_bridge hδ₁1 hwidth
      (show |p.1| ≤ δ₁ from le_of_lt hp.1) (show |p'.1| ≤ δ₁ from le_of_lt hp'.1)
      (hχ.injOn hp.2 hp'.2 he)
  · exact fun x y hx hy => hstart x y (hx.trans hδ₀') (hy.trans hδ₀')
  · exact fun x y hx hy => hend x y (hx.trans hδ₀') (hy.trans hδ₀')
  · intro x y hx hy hy' i p hp he
    have hp1 : |p.2| < 1 := by linarith
    rcases lt_or_ge y δ₀ with h | h
    · have hy0 : |y| ≤ δ₀ := abs_le.2 ⟨by linarith, h.le⟩
      rw [hstart x y (hx.trans hδ₀') hy0] at he
      obtain rfl := hneck.bands.eq_of_apply_eq _ _ _ _ (by linarith) hp1 he
      have h2 := ((hband' _).1.injective _ _ (show |((u₀ + x, y) : ℝ × ℝ).2| < 1 by linarith) hp1
        he).1
      linarith [(abs_le.1 hp).2]
    rcases le_or_gt y (1 - δ₀) with h' | h'
    · refine hthin p.2 (mem_ball_zero_iff.2 (hp.trans_lt hδt)) i p.1 ?_
      exact ⟨(x, y), ⟨abs_le.1 (hx.trans hδ₀'), h, h'⟩, he⟩
    · have hy0 : |1 - y| ≤ δ₀ := abs_le.2 ⟨by linarith, by linarith⟩
      have he' : G' j (π - x, 1 - y) = G' i p := by
        rw [← hend x (1 - y) (hx.trans hδ₀') hy0, sub_sub_cancel, he]
      obtain rfl := hneck.bands.eq_of_apply_eq _ _ _ _ (by linarith) hp1 he'
      have h2 := ((hband' _).1.injective _ _ (show |((π - x, 1 - y) : ℝ × ℝ).2| < 1 by linarith)
        hp1 he').1
      linarith [(abs_le.1 hp).2]
  · intro hy0 hmem
    rw [hcore'] at hmem
    exact ((hrect _ _ (hx.trans (hδ₀'.trans hδ₀r.le)) hy).2.1 hy0).ne
      ((hcurve _ (hbO x y (hx.trans (hδ₀'.trans hδ₀r.le)) hy)).1 hmem).symm

end FloerTheory.BorderedUniqueness.Lower

end
