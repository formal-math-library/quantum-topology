/-
A slide of the circles of one side of a diagram keeps the fan.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Dilation
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.CutIsotopy
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.DiscSlab
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.RimCoordinates
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Foot.SlideIsotopy
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.LevelPaths
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SameCircles
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Shrink

/-!
# Slides of circles and fans

One circle of a handlebody is slid over another one in a ring of the surface. The handlebody is cut
along the disc of the second circle, one foot of the handle walks over the first circle and back to
its place around a closed loop. This carries the old circles to the new ones, and the framing keeps
its fan up to homotopy.

## Main results

* `FurtherProofs.KuperbergFramed.HasLooseFan.slide`: the fan after a slide.
-/

open Set Filter Metric Function Kuperberg Manifold Canon.Chartwise Manifold3.KKT
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {h : M → ℝ} {σ : ℝ} {g : ℕ} {γ γ' : Fin g → Circle → M} {χ : VecThree → M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- A path in a surface which avoids the centre of a ball is pushed off the ball. -/
theorem joinedIn_diff_ball (hχ : IsSurfaceChart o h χ) {C : Set M} (hC : IsClosed C)
    (hχC : Disjoint (χ '' closedBall 0 1) C) {a b : M}
    (hab : JoinedIn ({p | h p = 0} \ insert (χ 0) C) a b) (ha : a ∉ χ '' closedBall 0 1)
    (hb : b ∉ χ '' closedBall 0 1) :
    JoinedIn ({p | h p = 0} \ (χ '' closedBall 0 1 ∪ C)) a b := by
  have hcont : Continuous χ := hχ.1.continuous
  set P : Set M := range hab.somePath
  have hP : IsClosed P := (isCompact_range hab.somePath.continuous).isClosed
  have h0 : χ 0 ∉ P := by
    rintro ⟨t, ht⟩
    exact (hab.somePath_mem t).2 (.inl ht)
  obtain ⟨r, hr, hrP⟩ := Metric.isOpen_iff.1 (hP.isOpen_compl.preimage hcont) 0 h0
  obtain ⟨η, hη, hηC⟩ := (isCompact_closedBall (0 : VecThree) 1).exists_cthickening_subset_open
    (((hC.union (finite_singleton a |>.insert b).isClosed).isOpen_compl).preimage hcont)
    fun v hv h1 => by
      rcases h1 with h1 | rfl | h1
      · exact hχC.le_bot ⟨mem_image_of_mem χ hv, h1⟩
      · exact hb (mem_image_of_mem χ hv)
      · exact ha (h1 ▸ mem_image_of_mem χ hv)
  rw [cthickening_closedBall hη.le zero_le_one] at hηC
  set s : ℝ := min (min (r / 2) η) 1
  have hs : 0 < s := lt_min (lt_min (half_pos hr) hη) one_pos
  have hs1 : s ≤ 1 := min_le_right _ _
  have hχs := isSurfaceChart_comp_smul hχ hs
  obtain ⟨Φ, hΦ⟩ := exists_isDilation (hχs.2.2.1.isLocalDiffeomorph hχs.1) hχs.2.1
    (r := s⁻¹) ((one_le_inv₀ hs).2 hs1)
  have hfix : ∀ p, p ∈ C ∨ p = a ∨ p = b → Φ 1 p = p := fun p hp => hΦ.eq_self 1 fun h1 => by
    obtain ⟨v, hv, rfl⟩ := h1
    have h2 : s • v ∈ closedBall (0 : VecThree) (η + 1) := by
      rw [mem_closedBall_zero_iff] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      calc s * ‖v‖ ≤ s * (s⁻¹ + 1) := mul_le_mul_of_nonneg_left hv hs.le
        _ = 1 + s := by rw [mul_add, mul_inv_cancel₀ hs.ne', mul_one]
        _ ≤ η + 1 := by linarith [(min_le_left (min (r / 2) η) 1).trans (min_le_right _ _)]
    refine hηC h2 ?_
    rcases hp with h3 | h3 | h3
    exacts [.inl h3, .inr (.inr h3), .inr (.inl h3)]
  have hsub : Φ 1 '' P ⊆ {p | h p = 0} \ (χ '' closedBall 0 1 ∪ C) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hp0, hpC⟩ : p ∈ {p | h p = 0} \ insert (χ 0) C := by
      obtain ⟨t, rfl⟩ := hp
      exact hab.somePath_mem t
    have hoff : ∀ v, ‖v‖ ≤ s → χ v ≠ p := fun v hv h1 => hrP (mem_ball_zero_iff.2 (by
      linarith [(min_le_left (min (r / 2) η) 1).trans (min_le_left _ _)] : ‖v‖ < r)) (h1 ▸ hp)
    refine ⟨?_, ?_⟩
    · by_cases h1 : p ∈ range fun v => χ (s • v)
      · obtain ⟨v, rfl⟩ := h1
        obtain ⟨c, hc, h2⟩ := hΦ.ray 1 v
        have h3 : v 2 = 0 := by rw [← sign_eq_zero_iff, ← hχs.2.2.2, hp0, sign_zero]
        have h4 := hχs.2.2.2 (c • v)
        rw [PiLp.smul_apply, h3, smul_zero, sign_zero, sign_eq_zero_iff] at h4
        exact (congrArg h h2).trans h4
      · rw [hΦ.eq_self 1 fun h2 => h1 (image_subset_range _ _ h2)]
        exact hp0
    · rintro (⟨v, hv, h1⟩ | h1)
      · have h2 := hΦ.apply_eq (t := 1) ⟨zero_le_one, le_rfl⟩ (q := v)
          (mem_closedBall_zero_iff.1 hv)
        rw [one_pow, one_mul, add_sub_cancel, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, h1] at h2
        refine hoff (s • v) ?_ ((Φ 1).injective h2)
        rw [norm_smul, Real.norm_of_nonneg hs.le]
        exact mul_le_of_le_one_right hs.le (mem_closedBall_zero_iff.1 hv)
      · rw [← (Φ 1).injective ((hfix _ (.inl h1)).trans rfl)] at hpC
        exact hpC (.inr h1)
  have h1 := (show JoinedIn P a b from ⟨hab.somePath, mem_range_self⟩).map (Φ 1).continuous
  rw [hfix a (.inr (.inl rfl)), hfix b (.inr (.inr rfl))] at h1
  exact h1.mono hsub

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A diffeomorphism carries a based circle to a based circle. -/
theorem IsBasedCircle.diffeomorph_comp {c : Circle → M} (hc : IsBasedCircle (𝓡 3) c)
    (Ψ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) : IsBasedCircle (𝓡 3) fun z => Ψ (c z) where
  isEmbedding := Ψ.toHomeomorph.isEmbedding.comp hc.isEmbedding
  contMDiff := Ψ.contMDiff.comp hc.contMDiff
  velocity_ne_zero τ hτ h0 := by
    refine hc.velocity_ne_zero τ hτ ((Ψ.mfderivToContinuousLinearEquiv (by simp) _).injective ?_)
    have h1 := mfderiv_comp τ (Ψ.contMDiff.mdifferentiableAt (by simp))
      (hc.contMDiff.mdifferentiableAt (x := τ) (by simp))
    rw [map_zero]
    exact (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) h1).symm.trans h0

/-- **Slides of circles.** The circle `γ j` is slid over the circle `γ m` in a ring of the surface.
A framing which has a fan up to homotopy for the old circles has one for the new circles. -/
theorem HasLooseFan.slide [CompactSpace M] (hF : HasLooseFan o h σ γ χ F) (hσ : σ = 1 ∨ σ = -1)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hχ : IsSurfaceChart o h χ) (hγ : ∀ l, IsBasedCircle (𝓡 3) (γ l))
    (hγ' : ∀ l, IsBasedCircle (𝓡 3) (γ' l)) {m j : Fin g} (hmj : m ≠ j) {c : ℂ → M}
    (hc : IsLevelPlane h slideRing c) (hcircle : range (γ m) = c '' sphere 0 1)
    (hline : range (γ j) ∩ c '' slideRing = c '' {v ∈ slideRing | v.re = 2})
    (hdisj : ∀ l, l ≠ m → l ≠ j → Disjoint (range (γ l)) (c '' slideRing))
    (heq : ∀ l, l ≠ j → range (γ' l) = range (γ l))
    (hgraph : range (γ' j) = (range (γ j) \ c '' {v ∈ slideRing | v.re = 2}) ∪
      c '' {v ∈ slideRing | v.re = slideProfile v.im})
    (hbase : ∀ l, γ' l 1 = γ l 1) (hbase' : γ j 1 ∉ c '' {v ∈ slideRing | ‖v‖ ≤ 5})
    (hball : Disjoint (χ '' closedBall 0 1) (c '' {v ∈ slideRing | ‖v‖ ≤ 5}))
    (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ l z, χ v ≠ γ l z)
    (hconn : IsPreconnected ({p | h p = 0} \ ⋃ l, range (γ' l))) : HasLooseFan o h σ γ' χ F := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hγc : ∀ l, Continuous (γ l) := fun l => (hγ l).isEmbedding.continuous
  have hγ0 : ∀ l z, h (γ l z) = 0 := by
    obtain ⟨G, Θ, -, hΘ⟩ := hF
    exact eq_zero_of_isFan hσ0 hΘ
  have hsph : sphere (0 : ℂ) 1 ⊆ slideRing := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by rw [hz]; norm_num, by rw [hz]; norm_num⟩
  have hκ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun p => σ * h p := contMDiff_const.mul hh
  have hκreg : ∀ p, σ * h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun p => σ * h p) p ≠ 0 :=
    fun p hp h0 => by
      have h1 := const_smul_mfderiv (I := 𝓡 3) (z := p) (hh.mdifferentiableAt (by simp)) σ
      exact hreg p ((mul_eq_zero.1 hp).resolve_left hσ0)
        ((smul_eq_zero.1 (h1.symm.trans h0)).resolve_left hσ0)
  have hcκ : IsLevelPlane (fun p => σ * h p) slideRing c := ⟨hc.isOpen, hc.contMDiffOn, hc.injOn,
    hc.injective_mfderiv, fun z hz => by rw [hc.apply_eq_zero z hz, mul_zero]⟩
  -- the disc of the circle which is crossed
  obtain ⟨e₀, he₀, hrim₀, hdisc, hball₀, hslab⟩ := hF.exists_slab hσ hh hreg hχ hoff m
  obtain ⟨e, he, hee, hrim⟩ := exists_isMeridianChart_rim he₀ hcκ hsph
    (hcircle.symm.trans hrim₀.symm)
  -- where the new circles are
  have hline' : ∀ z ∈ slideRing, c z ∈ range (γ j) → z.re = 2 := fun z hz h1 => by
    obtain ⟨v, hv, h2⟩ := hline.subset ⟨h1, mem_image_of_mem c hz⟩
    rw [← hc.injOn hv.1 hz h2, hv.2]
  have hNc : ∀ z ∈ slideRing, c z ∈ range (γ' j) ↔ z.re = slideProfile z.im := fun z hz => by
    rw [hgraph]
    refine ⟨?_, fun h1 => .inr ⟨z, ⟨hz, h1⟩, rfl⟩⟩
    rintro (⟨h1, h2⟩ | ⟨v, hv, h1⟩)
    · exact absurd ⟨z, ⟨hz, hline' z hz h1⟩, rfl⟩ h2
    · rw [← hc.injOn hv.1 hz h1, hv.2]
  have hγ'0 : ∀ l z, h (γ' l z) = 0 := fun l z => by
    by_cases hl : l = j
    · subst hl
      rcases hgraph.subset (mem_range_self z) with ⟨⟨z', h1⟩, -⟩ | ⟨v, hv, h1⟩
      · rw [← h1, hγ0]
      · rw [← h1, hc.apply_eq_zero v hv.1]
    · obtain ⟨z', h1⟩ := (heq l hl).subset (mem_range_self z)
      rw [← h1, hγ0]
  set C : Set M := ⋃ l, range (γ' l) with hC
  have hCcl : IsClosed C := isClosed_iUnion_of_finite fun l =>
    (isCompact_range (hγ' l).isEmbedding.continuous).isClosed
  have hball' : ∀ v ∈ closedBall (0 : VecThree) 1, χ v ∉ C := fun v hv h1 => by
    obtain ⟨l, h1⟩ := mem_iUnion.1 h1
    have h2 : ∀ l, χ v ∉ range (γ l) := fun l ⟨z, hz⟩ =>
      hoff v (mem_closedBall_zero_iff.1 hv) l z hz.symm
    by_cases hl : l = j
    · subst hl
      rcases hgraph.subset h1 with ⟨h3, -⟩ | ⟨z, hz, h3⟩
      · exact h2 _ h3
      rcases le_total 3 |z.im| with h4 | h4
      · refine h2 l (hline.superset ⟨z, ⟨hz.1, ?_⟩, h3⟩).1
        rw [hz.2, slideProfile_of_ge h4]
      · have h5 : |z.re| ≤ 2 := by
          rw [hz.2]
          exact abs_le.2 (slideProfile_mem _)
        exact hball.le_bot ⟨mem_image_of_mem χ hv, z, ⟨hz.1, by
          linarith [Complex.norm_le_abs_re_add_abs_im z]⟩, h3⟩
    · exact h2 l ((heq l hl).subset h1)
  have hpt : ∀ x : ℝ, 1 < |x| → |x| ≤ 5 → x ≠ -2 →
      c x ∈ {p | h p = 0} \ insert (χ 0) C ∧ c x ∉ χ '' closedBall 0 1 := fun x h1 h2 h3 => by
    have hx : (x : ℂ) ∈ slideRing := by
      constructor <;> rw [Complex.norm_real, Real.norm_eq_abs] <;> linarith
    have h4 : c x ∉ χ '' closedBall 0 1 := fun h4 => hball.le_bot ⟨h4, x, ⟨hx, by
      rwa [Complex.norm_real]⟩, rfl⟩
    refine ⟨⟨hc.apply_eq_zero _ hx, ?_⟩, h4⟩
    rintro (h5 | h5)
    · exact h4 ⟨0, mem_closedBall_self zero_le_one, h5.symm⟩
    obtain ⟨l, h5⟩ := mem_iUnion.1 h5
    by_cases hl : l = j
    · subst hl
      have h6 := (hNc _ hx).1 h5
      rw [Complex.ofReal_re, Complex.ofReal_im, slideProfile_of_le (by simp)] at h6
      exact h3 h6
    rw [heq l hl] at h5
    by_cases hm : l = m
    · subst hm
      obtain ⟨w, hw, h6⟩ := hcircle.subset h5
      rw [hc.injOn (hsph hw) hx h6, mem_sphere_zero_iff_norm, Complex.norm_real] at hw
      exact h1.ne' hw
    · exact (hdisj l hm hl).le_bot ⟨h5, mem_image_of_mem c hx⟩
  -- the closed set at which the isotopy rests
  set L : Set M := χ '' startBall σ ∪ {γ j 1} ∪ ⋃ l : {l // l ≠ m ∧ l ≠ j}, range (γ l) with hL
  have hLcl : IsClosed L := (((isCompact_closedBall _ _).image hχ.1.continuous).isClosed.union
    isClosed_singleton).union (isClosed_iUnion_of_finite fun l =>
      (isCompact_range (hγc l)).isClosed)
  have hLe : Disjoint L (meridianDisc e) := by
    rw [hee, hL, disjoint_union_left, disjoint_union_left, disjoint_iUnion_left]
    exact ⟨⟨hball₀, disjoint_singleton_left.2 fun h1 =>
      (hdisc j hmj.symm).le_bot ⟨mem_range_self 1, h1⟩⟩, fun l => hdisc l l.2.1⟩
  have hNe : Disjoint (range (γ' j)) (meridianDisc e) := disjoint_left.2 fun p hp hpe => by
    rw [hee] at hpe
    rcases hgraph.subset hp with ⟨h1, -⟩ | ⟨z, hz, rfl⟩
    · exact (hdisc j hmj.symm).le_bot ⟨h1, hpe⟩
    obtain ⟨q, hq, h1⟩ := hpe
    have h2 := (he₀.eq_zero_iff q (he₀.disc_subset hq)).1 (h1 ▸ hcκ.apply_eq_zero z hz.1)
    have h5 : e₀ q ∈ e₀ '' (sphere 0 1 ×ˢ {0}) :=
      mem_image_of_mem e₀ ⟨mem_sphere_zero_iff_norm.2 h2, hq.2⟩
    obtain ⟨w, hw, h3⟩ := (hcircle.symm.trans hrim₀.symm).superset (h1 ▸ h5)
    rw [hc.injOn (hsph hw) hz.1 h3, mem_sphere_zero_iff_norm] at hw
    have h4 := two_le_norm_slideProfile z.im
    rw [← hz.2, Complex.eta, hw] at h4
    norm_num at h4
  have hLc : ∀ z ∈ slideRing, ‖z‖ ≤ 5 → c z ∉ L := fun z hz hz5 => by
    rintro ((⟨v, hv, h1⟩ | h1) | h1)
    · exact hball.le_bot ⟨⟨v, mem_closedBall_zero_iff.2 (norm_le_one_of_mem_startBall hσ hv), h1⟩,
        z, ⟨hz, hz5⟩, rfl⟩
    · exact hbase' ⟨z, ⟨hz, hz5⟩, h1⟩
    · obtain ⟨l, h1⟩ := mem_iUnion.1 h1
      exact (hdisj l l.2.1 l.2.2).le_bot ⟨h1, mem_image_of_mem c hz⟩
  have hjoin : JoinedIn ({p | σ * h p = 0} \ (L ∪ range (γ' j) ∪ c '' sphere 0 1)) (c (-3))
      (c (3 / 2)) := by
    obtain ⟨h1, h1'⟩ := hpt (-3) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨h2, h2'⟩ := hpt (3 / 2) (by norm_num) (by norm_num) (by norm_num)
    have h3 := joinedIn_diff_ball hχ hCcl (disjoint_left.2 (forall_mem_image.2 hball'))
      (joinedIn_level_diff hh hreg hCcl hconn h1 h2) h1' h2'
    push_cast at h3
    refine h3.mono fun p hp => ⟨by rw [mem_ofPred_eq, hp.1, mul_zero], ?_⟩
    have h4 : ∀ l, p ∉ range (γ' l) := fun l h4 => hp.2 (.inr (mem_iUnion.2 ⟨l, h4⟩))
    rintro ((((h5 | h5) | h5) | h5) | h5)
    · exact hp.2 (.inl (image_mono (fun v hv =>
        mem_closedBall_zero_iff.2 (norm_le_one_of_mem_startBall hσ hv)) h5))
    · exact h4 j ⟨1, (hbase j).trans h5.symm⟩
    · obtain ⟨l, h5⟩ := mem_iUnion.1 h5
      exact h4 l (heq l l.2.2 ▸ h5)
    · exact h4 j h5
    · exact h4 m (heq m hmj ▸ hcircle ▸ h5)
  -- the slide
  obtain ⟨ε, ⟨k, Φ, hk, hkreg, hsign, hform, hΦ, h0, hside, hfix, hcap, hfixN, hmove⟩,
    ⟨G, hFG, hG⟩, hγS, hε⟩ := ((exists_slideIsotopy o hκ hκreg he hcκ hrim hLcl
      (isCompact_range (hγ' j).isEmbedding.continuous).isClosed hLe hNe hLc hNc hjoin).and
      ((hslab e he hee).and ((eventually_disjoint_slab he (L := ⋃ l : {l // l ≠ m}, range (γ l))
        (isClosed_iUnion_of_finite fun l => (isCompact_range (hγc l)).isClosed)
        (hee ▸ disjoint_iUnion_left.2 fun l => hdisc l l.2)).and self_mem_nhdsWithin))).exists
  have hfix' : ∀ᶠ p in 𝓝ˢ (sideZeros γ χ σ), ∀ t, Φ t p = p := by
    refine hfix.filter_mono (nhdsSet_mono ?_)
    rintro _ (⟨l, rfl⟩ | h1)
    · by_cases hm : l = m
      · exact .inr (hcircle ▸ hm ▸ mem_range_self 1)
      by_cases hl : l = j
      · exact .inl (.inl (.inr (congrArg (γ · 1) hl)))
      · exact .inl (.inr (mem_iUnion.2 ⟨⟨l, hm, hl⟩, mem_range_self 1⟩))
    · exact .inl (.inl (.inl h1))
  have hcut := (show HasLooseFan o h σ γ χ G by
    obtain ⟨G', Θ, h1, hΘ⟩ := hF
    exact ⟨G', Θ, hFG.symm.trans h1, hΘ⟩).cut_isotopy hσ hγc hχ.1.continuous hh hreg he hε hG hk
      hkreg hsign hform hΦ h0 hside hfix' hcap
  -- the moved circles
  set δ : Fin g → Circle → M := fun l z => if k (γ l z) < 0 then γ l z else Φ 1 (γ l z) with hδ
  have hδm : δ m = γ m := funext fun z => if_pos <| by
    obtain ⟨w, hw, h1⟩ := hcircle.subset (mem_range_self z)
    have h2 := mem_sphere_zero_iff_norm.1 hw
    have h3 := (eventually_nhdsSet_iff_forall.1 hrim (w, 0) ⟨hw, rfl⟩).self_of_nhds h2
    have h4 := (eventually_nhdsSet_iff_forall.1 hform (w, 0) ⟨mem_closedBall_zero_iff.2 h2.le,
      neg_nonpos.2 (le_of_lt hε), le_of_lt hε⟩).self_of_nhds.2
    rw [add_zero, one_smul] at h3
    rw [← h1, ← h3, h4, capHeight_of_le hε (by rw [abs_zero]; exact (half_pos hε).le), h2]
    norm_num
  have hδl : ∀ l, l ≠ m → δ l = fun z => Φ 1 (γ l z) := fun l hl => funext fun z => if_neg <| by
    have h1 := hsign (γ l z) fun h1 => hγS.le_bot ⟨mem_iUnion.2 ⟨⟨l, hl⟩, mem_range_self z⟩, h1⟩
    rw [hγ0, mul_zero, sign_zero, sign_eq_zero_iff] at h1
    exact h1.not_lt
  obtain ⟨O, hO, hZO, hfixO⟩ := eventually_nhdsSet_iff_exists.1 hfix'
  have hδO : ∀ l z, γ l z ∈ O → δ l z = γ l z := fun l z hz => by
    simp only [hδ]
    split_ifs
    exacts [rfl, hfixO _ hz 1]
  have hδb : ∀ l, IsBasedCircle (𝓡 3) (δ l) := fun l => by
    by_cases hl : l = m
    · rw [hl, hδm]
      exact hγ m
    · rw [hδl l hl]
      exact (hγ l).diffeomorph_comp (Φ 1)
  have hlinej : c '' {v ∈ slideRing | v.re = 2} ⊆ range (γ j) := fun p hp => (hline.superset hp).1
  have hδr : ∀ l, range (γ' l) = range (δ l) := fun l => by
    by_cases hm : l = m
    · rw [hm, heq m hmj, hδm]
    rw [hδl l hm]
    by_cases hl : l = j
    · rw [hl, hgraph, show range (fun z => Φ 1 (γ j z)) = Φ 1 '' range (γ j) from range_comp _ _]
      conv_rhs => rw [← sdiff_union_of_subset hlinej, image_union]
      congr 1
      · refine (image_congr fun p hp => ?_).trans (image_id _) |>.symm
        obtain ⟨z, hz⟩ := hp.1
        exact hfixN p (hgraph.superset (.inl hp)) (by rw [← hz, hγ0, mul_zero]) fun h1 =>
          hp.2 (hline.subset ⟨hp.1, h1⟩)
      · refine Subset.antisymm ?_ ?_
        · rintro _ ⟨v, hv, rfl⟩
          have h1 := line_mem_slideRing hv.1 hv.2
          refine ⟨_, ⟨_, ⟨h1, rfl⟩, rfl⟩, (hmove v.im h1).trans ?_⟩
          rw [← hv.2, Complex.eta]
        · rintro _ ⟨_, ⟨⟨x, y⟩, ⟨hv, rfl : x = 2⟩, rfl⟩, rfl⟩
          exact ⟨_, ⟨slideProfile_mem_slideRing hv, rfl⟩, (hmove y hv).symm⟩
    · rw [heq l hl]
      refine congrArg range (funext fun z => ?_)
      exact ((eventually_nhdsSet_iff_forall.1 hfix _ (.inl (.inr (mem_iUnion.2
        ⟨⟨l, hm, hl⟩, mem_range_self z⟩)))).self_of_nhds 1).symm
  obtain ⟨δ', hδ', hδ'O⟩ := exists_pos_forall_mem_of_sideZeros hO hZO hγc
  obtain ⟨G', Θ, h1, hΘ⟩ := hcut
  exact HasLooseFan.of_range_eq ⟨G', Θ, (hFG.congr hδ' fun l τ hτ =>
    hδO l _ (hδ'O l τ hτ)).trans h1, hΘ⟩ 1 hδb hγ' hδr fun l =>
      (hbase l).trans (hδO l 1 (hZO (.inl ⟨l, rfl⟩))).symm

end FurtherProofs.KuperbergFramed
