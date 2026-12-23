/-
Strips that converge without losing a degree converge uniformly.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.OuterChains

/-!
# Limits that lose no degree

Let strips solve Floer's equation off finitely many points and converge there to a disc.  If the
degree falls along the disc by as much as along the strips, then nothing breaks off at the ends.

## Main results

* `SeidelSmith.IsExactPair.tendstoUniformlyOn_of_degree_le`: the strips converge uniformly off these
  points.
-/

open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

/-- A path that stays near the points of a separated set stays near one of them. -/
theorem dist_lt_of_separated {W : Type*} [PseudoMetricSpace W] {T : Set ℝ} (hT : IsPreconnected T)
    {f : ℝ → W} (hf : ContinuousOn f T) {Q : Set W} {ρ ε : ℝ}
    (hsep : ∀ q ∈ Q, ∀ q' ∈ Q, dist q q' ≤ 2 * ρ → q = q') (hε : ε ≤ ρ)
    (hQ : ∀ t ∈ T, ∃ q ∈ Q, dist (f t) q < ε) {x : W} (hx : x ∈ Q) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (h₀ : dist (f t₀) x < ε) {t : ℝ} (ht : t ∈ T) : dist (f t) x < ε := by
  have hgap : ∀ t ∈ T, dist (f t) x ≤ ρ → dist (f t) x < ε := fun t ht h => by
    obtain ⟨q, hq, hqt⟩ := hQ t ht
    obtain rfl := hsep q hq x hx (by linarith [dist_triangle_left q x (f t)])
    exact hqt
  by_contra! h
  have h1 : ρ < dist (f t) x := not_le.1 fun h1 => not_lt.2 h (hgap t ht h1)
  obtain ⟨t', ht', h2⟩ := hT.intermediate_value ht₀ ht
    ((continuous_id.dist (continuous_const (y := x))).comp_continuousOn hf)
    ⟨(h₀.trans_le hε).le, h1.le⟩
  exact absurd (hgap t' ht' h2.le) (not_lt.2 (hε.trans h2.ge))

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ} {X : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ K : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {e : X → W} {θ : W → W →L[ℝ] ℝ} {gα gβ : W → ℝ} {A : ℝ}

namespace IsExactPair

variable (h : IsExactPair Tα Tβ J e θ gα gβ K) {J' : ℕ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  (hJ' : ∀ n, IsTamedPath Tα Tβ (J' n)) (hlim : Tendsto J' atTop (𝓝 J)) {P : Set (ℝ × ℝ)}
  (hP : P.Finite) (hPS : P ⊆ Icc (0 : ℝ) 1 ×ˢ univ) {deg : X → ℤ}
  (hdeg : ∀ x y u, IsDiscBetween Tα Tβ J x y u → (∀ z, u z ∈ K) → (∃ z z', u z ≠ u z') →
    deg y < deg x)
  {D : ℕ → Set (ℝ × ℝ)} (hD : ∀ ρ > 0, ∀ᶠ n in atTop, {z | ∀ p ∈ P, ρ < dist z p} ⊆ D n)
  {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsStripIn Tα Tβ K (J' n) e A (D n) (v n)) {x y : ℕ → X}
  (hx : ∀ n, x n ∈ Tα ∩ Tβ) (hy : ∀ n, y n ∈ Tα ∩ Tβ)
  (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v n z)) (e (x n)) < ε)
  (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v n z)) (e (y n)) < ε)
  {p q : X} {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsDiscBetween Tα Tβ J p q u)
  (hval : TendstoLocallyUniformlyOn (fun n z => e (v n z)) (fun z => e (stripForm u z)) atTop
    ((Icc (0 : ℝ) 1 ×ˢ univ) \ P))
  (hpq : ∀ n, deg (x n) - deg (y n) ≤ deg p - deg q)

include h hJ' hlim hP hPS hdeg hD hv hx hy hbot htop hu hval hpq

/-- If no degree is lost in the limit, the strips are near common points at all large times. -/
theorem exists_forall_slice_near [FiniteDimensional ℝ W] {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ n in atTop, ∀ t, R ≤ |t| → ∃ b ∈ Tα ∩ Tβ, ∀ s ∈ Icc (0 : ℝ) 1,
      dist (e (v n (s, t))) (e b) < ε := by
  have hX : T2Space X := h.isClosedEmbedding.isEmbedding.t2Space
  by_contra! hbad
  obtain ⟨σ, hσ, hbad⟩ := extraction_forall_of_frequently fun k : ℕ => not_eventually.1 (hbad k)
  push Not at hbad
  choose τ hτ hbad using hbad
  obtain ⟨ψ, p₁, q₁, p', q', u₁, u', Z, hψ, hZ, hu₁, -, hu', huK', -, hdeg', hval₁, -, hval'⟩ :=
    h.exists_outer_limit (J' := J' ∘ σ) (fun n => hJ' _) (hlim.comp hσ.tendsto_atTop) hP hPS hdeg
      (D := D ∘ σ) (fun ρ hρ => hσ.tendsto_atTop.eventually (hD ρ hρ)) (fun n => hv _)
      (fun n => hx _) (fun n => hy _) (fun n => hbot _) (fun n => htop _) τ
  have hτψ : Tendsto (fun n => |τ (ψ n)|) atTop atTop :=
    (tendsto_atTop_mono hτ tendsto_natCast_atTop_atTop).comp hψ.tendsto_atTop
  obtain rfl := hZ.eq_empty hτψ
  -- the two limits agree
  obtain ⟨M, hM⟩ := (hP.isCompact.image continuous_snd).isBounded.exists_norm_le
  have hoff : ∀ t : ℝ, M < |t| → ((0 : ℝ), t) ∈ (Icc (0 : ℝ) 1 ×ˢ univ) \ P := fun t ht =>
    ⟨by simp, fun h0 => not_lt.2 (hM _ (mem_image_of_mem _ h0)) ht⟩
  have hagree : ∀ t : ℝ, M < |t| → stripForm u₁ (0, t) = stripForm u (0, t) := fun t ht =>
    h.isClosedEmbedding.injective (tendsto_nhds_unique (hval₁.tendsto_at (hoff t ht))
      ((hval.tendsto_at (hoff t ht)).comp (hσ.comp hψ).tendsto_atTop))
  obtain ⟨h1, h2⟩ := tendsto_stripForm_edge hu.isWhitneyDisk
  obtain ⟨h3, h4⟩ := tendsto_stripForm_edge hu₁.isWhitneyDisk
  obtain rfl : p₁ = p := tendsto_nhds_unique h3 (h1.congr' (by
    filter_upwards [tendsto_abs_atBot_atTop.eventually_gt_atTop M] with t ht using
      (hagree t ht).symm))
  obtain rfl : q₁ = q := tendsto_nhds_unique h4 (h2.congr' (by
    filter_upwards [tendsto_abs_atTop_atTop.eventually_gt_atTop M] with t ht using
      (hagree t ht).symm))
  -- the second disc is constant
  have hconst : ∀ z z', u' z = u' z' := by
    by_contra! hne
    obtain ⟨z, z', hne⟩ := hne
    linarith [hdeg _ _ _ hu' huK' ⟨z, z', hne⟩, hdeg' hτψ 0, hpq (σ (ψ 0))]
  have hslice : IsCompact (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) := isCompact_Icc.prod isCompact_singleton
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hslice).1 (hval'.mono fun z hz =>
      ⟨⟨hz.1, mem_univ _⟩, notMem_empty _⟩)) ε hε).exists
  obtain ⟨s, hs, hs'⟩ := hbad (ψ n) p' hu'.left_mem
  have h5 := hn (s, 0) ⟨hs, rfl⟩
  rw [dist_comm, zero_add] at h5
  refine not_lt.2 hs' (lt_of_eq_of_lt ?_ h5)
  have h6 : stripForm u' (s, 0) = p' := by
    have := StripPath.stripArc_eq_stripForm u' 0 ⟨s, hs⟩
    rw [StripPath.stripArc_apply, hconst _ StripPath.bottomPoint,
      hu'.isWhitneyDisk.1 StripPath.bottomPoint rfl] at this
    exact this.symm
  simp [h6]

/-- **If no degree is lost in the limit, nothing breaks off**: the strips have the ends of the limit
and are near it everywhere but near the points of `P`. -/
theorem tendstoUniformlyOn_of_degree_le [FiniteDimensional ℝ W] :
    (∀ᶠ n in atTop, x n = p ∧ y n = q) ∧ ∀ ρ > 0,
      TendstoUniformlyOn (fun n z => e (v n z)) (fun z => e (stripForm u z)) atTop
        {z | z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧ ∀ b ∈ P, ρ ≤ dist z b} := by
  have hfin := h.finite_inter.image e
  obtain ⟨δ, hδ, -, hsep⟩ := exists_separation hfin one_pos
  obtain ⟨M, hM⟩ := (hP.isCompact.image continuous_snd).isBounded.exists_norm_le
  have hmem : ∀ {t : ℝ}, M + 1 < |t| → ∀ s, ∀ b ∈ P, 1 < dist (s, t) b := fun {t} ht s b hb => by
    have h1 : |b.2| ≤ M := hM _ (mem_image_of_mem _ hb)
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    rw [Real.dist_eq]
    linarith [abs_sub_abs_le_abs_sub t b.2]
  -- one end
  have hend : ∀ {T : ℝ → Set ℝ} {l : Filter ℝ} {x' : ℕ → X} {p' : X}, (∀ R, IsPreconnected (T R)) →
      (∀ R, ∀ᶠ t in l, t ∈ T R) → l.NeBot → (∀ R, ∀ t ∈ T R, R ≤ |t|) → (∀ n, x' n ∈ Tα ∩ Tβ) →
      (∀ n, Tendsto (fun t => e (v n (0, t))) l (𝓝 (e (x' n)))) → p' ∈ Tα ∩ Tβ →
      Tendsto (fun t => stripForm u (0, t)) l (𝓝 p') → (∀ᶠ n in atTop, x' n = p') ∧
        ∀ ε > 0, ∃ R, ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ T R, dist (e (v n z)) (e p') < ε := by
    intro T l x' p' hT hTl hl hTR hx' hlim' hp' hup
    have hnear : ∀ ε > 0, ε ≤ δ → ∃ R, ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ T R,
        dist (e (v n z)) (e (x' n)) < ε := fun ε hε hεδ => by
      obtain ⟨R, hR⟩ := h.exists_forall_slice_near hJ' hlim hP hPS hdeg hD hv hx hy hbot htop hu
        hval hpq hε
      refine ⟨max R (M + 2), ?_⟩
      filter_upwards [hR, hD 1 one_pos] with n hn hDn z hz
      have hTn : ∀ t ∈ T (max R (M + 2)), R ≤ |t| ∧ M + 1 < |t| := fun t ht =>
        ⟨(le_max_left _ _).trans (hTR _ t ht), by linarith [le_max_right R (M + 2), hTR _ t ht]⟩
      obtain ⟨t₀, ht₀, ht₀'⟩ := ((hTl (max R (M + 2))).and
        ((hlim' n).eventually (ball_mem_nhds _ hε))).exists
      have h0 := dist_lt_of_separated (hT _) (f := fun t => e (v n (0, t)))
        (h.isClosedEmbedding.continuous.comp_continuousOn
          ((hv n).isStripSolution.contMDiffOn.continuousOn.comp (by fun_prop) fun t ht =>
            ⟨hDn (hmem (hTn t ht).2 0), by simp⟩)) hsep hεδ
        (fun t ht => by
          obtain ⟨b, hb, hbt⟩ := hn t (hTn t ht).1
          exact ⟨_, mem_image_of_mem e hb, hbt 0 (by simp)⟩) (mem_image_of_mem e (hx' n)) ht₀ ht₀'
        hz.2
      obtain ⟨b, hb, hbt⟩ := hn z.2 (hTn z.2 hz.2).1
      have h1 := hsep _ (mem_image_of_mem e hb) _ (mem_image_of_mem e (hx' n)) (by
        linarith [dist_triangle_left (e b) (e (x' n)) (e (v n (0, z.2))), hbt 0 (by simp), h0])
      rw [← h1]
      exact hbt z.1 hz.1
    have heq : ∀ᶠ n in atTop, x' n = p' := by
      obtain ⟨R, hR⟩ := hnear (δ / 2) (half_pos hδ) (half_le_self hδ.le)
      obtain ⟨t, ⟨ht, ht'⟩, ht''⟩ := (((hTl R).and (hTl (M + 2))).and
        (((h.isClosedEmbedding.continuous.tendsto _).comp hup).eventually
          (ball_mem_nhds _ (half_pos hδ)))).exists
      have hoff : ((0 : ℝ), t) ∈ (Icc (0 : ℝ) 1 ×ˢ univ) \ P := ⟨by simp, fun h0 => by
        have h1 := hmem (by linarith [hTR _ t ht'] : M + 1 < |t|) 0 _ h0
        rw [dist_self] at h1
        linarith⟩
      filter_upwards [hR, (hval.tendsto_at hoff).eventually (ball_mem_nhds _ (half_pos hδ))]
        with n h1 h2
      refine h.isClosedEmbedding.injective (hsep _ (mem_image_of_mem e (hx' n)) _
        (mem_image_of_mem e hp') ?_)
      have h3 := h1 (0, t) ⟨by simp, ht⟩
      have h4 : dist (e (v n (0, t))) (e (stripForm u (0, t))) < δ / 2 := h2
      have h5 : dist (e (stripForm u (0, t))) (e p') < δ / 2 := ht''
      linarith [dist_triangle_left (e (x' n)) (e p') (e (v n (0, t))),
        dist_triangle (e (v n (0, t))) (e (stripForm u (0, t))) (e p')]
    refine ⟨heq, fun ε hε => ?_⟩
    obtain ⟨R, hR⟩ := hnear (min ε δ) (lt_min hε hδ) (min_le_right _ _)
    refine ⟨R, ?_⟩
    filter_upwards [hR, heq] with n h1 h2 z hz
    rw [← h2]
    exact (h1 z hz).trans_le (min_le_left _ _)
  obtain ⟨hu1, hu2⟩ := tendsto_stripForm_edge hu.isWhitneyDisk
  obtain ⟨hp, hp'⟩ := hend (T := fun R => Iic (-R)) (l := atBot) (x' := x)
    (fun _ => isPreconnected_Iic) (fun R => Iic_mem_atBot _) inferInstance (fun R t ht => by
      linarith [neg_le_abs t, mem_Iic.1 ht]) hx (fun n => Metric.tendsto_nhds.2 fun ε hε => by
        obtain ⟨R, hR⟩ := hbot n ε hε
        filter_upwards [Iic_mem_atBot (-R)] with t ht using hR (0, t) ⟨by simp, ht⟩) hu.left_mem hu1
  obtain ⟨hq, hq'⟩ := hend (T := Ici) (l := atTop) (x' := y) (fun _ => isPreconnected_Ici)
    (fun R => Ici_mem_atTop _) inferInstance (fun R t ht => (mem_Ici.1 ht).trans (le_abs_self t)) hy
      (fun n => Metric.tendsto_nhds.2 fun ε hε => by
        obtain ⟨R, hR⟩ := htop n ε hε
        filter_upwards [Ici_mem_atTop R] with t ht using hR (0, t) ⟨by simp, ht⟩) hu.right_mem hu2
  refine ⟨hp.and hq, fun ρ hρ => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  obtain ⟨R, hR⟩ := hp' _ (half_pos hε)
  obtain ⟨R', hR'⟩ := hq' _ (half_pos hε)
  obtain ⟨S, hS⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu.isWhitneyDisk
    (h.isClosedEmbedding.continuous.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (e p) (half_pos hε)))
  obtain ⟨S', hS'⟩ := StripDisc.exists_mapsTo_halfStrip_top hu.isWhitneyDisk
    (h.isClosedEmbedding.continuous.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (e q) (half_pos hε)))
  set L := max (max R R') (max S S') with hL
  have hclosed : IsClosed {z : ℝ × ℝ | ∀ b ∈ P, ρ ≤ dist z b} := by
    simp only [ofPred_forall]
    exact isClosed_biInter fun b _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hcomp := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := -L) (b := L))
    |>.inter_right hclosed
  filter_upwards [hR, hR', Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hcomp).1 (hval.mono fun z hz =>
      ⟨⟨hz.1.1, mem_univ _⟩, fun h0 => by simpa using hρ.trans_le (hz.2 z h0)⟩)) ε hε]
    with n h1 h2 h3 z hz
  by_cases hz1 : z.2 ≤ -L
  · have h4 := h1 z ⟨hz.1.1, mem_Iic.2 (by
      linarith [le_max_left (max R R') (max S S'), le_max_left R R'])⟩
    have h5 : dist (e (stripForm u z)) (e p) < ε / 2 := by
      simpa using hS (x := (z.1, -z.2)) ⟨hz.1.1, mem_Ici.2 (by
        linarith [le_max_right (max R R') (max S S'), le_max_left S S'])⟩
    linarith [dist_triangle_right (e (stripForm u z)) (e (v n z)) (e p)]
  · by_cases hz2 : L ≤ z.2
    · have h4 := h2 z ⟨hz.1.1, mem_Ici.2 (by
        linarith [le_max_left (max R R') (max S S'), le_max_right R R'])⟩
      have h5 : dist (e (stripForm u z)) (e q) < ε / 2 := by
        simpa using hS' (x := z) ⟨hz.1.1, mem_Ici.2 (by
          linarith [le_max_right (max R R') (max S S'), le_max_right S S'])⟩
      linarith [dist_triangle_right (e (stripForm u z)) (e (v n z)) (e q)]
    · exact h3 z ⟨⟨hz.1.1, (not_le.1 hz1).le, (not_le.1 hz2).le⟩, hz.2⟩

end IsExactPair

end SeidelSmith
