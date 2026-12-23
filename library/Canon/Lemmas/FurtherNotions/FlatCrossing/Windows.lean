/-
Bands made flat where their cores cross a level of a tube vertically.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherNotions.FlatCrossing.Beside
import Canon.Lemmas.FurtherNotions.FlatCrossing.Tubes
import Canon.Lemmas.Skein.BandWindow
import Canon.Lemmas.FieldTheoryResults.RTDefect.LineSqueeze

/-!
# Flat windows of bands

Where the core of a band is vertical in a tube, the band is replaced by a flat strip with its face
up.  The move takes place in a small neighbourhood of the crossing, beside all other framed links.

## Main results

* `FurtherNotions.FlatCrossing.exists_box`: space embedded in a small box round a point.
* `FurtherNotions.FlatCrossing.exists_window`: window surgery beside other framed links.
* `FurtherNotions.FlatCrossing.exists_windows`: flat strips at all crossings.
-/

open Set Function Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.FlatCrossing

/-- The line embedded in a bounded interval, by the identity near zero. -/
theorem exists_bounded_embedding {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ y, 0 < deriv φ y) ∧ (∀ y, |φ y| ≤ ρ) ∧
      ∀ y, |y| ≤ ρ / 2 → φ y = y := by
  obtain ⟨f, hf, hf', hfr, hfe⟩ := FieldTheoryResults.RTDefect.exists_squeeze
    (show -(ρ / 2) < ρ / 2 by linarith) (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨fun y => ρ * f y - ρ / 2, (contDiff_const.mul hf).sub contDiff_const, fun y => ?_,
    fun y => abs_le.2 ⟨?_, ?_⟩, fun y hy => ?_⟩
  · have h := (((hf.differentiable (by simp) y).hasDerivAt.const_mul ρ).sub_const (ρ / 2)).deriv
    exact lt_of_lt_of_eq (mul_pos hρ (hf' y)) h.symm
  · nlinarith [(hfr y).1]
  · nlinarith [(hfr y).2]
  · simp only [hfe y (abs_le.1 hy)]
    field_simp
    ring

/-- **A box round a point**: space embedded in a small neighbourhood of a point. -/
theorem exists_box {O : Set (ℂ × ℝ)} (hO : IsOpen O) {p : ℂ × ℝ} (hp : p ∈ O) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → ℂ × ℝ) (C : Set (ℂ × ℝ)) (ρ : ℝ), 0 < ρ ∧ IsCompact C ∧
      C ⊆ O ∧ C ∈ 𝓝 p ∧
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ × ℝ) ∞ ψ ∧ Injective ψ ∧
      (∀ q, ψ q ∈ C) ∧
      ∀ t z : ℝ, |t| ≤ ρ → |z| ≤ ρ → ψ !₂[t, 0, z] = (p.1 + t, p.2 + z) := by
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hp)
  obtain ⟨φ, hφ, hφ', hφr, hφe⟩ := exists_bounded_embedding (half_pos hr)
  let ψ : EuclideanSpace ℝ (Fin 3) → ℂ × ℝ := fun q =>
    (p.1 + ((φ (q 0) : ℂ) + φ (q 1) * Complex.I), p.2 + φ (q 2))
  have hφ0 : φ 0 = 0 := hφe 0 (by rw [abs_zero]; positivity)
  have hinj : Injective φ := (strictMono_of_deriv_pos hφ').injective
  refine ⟨ψ, Metric.closedBall p r, r / 2 / 2, by positivity, isCompact_closedBall _ _, hrO,
    Metric.closedBall_mem_nhds _ hr, fun q => ?_, fun q q' h => ?_, fun q => ?_,
    fun t z ht hz => ?_⟩
  · let L : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i =>
      deriv φ (q i) • EuclideanSpace.proj i
    have hL : ∀ i, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => φ (q i)) (L i) q := fun i =>
      (hφ.differentiable (by simp) (q i)).hasDerivAt.comp_hasFDerivAt q
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    have hd : HasFDerivAt ψ ((Complex.ofRealCLM.comp (L 0) +
        Complex.I • Complex.ofRealCLM.comp (L 1)).prod (L 2)) q :=
      (((Complex.ofRealCLM.hasFDerivAt.comp q (hL 0)).add
        ((Complex.ofRealCLM.hasFDerivAt.comp q (hL 1)).mul_const Complex.I)).const_add p.1).prodMk
          ((hL 2).const_add p.2)
    have hsm : ContDiff ℝ ∞ ψ := by
      have h1 : ∀ i, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => φ (q i) := fun i =>
        hφ.comp (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
      exact (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (h1 0)).add
        ((Complex.ofRealCLM.contDiff.comp (h1 1)).mul contDiff_const))).prodMk
          (contDiff_const.add (h1 2))
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Filter.Eventually.of_forall fun y => hsm.contDiffAt) hd (bijective_iff_has_inverse.2
        ⟨fun w => !₂[w.1.re / deriv φ (q 0), w.1.im / deriv φ (q 1), w.2 / deriv φ (q 2)],
          fun v => ?_, fun w => ?_⟩)
    · ext i
      fin_cases i <;> simp [L, (hφ' _).ne']
    · refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [L, (hφ' _).ne', mul_div_cancel₀]
  · have h1 := add_left_cancel (congrArg Prod.fst h)
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero] at h2
    simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add] at h3
    have h4 := add_left_cancel (congrArg Prod.snd h)
    ext i
    fin_cases i
    exacts [hinj h2, hinj h3, hinj h4]
  · rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def]
    simp only [ψ, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left]
    refine max_le ((norm_add_le _ _).trans ?_) ((hφr _).trans (half_le_self hr.le))
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    exact (add_le_add (hφr _) (hφr _)).trans (add_halves r).le
  · simp [ψ, hφ0, hφe t ht, hφe z hz]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- **Window surgery beside other links.**  Along a window of its core a band is replaced by a band
with the same core that is given in a chart; this moves the framed link inside every neighbourhood
`T` of the window. -/
theorem exists_window {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (i₀ : Fin n) {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ) (hinj : Injective ψ)
    {a a' b₁' b₁ : ℝ} (ha : a < a') (hab : a' ≤ b₁') (hb₁ : b₁' < b₁) (hlt : b₁ - a < 1)
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ContDiff ℝ ∞ S)
    (hcore : ∀ τ ∈ Icc a b₁, ψ (S (τ, 0)) = b i₀ (τ, 0))
    (hSinj : ∀ τ ∈ Icc a b₁, Injective (fderiv ℝ S (τ, 0))) {L : FramedLink I M}
    (hL : (L : Set M) = bandSet b) {T : Set M} (hT : ∀ τ ∈ Icc a b₁, T ∈ 𝓝 (b i₀ (τ, 0)))
    {w₀ : ℝ} (hw₀ : 0 < w₀) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (ε : ℝ) (L' : FramedLink I M), 0 < ε ∧ ε ≤ w₀ ∧
      IsBandFamily I b' ∧ (L' : Set M) = bandSet b' ∧ MovesIn T L L' ∧
      (∀ i τ, b' i (τ, 0) = b i (τ, 0)) ∧
      (∀ τ ∈ Icc a' b₁', ∀ t ∈ Icc (-1 : ℝ) 1, b' i₀ (τ, t) = ψ (S (τ, ε * t))) ∧
      ∀ i τ, (i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo a b₁) → ∀ t, b' i (τ, t) = b i (τ, ε * t) := by
  obtain ⟨Φ, δ, hδ, hΦsm, hgerm, hΦ0, hΦcore, hΦwin, hΦoff⟩ :=
    exists_isBandGerm_window_family hb i₀ hψ hinj ha hab hb₁ hlt hS hcore hSinj
  obtain ⟨ε₀, hε₀, hfam⟩ := exists_pos_forall_isBandFamily_thinBand hΦsm (fun u _ => hgerm u)
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ τ ∈ Icc a b₁, Φ 1 i₀ (τ, t) ∈ T :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ => by
      have h1 : ContinuousAt (fun z : ℝ × ℝ => Φ 1 i₀ (z.2, z.1)) (0, τ) :=
        ((hgerm 1).1 i₀).continuous.comp continuous_swap |>.continuousAt
      refine h1.preimage_mem_nhds ?_
      simp only [hΦcore]
      exact hT τ hτ
  obtain ⟨δ₁, hδ₁, hδ₁T⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨ε, hε, h1, h2, h3, h4, h5⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ 1 ∧ ε ≤ δ ∧ ε ≤ w₀ ∧ ε < δ₁ :=
    ⟨min (min ε₀ 1) (min δ (min w₀ (δ₁ / 2))), by positivity, by simp, by simp, by simp, by simp,
      by simp [hδ₁]⟩
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 - u + u * ε := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · simp [← h]
    · linarith [hu.2, mul_pos h hε]
  have hΨ0 : thinBand (1 - 0 + 0 * ε) (Φ 0) = b := by
    rw [sub_zero, zero_mul, add_zero, thinBand_one, hΦ0]
  have hΨ1 : thinBand (1 - 1 + 1 * ε) (Φ 1) = thinBand ε (Φ 1) := by
    rw [sub_self, one_mul, zero_add]
  have hb' : IsBandFamily I (thinBand ε (Φ 1)) := hfam 1 ⟨zero_le_one, le_rfl⟩ ε hε h1
  have hthin : ∀ t : ℝ, |t| ≤ 1 → |ε * t| ≤ ε := fun t ht => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le ht
  have hmem : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ (L : Set M) := fun i s t ht => by
    rw [hL]
    exact ⟨i, s, t, ht, rfl⟩
  refine ⟨thinBand ε (Φ 1), ε, ⟨bandSet (thinBand ε (Φ 1)), n, _, hb', rfl⟩, hε, h4, hb', rfl,
    movesIn_of_isBandGerm_family (Φ := fun u => thinBand (1 - u + u * ε) (Φ u)) (fun i => ?_)
      (fun u hu => (hgerm u).thinBand (hpos u hu).ne') (hΨ0.symm ▸ hb) (hΨ1.symm ▸ hb')
      (by rw [hΨ0, hL]) (by rw [hΨ1]; rfl) ?_ fun u _ i s => Or.inl ?_,
    fun i τ => ?_, fun τ hτ t ht => ?_, fun i τ hcond t => ?_⟩
  · have e1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        (p.1, (p.2.1, (1 - p.1 + p.1 * ε) * p.2.2)) := by fun_prop
    refine ((hΦsm i).comp e1.contMDiff).congr fun p => ?_
    rw [thinBand_apply]
    rfl
  · rintro _ ⟨i, s, t, ht, rfl⟩
    rw [thinBand_apply]
    by_cases hcond : i ≠ i₀ ∨ ∀ k : ℤ, s + (k : ℝ) ∉ Ioo a b₁
    · rw [hΦoff 1 i s hcond]
      exact Or.inl (hmem i s _ ((hthin t ht).trans h2))
    · push Not at hcond
      obtain ⟨rfl, k, hk⟩ := hcond
      rw [← apply_add_int_of_periodic ((hgerm 1).2.1 i) k]
      refine Or.inr (hδ₁T ?_ _ (Ioo_subset_Icc_self hk))
      rw [dist_zero_right]
      exact (hthin t ht).trans_lt h5
  · rw [thinBand_apply, mul_zero, hΦcore]
    exact hmem i s 0 (by simp)
  · rw [thinBand_apply, mul_zero, hΦcore]
  · rw [thinBand_apply]
    exact hΦwin τ hτ _ ((hthin t (abs_le.2 ht)).trans h3)
  · rw [thinBand_apply]
    exact hΦoff 1 i τ hcond _

variable {ι : Type*} {O : Set (ℂ × ℝ)} {e : ι → ℂ × ℝ → M} {c : ℝ}

/-- The flat strip of a window: its core is vertical and its face is up. -/
def flatStrip (s κ : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[κ / |κ| * p.2, 0, (p.1 - s) / κ]

/-- The flat strip is smooth. -/
theorem contDiff_flatStrip (s κ : ℝ) : ContDiff ℝ ∞ (flatStrip s κ) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.mul contDiff_snd
  · exact contDiff_const
  · exact (contDiff_fst.sub contDiff_const).div_const _

/-- The flat strip is immersed. -/
theorem injective_fderiv_flatStrip (s : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (p : ℝ × ℝ) :
    Injective (fderiv ℝ (flatStrip s κ) p) := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun q => (s + κ * q 2, κ / |κ| * q 0)
  have hg : Differentiable ℝ g := by
    have h : ∀ i, Differentiable ℝ fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
    exact ((differentiable_const s).add ((h 2).const_mul κ)).prodMk ((h 0).const_mul _)
  have hσ : κ / |κ| * (κ / |κ|) = 1 := by
    rw [div_mul_div_comm, abs_mul_abs_self, div_self (mul_self_ne_zero.2 hκ)]
  have hgf : ∀ p, g (flatStrip s κ p) = p := fun p => by
    refine Prod.ext ?_ ?_
    · simp [g, flatStrip, mul_div_cancel₀ _ hκ]
    · simp [g, flatStrip, ← mul_assoc, hσ]
  have h := injective_mfderiv_of_leftInverse (I := 𝓘(ℝ, ℝ × ℝ))
    (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (x := p)
    ((contDiff_flatStrip s κ).differentiable (by simp) p).mdifferentiableAt
    (hg _).mdifferentiableAt hgf
  rwa [mfderiv_eq_fderiv] at h

/-- One band is made flat where its core is vertical. -/
theorem exists_flat_window (hO : IsOpen O) (he : IsTubes I O e) {L : FramedLink I M} {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hL : (L : Set M) = bandSet b) (i : ι)
    (j : Fin n) {s κ x : ℝ} (hκ : κ ≠ 0) (hx : ((x : ℂ), c) ∈ O)
    (hcore : ∀ᶠ z in 𝓝 c, b j (s + κ * (z - c), 0) = e i (x, z)) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (C : Set (ℂ × ℝ)) (b' : Fin n → ℝ × ℝ → M) (w ε : ℝ) (L' : FramedLink I M), IsCompact C ∧
      C ⊆ O ∧ 0 < w ∧ w ≤ 1 ∧ IsBandFamily I b' ∧ (L' : Set M) = bandSet b' ∧
      MovesIn (e i '' C) L L' ∧ (∀ i τ, b' i (τ, 0) = b i (τ, 0)) ∧ 0 < ε * κ ∧
      (∀ᶠ z in 𝓝 c, ∀ t ∈ Icc (-1 : ℝ) 1,
        b' j (s + κ * (z - c), t) = e i ((x + ε * t : ℝ), z)) ∧
      ∀ i τ, (i ≠ j ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo (s - η₀) (s + η₀)) →
        ∀ t, b' i (τ, t) = b i (τ, w * t) := by
  obtain ⟨ψ, C, ρ, hρ, hC, hCO, hCx, hψ, hψinj, hψC, hψe⟩ := exists_box hO hx
  -- the window
  have hint : ∀ᶠ z in 𝓝 c, ((x : ℂ), z) ∈ interior C :=
    (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hCx))
  obtain ⟨r, hr, hrP⟩ := Metric.eventually_nhds_iff.1 (hcore.and hint)
  have hκ0 := abs_pos.2 hκ
  obtain ⟨η, hη, h1, h2, h3, h4⟩ : ∃ η > 0, η ≤ η₀ ∧ η ≤ 1 / 4 ∧ η ≤ ρ * |κ| ∧ η < r * |κ| :=
    ⟨min (min η₀ (1 / 4)) (min (ρ * |κ|) (r * |κ| / 2)), by positivity, by simp, by simp, by simp,
      by simp [mul_pos hr hκ0]⟩
  have hτ : ∀ τ ∈ Icc (s - η) (s + η), |(τ - s) / κ| ≤ ρ ∧ |(τ - s) / κ| < r := fun τ hτ => by
    have h5 : |τ - s| ≤ η := abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [abs_div, div_le_iff₀ hκ0, div_lt_iff₀ hκ0]
    exact ⟨h5.trans h3, h5.trans_lt h4⟩
  have hτP : ∀ τ ∈ Icc (s - η) (s + η), b j (τ, 0) = e i (x, c + (τ - s) / κ) ∧
      ((x : ℂ), c + (τ - s) / κ) ∈ interior C := fun τ hτ' => by
    have h5 := hrP (y := c + (τ - s) / κ) (by
      rw [Real.dist_eq, add_sub_cancel_left]
      exact (hτ τ hτ').2)
    rwa [add_sub_cancel_left, mul_div_cancel₀ _ hκ, add_sub_cancel] at h5
  have hsub : Ioo (s - η) (s + η) ⊆ Ioo (s - η₀) (s + η₀) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hstrip : ∀ τ ∈ Icc (s - η) (s + η), ∀ t, |t| ≤ ρ →
      e i (ψ (flatStrip s κ (τ, t))) = e i ((x + κ / |κ| * t : ℝ), c + (τ - s) / κ) :=
    fun τ hτ' t ht => by
      rw [flatStrip, hψe _ _ ?_ (hτ τ hτ').1, ← Complex.ofReal_add]
      rw [abs_mul, abs_div, abs_abs, div_self hκ0.ne', one_mul]
      exact ht
  obtain ⟨b', ε, L', hε, hεw, hb', hL', hmove, hcore', hwin, hoff⟩ := exists_window hb j
    (ψ := fun q => e i (ψ q))
    (fun q => (hψ q).comp _ _ (he.isLocalDiffeomorphAt i _ (hCO (hψC q))))
    (fun q q' h => hψinj (he.eq_of_eq i i _ (hCO (hψC q)) _ (hCO (hψC q')) h).2)
    (a := s - η) (a' := s - η / 2) (b₁' := s + η / 2) (b₁ := s + η) (by linarith) (by linarith)
    (by linarith) (by linarith) (contDiff_flatStrip s κ)
    (fun τ hτ' => by
      rw [hstrip τ hτ' 0 (by simpa using hρ.le), (hτP τ hτ').1, mul_zero, add_zero])
    (fun τ _ => injective_fderiv_flatStrip s hκ _) hL (T := e i '' C)
    (fun τ hτ' => by
      rw [(hτP τ hτ').1]
      exact Filter.mem_of_superset ((Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_interior
        fun q hq => he.isLocalDiffeomorphAt i q (hCO (interior_subset hq))).mem_nhds
          (mem_image_of_mem _ (hτP τ hτ').2)) (image_mono interior_subset))
    (lt_min one_pos hρ)
  refine ⟨C, b', ε, κ / |κ| * ε, L', hC, hCO, hε, hεw.trans (min_le_left _ _), hb', hL', hmove,
    hcore', ?_, ?_, fun i' τ h t => hoff i' τ (h.imp_right fun h k hk => h k (hsub hk)) t⟩
  · rw [mul_right_comm, div_mul_eq_mul_div]
    exact mul_pos (div_pos (mul_self_pos.2 hκ) hκ0) hε
  · have h5 : ∀ᶠ z in 𝓝 c, s + κ * (z - c) ∈ Icc (s - η / 2) (s + η / 2) := by
      have h6 : ContinuousAt (fun z => s + κ * (z - c)) c := by fun_prop
      exact h6.preimage_mem_nhds (Icc_mem_nhds (by simpa using hη) (by simpa using hη))
    filter_upwards [h5] with z hz t ht
    rw [hwin _ hz t ht, hstrip _ ⟨by linarith [hz.1], by linarith [hz.2]⟩, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hκ, add_sub_cancel, mul_assoc]
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_of_le_one_right hε.le (abs_le.2 ht)).trans (hεw.trans (min_le_right _ _))

/-- **Flat windows.**  Bands whose cores cross a level vertically are made flat near the crossings,
with their faces up. -/
theorem exists_windows (hO : IsOpen O) (he : IsTubes I O e) {L : FramedLink I M} {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hL : (L : Set M) = bandSet b) {K : Type*}
    [Finite K] {D : Set ℂ} {tube : K → ι} {band : K → Fin n} {s κ : K → ℝ}
    (hcr : IsCrossing D e c b tube band s κ) {x : K → ℝ} (hx : ∀ k, ((x k : ℂ), c) ∈ O)
    (hcore : ∀ k, ∀ᶠ z in 𝓝 c, b (band k) (time c s κ k z, 0) = e (tube k) (x k, z)) :
    ∃ (C : Set (ℂ × ℝ)) (b' : Fin n → ℝ × ℝ → M) (L' : FramedLink I M), IsCompact C ∧ C ⊆ O ∧
      IsBandFamily I b' ∧ (L' : Set M) = bandSet b' ∧ MovesIn (⋃ i, e i '' C) L L' ∧
      IsCrossing D e c b' tube band s κ ∧
      ∀ k, ∃ ε : ℝ, 0 < ε * κ k ∧ ∀ᶠ z in 𝓝 c, ∀ t ∈ Icc (-1 : ℝ) 1,
        b' (band k) (time c s κ k z, t) = e (tube k) ((x k + ε * t : ℝ), z) := by
  classical
  have := Fintype.ofFinite K
  suffices h : ∀ F : Finset K, ∃ (C : Set (ℂ × ℝ)) (b' : Fin n → ℝ × ℝ → M) (L' : FramedLink I M),
      IsCompact C ∧ C ⊆ O ∧ IsBandFamily I b' ∧ (L' : Set M) = bandSet b' ∧
      MovesIn (⋃ i, e i '' C) L L' ∧ (∀ j τ, b' j (τ, 0) = b j (τ, 0)) ∧
      ∀ k ∈ F, ∃ ε : ℝ, 0 < ε * κ k ∧ ∀ᶠ z in 𝓝 c, ∀ t ∈ Icc (-1 : ℝ) 1,
        b' (band k) (time c s κ k z, t) = e (tube k) ((x k + ε * t : ℝ), z) by
    obtain ⟨C, b', L', hC, hCO, hb', hL', hmove, hcore', hflat⟩ := h Finset.univ
    exact ⟨C, b', L', hC, hCO, hb', hL', hmove, ⟨hcr.speed_ne_zero, hcr.eq_of_eq,
      fun i v hv j τ h => hcr.exists_eq i v hv j τ (by rwa [← hcore'])⟩,
      fun k => hflat k (Finset.mem_univ k)⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, b, L, isCompact_empty, empty_subset _, hb, hL, MovesIn.refl _ _,
      fun _ _ => rfl, fun k hk => absurd hk (Finset.notMem_empty k)⟩
  | @insert k₀ F hk₀ ih =>
    obtain ⟨C, b', L', hC, hCO, hb', hL', hmove, hcore', hflat⟩ := ih
    -- a window that misses the other crossings
    have hgap : ∀ k, ∃ η > 0, k ≠ k₀ → band k = band k₀ → ∀ m : ℤ, η ≤ |s k + m - s k₀| := by
      intro k
      by_cases hk : k ≠ k₀ ∧ band k = band k₀
      · have h1 : s k₀ - s k ∉ range ((↑) : ℤ → ℝ) := by
          rintro ⟨m, hm⟩
          exact hk.1 (hcr.eq_of_eq k₀ k hk.2.symm m (by linarith)).symm
        obtain ⟨η, hη, h2⟩ := Metric.isOpen_iff.1
          Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl _ h1
        refine ⟨η, hη, fun _ _ m => not_lt.1 fun h3 => h2 (a := (m : ℝ)) ?_ (mem_range_self m)⟩
        rw [Metric.mem_ball, Real.dist_eq]
        rwa [show (m : ℝ) - (s k₀ - s k) = s k + m - s k₀ by ring]
      · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
    choose η hη hηgap using hgap
    obtain ⟨η₀, hη₀, hη₀η⟩ := NormalBand.exists_pos_forall_le η hη
    obtain ⟨C', b'', w, ε, L'', hC', hC'O, hw, hw1, hb'', hL'', hmove', hcore'', hε, hwin, hoff⟩ :=
      exists_flat_window hO he hb' hL' (tube k₀) (band k₀) (s := s k₀) (hcr.speed_ne_zero k₀)
        (hx k₀) ((hcore k₀).mono fun z hz => by rw [hcore']; exact hz) (half_pos hη₀)
    refine ⟨C ∪ C', b'', L'', hC.union hC', union_subset hCO hC'O, hb'', hL'',
      (hmove.trans hmove').mono ?_, fun j τ => (hcore'' j τ).trans (hcore' j τ), fun k hk => ?_⟩
    · simp only [image_union, iUnion_union_distrib]
      exact union_subset_union_right _ (subset_iUnion (fun i => e i '' C') (tube k₀))
    · rcases Finset.mem_insert.1 hk with rfl | hkF
      · exact ⟨ε, hε, hwin⟩
      · obtain ⟨ε', hε', h1⟩ := hflat k hkF
        have hkk₀ : k ≠ k₀ := fun h => hk₀ (h ▸ hkF)
        have h2 : ∀ᶠ z in 𝓝 c, |time c s κ k z - s k| < η₀ / 2 := by
          have h3 : ContinuousAt (fun z => |time c s κ k z - s k|) c := by
            unfold time
            fun_prop
          exact h3.eventually_lt continuousAt_const (by simpa [time] using hη₀)
        refine ⟨ε' * w, by nlinarith [mul_pos hε' hw], ?_⟩
        filter_upwards [h1, h2] with z h3 h4 t ht
        have h5 : w * t ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by
          rw [abs_mul, abs_of_pos hw]
          exact mul_le_one₀ hw1 (abs_nonneg t) (abs_le.2 ht))
        rw [hoff _ _ ?_ t, h3 _ h5, mul_assoc]
        by_cases hbk : band k = band k₀
        · refine Or.inr fun m hm => ?_
          have h6 := (hη₀η k).trans (hηgap k hkk₀ hbk m)
          have h7 : |time c s κ k z + m - s k₀| < η₀ / 2 :=
            abs_lt.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩
          have h8 := abs_sub_le (s k + m - s k₀) (time c s κ k z + m - s k₀) 0
          rw [sub_zero, sub_zero, show s k + m - s k₀ - (time c s κ k z + m - s k₀) =
            -(time c s κ k z - s k) by ring, abs_neg] at h8
          linarith
        · exact Or.inl hbk

end FurtherNotions.FlatCrossing
