/-
Lemmas only: the rectangle between a circle and its copy in a band sum.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.StraightRectangle
import Canon.Lemmas.FloerApplications.Based.Diagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.UnitsSlab
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings
import Canon.Lemmas.FloerAnalysis.SURG.BandStraighten
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry

/-!
# The rectangles of the pairs

In the band of the circle along which a band sum runs, with the upper circles straightened to
radii, the strip between the circle and its copy is a picture with the band sum as the horizontals
at `0` and `1`.  Near a crossing of the circle the copy has one crossing, the one over its level,
so any two crossings and the two points near them on the copy are the corners of a rectangle.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.isDisc_band`: band coordinates as a disc.
* `FloerTheory.BorderedUniqueness.Lower.isPositiveAt_straighten`: a straightened band is positive.
* `FloerTheory.BorderedUniqueness.Lower.bandSum_mem_copy`: the band sum next to the copy.
* `FloerTheory.BorderedUniqueness.Lower.exists_pairWindows`: the rectangles.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBand IsBandFamily IsPositiveAt bandCurve bandDeriv wave waveGraph)
open FarFloer.Based (BasedDiagram)
open FarFloer.Signs (IsStraightRectangle)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Band coordinates as a disc**: a positive band, its height scaled, on a window narrower than
a turn. -/
theorem isDisc_band {H : ℝ × ℝ → S} (hH : IsBand H) (hpos : IsPositiveAt H 0) {lam : ℝ}
    (hlam : 0 < lam) {U : Set ℂ} (hU : IsOpen U) (hs : ∀ z ∈ U, |lam * z.im| < 1)
    (hw : ∀ z ∈ U, ∀ z' ∈ U, |z.re - z'.re| < 2 * π) :
    BP.IsDisc (fun z : ℂ => H (z.re, lam * z.im)) U := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  set P : ℂ →L[ℝ] ℝ × ℝ := Complex.reCLM.prod (lam • Complex.imCLM)
  have hP : ∀ z : ℂ, P z = (z.re, lam * z.im) := fun z => rfl
  have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ => H (z.re, lam * z.im) :=
    hH.contMDiff.comp P.contMDiff
  refine ⟨hU, hsm.contMDiffOn, fun z hz z' hz' e => ?_, fun z hz => ?_⟩
  · have h := hH.eq_of_abs_lt (p := P z) (q := P z') (hs z hz) (hs z' hz') e (hw z hz z' hz')
    simp only [hP, Prod.mk.injEq, mul_eq_mul_left_iff, hlam.ne', or_false] at h
    exact Complex.ext h.1 h.2
  obtain ⟨m, hm, hme⟩ := HS.exists_pos_det_chartAt_comp
    ((hsm z).mdifferentiableAt (by simp)) (mem_chart_source ℂ (H (z.re, lam * z.im)))
  have hc : DifferentiableAt ℝ (fun p => chartAt ℂ (H (z.re, lam * z.im)) (H p)) (P z) :=
    (HS.contDiffAt_chart_band hH (mem_chart_source ℂ _)).differentiableAt one_ne_zero
  have harea : (fderiv ℝ (chartAt ℂ (H (z.re, lam * z.im)) ∘
      fun z : ℂ => H (z.re, lam * z.im)) z).det =
        lam * HS.bandArea H (H (P z)) (P z) := by
    set Γ := fun p => chartAt ℂ (H (z.re, lam * z.im)) (H p)
    have e : (chartAt ℂ (H (z.re, lam * z.im)) ∘ fun z : ℂ => H (z.re, lam * z.im)) = Γ ∘ P := rfl
    have h1 : P (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) := by simp [hP]
    have h2 : P Complex.I = lam • ((0 : ℝ), (1 : ℝ)) := by simp [hP]
    rw [e, (hc.hasFDerivAt.comp z P.hasFDerivAt).fderiv, ModelDisk.clm_det, HS.bandArea]
    simp only [ModelDisk.clmHol, ModelDisk.clmAnti, ContinuousLinearMap.comp_apply, h1, h2,
      map_smul, hP]
    simp [Γ, signedArea, Complex.normSq_apply]
    ring
  rw [harea] at hme
  exact pos_of_mul_pos_right (hme ▸ mul_pos hlam (hH.bandArea_pos hpos (hs z hz))) hm.le

/-- A band is positive if it is a positive band with a deformed angle and a scaled height. -/
theorem isPositiveAt_straighten {G G' : ℝ × ℝ → S} (hG : IsBand G) (hpos : IsPositiveAt G 0)
    {η₀ : ℝ} (hη₀ : 0 < η₀) {σ : ℝ × ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ0 : ∀ t, σ (t, 0) = t)
    (he : ∀ p : ℝ × ℝ, |p.2| < 1 → G' p = G (σ p, η₀ * p.2)) : IsPositiveAt G' 0 := by
  set Γ := fun p => chartAt ℂ (G (0, 0)) (G p)
  have hq : G' (0, 0) = G (0, 0) := by rw [he _ (by simp), hσ0]; simp
  have hev : (fun p => chartAt ℂ (G (0, 0)) (G' p)) =ᶠ[𝓝 (0, (0 : ℝ))]
      Γ ∘ fun p => (σ p, η₀ * p.2) := by
    filter_upwards [(continuous_snd.abs.tendsto ((0 : ℝ), (0 : ℝ))).eventually
      (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp))] with p hp
    simp [Γ, he p hp]
  have hσd := (hσ.differentiable (by simp) ((0 : ℝ), (0 : ℝ))).hasFDerivAt
  have hσ1 : fderiv ℝ σ (0, 0) (1, 0) = 1 := by
    have hd : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ))
    have h := hσd.comp_hasDerivAt_of_eq 0 hd rfl
    exact h.unique ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hσ0))
  have hΓ : HasFDerivAt Γ (fderiv ℝ Γ (0, 0)) (σ (0, 0), η₀ * ((0 : ℝ), (0 : ℝ)).2) := by
    rw [hσ0, mul_zero]
    exact ((HS.contDiffAt_chart_band hG (mem_chart_source ℂ (G (0, 0)))).differentiableAt
      one_ne_zero).hasFDerivAt
  have hd := (hΓ.comp ((0 : ℝ), (0 : ℝ))
      (hσd.prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul η₀))).congr_of_eventuallyEq
        hev
  show 0 < HS.bandArea G' (G' (0, 0)) (0, 0)
  rw [HS.bandArea, hq, hd.fderiv]
  have h1 : fderiv ℝ σ (0, 0) (0, 1) • ((1 : ℝ), (0 : ℝ)) + η₀ • ((0 : ℝ), (1 : ℝ)) =
      (fderiv ℝ σ (0, 0) (0, 1), η₀) := by simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
    ContinuousLinearMap.coe_snd', hσ1, smul_eq_mul, mul_one, mul_zero, ← h1, map_add, map_smul]
  have h := mul_pos hη₀ hpos
  simp only [HS.bandArea] at h
  refine h.trans_eq ?_
  simp [signedArea]
  ring

omit [RiemannSurface S] in
/-- **The band sum next to the copy**: there it is the core, the copy, or a strand over angles
within the width of the end of the path. -/
theorem bandSum_mem_copy {d : ℕ} {K B : Set S} {G : Fin d → ℝ × ℝ → S} {s j : Fin d}
    {ψ : ℝ × ℝ → S} {u₀ w₀ δ ε η : ℝ} {c : Fin d → Circle → S}
    (hG : IsBandFamily K G) (hψ : IsBandPath G B s j ψ u₀ w₀ δ)
    (hc : IsBandSum G s j ψ u₀ w₀ ε η c) (hε : ε < δ) (hη : η < δ) {p : ℝ × ℝ}
    (hp : |p.2| ≤ δ) (h : G j p ∈ circleSet c) :
    p.2 = 0 ∨ p.2 = η ∨ ∃ x, |x| ≤ ε ∧ ∃ m : ℤ, p.1 = w₀ - x + m * (2 * π) := by
  have h1 : |p.2| < 1 := hp.trans_lt (by linarith [hψ.lt])
  obtain ⟨g, -, -, -, hg, -, hslid⟩ := hc.range_slid
  have hat : ∀ k t y, |y| < 1 → G j p = G k (t, y) → p.2 = y := fun k t y hy e => by
    obtain rfl := hG.eq_of_apply_eq j k p (t, y) h1 hy e
    exact ((hG.isBand j).injective p (t, y) h1 hy e).1
  have hstrand : ∀ e y, |e| ≤ 1 → y ∈ Icc 0 (1 - η) → G j p = ψ (e * g y, y) →
      ∃ x, |x| ≤ ε ∧ ∃ m : ℤ, p.1 = w₀ - x + m * (2 * π) := fun e y he hy heq => by
    have hx : |e * g y| ≤ ε := by
      rw [abs_mul, abs_of_pos (hg y hy).1]
      nlinarith [(hg y hy).1, (hg y hy).2, abs_nonneg e]
    rcases band_eq_path hG hψ hp (hx.trans hε.le) ⟨hy.1, by linarith [hy.2, hc.pos.2]⟩ heq with
      ⟨hi, -⟩ | ⟨-, -, hm⟩
    · exact absurd hi.symm hψ.ne
    · exact ⟨_, hx, hm⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 h
  rcases eq_or_ne k s with rfl | hks
  · rw [hslid] at hk
    rcases hk with (⟨t, -, e⟩ | ⟨t, -, e⟩) | ⟨y, hy, e⟩ | ⟨y, hy, e⟩
    · exact Or.inl (hat _ _ _ (by simp) e.symm)
    · exact Or.inr (Or.inl (hat _ _ _ (by rw [abs_of_pos hc.pos.2]; linarith [hψ.lt]) e.symm))
    · exact Or.inr (Or.inr (hstrand 1 y (by simp) hy (by rw [one_mul]; exact e.symm)))
    · exact Or.inr (Or.inr (hstrand (-1) y (by simp) hy (by rw [neg_one_mul]; exact e.symm)))
  · rw [hc.range_other k hks] at hk
    obtain ⟨t, e⟩ := hk
    exact Or.inl (hat _ _ _ (by simp) e.symm)

end Surface

variable {D : BasedDiagram} {K : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}
  {s j : Fin D.d} {ψ : ℝ × ℝ → D.Surface} {u₀ w₀ δ : ℝ}

/-- **The rectangles of the pairs.**  For neighbourhoods of the crossings of the circle `j` and a
thin band sum, points of the copy within the neighbourhoods of two crossings and on their upper
circles are, with these crossings, the corners of a straight rectangle in the band. -/
theorem exists_pairWindows (hG : IsBandFamily K G)
    (hcore : ∀ k, range (D.lower k) = range fun u => G k (u, 0))
    (hψ : IsBandPath G (circleSet D.upper) s j ψ u₀ w₀ δ) :
    ∃ N : D.Surface → Set D.Surface, (∀ p, N p ∈ 𝓝 p) ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, IsBandSum G s j ψ u₀ w₀ ε η c →
      ∀ w w' u u' : ℝ, w₀ < w → w < w' → w' < w₀ + 2 * π →
      G j (w, 0) ∈ circleSet D.upper → G j (w', 0) ∈ circleSet D.upper →
      G j (u, η) ∈ circleSet D.upper → G j (u', η) ∈ circleSet D.upper →
      G j (u, η) ∈ N (G j (w, 0)) → G j (u', η) ∈ N (G j (w', 0)) →
      ∃ (φ : ℂ → D.Surface) (U : Set ℂ) (L : Finset ℝ) (x₀ x₁ : ℝ),
        IsStraightRectangle D.upper c φ U L x₀ x₁ j s ∧
        φ x₀ = G j (w, 0) ∧ φ x₁ = G j (w', 0) ∧
        φ (x₀ + Complex.I) = G j (u, η) ∧ φ (x₁ + Complex.I) = G j (u', η) ∧
        Disjoint K (φ '' U) := by
  classical
  have : T2Space D.Surface := RiemannSurface.toT2Space
  have hB := hG.isBand j
  -- the upper circles straightened
  have htr : ∀ m z t, D.upper m z = G j (t, 0) →
      ((starRingEnd ℂ) (velocity (D.upper m) z) * bandDeriv (G j) (t, 0) (1, 0)).im ≠ 0 := by
    intro m z t hz
    have hsys := hG.isCircleSystem_waveGraph (v := 0) (by simp)
    have hbe := hsys.isSmoothEmbedding_circleDescent j
    have hGb : ∀ t, bandCurve G 0 j (Circle.exp t) = G j (t, 0) := fun t => by
      rw [show bandCurve G 0 j = Manifold.circleDescent (waveGraph G 0 j) from rfl,
        Manifold.circleDescent_exp (hsys.periodic j)]
      simp [waveGraph, wave]
    have h := HS.transverse_of_range_eq (D.upper_isSmoothEmbedding m) (D.lower_isSmoothEmbedding j)
      hbe ((hG.range_bandCurve_zero j).trans (hcore j).symm) (fun z z' e h => by
        refine D.transverse j m z' z e.symm ?_
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
        linarith) (s := z) (t := Circle.exp t) (hz.trans (hGb t).symm)
    have he : velocity (bandCurve G 0 j) (Circle.exp t) = bandDeriv (G j) (t, 0) (1, 0) := by
      rw [← RegionIndex.curveVelocity_comp_exp (c := bandCurve G 0 j)
        ((hbe.isImmersion.contMDiff.comp contMDiff_circleExp).of_le (by simp)) t]
      exact hB.curveVelocity_eq (q := fun t => (t, (0 : ℝ)))
        (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t 0))
        (Eventually.of_forall hGb)
    exact he ▸ h
  obtain ⟨η₀, hη₀, hη₁, G', hG', hG'0, ⟨σ, hσ, -, hσ0, hG'eq⟩, hrad⟩ := hB.exists_straighten
    D.upper_isSmoothEmbedding (fun i i' t hi hi' => by_contra fun hne =>
      disjoint_left.1 (D.upper_disjoint hne) hi hi') htr
  have hpos' := isPositiveAt_straighten hB (hψ.positive j) hη₀ hσ hσ0 hG'eq
  have hrad' : ∀ p : ℝ × ℝ, |p.2| < 1 →
      (G' p ∈ circleSet D.upper ↔ G j (p.1, 0) ∈ circleSet D.upper) := fun p hp => by
    simp only [mem_iUnion, circleSet]
    exact exists_congr fun i => hrad.mem_iff i p hp
  -- the levels and the margin
  have hw₀ : ∀ t, t = w₀ ∨ t = w₀ + 2 * π → G j (t, 0) ∉ circleSet D.upper := fun t ht h => by
    have e : G j (t, 0) = G j (w₀, 0) := by
      rcases ht with rfl | rfl
      exacts [rfl, hB.periodic w₀ 0]
    have e' : ψ (0, 1) = G j (w₀, 0) := by
      simpa using hψ.apply_end 0 0 (by simpa using hψ.pos.le) (by simpa using hψ.pos.le)
    exact disjoint_left.1 hψ.disjoint ⟨(0, 1), ⟨⟨by linarith [hψ.pos], hψ.pos.le⟩, by norm_num⟩,
      rfl⟩ (e' ▸ e ▸ h)
  set Λ : Set ℝ := {t | t ∈ Icc w₀ (w₀ + 2 * π) ∧ G j (t, 0) ∈ circleSet D.upper}
  have hclosed : ∀ i, IsClosed {t : ℝ | G j (t, 0) ∈ range (D.upper i)} := fun i =>
    (isCompact_range (D.upper_isSmoothEmbedding i).contMDiff.continuous).isClosed.preimage
      (hB.contMDiff.continuous.comp (by fun_prop))
  have hΛ : Λ.Finite := by
    have hone : ∀ i, (Icc w₀ (w₀ + 2 * π) ∩ {t : ℝ | G j (t, 0) ∈ range (D.upper i)}).Finite :=
      fun i => by
      refine (isCompact_Icc.inter_right (hclosed i)).finite ?_
      rw [isDiscrete_iff_nhdsNE]
      intro x hx
      rw [← empty_mem_iff_bot]
      refine mem_inf_of_inter
        (t := Icc w₀ (w₀ + 2 * π) ∩ {t : ℝ | G j (t, 0) ∈ range (D.upper i)})
        (s := {y : ℝ | G j (y, 0) ∈ range (D.upper i) → y = x} \ {x}) ?_ (mem_principal_self _) ?_
      · exact sdiff_mem_nhdsWithin_compl (hrad.discrete i x hx.2) _
      · rintro y ⟨⟨h1, h2⟩, -, h3⟩
        exact h2 (h1 h3)
    refine (finite_iUnion hone).subset ?_
    rintro t ⟨ht, h⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, ht, hi⟩
  obtain ⟨a, ha, hΛa⟩ : ∃ a > 0, ∀ t ∈ Λ, t ∈ Ioo (w₀ + 2 * a) (w₀ + 2 * π - 2 * a) := by
    obtain ⟨a, ha, h⟩ := (((eventually_all_finite hΛ (l := 𝓝 (0 : ℝ))).2 fun t ht => by
      have h1 : w₀ < t := ht.1.1.lt_of_ne fun e => hw₀ t (Or.inl e.symm) ht.2
      have h2 : t < w₀ + 2 * π := ht.1.2.lt_of_ne fun e => hw₀ t (Or.inr e) ht.2
      filter_upwards [eventually_lt_nhds (show (0 : ℝ) < (t - w₀) / 2 by linarith),
        eventually_lt_nhds (show (0 : ℝ) < (w₀ + 2 * π - t) / 2 by linarith)] with a h3 h4
      exact (⟨by linarith, by linarith⟩ :
        t ∈ Ioo (w₀ + 2 * a) (w₀ + 2 * π - 2 * a))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) |>.exists
    exact ⟨a, h, ha⟩
  -- the windows
  set J : ℝ → Set ℝ := fun t => Ioo (w₀ + a) (w₀ + 2 * π - a) \ (Λ \ {t})
  set N : D.Surface → Set D.Surface := fun p =>
    if h : ∃ t ∈ Λ, G j (t, 0) = p then G' '' (J h.choose ×ˢ Ioo (-1) 1) else univ with hN
  have hJ : ∀ t ∈ Λ, t ∈ J t := fun t ht =>
    ⟨⟨by linarith [(hΛa t ht).1], by linarith [(hΛa t ht).2]⟩, fun h => h.2 rfl⟩
  refine ⟨N, fun p => ?_, ?_⟩
  · simp only [hN]
    split_ifs with h
    · refine (hG'.isOpen_image ((isOpen_Ioo.sdiff (hΛ.sdiff).isClosed).prod isOpen_Ioo)
        fun q hq => abs_lt.2 hq.2).mem_nhds ⟨(h.choose, 0), ⟨hJ _ h.choose_spec.1, by norm_num⟩,
          (hG'0 _).trans h.choose_spec.2⟩
    · exact univ_mem
  -- the angles of the straightened band near the core
  obtain ⟨v₀, hv₀, hv₀'⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_Icc (a := w₀ + a) (b := w₀ + 2 * π - a)).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun v t => |σ (t, v) - t| < a / 2) fun t _ =>
        (((hσ.continuous.comp (continuous_snd.prodMk continuous_fst)).sub
          continuous_snd).abs.continuousAt).eventually_lt continuousAt_const (by
            simp only [comp_apply, Pi.sub_apply, hσ0]
            simpa using half_pos ha))
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hψ.pos,
    Ioo_mem_nhdsGT (half_pos ha)] with ε hε0 hεδ hεa
  filter_upwards [Ioo_mem_nhdsGT (half_pos hψ.pos), Ioo_mem_nhdsGT (half_pos hη₀),
    Ioo_mem_nhdsGT (mul_pos hη₀ (half_pos hv₀))] with η hηδ hηη hηv
  intro c hc w w' u u' hw hww hw' hpw hpw' hpu hpu' hu hu'
  have hwΛ : w ∈ Λ := ⟨⟨hw.le, by linarith⟩, hpw⟩
  have hwΛ' : w' ∈ Λ := ⟨⟨by linarith, hw'.le⟩, hpw'⟩
  set lam := η / η₀ with hlam
  have hlam0 : 0 < lam := div_pos hηδ.1 hη₀
  have hlη : η₀ * lam = η := mul_div_cancel₀ _ hη₀.ne'
  have hlam1 : lam < 1 / 2 := by rw [hlam, div_lt_iff₀ hη₀]; linarith [hηη.2]
  have hlamv : lam < v₀ / 2 := by rw [hlam, div_lt_iff₀ hη₀]; linarith [hηv.2]
  set φ : ℂ → D.Surface := fun z => G' (z.re, lam * z.im)
  set U : Set ℂ := Ioo (w₀ + a) (w₀ + 2 * π - a) ×ℂ Ioo (-1 : ℝ) 2
  have hsmall : ∀ z ∈ U, |lam * z.im| < 1 ∧ |lam * z.im| < v₀ ∧ |η * z.im| ≤ δ := fun z hz => by
    have h2 : |z.im| ≤ 2 := abs_le.2 ⟨by linarith [hz.2.1], hz.2.2.le⟩
    rw [abs_mul, abs_mul, abs_of_pos hlam0, abs_of_pos hηδ.1]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [abs_nonneg z.im, hηδ.1, hηδ.2,
      mul_le_mul_of_nonneg_left h2 hηδ.1.le, mul_le_mul_of_nonneg_left h2 hlam0.le]
  have hφ : ∀ z ∈ U, φ z = G j (σ (z.re, lam * z.im), η * z.im) := fun z hz => by
    show G' (z.re, lam * z.im) = _
    rw [hG'eq _ (hsmall z hz).1, ← mul_assoc, hlη]
  have hσU : ∀ z ∈ U, σ (z.re, lam * z.im) ∈ Ioo (w₀ + ε) (w₀ + 2 * π - ε) := fun z hz => by
    have h := abs_lt.1 (hv₀' (y := lam * z.im)
      (by simpa [Real.dist_eq] using (hsmall z hz).2.1) z.re (Ioo_subset_Icc_self hz.1))
    constructor <;> linarith [hz.1.1, hz.1.2, hεa.2, h.1, h.2]
  have hcorner : ∀ v t : ℝ, t ∈ Λ → G j (v, η) ∈ circleSet D.upper →
      G j (v, η) ∈ N (G j (t, 0)) → G j (v, η) = φ (t + Complex.I) := by
    intro v t ht hv hvN
    have hex : ∃ t' ∈ Λ, G j (t', 0) = G j (t, 0) := ⟨t, ht, rfl⟩
    simp only [hN, dif_pos hex] at hvN
    have hte : hex.choose = t := by
      obtain ⟨h1, h2⟩ := hex.choose_spec
      refine (Prod.mk.inj (hB.eq_of_abs_lt (p := (hex.choose, 0)) (q := (t, 0)) (by simp)
        (by simp) h2 ?_)).1
      rw [abs_lt]
      constructor <;> linarith [(hΛa _ h1).1, (hΛa _ h1).2, (hΛa t ht).1, (hΛa t ht).2]
    rw [hte] at hvN
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, e⟩ := hvN
    have hy1 : |y| < 1 := abs_lt.2 hy
    have hxΛ : G j (x, 0) ∈ circleSet D.upper := (hrad' (x, y) hy1).1 (e ▸ hv)
    have hxt : x = t := by_contra fun hne =>
      hx.2 ⟨⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hxΛ⟩, hne⟩
    subst hxt
    rw [hG'eq _ hy1] at e
    have hy2 : |η₀ * y| < 1 := by
      rw [abs_mul, abs_of_pos hη₀]
      nlinarith [abs_nonneg y]
    have h2 : η₀ * y = η :=
      (hB.injective _ _ hy2 (by rw [abs_of_pos hηδ.1]; linarith [hψ.lt, hηδ.2]) e).1
    have hyl : y = lam := mul_left_cancel₀ hη₀.ne' (h2.trans hlη.symm)
    rw [hyl, hlη] at e
    have hU : (x : ℂ) + Complex.I ∈ U :=
      ⟨by simpa using hx.1, by norm_num⟩
    rw [hφ _ hU]
    simpa using e.symm
  have hcore0 : ∀ x : ℝ, φ x = G j (x, 0) := fun x => by simp [φ, hG'0]
  refine ⟨φ, U, hΛ.toFinset, w, w', ⟨isDisc_band hG' hpos' hlam0
      (isOpen_Ioo.reProdIm isOpen_Ioo) (fun z hz => (hsmall z hz).1)
      (fun z hz z' hz' => abs_lt.2 ⟨by linarith [hz.1.1, hz'.1.2, ha],
        by linarith [hz.1.2, hz'.1.1, ha]⟩), ?_, hΛ.mem_toFinset.2 hwΛ, hΛ.mem_toFinset.2 hwΛ',
      hww, fun z hz => ?_, fun z hz => ?_, fun x _ => ?_, fun x hx => ?_, hψ.ne.symm⟩,
    hcore0 w, hcore0 w', (hcorner u w hwΛ hpu hu).symm, (hcorner u' w' hwΛ' hpu' hu').symm, ?_⟩
  · exact Complex.reProdIm_subset_iff.2 (prod_mono
      (Icc_subset_Ioo (by linarith [(hΛa w hwΛ).1]) (by linarith [(hΛa w' hwΛ').2]))
      (Icc_subset_Ioo (by norm_num) (by norm_num)))
  · rw [hΛ.mem_toFinset]
    refine (hrad' (z.re, lam * z.im) (hsmall z hz).1).trans ⟨fun h => ⟨?_, h⟩, And.right⟩
    exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  · rw [hφ z hz]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases bandSum_mem_copy hG hψ hc hεδ.2 (by linarith [hηδ.2, hψ.pos])
        (p := (σ (z.re, lam * z.im), η * z.im)) (hsmall z hz).2.2 h with h | h | ⟨x, hx, m, hm⟩
      · exact Or.inl ((mul_eq_zero.1 h).resolve_left hηδ.1.ne')
      · exact Or.inr ((mul_eq_left₀ hηδ.1.ne').1 h)
      · exfalso
        obtain ⟨h1, h2⟩ := hσU z hz
        obtain ⟨h3, h4⟩ := abs_le.1 hx
        simp only at hm
        rw [hm] at h1 h2
        have hm0 : (0 : ℝ) < m := by nlinarith [Real.pi_pos]
        have hm1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
        norm_cast at hm0 hm1
        omega
    · rcases h with h | h <;> rw [h]
      · exact mem_iUnion.2 ⟨j, by
          simp only [hc.range_other j hψ.ne.symm, mul_zero]; exact ⟨_, rfl⟩⟩
      · obtain ⟨g, -, -, -, -, -, hslid⟩ := hc.range_slid
        refine mem_iUnion.2 ⟨s, hslid.superset (Or.inl (Or.inr
          ⟨σ (z.re, lam * 1), ?_, by rw [mul_one η]⟩))⟩
        exact Ioo_subset_Icc_self (h ▸ hσU z hz)
  · rw [hcore0, hc.range_other j hψ.ne.symm]
    exact ⟨x, rfl⟩
  · have hxU : (x : ℂ) + Complex.I ∈ U := by
      refine ⟨?_, by norm_num⟩
      simp only [Set.mem_preimage, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero]
      exact ⟨by linarith [hx.1, (hΛa w hwΛ).1], by linarith [hx.2, (hΛa w' hwΛ').2]⟩
    have h := hσU _ hxU
    obtain ⟨g, -, -, -, -, -, hslid⟩ := hc.range_slid
    rw [hφ _ hxU]
    exact hslid.superset (Or.inl (Or.inr ⟨_, Ioo_subset_Icc_self h, by simp⟩))
  · refine disjoint_right.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [hφ z hz]
    exact hG.notMem j _ ((hsmall z hz).2.2.trans_lt (by linarith [hψ.lt]))

end FloerTheory.BorderedUniqueness.Lower

end
