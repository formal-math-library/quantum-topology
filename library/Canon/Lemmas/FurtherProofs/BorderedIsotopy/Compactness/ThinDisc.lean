/-
Twisted maps from half discs into a thin neighbourhood of a boundary curve.
-/
import Canon.Lemmas.FloerAnalysis.REG.EdgeRegularity
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Birth
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.HalfDiscSheet
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Charts
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Regularity
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.TwistBounds

/-!
# Thin half discs

Let a twisted map carry a half disc at the left edge into a chart in which the edge goes to the real
line.  If it stays close to this line its derivative is bounded, by a constant over the size of the
half disc that depends neither on the map nor on its height.  In the disc of a birth the same holds
for the pieces of twisted curves that stay close to the β-circle: as one circle only passes through
this disc, such a piece is one sheet over its half disc.

## Main definitions

* `BorderedFloer.Isotopy.Twist.IsEdgeMap`: twisted maps on a half disc at the left edge.

## Main results

* `BorderedFloer.Isotopy.Twist.exists_lipschitz_of_thin`: the bound for twisted maps.
* `BorderedFloer.Isotopy.BirthDisc.exists_lipschitz_of_thin`: the bound for twisted curves.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

namespace Twist

variable (T : Twist H)

/-- Every twist on a piece of the strip of bounded height is that on one near the height zero. -/
theorem exists_height (t : ℝ) : ∃ c : ℝ, |c| ≤ |T.height| + 1 ∧
    ∀ z : ℂ, |z.im - t| ≤ 1 → T (z + ((c - t : ℝ) : ℂ) * Complex.I) = T z := by
  have hh := le_abs_self T.height
  have hh' := neg_abs_le T.height
  rcases le_total |t| (|T.height| + 1) with h | h
  · exact ⟨t, h, fun z _ => by simp⟩
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at h
    refine ⟨|T.height| + 1, (abs_of_nonneg (by positivity)).le, fun z hz => ?_⟩
    refine T.apply_eq_of_re_eq (by simp) (.inl ⟨?_, ?_⟩)
    · have : (z + ((|T.height| + 1 - t : ℝ) : ℂ) * Complex.I).im = z.im + (|T.height| + 1 - t) := by
        simp
      rw [this]
      linarith [(abs_le.1 hz).1]
    · linarith [(abs_le.1 hz).1]
  · rw [abs_of_nonpos h0] at h
    refine ⟨-(|T.height| + 1), by rw [abs_neg]; exact (abs_of_nonneg (by positivity)).le,
      fun z hz => ?_⟩
    refine T.apply_eq_of_re_eq (by simp) (.inr ⟨?_, ?_⟩)
    · have : (z + ((-(|T.height| + 1) - t : ℝ) : ℂ) * Complex.I).im =
          z.im + (-(|T.height| + 1) - t) := by simp
      rw [this]
      linarith [(abs_le.1 hz).2]
    · linarith [(abs_le.1 hz).2]

/-- A twisted map on a half disc at the left edge with values in a chart that carries the edge to
the real line. -/
structure IsEdgeMap (φ : OpenPartialHomeomorph H.Surface ℂ)
    (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (t s : ℝ) (U : ℂ → H.Surface) : Prop where
  /-- The half disc is not empty. -/
  pos : 0 < s
  /-- It is small. -/
  le : s ≤ 1 / 2
  /-- The map is continuous. -/
  continuousOn : ContinuousOn U (ball (t * Complex.I) s ∩ {z | 0 ≤ z.re})
  /-- It is smooth inside. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U (ball (t * Complex.I) s ∩ {z | 0 < z.re})
  /-- It takes values in the chart. -/
  mem_source : ∀ z ∈ ball (t * Complex.I) s ∩ {z | 0 ≤ z.re}, U z ∈ φ.source
  /-- The edge goes to the real line. -/
  edge : ∀ z ∈ ball (t * Complex.I) s, z.re = 0 → (φ (U z)).im = 0
  /-- The twisted map is holomorphic. -/
  equation : ∀ z ∈ ball (t * Complex.I) s ∩ {z | 0 < z.re},
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => T y (U y)) z Complex.I =
      J z.re (T z (U z)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => T y (U y)) z (1 : ℂ))

/-- A square goes to the half disc. -/
theorem mem_halfDisc_of_mem_closedRect {t s : ℝ} (hs : 0 < s) {p : ℝ × ℝ}
    (hp : p ∈ closedRect (1 / 2) (1 / 2)) :
    (t * Complex.I + s • Complex.equivRealProdCLM.symm p ∈ ball (t * Complex.I) s ∩ {z | 0 ≤
        z.re}) ∧
      (t * Complex.I + s • Complex.equivRealProdCLM.symm p).re = s * p.1 := by
  have hre : (t * Complex.I + s • Complex.equivRealProdCLM.symm p).re = s * p.1 := by
    simp [Complex.equivRealProdCLM_symm_apply]
  refine ⟨⟨?_, show (0 : ℝ) ≤ _ from hre ▸ mul_nonneg hs.le hp.1.1⟩, hre⟩
  have h1 : ‖Complex.equivRealProdCLM.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.equivRealProdCLM_symm_apply]
    simp
    ring
  have h2 : ‖Complex.equivRealProdCLM.symm p‖ < 1 := by
    refine (sq_lt_one_iff₀ (norm_nonneg _)).1 (h1.trans_lt ?_)
    nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
  nlinarith

variable {T}

/-- **The equation in a square.**  Twisted maps on half discs of any size, at any height, become
solutions on one square of equations with uniformly bounded coefficients. -/
theorem exists_isEdgeFamily {φ : OpenPartialHomeomorph H.Surface ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) (ht : φ.target = univ)
    {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J) {R : ℝ}
    (hR : 0 < R) {ι : Type*} {t s : ι → ℝ} {U : ι → ℂ → H.Surface}
    (hU : ∀ i, T.IsEdgeMap φ J (t i) (s i) (U i))
    (hb : ∀ i, ∀ z ∈ ball (t i * Complex.I) (s i) ∩ {z | 0 ≤ z.re}, φ (U i z) ∈ ball (0 : ℂ) R) :
    ∃ A B, IsEdgeFamily Complex.imCLM (ball (0 : ℂ) R) (1 / 2) (1 / 2) A B
      fun i p => φ (U i (t i * Complex.I + s i • Complex.equivRealProdCLM.symm p)) := by
  choose c hc hcT using fun i => T.exists_height (t i)
  set L := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have hLp : ∀ p : ℝ × ℝ, L p = p.1 + p.2 * Complex.I := Complex.equivRealProdCLM_symm_apply
  have hLn : ∀ p ∈ closedRect (1 / 2) (1 / 2), ‖L p‖ < 1 := fun p hp => by
    show ‖Complex.equivRealProdCLM.symm p‖ < 1
    simpa using (mem_halfDisc_of_mem_closedRect (t := 0) one_pos hp).1.1
  -- the coefficients
  set ψ : ι → ℝ × ℝ → ℂ := fun i p => c i * Complex.I + s i • L p
  set A : ι → (ℝ × ℝ) × ℂ → ℂ →L[ℝ] ℂ := fun i q =>
    T.pullCoeff φ J (ψ i q.1, (ψ i q.1).re, q.2)
  set D : ι → (ℝ × ℝ) × ℂ → ℂ →L[ℝ] ℂ := fun i q => T.driftCoeff φ (ψ i q.1, q.2)
  set S : Set ((ℝ × ℝ) × ℂ) := closedRect (1 / 2) (1 / 2) ×ˢ ball (0 : ℂ) R
  have hS : UniqueDiffOn ℝ S :=
    uniqueDiffOn_closedRect_prod (by norm_num) (by norm_num) isOpen_ball
  have hSb : Bornology.IsBounded S := isCompact_closedRect.isBounded.prod isBounded_ball
  set Q := closedBall (0 : ℂ) (|T.height| + 2)
  set K : Set (ℂ × (ℝ × ℂ)) := Q ×ˢ (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) R)
  have hψQ : ∀ i, ∀ p ∈ closedRect (1 / 2) (1 / 2), ψ i p ∈ Q ∧ (ψ i p).re ∈ Icc (0 : ℝ) 1 :=
      fun i p hp => by
    have hs0 := (hU i).pos
    have hs1 := (hU i).le
    constructor
    · refine mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans ?_)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_smul, Real.norm_eq_abs,
        Real.norm_of_nonneg hs0.le]
      nlinarith [hc i, hLn p hp, norm_nonneg (L p)]
    · have : (ψ i p).re = s i * p.1 := by simp [ψ, hLp]
      rw [this]
      constructor <;> nlinarith [hp.1.1, hp.1.2]
  have hψ : HasUniformDerivBounds ⊤ (fun i (q : (ℝ × ℝ) × ℂ) => ψ i q.1) S :=
    (HasUniformDerivBounds.of_const (c := fun i => (c i : ℂ) * Complex.I) (C := |T.height| + 1)
      fun i => by simpa using hc i).add
      (((HasUniformDerivBounds.of_const (c := s) (C := 1 / 2) fun i => by
        rw [Real.norm_of_nonneg (hU i).pos.le]
        exact (hU i).le).bilinear
          (.of_clm (L.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℂ)) hSb hS)
            (ContinuousLinearMap.lsmul ℝ ℝ) hS)) hS
  have hy : HasUniformDerivBounds ⊤ (fun (_ : ι) (q : (ℝ × ℝ) × ℂ) => q.2) S :=
    .of_clm (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℂ) hSb hS
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hKv : Convex ℝ K :=
    (convex_closedBall _ _).prod ((convex_Icc _ _).prod (convex_closedBall _ _))
  have hKi : (interior K).Nonempty := by
    rw [interior_prod_eq, interior_prod_eq, interior_Icc]
    exact ⟨(0, 1 / 2, 0), ball_subset_interior_closedBall (mem_ball_self (by positivity)),
      ⟨by norm_num, by norm_num⟩, ball_subset_interior_closedBall (mem_ball_self hR)⟩
  have hKs : K ⊆ univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target) := fun q hq =>
    ⟨mem_univ _, hq.2.1, ht ▸ mem_univ _⟩
  have hmem : ∀ i, ∀ q ∈ S, (ψ i q.1, (ψ i q.1).re, q.2) ∈ K := fun i q hq =>
    ⟨(hψQ i _ hq.1).1, (hψQ i _ hq.1).2, ball_subset_closedBall hq.2⟩
  have hA : HasUniformDerivBounds ⊤ A S :=
    ((T.hasUniformDerivBounds_pullCoeff (ι := Unit) (P := fun _ => J) continuous_const
      (fun _ => hJ) hφ hKc hKv hKi hKs).comp_index fun _ => ()).comp
        (hψ.prodMk ((hψ.clm_comp Complex.reCLM hS).prodMk hy hS) hS) (uniqueDiffOn_convex hKv hKi)
          hS hmem
  have hD : HasUniformDerivBounds ⊤ D S := by
    have hu : UniqueDiffOn ℝ (Q ×ˢ closedBall (0 : ℂ) R) :=
      uniqueDiffOn_convex ((convex_closedBall _ _).prod (convex_closedBall _ _)) (by
        rw [interior_prod_eq]
        exact ⟨(0, 0), ball_subset_interior_closedBall (mem_ball_self (by positivity)),
          ball_subset_interior_closedBall (mem_ball_self hR)⟩)
    exact (T.hasUniformDerivBounds_driftCoeff hφ
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) hu
        fun q hq => ⟨mem_univ _, ht ▸ mem_univ _⟩).comp (hψ.prodMk hy hS) hu hS
          fun i q hq => ⟨(hmem i q hq).1, (hmem i q hq).2.2⟩
  obtain ⟨hsm, hsq⟩ := T.pullCoeff_smooth_and_sq hJ hφ
  -- the maps
  set χ : ι → ℝ × ℝ → ℂ := fun i p => t i * Complex.I + s i • L p
  have hχ : ∀ i, ∀ p ∈ closedRect (1 / 2) (1 / 2),
      χ i p ∈ ball (t i * Complex.I) (s i) ∩ {z | 0 ≤ z.re} ∧ (χ i p).re = s i * p.1 :=
        fun i p hp =>
    mem_halfDisc_of_mem_closedRect (hU i).pos hp
  have hχ1 : ∀ i, ∀ p ∈ openRect (1 / 2) (1 / 2),
      χ i p ∈ ball (t i * Complex.I) (s i) ∩ {z | 0 < z.re} := fun i p hp =>
    ⟨(hχ i p (openRect_subset_closedRect hp)).1.1, show 0 < (χ i p).re from
      (hχ i p (openRect_subset_closedRect hp)).2 ▸ mul_pos (hU i).pos hp.1.1⟩
  have hχd : ∀ i p, HasFDerivAt (χ i) (s i • L) p := fun i p =>
    ((L.hasFDerivAt (x := p)).const_smul (s i)).const_add _
  have hχs : ∀ i, ContDiff ℝ ∞ (χ i) := fun i => contDiff_const.add (L.contDiff.const_smul (s i))
  have ho : ∀ i, IsOpen (ball (t i * Complex.I) (s i) ∩ {z | 0 < z.re}) := fun i =>
    isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hf : ∀ i, ∀ z ∈ ball (t i * Complex.I) (s i) ∩ {z | 0 < z.re},
      ContDiffAt ℝ ∞ (φ ∘ U i) z := fun i z hz => contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_of_mem_maximalAtlas hφ ((hU i).mem_source z ⟨hz.1, show 0 ≤
        z.re from le_of_lt hz.2⟩)).comp _
      ((hU i).contMDiffOn.contMDiffAt ((ho i).mem_nhds hz)))
  refine ⟨A, fun i q => (-s i) • (D i q 1 + A i q (D i q Complex.I)), by norm_num, by norm_num,
    isOpen_ball, convex_ball _ _, isBounded_ball, hA, ?_,
    fun i q hq v => hsq _ _ (hmem i q hq).2.1 _ (ht ▸ mem_univ _) v, ?_,
    fun i => φ.continuousOn.comp ((hU i).continuousOn.comp (hχs i).continuous.continuousOn
      fun p hp => (hχ i p hp).1) fun p hp => (hU i).mem_source _ (hχ i p hp).1,
    fun i p hp => hb i _ (hχ i p hp).1,
    fun i p hp => ((hf i _ (hχ1 i p hp)).comp p (hχs i).contDiffAt).contDiffWithinAt, ?_, ?_⟩
  · exact (HasUniformDerivBounds.of_const (c := fun i => -s i) (C := 1 / 2) fun i => by
      rw [norm_neg, Real.norm_of_nonneg (hU i).pos.le]
      exact (hU i).le).bilinear ((hD.clm_comp (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)) hS).add
        (hA.clm_apply (hD.clm_comp (ContinuousLinearMap.apply ℝ ℂ Complex.I) hS) hS) hS)
          (ContinuousLinearMap.lsmul ℝ ℝ) hS
  · obtain ⟨O, -, hKO, c', -, hc'⟩ := exists_isOpen_injective_bound Complex.imCLM hsm.continuousOn
      hKc hKs fun q hq v => eq_zero_of_im_eq_zero (hsq _ _ hq.2.1 _ (ht ▸ mem_univ _))
    exact ⟨c', fun i q hq v => hc' _ ⟨hKO (hmem i q hq), hKs (hmem i q hq)⟩ v⟩
  · intro i p hp
    set z := χ i p
    obtain ⟨hzb, hz0⟩ := hχ1 i p hp
    set W : ℂ → ℂ := fun y => y + ((c i - t i : ℝ) : ℂ) * Complex.I
    have hWz : W z = ψ i p := by
      simp only [W, z, χ, ψ]
      push_cast
      ring
    have hWd : HasFDerivAt W (ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).add_const _
    have hev : (fun y => T (W y) (U i y)) =ᶠ[𝓝 z] fun y => T y (U i y) := by
      filter_upwards [isOpen_ball.mem_nhds hzb] with y hy
      refine congrFun (hcT i y ?_) _
      have h := (Complex.abs_im_le_norm _).trans (mem_ball_iff_norm.1 hy).le
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at h
      linarith [(hU i).le]
    have heq := (hU i).equation z ⟨hzb, hz0⟩
    have hsrc := (hU i).mem_source z ⟨hzb, show 0 ≤ z.re from le_of_lt hz0⟩
    have h := (T.chart_equation_iff (u := U i) hφ J (ψ i p).re
      (((hU i).contMDiffOn.contMDiffAt ((ho i).mem_nhds ⟨hzb, hz0⟩)).mdifferentiableAt (by simp))
        hWd.differentiableAt hsrc 1 Complex.I).1 (by
          have e1 : surfaceDeriv (fun y => T (W y) (U i y)) z =
            surfaceDeriv (fun y => T y (U i y)) z := hev.mfderiv_eq
          have e2 : T (W z) (U i z) = T z (U i z) := hev.self_of_nhds
          have e3 : (ψ i p).re = z.re := by simp [ψ, z, χ]
          rw [e1, e2, e3]
          exact heq)
    have h1 : fderiv ℝ (φ ∘ U i) z Complex.I + D i (p, φ (U i z)) Complex.I =
        A i (p, φ (U i z)) (fderiv ℝ (φ ∘ U i) z 1 + D i (p, φ (U i z)) 1) := by
      have e : T.chartDeriv φ (U i) W z = fderiv ℝ (φ ∘ U i) z + D i (p, φ (U i z)) := by
        rw [chartDeriv, hWd.fderiv, hWz]
        rfl
      rw [e, hWz] at h
      exact h
    have h2 := congrArg (A i (p, φ (U i z))) h1
    rw [hsq _ _ (hψQ i p (openRect_subset_closedRect hp)).2 _ (ht ▸ mem_univ _), map_add] at h2
    have hd := ((hf i z ⟨hzb, hz0⟩).differentiableAt (by simp)).hasFDerivAt.comp p (hχd i p)
    have hdir : ∀ e, dirDeriv e (fun p => φ (U i (χ i p))) p =
        (s i : ℂ) * fderiv ℝ (φ ∘ U i) z (L e) := fun e => by
      refine (ContinuousLinearMap.ext_iff.1 hd.fderiv e).trans ?_
      rw [ContinuousLinearMap.comp_apply, smul_apply, map_smul,
        Complex.real_smul]
    show dirDeriv (1, 0) (fun p => φ (U i (χ i p))) p +
      A i (p, φ (U i z)) (dirDeriv (0, 1) (fun p => φ (U i (χ i p))) p) =
        (-s i) • (D i (p, φ (U i z)) 1 + A i (p, φ (U i z)) (D i (p, φ (U i z)) Complex.I))
    rw [hdir, hdir, show L (1, 0) = 1 by simp [hLp], show L (0, 1) = Complex.I by simp [hLp],
      ← Complex.real_smul, ← Complex.real_smul, map_smul]
    simp only [Complex.real_smul, Complex.ofReal_neg]
    linear_combination (s i : ℂ) * h2
  · intro i y hy
    have h0 : ((0 : ℝ), y) ∈ closedRect (1 / 2) (1 / 2) := ⟨⟨le_rfl, by norm_num⟩, hy⟩
    exact (hU i).edge _ (hχ i _ h0).1.1 ((hχ i _ h0).2.trans (mul_zero _))

/-- **Thin half discs.**  A twisted map that carries a half disc at the left edge to a thin strip
about the real line, in a chart onto the plane, is Lipschitz on a smaller half disc, with a constant
that depends only on the size of the half disc. -/
theorem exists_lipschitz_of_thin {φ : OpenPartialHomeomorph H.Surface ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) (ht : φ.target = univ)
    {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J) (M : ℝ) :
    ∃ η > 0, ∃ L : ℝ, ∀ (t s : ℝ) (U : ℂ → H.Surface), T.IsEdgeMap φ J t s U →
      (∀ z ∈ ball (t * Complex.I) s ∩ {z | 0 ≤ z.re}, |(φ (U z)).re| ≤ M ∧ |(φ (U z)).im| ≤ η) →
      ∀ z ∈ ball (t * Complex.I) (s / 4) ∩ {z | 0 < z.re},
        ∀ w ∈ ball (t * Complex.I) (s / 4) ∩ {z | 0 < z.re},
          ‖φ (U z) - φ (U w)‖ ≤ L / s * ‖z - w‖ := by
  let ι := {i : ℝ × ℝ × (ℂ → H.Surface) // T.IsEdgeMap φ J i.1 i.2.1 i.2.2 ∧
    ∀ z ∈ ball (i.1 * Complex.I) i.2.1 ∩ {z | 0 ≤ z.re}, φ (i.2.2 z) ∈ ball (0 : ℂ) (|M| + 2)}
  obtain ⟨A, B, hfam⟩ := exists_isEdgeFamily (T := T) hφ ht hJ (by positivity : 0 < |M| + 2)
    (fun i : ι => i.2.1) fun i : ι => i.2.2
  obtain ⟨η, hη, L, hL⟩ := hfam.exists_gradient_bound_of_small
  refine ⟨min η 1, lt_min hη one_pos, 2 * L, fun t s U hU hthin z hz w hw => ?_⟩
  have hb : ∀ z ∈ ball (t * Complex.I) s ∩ {z | 0 ≤ z.re}, φ (U z) ∈ ball (0 : ℂ) (|M| + 2) :=
      fun z hz => by
    obtain ⟨h1, h2⟩ := hthin z hz
    refine mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_)
    linarith [le_abs_self M, min_le_right η 1]
  set i : ι := ⟨(t, s, U), hU, hb⟩
  have hgrad := hL i 0 (1 / 2) (by norm_num) (by norm_num) le_rfl (by norm_num) fun p hp => by
    rw [zero_sub, zero_add] at hp
    exact (hthin _ (mem_halfDisc_of_mem_closedRect hU.pos hp).1).2.trans (min_le_left _ _)
  -- the points in the square
  set c : ℂ → ℝ × ℝ := fun z => Complex.equivRealProdCLM (s⁻¹ • (z - t * Complex.I))
  have hc : ∀ z, t * Complex.I + s • Complex.equivRealProdCLM.symm (c z) = z := fun z => by
    rw [ContinuousLinearEquiv.symm_apply_apply, smul_smul, mul_inv_cancel₀ hU.pos.ne', one_smul,
      add_sub_cancel]
  set O : Set (ℝ × ℝ) := Ioo 0 (1 / 2 / 2) ×ˢ Ioo (0 - 1 / 2 / 2) (0 + 1 / 2 / 2)
  have hcO : ∀ z ∈ ball (t * Complex.I) (s / 4) ∩ {z | 0 < z.re}, c z ∈ O := fun z hz => by
    have hs := hU.pos
    have h := mem_ball_iff_norm.1 hz.1
    have h1 := (Complex.abs_re_le_norm _).trans_lt h
    have h2 := (Complex.abs_im_le_norm _).trans_lt h
    have h0 : 0 < z.re := hz.2
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, sub_zero,
      add_zero] at h1 h2
    have e : c z = (s⁻¹ * z.re, s⁻¹ * (z.im - t)) := by simp [c]
    rw [e]
    refine ⟨⟨by positivity, ?_⟩, ?_, ?_⟩
    · rw [inv_mul_lt_iff₀ hs]
      linarith [le_abs_self z.re]
    · rw [lt_inv_mul_iff₀ hs]
      linarith [neg_abs_le (z.im - t)]
    · rw [inv_mul_lt_iff₀ hs]
      linarith [le_abs_self (z.im - t)]
  have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun p => φ (U (t * Complex.I + s • Complex.equivRealProdCLM.symm p))) (s := O)
    (fun p hp => ((hfam.contDiffOn i).contDiffAt (isOpen_openRect.mem_nhds
      ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩)
        ).differentiableAt (by simp)) hgrad ((convex_Ioo _ _).prod (convex_Ioo _ _)) (hcO w hw)
            (hcO z hz)
  rw [hc, hc] at hlip
  have hL0 : 0 ≤ L := by linarith [(norm_nonneg _).trans (hgrad _ (hcO z hz))]
  have hcc : ‖c z - c w‖ ≤ s⁻¹ * ‖z - w‖ := by
    rw [← map_sub, ← smul_sub, sub_sub_sub_cancel_right]
    refine (Complex.equivRealProd_apply_le _).trans_eq ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hU.pos.le]
  refine hlip.trans ((mul_le_mul_of_nonneg_left hcc (by positivity)).trans_eq ?_)
  field_simp

end Twist

/-- Over the left edge a twisted curve goes to the β-circles. -/
theorem IsCurveData.mem_betaSet {H : TwistedDiagram Z} {J : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}
    (h : IsCurveData H J x y ρs Pm Pp E u v) {q : X} (hq : q ∉ Pm ∪ Pp) (h0 : (v q).re = 0) :
    u q ∈ H.betaSet := by
  have := h.source.2
  have hE : q ∉ E := fun hE => by
    obtain ⟨τ, lab, -, -, hlab⟩ := h.chords
    have h1 := congrArg Complex.re (hlab ⟨q, hE⟩).1
    rw [h0] at h1
    simp at h1
  refine ((h.boundary q ⟨(h.isStripMap.mem_boundary_iff_re hq).2 ?_,
    fun h' => h'.elim hq hE⟩).resolve_left ?_).2 <;> rw [h0]
  · exact fun h => lt_irrefl _ h.1
  · exact fun h => zero_ne_one h.1

/-- On a chart over a half disc at the left edge a twisted curve is a twisted map. -/
theorem IsCurveData.isEdgeMap {H : TwistedDiagram Z} {V : Set H.Surface} {J : H.StructureFamily}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}
    (h : IsCurveData H J x y ρs Pm Pp E u v) (c : StripCover.StripChart v) {t s : ℝ} (hs0 : 0 < s)
    (hs : s ≤ 1 / 2) (hcr : c.region = ball (t * Complex.I) s) (hcv : EqOn c.toFun v c.source)
    (hcP : ∀ q ∈ c.source, q ∉ Pm ∪ Pp) {φ : OpenPartialHomeomorph H.Surface ℂ}
    (hsrc : ∀ q ∈ c.source, u q ∈ φ.source)
    (hedge : ∀ a ∈ φ.source, a ∈ H.betaSet → (φ a).im = 0) :
    H.twist.IsEdgeMap φ J t s (u ∘ c.invFun) := by
  have := h.source.2
  have htar : ∀ z ∈ ball (t * Complex.I) s ∩ {z | 0 ≤ z.re}, z ∈ c.target := fun z hz => by
    rw [c.target_eq, hcr]
    exact ⟨hz.1, hz.2, (StripCover.re_lt_one_of_mem_ball (by linarith) hz.1).le⟩
  have hcs : ∀ z ∈ c.target, c.invFun z ∈ c.source := fun z hz => c.map_target hz
  have hv : ∀ z ∈ c.target, v (c.invFun z) = z := fun z hz =>
    (hcv (hcs z hz)).symm.trans (c.right_inv hz)
  have hcurve := (h.isInsideCurve hJ).isSurfaceCurveOn_stripChart c
  have hin : ∀ z ∈ ball (t * Complex.I) s ∩ {z | 0 < z.re},
      z ∈ c.region ∩ StripCover.openStrip := fun z hz => by
    rw [hcr]
    exact ⟨hz.1, hz.2, StripCover.re_lt_one_of_mem_ball (by linarith) hz.1⟩
  have heq : EqOn (fun z => H.twist z (u (c.invFun z))) (H.moving Pm Pp u v ∘ c.invFun)
      (c.region ∩ StripCover.openStrip) := fun z hz => by
    have hz' : z ∈ c.target := c.target_eq ▸ ⟨hz.1, StripCover.openStrip_subset_closedStrip hz.2⟩
    rw [Function.comp_apply, TwistedDiagram.moving_of_notMem (hcP _ (hcs z hz')), hv z hz']
  refine ⟨hs0, hs, h.continuous.1.comp_continuousOn (c.continuousOn_invFun.mono htar),
    fun z hz => ?_, fun z hz => hsrc _ (hcs z (htar z hz)), fun z hz h0 => ?_, fun z hz => ?_⟩
  · have hm := ((hcurve.smooth z (hin z hz)).contMDiffAt (hcurve.isOpen.mem_nhds (hin z hz))
      ).congr_of_eventuallyEq (heq.eventuallyEq_of_mem (hcurve.isOpen.mem_nhds (hin z hz)))
    refine ((H.twist.contMDiff_inv (z, H.twist z (u (c.invFun z)))).comp z
      (contMDiffAt_id.prodMk hm)).contMDiffWithinAt.congr (fun w _ => ?_) ?_ <;>
    exact (H.twist.inv_toFun _ _).symm
  · have hz' := htar z ⟨hz, h0.ge⟩
    exact hedge _ (hsrc _ (hcs z hz')) (h.mem_betaSet (hcP _ (hcs z hz')) (by rw [hv z hz', h0]))
  · have h1 := hcurve.equation z (hin z hz)
    rw [← (heq.eventuallyEq_of_mem (hcurve.isOpen.mem_nhds (hin z hz))).mfderiv_eq,
      ← heq (hin z hz), Function.comp_apply, hv z (htar z ⟨hz.1, show 0 ≤ z.re from le_of_lt hz.2⟩)]
      at h1
    exact h1

namespace BirthDisc

variable (D : BirthDisc H)

/-- One circle passes through the disc. -/
theorem exists_range_beta : ∃ j, ∀ a ∈ D.chart.source, a ∈ H.betaSet → a ∈ range (H.beta j) := by
  have ht : ∀ z, z ∈ D.chart.target := fun z => D.target_eq ▸ mem_univ z
  have hcl : ∀ j, IsClosed (range (H.beta j)) := fun j =>
    (isCompact_range (H.circle_spec.1 j).1.isEmbedding.continuous).isClosed
  set γ : ℝ → H.Surface := fun x => D.chart.symm (x + D.profile x * Complex.I)
  have hγ : Continuous γ := (continuousOn_univ.1 (D.target_eq ▸ D.chart.continuousOn_symm)).comp
    (Complex.continuous_ofReal.add ((Complex.continuous_ofReal.comp
      D.contDiff_profile.continuous).mul continuous_const))
  have hγβ : ∀ x, γ x ∈ H.betaSet := fun x => by
    rw [D.mem_betaSet_iff _ (D.chart.map_target (ht _)), D.chart.right_inv (ht _)]
    simp
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hγβ 0)
  have hsub : range γ ⊆ range (H.beta j) := by
    have hno : ∀ a ∈ range (H.beta j), a ∉ ⋃ j' : {j' // j' ≠ j}, range (H.beta j') := fun a ha h =>
        by
      obtain ⟨j', hj'⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (H.circle_spec.2.2.1 j'.2) hj' ha
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range hγ)
      (range (H.beta j)) (⋃ j' : {j' // j' ≠ j}, range (H.beta j')) (hcl j)
      (isClosed_iUnion_of_finite fun j' => hcl j') ?_
      (eq_empty_of_forall_notMem fun a ha => hno a ha.2.1 ha.2.2)).resolve_right
        fun h => hno _ hj (h (mem_range_self 0))
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hγβ x)
    by_cases hij : i = j
    · exact .inl (hij ▸ hi)
    · exact .inr (mem_iUnion.2 ⟨⟨i, hij⟩, hi⟩)
  refine ⟨j, fun a ha hb => hsub ⟨(D.chart a).re, ?_⟩⟩
  have h := (D.mem_betaSet_iff a ha).1 hb
  show D.chart.symm _ = a
  rw [← h, Complex.re_add_im, D.chart.left_inv ha]

/-- The chart in which the β-circles are the real line. -/
theorem exists_straightened : ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface,
    φ.source = D.chart.source ∧ φ.target = univ ∧
      ∀ a, φ a = D.chart a - D.profile (D.chart a).re * Complex.I := by
  set f : ℂ → ℂ := fun z => D.profile z.re * Complex.I
  have hf : ContDiff ℝ ∞ f := (Complex.ofRealCLM.contDiff.comp
    (D.contDiff_profile.comp Complex.reCLM.contDiff)).mul contDiff_const
  have hre : ∀ z, (f z).re = 0 := fun z => by simp [f]
  let e : ℂ ≃ₜ ℂ :=
    { toFun z := z - f z
      invFun z := z + f z
      left_inv z := by simp [f]
      right_inv z := by simp [f]
      continuous_toFun := continuous_id.sub hf.continuous
      continuous_invFun := continuous_id.add hf.continuous }
  refine ⟨D.chart.trans e.toOpenPartialHomeomorph,
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, ?_, ?_, fun a => rfl⟩
  · exact (contDiff_id.sub hf).contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas D.chart_mem).mono fun _ hq => hq.1)
  · exact (contMDiffOn_symm_of_mem_maximalAtlas D.chart_mem).comp
      (contDiff_id.add hf).contMDiff.contMDiffOn fun _ hz => hz.2
  · simp
  · simp [D.target_eq]

/-- **Thin half discs of a birth.**  If a twisted curve carries a piece over a half disc at the
left edge to a thin neighbourhood of the β-circle in the disc of the birth, it is Lipschitz there,
as a function of the point of the strip. -/
theorem exists_lipschitz_of_thin {V : Set H.Surface} {J : D.twisted.StructureFamily}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ∃ η > 0, ∃ L : ℝ, ∀ (x y : D.twisted.Generator)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type) (_ : TopologicalSpace X)
      (_ : ChartedSpace (EuclideanHalfSpace 2) X) (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ),
      IsCurveData D.twisted J x y ρs Pm Pp E u v → ∀ t s : ℝ, 0 < s → s ≤ 1 / 2 →
      ∀ p₀ ∈ (𝓡∂ 2).interior X ∩ v ⁻¹' ball (t * Complex.I) s,
        let C := connectedComponentIn ((𝓡∂ 2).interior X ∩ v ⁻¹' ball (t * Complex.I) s) p₀
        (∀ q ∈ C, u q ∈ D.chart.source ∧ |(D.chart (u q)).re| ≤ D.size + 1 ∧
          |(D.chart (u q)).im - D.profile (D.chart (u q)).re| ≤ η) →
        ∀ p ∈ C, ∀ q ∈ C, v p ∈ ball (t * Complex.I) (s / 8) → v q ∈ ball (t * Complex.I) (s / 8) →
          ‖D.chart (u p) - D.chart (u q)‖ ≤ L / s * ‖v p - v q‖ := by
  obtain ⟨φ, hφ, hφs, hφt, hφa⟩ := D.exists_straightened
  obtain ⟨η, hη, L, hL⟩ := Twist.exists_lipschitz_of_thin (T := D.twist) hφ hφt hJ.1 (D.size + 1)
  obtain ⟨j, hj⟩ := D.exists_range_beta
  set g : ℂ → ℂ := fun z => z + D.profile z.re * Complex.I
  have hg : ContDiff ℝ 1 g := contDiff_id.add ((Complex.ofRealCLM.contDiff.comp
    ((D.contDiff_profile.of_le (by simp)).comp Complex.reCLM.contDiff)).mul contDiff_const)
  have hgφ : ∀ a, g (φ a) = D.chart a := fun a => by simp [g, hφa]
  have hφβ : ∀ a ∈ φ.source, a ∈ H.betaSet → (φ a).im = 0 := fun a ha hb => by
    rw [hφa, Complex.sub_im, (D.mem_betaSet_iff a (hφs ▸ ha)).1 hb]
    simp
  set Q := Icc (-(D.size + 1)) (D.size + 1) ×ℂ Icc (-η) η
  have hQ : IsCompact Q := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨K, hK⟩ := hg.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hQ
  refine ⟨η, hη, K * L, ?_⟩
  intro x y ρs X _ _ Pm Pp E u v h t s hs0 hs p₀ hp₀ C hthin p hp q hq hvp hvq
  have := h.source.1
  have := h.source.2
  have htar : ∀ z, z ∈ φ.target := fun z => hφt ▸ mem_univ z
  -- the closure of the piece is as thin
  have hcl : ∀ r ∈ closure C, u r ∈ φ.source ∧ φ (u r) ∈ Q := by
    have hQc : IsClosed (φ.symm '' Q) :=
      (hQ.image_of_continuousOn (φ.continuousOn_symm.mono fun z _ => htar z)).isClosed
    have hsub : closure C ⊆ u ⁻¹' (φ.symm '' Q) := by
      refine closure_minimal (fun r hr => ?_) (hQc.preimage h.continuous.1)
      obtain ⟨h1, h2, h3⟩ := hthin r hr
      refine ⟨φ (u r), ⟨?_, ?_⟩, φ.left_inv (hφs ▸ h1)⟩ <;> rw [hφa]
      · simpa using abs_le.1 h2
      · simpa using abs_le.1 h3
    intro r hr
    obtain ⟨z, hz, hzr⟩ := hsub hr
    rw [← hzr, φ.right_inv (htar z)]
    exact ⟨φ.map_target (htar z), hz⟩
  obtain ⟨c, hcr, hcv, hCc, hcC⟩ := h.isStripMap.exists_chart_of_subsingleton_edge
    (by linarith : s ≤ 1) hp₀ fun y' r hr r' hr' => by
      have hβ : ∀ r ∈ {q | q ∈ closure C ∧ q ∉ Pm ∪ Pp ∧ v q = y' * Complex.I},
          u r ∈ range (H.beta j) := fun r hr =>
        hj _ (hφs ▸ (hcl r hr.1).1) (h.mem_betaSet hr.2.1 (by rw [hr.2.2]; simp))
      exact ((h.monotone y').1 j).unique ⟨hr.2.1, hr.2.2, hβ r hr⟩ ⟨hr'.2.1, hr'.2.2, hβ r' hr'⟩
  have hE := h.isEdgeMap hJ c hs0 hs hcr hcv (fun r hr => (hcC r hr).1)
    (fun r hr => (hcl r (hcC r hr).2).1) hφβ
  have hinv : ∀ r ∈ C, c.invFun (v r) = r := fun r hr => by
    rw [← hcv (hCc hr)]
    exact c.left_inv (hCc hr)
  have hpos : ∀ r ∈ C, 0 < (v r).re := fun r hr =>
    (h.isStripMap.re_mem_Ioo fun hb => (𝓡∂ 2).disjoint_interior_boundary.le_bot
      ⟨(connectedComponentIn_subset _ _ hr).1, hb⟩).1
  have hlip : ‖φ (u (c.invFun (v p))) - φ (u (c.invFun (v q)))‖ ≤ L / s * ‖v p - v q‖ :=
    hL t s _ hE (fun z hz => by
      have hzc : z ∈ c.target := by
        rw [c.target_eq, hcr]
        exact ⟨hz.1, hz.2, (StripCover.re_lt_one_of_mem_ball (by linarith) hz.1).le⟩
      have h1 := (hcl _ (hcC _ (c.map_target hzc)).2).2
      exact ⟨abs_le.2 h1.1, abs_le.2 h1.2⟩)
    (v p) ⟨ball_subset_ball (by linarith) hvp, hpos p hp⟩
    (v q) ⟨ball_subset_ball (by linarith) hvq, hpos q hq⟩
  rw [hinv p hp, hinv q hq] at hlip
  have h2 := hK.norm_sub_le (hcl p (subset_closure hp)).2 (hcl q (subset_closure hq)).2
  rw [hgφ, hgφ] at h2
  refine h2.trans ((mul_le_mul_of_nonneg_left hlip K.coe_nonneg).trans_eq ?_)
  ring

end BirthDisc

end BorderedFloer.Isotopy
