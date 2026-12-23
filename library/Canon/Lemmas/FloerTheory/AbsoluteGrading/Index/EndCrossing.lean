/-
The crossing pairing of a path that ends on a circle with that circle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.ArrivalSide
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.PlanarCrossing
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.CycleCrossing
import Canon.Lemmas.FloerAnalysis.Stab.CrossFunction

/-!
# The crossing at an end on a circle

A path that ends at a point of a circle, and meets the circle nowhere else, crosses exactly one of
the two pushes of the circle along a field transverse to it there, the one to the side from which
the path arrives.  So its averaged pairing with the full turn of the circle is minus a half of the
sign of this side.

## Main results

* `FloerTheory.AbsoluteGrading.rectIncrement_eq_of_signs`: the turns of a function with the signs of
  a linear one on the edges of a rectangle.
* `FloerTheory.AbsoluteGrading.pairing_single_circle`: the pairing.
-/

noncomputable section

open Set Filter Complex FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Increment HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FloerTheory.AbsoluteGrading

/-- **The signs of a linear function** on the edges of a rectangle give its turns. -/
theorem rectIncrement_eq_of_signs {F : ℝ × ℝ → ℂ} {a b c d σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hab : a < b) (hcd : c < d) (hF : ContinuousOn F (Icc a b ×ˢ Icc c d))
    (ha : ∀ t ∈ Icc c d, σ * (F (a, t)).im < 0) (hb : ∀ t ∈ Icc c d, 0 < σ * (F (b, t)).im)
    (hc : ∀ x ∈ Icc a b, (F (x, c)).re < 0) (hd : ∀ x ∈ Icc a b, 0 < (F (x, d)).re) :
    rectIncrement F a b c d = -(σ : ℂ) * (2 * π * I) := by
  set m := (a + b) / 2
  set e := (c + d) / 2
  let G : ℝ × ℝ → ℂ := fun z => ((z.2 - e : ℝ) : ℂ) + ((σ * (z.1 - m) : ℝ) : ℂ) * I
  have hG : Continuous G := by fun_prop
  have hGim : ∀ z, σ * (G z).im = σ * σ * (z.1 - m) := fun z => by simp [G]; ring
  have hGre : ∀ z, (G z).re = z.2 - e := fun z => by simp [G]
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- the linear function has the same turns
  have hpath : rectIncrement F a b c d = rectIncrement G a b c d := by
    have h := rectIncrement_eq_of_homotopy (a := a) (b := b) (c := c) (d := d)
      (H := fun z => ((1 - z.1 : ℝ) : ℂ) * F z.2 + (z.1 : ℂ) * G z.2) ?_ ?_
    · simpa using h
    · refine ContinuousOn.add ?_ (by fun_prop)
      refine ((by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => ((1 - z.1 : ℝ) : ℂ)).continuousOn.mul
        (hF.comp continuous_snd.continuousOn fun z hz => ?_))
      rw [uIcc_of_le hab.le, uIcc_of_le hcd.le] at hz
      exact hz.2
    · rintro r ⟨hr₀, hr₁⟩ ⟨x, t⟩ hp h0
      simp only [rectEdges, uIcc_of_le hab.le, uIcc_of_le hcd.le, mem_union, mem_prod,
        mem_insert_iff, mem_singleton_iff] at hp
      have hi := congrArg (fun w : ℂ => σ * w.im) h0
      have hre := congrArg Complex.re h0
      simp only [add_im, Complex.im_ofReal_mul, mul_add, zero_im, mul_zero] at hi
      simp only [add_re, Complex.re_ofReal_mul, zero_re, hGre] at hre
      rw [show σ * (r * (G (x, t)).im) = r * (σ * (G (x, t)).im) by ring, hGim, hσσ, one_mul,
        show σ * ((1 - r) * (F (x, t)).im) = (1 - r) * (σ * (F (x, t)).im) by ring] at hi
      have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr₁
      have hmix : r = 0 ∨ 0 < r := hr₀.eq_or_lt.imp Eq.symm id
      rcases hp with ⟨hx, ht | ht⟩ | ⟨hx | hx, ht⟩
      · have h1 : (F (x, t)).re < 0 := ht ▸ hc x hx
        have h2 : t - e < 0 := by simp only [e]; linarith
        rcases hmix with rfl | hr <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos hr' h1.le]
      · have h1 : 0 < (F (x, t)).re := ht ▸ hd x hx
        have h2 : 0 < t - e := by simp only [e]; linarith
        rcases hmix with rfl | hr <;> nlinarith [mul_nonneg hr' h1.le]
      · have h1 : σ * (F (x, t)).im < 0 := hx ▸ ha t ht
        have h2 : x - m < 0 := by simp only [m]; linarith
        rcases hmix with rfl | hr <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos hr' h1.le]
      · have h1 : 0 < σ * (F (x, t)).im := hx ▸ hb t ht
        have h2 : 0 < x - m := by simp only [m]; linarith
        rcases hmix with rfl | hr <;> nlinarith [mul_nonneg hr' h1.le]
  -- its turns
  let P : ℝ × ℝ → ℂ := fun z => ofPair z - ⟨e, m⟩
  have hGP : G = fun z => P (z.2, if σ = 1 then z.1 else 2 * m - z.1) := funext fun z => by
    rcases hσ with rfl | rfl <;>
      · refine Complex.ext ?_ ?_ <;> simp [G, P, ofPair] <;> norm_num <;> ring
  have hP := boundaryIncrement_sub (a := c) (b := d) (c := a) (d := b) (p := ⟨e, m⟩)
    ⟨by simp only [e]; linarith, by simp only [e]; linarith⟩
    ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  rw [← rectIncrement_eq_boundaryIncrement hcd.le hab.le] at hP
  have swap : ∀ (Q : ℝ × ℝ → ℂ) (a b c d : ℝ),
      rectIncrement (fun z => Q (z.2, z.1)) a b c d = -rectIncrement Q c d a b :=
    fun Q a b c d => by
    simp only [rectIncrement]
    ring
  rw [hpath, hGP]
  rcases hσ with rfl | rfl
  · simp only [if_true]
    rw [swap P, hP]
    simp
  · simp only [show (-1 : ℝ) ≠ 1 by norm_num, if_false]
    rw [swap (fun z => P (z.1, 2 * m - z.2))]
    have hne : ∀ z ∈ rectEdges c d a b, P z ≠ 0 := fun z hz h0 => by
      simp only [rectEdges, uIcc_of_le hcd.le, uIcc_of_le hab.le, mem_union, mem_prod,
        mem_insert_iff, mem_singleton_iff] at hz
      have h1 := congrArg Complex.re h0
      have h2 := congrArg Complex.im h0
      simp [P, ofPair] at h1 h2
      rcases hz with ⟨-, hz | hz⟩ | ⟨hz | hz, -⟩ <;> simp only [e, m] at h1 h2 <;> linarith
    have hPc : Continuous P := by simp only [P, ofPair]; fun_prop
    have hrev : rectIncrement P c d b a = -rectIncrement P c d a b := by
      have := rectIncrement_split_snd (F := P) (a := c) (b := d) (c := b) (d := b) (e := a)
        (p := a) (q := b) (fun x hx => ⟨(hPc.comp (by fun_prop)).continuousOn, fun t ht =>
          hne (x, t) (Or.inr ⟨hx, by rwa [uIcc_of_le hab.le]⟩)⟩)
        ⟨hab.le, le_rfl⟩ ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
      rw [show rectIncrement P c d b b = 0 by simp [rectIncrement, increment_self]] at this
      linear_combination this
    have hrefl := rectIncrement_comp (F := P) (a := c) (b := d) (c := a) (d := b) (α := id)
      (β := fun t => 2 * m - t) (p := c) (q := d) (r := a) (s := b)
      continuousOn_id (fun x hx => by rwa [uIcc_of_le hcd.le] at hx) (by fun_prop)
      (fun t ht => by
        rw [uIcc_of_le hab.le] at ht
        constructor <;> simp only [m] <;> linarith [ht.1, ht.2])
      hPc.continuousOn (fun t ht x hx => hne (x, t) (Or.inl ⟨by rwa [uIcc_of_le hcd.le], by
        simp only [mem_insert_iff, mem_singleton_iff]
        rcases ht with rfl | rfl
        · right; simp only [m]; ring
        · left; simp only [m]; ring⟩))
      fun x hx t ht => hne (x, t) (Or.inr ⟨hx, by rwa [uIcc_of_le hab.le]⟩)
    simp only [id, show 2 * m - a = b by simp [m]; ring, show 2 * m - b = a by simp [m]; ring,
      hrev] at hrefl
    rw [hrefl, hP]
    simp

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {g : Fin d → Circle → S} {Φ : ℝ → S → S} {V : S → ℂ} {W : Set S} {s : ℝ}

omit [Nonempty S] in
/-- **In a drawing about a point of the circle** in which the circle lies on the real axis, small
pushes move the circle to the side of the field. -/
theorem eventually_im_push (hg : IsCurveFamily g) (hΦ : IsPush Φ V) {k : Fin d} {b : ℝ}
    {O : Set S} {ψ : S → ℂ} (hO : IsOpen O) (hb : g k (Circle.exp b) ∈ O)
    (hψ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ O) (hop : IsOrientationPreservingOn ψ O)
    (haxis : ∀ᶠ θ in 𝓝 b, (ψ (g k (Circle.exp θ))).im = 0)
    (hpos : 0 < deriv (fun θ => (ψ (g k (Circle.exp θ))).re) b)
    (hV : (conj (velocity (g k) (Circle.exp b)) * V (g k (Circle.exp b))).im ≠ 0) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ᶠ z : ℝ × ℝ in 𝓝 (0, b),
      z.1 ≠ 0 → 0 < κ * z.1 * (ψ (Φ z.1 (g k (Circle.exp z.2)))).im := by
  set p := g k (Circle.exp b)
  set χ := chartAt ℂ p
  have hpχ : p ∈ χ.source := mem_chart_source ℂ p
  have hχ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  have hψp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ p := hψ.contMDiffAt (hO.mem_nhds hb)
  set h : ℂ → ℂ := ψ ∘ χ.symm
  have hh : ContDiffAt ℝ 1 h (χ p) := by
    obtain ⟨-, e⟩ := contMDiffAt_iff.1 hψp
    simpa [h, χ, Function.comp_def, contDiffWithinAt_univ, chartAt_self_eq] using e
  set L := fderiv ℝ h (χ p)
  have hdet : 0 < L.det := by
    have e := det_fderiv_chart_pos hψp (fun x hx => hx ▸ hop p hb) hχ
      (IsManifold.chart_mem_maximalAtlas (ψ p)) hpχ (mem_chart_source ℂ (ψ p))
    simpa [L, h, χ, chartAt_self_eq] using e
  set v := velocity (g k) (Circle.exp b)
  have hA : ContinuousAt (fun θ => g k (Circle.exp θ)) b :=
    ((hg.continuous k).comp Circle.exp.continuous).continuousAt
  have hd : HasDerivAt (fun θ => ψ (g k (Circle.exp θ))) (L v) b := by
    have e1 : HasFDerivAt h L (χ p) := (hh.differentiableAt one_ne_zero).hasFDerivAt
    refine (e1.comp_hasDerivAt b (hasDerivAt_velocity (hg.contMDiff k) b)).congr_of_eventuallyEq ?_
    filter_upwards [hA.eventually_mem (χ.open_source.mem_nhds hpχ)] with θ hθ
    simp [h, χ, (chartAt ℂ p).left_inv hθ, p]
  have hvim : (L v).im = 0 := by
    have e := (imCLM.hasFDerivAt.comp_hasDerivAt b hd)
    exact e.unique ((hasDerivAt_const b (0 : ℝ)).congr_of_eventuallyEq haxis)
  have hvre : 0 < (L v).re := by
    have e : deriv (fun θ => (ψ (g k (Circle.exp θ))).re) b = (L v).re :=
      (reCLM.hasFDerivAt.comp_hasDerivAt b hd).deriv
    rwa [← e]
  set κ := (L (V p)).im
  have hκ : κ ≠ 0 := fun e => by
    have := im_conj_map_mul_map L v (V p)
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, hvim,
      show (L (V p)).im = 0 from e] at this
    simp only [mul_zero, neg_zero, zero_mul, add_zero] at this
    exact hV ((mul_eq_zero.1 this.symm).resolve_left hdet.ne')
  refine ⟨κ, hκ, ?_⟩
  obtain ⟨U, H, hU, h0U, hUs, hHc, hHe, hH0⟩ := hΦ.exists_quotient χ hχ
  set B := ‖V p‖ + 1
  have hB : 0 < B := by positivity
  set η := |κ| / (2 * B + 2 * ‖L‖ + 2)
  have hη : 0 < η := div_pos (abs_pos.2 hκ) (by positivity)
  have hz : Continuous fun z : ℝ × ℝ => (z.1, g k (Circle.exp z.2)) :=
    continuous_fst.prodMk ((hg.continuous k).comp (Circle.exp.continuous.comp continuous_snd))
  have hz₀ : Tendsto (fun z : ℝ × ℝ => (z.1, g k (Circle.exp z.2))) (𝓝 (0, b)) (𝓝 (0, p)) :=
    hz.tendsto _
  have hU0 : U ∈ 𝓝 ((0 : ℝ), p) := hU.mem_nhds (h0U p hpχ)
  have evH : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, b), ‖H (z.1, g k (Circle.exp z.2)) - V p‖ < min η 1 := by
    have hc : ContinuousAt H (0, p) := hHc.continuousAt hU0
    have e : H (0, p) = V p := (hH0 p hpχ).trans (component_chartAt V p)
    have := (hc.tendsto.comp hz₀)
    rw [e] at this
    filter_upwards [this.eventually (Metric.ball_mem_nhds _ (lt_min hη one_pos))] with z hz
    exact mem_ball_iff_norm.1 hz
  have hpair : Tendsto (fun z : ℝ × ℝ => (χ (Φ z.1 (g k (Circle.exp z.2))),
      χ (g k (Circle.exp z.2)))) (𝓝 (0, b)) (𝓝 (χ p, χ p)) := by
    have h1 : Tendsto (fun z : ℝ × ℝ => Φ z.1 (g k (Circle.exp z.2))) (𝓝 (0, b)) (𝓝 p) := by
      simpa [hΦ.apply_zero, Function.comp_def] using (hΦ.continuous.tendsto (0, p)).comp hz₀
    exact (((χ.continuousAt hpχ).tendsto.comp h1).prodMk_nhds
      ((χ.continuousAt hpχ).tendsto.comp ((continuous_snd.tendsto _).comp hz₀)))
  have evL := hpair.eventually ((hh.hasStrictFDerivAt one_ne_zero).isLittleO.def hη)
  have evaxis := (continuous_snd.tendsto ((0 : ℝ), b)).eventually haxis
  filter_upwards [evH, evL, evaxis, hz₀.eventually hU0] with z hH hL hax hzU hz0
  set q := g k (Circle.exp z.2)
  obtain ⟨hq, hq'⟩ := hUs (z.1, q) hzU
  rw [show h (χ (Φ z.1 q)) = ψ (Φ z.1 q) by simp [h, χ, (chartAt ℂ p).left_inv hq'],
    show h (χ q) = ψ q by simp [h, χ, (chartAt ℂ p).left_inv hq],
    hHe (z.1, q) hzU, map_smul, norm_smul] at hL
  set T := H (z.1, q)
  set R := ψ (Φ z.1 q) - ψ q - z.1 • L T
  have hTB : ‖T‖ ≤ B := by
    have := norm_sub_norm_le T (V p)
    have := hH.le.trans (min_le_right _ _)
    simp only [B]; linarith
  have e1 : |R.im| ≤ η * B * |z.1| := by
    refine (Complex.abs_im_le_norm R).trans (hL.trans ?_)
    rw [Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hTB (mul_nonneg hη.le (abs_nonneg z.1))]
  have e2 : |(L T).im - κ| ≤ ‖L‖ * η := by
    rw [show (L T).im - κ = (L (T - V p)).im by rw [map_sub, sub_im]]
    exact (Complex.abs_im_le_norm _).trans ((L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hH.le.trans (min_le_left _ _)) (norm_nonneg L)))
  have e3 : (ψ (Φ z.1 q)).im = z.1 * (L T).im + R.im := by
    simp [R, hax]
  have hbd : η * (B + ‖L‖) < |κ| := by
    have : η * (2 * B + 2 * ‖L‖ + 2) = |κ| := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_nonneg hη.le (norm_nonneg L), mul_pos hη hB]
  have hu : 0 < |z.1| := abs_pos.2 hz0
  have e4 : |κ * z.1 * (ψ (Φ z.1 q)).im - (κ * z.1) ^ 2| ≤ |κ| * z.1 ^ 2 * (η * (B + ‖L‖)) := by
    rw [show κ * z.1 * (ψ (Φ z.1 q)).im - (κ * z.1) ^ 2 =
      κ * z.1 * (z.1 * ((L T).im - κ) + R.im) by rw [e3]; ring, abs_mul, abs_mul]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
    rw [abs_mul, ← sq_abs z.1]
    nlinarith [mul_le_mul_of_nonneg_left e2 (mul_nonneg (mul_nonneg (abs_nonneg κ) hu.le) hu.le),
      mul_le_mul_of_nonneg_left e1 (mul_nonneg (abs_nonneg κ) hu.le)]
  have e5 : |κ| * z.1 ^ 2 * (η * (B + ‖L‖)) < (κ * z.1) ^ 2 := by
    rw [mul_pow, ← sq_abs κ]
    have : 0 < |κ| * z.1 ^ 2 := mul_pos (abs_pos.2 hκ) (by positivity)
    nlinarith [mul_lt_mul_of_pos_left hbd this]
  linarith [(abs_le.1 e4).1]

/-- The path held at its ends outside the unit interval. -/
private def held (γ : ℝ → S) : ℝ → S := fun x => γ (max 0 (min 1 x))

/-- **The crossing at an end**: a path that ends on a circle at a point where the field is
transverse, and is off the circle before, pairs with the full turn of the circle to minus a half
of the sign of the side from which it arrives. -/
theorem pairing_single_circle (hg : IsCurveFamily g) (hΦ : IsPush Φ V) (hs : s ≠ 0) {k : Fin d}
    {b : ℝ} {γ : ℝ → S} (hγ : IsPushablePath Φ s W γ) (hW : PushApart Φ W (range (g k)) s)
    (hb : g k (Circle.exp b) ∈ W) (hend : γ 1 = g k (Circle.exp b))
    (hoff : ∀ t < 1, γ t ∉ range (g k)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (harr : ArrivesSide σ γ (g k) b)
    (hV : (conj (velocity (g k) (Circle.exp b)) * V (g k (Circle.exp b))).im ≠ 0) :
    (pairing Φ s (Finsupp.single γ 1) (Finsupp.single (arc (g k) b (b + 2 * π)) 1) : ℝ) =
      -σ / 2 := by
  obtain ⟨O, ψ, hO, hbO, hinj, hψ, hop, haxis, hpos, hside⟩ := harr
  obtain ⟨κ, hκ, hev⟩ := eventually_im_push hg hΦ hO hbO hψ hop haxis hpos hV
  set A := arc (g k) b (b + 2 * π)
  set c : ℝ → S := g k ∘ Circle.exp
  set p := g k (Circle.exp b)
  have hcc : Continuous c := (hg.continuous k).comp Circle.exp.continuous
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hA : IsPushablePath Φ s W A := isPushablePath_arc (hg.continuous k) hW hb (by
    rwa [Circle.exp_add, Circle.exp_two_pi, mul_one])
  -- the piece of the circle about the end
  set w : ℝ → ℝ := fun θ => (ψ (c θ)).re
  replace hpos : 0 < deriv w b := hpos
  obtain ⟨U₀, hU₀, T₀, hT₀, hUT⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨τ, hτ0, hτπ, hτnear, hτlt⟩ : ∃ τ > 0, τ < π ∧
      (∀ t ∈ Icc (b - τ) (b + τ), c t ∈ O ∧ t ∈ T₀ ∧ (ψ (c t)).im = 0) ∧
        w (b - τ) < w b ∧ w b < w (b + τ) := by
    have hd : HasDerivAt w (deriv w b) b :=
      (differentiableAt_of_deriv_ne_zero hpos.ne').hasDerivAt
    have e1 : ∀ᶠ θ in 𝓝 b, θ ≠ b → 0 < (θ - b) * (w θ - w b) := by
      filter_upwards [hd.isLittleO.def (half_pos hpos)] with θ hθ hne
      simp only [Real.norm_eq_abs, smul_eq_mul] at hθ
      have hm : 0 < (θ - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
      have := (abs_le.1 (show |(θ - b) * (w θ - w b - (θ - b) * deriv w b)| ≤
        deriv w b / 2 * (θ - b) ^ 2 by
          rw [abs_mul, ← sq_abs (θ - b)]
          nlinarith [mul_le_mul_of_nonneg_left hθ (abs_nonneg (θ - b))])).1
      nlinarith [mul_pos hpos hm]
    have e2 : ∀ᶠ θ in 𝓝 b, c θ ∈ O ∧ θ ∈ T₀ ∧ (ψ (c θ)).im = 0 :=
      (hcc.continuousAt.eventually_mem (hO.mem_nhds hbO)).and (Filter.Eventually.and hT₀ haxis)
    obtain ⟨τ, hτ, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
    have hpos' : (0 : ℝ) < min (τ / 2) 1 := lt_min (half_pos hτ) one_pos
    have hmem : ∀ t ∈ Icc (b - min (τ / 2) 1) (b + min (τ / 2) 1), dist t b < τ := fun t ht => by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_left (τ / 2) (1 : ℝ)]
    refine ⟨min (τ / 2) 1, hpos', (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi]),
      fun t ht => (hball (hmem t ht)).2, ?_, ?_⟩
    · have := (hball (hmem (b - min (τ / 2) 1) ⟨le_rfl, by linarith⟩)).1 (by linarith)
      nlinarith
    · have := (hball (hmem (b + min (τ / 2) 1) ⟨by linarith, le_rfl⟩)).1 (by linarith)
      nlinarith
  -- the piece of the path
  set δ := held γ
  have hδc : Continuous δ := hγ.continuous.comp (by fun_prop)
  have hδI : ∀ x, δ x ∈ γ '' Icc 0 1 := fun x =>
    ⟨_, ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩
  have hδeq : ∀ x ∈ Icc (0 : ℝ) 1, δ x = γ x := fun x hx => by
    simp [δ, held, hx.1, hx.2]
  have hδ1 : δ 1 = p := (hδeq 1 ⟨zero_le_one, le_rfl⟩).trans hend
  have hδoff : ∀ x < 1, δ x ∉ range (g k) := fun x hx =>
    hoff _ (max_lt zero_lt_one ((min_le_right _ _).trans_lt hx))
  obtain ⟨η, hη0, hη1, hηnear⟩ : ∃ η > 0, η < 1 ∧ ∀ x ∈ Icc (1 - η) 1, δ x ∈ O ∧
      w (b - τ) < (ψ (δ x)).re ∧ (ψ (δ x)).re < w (b + τ) ∧
      (x < 1 → 0 < σ * (ψ (δ x)).im) := by
    have hc : ContinuousAt (fun x => ψ (δ x)) 1 :=
      (hψ.continuousOn.continuousAt (hO.mem_nhds hbO)).comp_of_eq hδc.continuousAt hδ1
    have hre : ContinuousAt (fun x => (ψ (δ x)).re) 1 := Complex.continuous_re.continuousAt.comp hc
    have h3 : ∀ᶠ x in 𝓝[≤] (1 : ℝ), x < 1 → 0 < σ * (ψ (δ x)).im := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [eventually_nhdsWithin_iff.1 hside, eventually_gt_nhds (zero_lt_one (α := ℝ))]
        with x hx hx0 hle hlt
      rw [hδeq x ⟨hx0.le, hle⟩]
      exact hx hlt
    have e1 : δ 1 ∈ O := hδ1.symm ▸ hbO
    have e2 : (ψ (δ 1)).re = w b := by rw [hδ1]; rfl
    have h := ((((hδc.continuousAt.eventually_mem (hO.mem_nhds e1)).and
      (hre.eventually_const_lt (e2 ▸ hτlt.1))).and
      (hre.eventually_lt_const (e2 ▸ hτlt.2))).filter_mono nhdsWithin_le_nhds).and h3
    obtain ⟨l, hl, hsub⟩ := (mem_nhdsLE_iff_exists_Icc_subset).1 h
    refine ⟨min (1 - l) (1 / 2), lt_min (sub_pos.2 hl) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun x hx => ?_⟩
    have := hsub ⟨by linarith [hx.1, min_le_left (1 - l) (1 / 2 : ℝ)], hx.2⟩
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  set N := Icc (b - τ) (b + τ)
  set F := Icc (b + τ) (b + 2 * π - τ)
  have hfar : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ F, δ x ≠ c t := fun x hx t ht e => by
    rcases hx.2.lt_or_eq with h | rfl
    · exact hδoff x h (e ▸ mem_range_self _)
    · rw [hδ1] at e
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hg.injective k e)
      have hlo : (-1 : ℝ) < n := by nlinarith [ht.2, Real.pi_pos]
      have hhi : (n : ℝ) < 0 := by nlinarith [ht.1, Real.pi_pos]
      have h1 : (-1 : ℤ) < n := by exact_mod_cast hlo
      have h2 : n < 0 := by exact_mod_cast hhi
      omega
  -- small times
  have hpush : Continuous fun z : ℝ × ℝ => Φ z.1 (c z.2) :=
    hΦ.continuous.comp (continuous_fst.prodMk (hcc.comp continuous_snd))
  have apart : ∀ (X T : Set ℝ), IsCompact X → IsCompact T → (∀ x ∈ X, ∀ t ∈ T, δ x ≠ c t) →
      ∀ᶠ u in 𝓝 (0 : ℝ), ∀ z ∈ X ×ˢ T, δ z.1 ≠ Φ u (c z.2) := fun X T hX hT hne => by
    refine (hX.prod hT).eventually_forall_of_forall_eventually fun z hz => ?_
    exact (isOpen_ne_fun (hδc.comp (continuous_fst.comp continuous_snd))
      (hpush.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).mem_nhds
      (by simpa [hΦ.apply_zero] using hne _ hz.1 _ hz.2)
  have ev₁ : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ z ∈ Icc 0 (1 - η) ×ˢ (univ : Set Circle),
      δ z.1 ≠ Φ u (g k z.2) := by
    refine (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually fun z hz => ?_
    exact (isOpen_ne_fun (hδc.comp (continuous_fst.comp continuous_snd))
      (hΦ.continuous.comp (continuous_fst.prodMk ((hg.continuous k).comp
        (continuous_snd.comp continuous_snd))))).mem_nhds
      (by
        have hne : δ z.1 ≠ g k z.2 := fun e =>
          hδoff z.1 (by linarith [hz.1.2]) ⟨z.2, e.symm⟩
        simpa [hΦ.apply_zero] using hne)
  have ev₂ := apart (Icc 0 1) F isCompact_Icc isCompact_Icc hfar
  have ev₃ : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ t ∈ N, Φ u (c t) ∈ O := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    exact (hO.preimage hpush).mem_nhds (by simpa [hΦ.apply_zero] using (hτnear t ht).1)
  have hψat : ∀ t ∈ N, ContinuousAt (fun z : ℝ × ℝ => ψ (Φ z.1 (c z.2))) (0, t) := fun t ht =>
    (hψ.continuousOn.continuousAt (hO.mem_nhds (hτnear t ht).1)).comp_of_eq hpush.continuousAt
      (hΦ.apply_zero _)
  have hN0 : ∀ t ∈ N, (ψ (c t)).im = 0 := fun t ht => (hτnear t ht).2.2
  have hlev : 0 < σ * (ψ (δ (1 - η))).im :=
    (hηnear _ ⟨le_rfl, by linarith⟩).2.2.2 (by linarith)
  have ev₄ : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ t ∈ N,
      σ * (ψ (Φ u (c t))).im < σ * (ψ (δ (1 - η))).im := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    refine (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp
      (hψat t ht))).eventually_lt_const ?_
    simpa [hΦ.apply_zero, hN0 t ht] using hlev
  have hre : ∀ t ∈ N, ContinuousAt (fun u : ℝ => (ψ (Φ u (c t))).re) 0 := fun t ht =>
    Complex.continuous_re.continuousAt.comp
      ((hψat t ht).comp_of_eq (f := fun u : ℝ => (u, t)) (by fun_prop) rfl)
  have hNl : b - τ ∈ N := ⟨le_rfl, by linarith⟩
  have hNr : b + τ ∈ N := ⟨by linarith, le_rfl⟩
  have ev₅ : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ Icc (1 - η) 1,
      (ψ (Φ u (c (b - τ)))).re < (ψ (δ x)).re ∧ (ψ (δ x)).re < (ψ (Φ u (c (b + τ)))).re := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
    have hcx : ContinuousAt (fun z : ℝ × ℝ => (ψ (δ z.2)).re) (0, x) :=
      Complex.continuous_re.continuousAt.comp (((hψ.continuousOn.continuousAt
        (hO.mem_nhds (hηnear x hx).1)).comp hδc.continuousAt).comp_of_eq continuousAt_snd rfl)
    have h1 : ContinuousAt (fun z : ℝ × ℝ => (ψ (Φ z.1 (c (b - τ)))).re) (0, x) :=
      (hre _ hNl).comp_of_eq continuousAt_fst rfl
    have h2 : ContinuousAt (fun z : ℝ × ℝ => (ψ (Φ z.1 (c (b + τ)))).re) (0, x) :=
      (hre _ hNr).comp_of_eq continuousAt_fst rfl
    exact ((hcx.sub h1).eventually_const_lt (u := 0)
      (by simpa [hΦ.apply_zero, w] using sub_pos.2 (hηnear x hx).2.1)).mono
        (fun z hz => sub_pos.1 hz) |>.and (((h2.sub hcx).eventually_const_lt (u := 0)
      (by simpa [hΦ.apply_zero, w] using sub_pos.2 (hηnear x hx).2.2.1)).mono
        fun z hz => sub_pos.1 hz)
  have ev₆ : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ t ∈ N, u ≠ 0 → 0 < κ * u * (ψ (Φ u (c t))).im := by
    filter_upwards [hU₀] with u hu t ht
    exact hUT (Set.mk_mem_prod hu (hτnear t ht).2.1)
  have one : ∀ u, u ≠ 0 → |u| ≤ |s| →
      (∀ z ∈ Icc 0 (1 - η) ×ˢ (univ : Set Circle), δ z.1 ≠ Φ u (g k z.2)) →
      (∀ z ∈ Icc 0 1 ×ˢ F, δ z.1 ≠ Φ u (c z.2)) → (∀ t ∈ N, Φ u (c t) ∈ O) →
      (∀ t ∈ N, σ * (ψ (Φ u (c t))).im < σ * (ψ (δ (1 - η))).im) →
      (∀ x ∈ Icc (1 - η) 1, (ψ (Φ u (c (b - τ)))).re < (ψ (δ x)).re ∧
        (ψ (δ x)).re < (ψ (Φ u (c (b + τ)))).re) →
      (∀ t ∈ N, u ≠ 0 → 0 < κ * u * (ψ (Φ u (c t))).im) →
      (crossCount (Φ u) γ A : ℂ) * (2 * π * I) =
        if 0 < σ * κ * u then -(σ : ℂ) * (2 * π * I) else 0 := by
    intro u hu hus h₁ h₂ h₃ h₄ h₅ h₆
    have hγu := hγ.mono hus
    have hAu := hA.mono hus
    set D : ℝ → S := Φ u ∘ c
    have hD : Continuous D := (continuous_push hΦ u).comp hcc
    have hc2 : ∀ t, c (t + 2 * π) = c t := fun t => by
      simp [c, Circle.exp_add, Circle.exp_two_pi]
    have hDp : D (b + 2 * π) = D b := congrArg (Φ u) (hc2 b)
    have hx0 : ∀ x, δ x ≠ D b := fun x =>
      hγu.apart.symm.ne hΦ.apply_zero hu le_rfl (mem_range_self _) hb
    have hW' : ∀ {q}, q ∈ W → ∀ t, q ≠ D t := fun hq t =>
      hW.ne hΦ.apply_zero hu hus hq (mem_range_self _)
    have h0 : ∀ t, δ 0 ≠ D t := fun t => by
      rw [hδeq 0 ⟨le_rfl, zero_le_one⟩]; exact hW' hγ.start_mem t
    have h1 : ∀ t, δ 1 ≠ D t := fun t => by rw [hδ1]; exact hW' hb t
    have hm : ∀ t, δ (1 - η) ≠ D t := fun t =>
      h₁ (1 - η, Circle.exp t) ⟨⟨by linarith, le_rfl⟩, mem_univ _⟩
    have hF : ∀ t ∈ F, ∀ x, δ x ≠ D t := fun t ht x => by
      have := h₂ (max 0 (min 1 x), t)
        ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ht⟩
      simpa [δ, held, D] using this
    have hFl : b + τ ∈ F := ⟨le_rfl, by linarith⟩
    have hFr : b + 2 * π - τ ∈ F := ⟨by linarith, le_rfl⟩
    have hFr' : ∀ x, δ x ≠ D (b - τ) := fun x => by
      have := hF _ hFr x
      rwa [show b + 2 * π - τ = b - τ + 2 * π by ring,
        show D (b - τ + 2 * π) = D (b - τ) from congrArg (Φ u) (hc2 _)] at this
    have hends : EndsApart γ (Φ u ∘ A) 0 1 0 1 := endsApart_push hΦ hu hγu hAu
    rw [crossCount_mul (continuous_push hΦ u) hγ.continuous hA.continuous hends,
      ← pairIncrement_congr hδc hγ.continuous ((continuous_push hΦ u).comp hA.continuous)
        ((continuous_push hΦ u).comp hA.continuous)
        (fun x hx => hδeq x (by rwa [uIcc_of_le zero_le_one] at hx)) (eqOn_refl _ _) hends]
    have hcomp := pairIncrement_comp (γ := δ) (δ := D) (a := 0) (b := 1) (c := 0) (d' := 1)
      (α := id) (β := fun t => b + t * (b + 2 * π - b)) hδc hD continuous_id (by fun_prop)
      (fun x => by
        simp only [zero_mul, add_zero, one_mul, add_sub_cancel]
        exact ⟨hx0 x, hDp ▸ hx0 x⟩)
      fun t => ⟨h0 t, h1 t⟩
    simp only [Function.comp_id, id, zero_mul, add_zero, one_mul, add_sub_cancel] at hcomp
    rw [show (Φ u ∘ A) = D ∘ fun t => b + t * (b + 2 * π - b) from rfl, hcomp,
      ← pairIncrement_split_fst (m := 1 - η) hδc hD (fun x => ⟨hx0 x, hDp ▸ hx0 x⟩)
        (by rintro x (rfl | rfl | rfl) <;> assumption),
      pairIncrement_eq_zero hδc hD (a := 0) (b := 1 - η) (fun z hz => h₁ (z.1, Circle.exp z.2)
        ⟨by simpa [uIcc_of_le (by linarith : (0 : ℝ) ≤ 1 - η)] using hz.1, mem_univ _⟩), zero_add,
      ← pairIncrement_split_snd (m := b + τ) hδc hD (fun t => ⟨hm t, h1 t⟩) (by
        rintro t (rfl | rfl | rfl) x
        exacts [hx0 x, hF _ hFl x, hDp ▸ hx0 x]),
      ← pairIncrement_split_snd (c := b + τ) (d' := b + 2 * π) (m := b + 2 * π - τ) hδc hD
        (fun t => ⟨hm t, h1 t⟩) (by
        rintro t (rfl | rfl | rfl) x
        exacts [hF _ hFl x, hF _ hFr x, hDp ▸ hx0 x]),
      pairIncrement_eq_zero hδc hD (c := b + τ) (d := b + 2 * π - τ) (fun z hz => hF _
        (by simpa [F, uIcc_of_le (by linarith : b + τ ≤ b + 2 * π - τ)] using hz.2) _), zero_add]
    have hshift := pairIncrement_comp (γ := δ) (δ := D) (a := 1 - η) (b := 1) (c := b - τ)
      (d' := b) (α := id) (β := fun t => t + 2 * π) hδc hD continuous_id (by fun_prop)
      (fun x => ⟨by
        rw [show b - τ + 2 * π = b + 2 * π - τ by ring]; exact hF _ hFr x, hDp ▸ hx0 x⟩)
      fun t => ⟨hm t, h1 t⟩
    simp only [Function.comp_id, id] at hshift
    rw [show (D ∘ fun t => t + 2 * π) = D from funext fun t => congrArg (Φ u) (hc2 t),
      show b - τ + 2 * π = b + 2 * π - τ by ring] at hshift
    rw [← hshift, add_comm, pairIncrement_split_snd (c := b - τ) (d' := b + τ) hδc hD
      (fun t => ⟨hm t, h1 t⟩) (by
        rintro t (rfl | rfl | rfl) x
        exacts [hFr' x, hx0 x, hF _ hFl x])]
    -- read in the drawing
    have hη' : 1 - η ≤ 1 := by linarith
    have hτ' : b - τ ≤ b + τ := by linarith
    set δ' : ℝ → S := fun x => δ (max (1 - η) (min 1 x))
    set D' : ℝ → S := fun t => D (max (b - τ) (min (b + τ) t))
    have cδ' : Continuous δ' := hδc.comp (by fun_prop)
    have cD' : Continuous D' := hD.comp (by fun_prop)
    have eδ : EqOn δ δ' (uIcc (1 - η) 1) := fun x hx => by
      rw [uIcc_of_le hη'] at hx
      simp [δ', hx.1, hx.2]
    have eD : EqOn D D' (uIcc (b - τ) (b + τ)) := fun t ht => by
      rw [uIcc_of_le hτ'] at ht
      simp [D', ht.1, ht.2]
    have hap : EndsApart δ' D' (1 - η) 1 (b - τ) (b + τ) := by
      rintro ⟨x, t⟩ hxt
      have hk := rectEdges_subset hxt
      rw [← eδ hk.1, ← eD hk.2]
      rcases hxt with ⟨-, rfl | rfl⟩ | ⟨rfl | rfl, -⟩
      exacts [hFr' x, hF _ hFl x, hm t, h1 t]
    rw [pairIncrement_congr hδc cδ' hD cD' eδ eD hap,
      pairIncrement_drawn hO hψ hop hinj cδ' cD'
        (fun x => (hηnear _ ⟨le_max_left _ _, max_le hη' (min_le_left _ _)⟩).1)
        (fun t => h₃ _ ⟨le_max_left _ _, max_le hτ' (min_le_left _ _)⟩) hap,
      rectIncrement_congr (G := fun z => ψ (D z.2) - ψ (δ z.1)) fun z hz => by
        simp [← eδ (rectEdges_subset hz).1, ← eD (rectEdges_subset hz).2]]
    have hcont : ContinuousOn (fun z : ℝ × ℝ => ψ (D z.2) - ψ (δ z.1)) (Icc (1 - η) 1 ×ˢ N) :=
      (hψ.continuousOn.comp (hD.comp continuous_snd).continuousOn fun z hz => h₃ _ hz.2).sub
        (hψ.continuousOn.comp (hδc.comp continuous_fst).continuousOn fun z hz =>
          (hηnear _ hz.1).1)
    have hp0 : (ψ (δ 1)).im = 0 := by rw [hδ1]; exact hN0 b ⟨by linarith, by linarith⟩
    have hpos' : ∀ x ∈ Icc (1 - η) 1, 0 ≤ σ * (ψ (δ x)).im := fun x hx => by
      rcases hx.2.lt_or_eq with h | rfl
      · exact ((hηnear x hx).2.2.2 h).le
      · rw [hp0, mul_zero]
    have hsign : ∀ t ∈ N, 0 < σ * κ * u * (σ * (ψ (D t)).im) := fun t ht => by
      rw [show σ * κ * u * (σ * (ψ (D t)).im) = σ * σ * (κ * u * (ψ (Φ u (c t))).im) by
        simp only [D, Function.comp_apply]; ring, hσσ, one_mul]
      exact h₆ t ht hu
    split_ifs with hcase
    · refine rectIncrement_eq_of_signs hσ (by linarith) (by linarith) hcont (fun t ht => ?_)
        (fun t ht => ?_) (fun x hx => ?_) fun x hx => ?_
      · simpa [mul_sub, D] using h₄ t ht
      · simp only [sub_im, hp0, sub_zero]
        exact (pos_iff_pos_of_mul_pos (hsign t ht)).1 hcase
      · simpa [D] using (h₅ x hx).1
      · simpa [D] using (h₅ x hx).2
    · refine rectIncrement_eq_zero ?_ fun z hz => ?_
      · rwa [uIcc_of_le hη', uIcc_of_le hτ']
      · rw [uIcc_of_le hη', uIcc_of_le hτ'] at hz
        intro h0
        have h0' := congrArg (fun w : ℂ => σ * w.im) h0
        simp only [sub_im, mul_sub, zero_im, mul_zero] at h0'
        nlinarith [hsign z.2 hz.2, hpos' z.1 hz.1, not_lt.1 hcase]
  have hsu : ∀ᶠ u in 𝓝 (0 : ℝ), |u| ≤ |s| :=
    (continuous_abs.tendsto' 0 0 abs_zero).eventually (Iic_mem_nhds (abs_pos.2 hs))
  have ev := hsu.and (ev₁.and (ev₂.and (ev₃.and (ev₄.and (ev₅.and ev₆)))))
  have hneg : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  obtain ⟨u, ⟨⟨hus, a₁, a₂, a₃, a₄, a₅, a₆⟩, hus', b₁, b₂, b₃, b₄, b₅, b₆⟩, hu⟩ :=
    (((ev.and (hneg.eventually ev)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      eventually_mem_nhdsWithin).exists
  replace hu : 0 < u := hu
  have e₁ := one u hu.ne' hus a₁ a₂ a₃ a₄ a₅ a₆
  have e₂ := one (-u) (neg_ne_zero.2 hu.ne') hus' b₁ b₂ b₃ b₄ b₅ b₆
  have hσκ : σ * κ ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hκ
  have esum : (crossCount (Φ u) γ A : ℂ) + crossCount (Φ (-u)) γ A = -(σ : ℂ) := by
    refine mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_
    rw [add_mul, e₁, e₂]
    rcases lt_or_gt_of_ne hσκ with h | h
    · rw [if_neg (by nlinarith), if_pos (by nlinarith), zero_add]
    · rw [if_pos (by nlinarith), if_neg (by nlinarith), add_zero]
  rw [← pairing_time_eq hΦ hs hu.ne' hus (isPushable_single hγ 1) (isPushable_single hA 1),
    pairing_single_single, pairWeight]
  have := congrArg Complex.re esum
  simp only [add_re, intCast_re, neg_re, ofReal_re] at this
  push_cast
  linarith

end FloerTheory.AbsoluteGrading

end
