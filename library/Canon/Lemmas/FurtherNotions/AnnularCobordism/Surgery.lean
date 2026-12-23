/-
Surgery on dotted surfaces along tubes of revolution.
-/
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Dots
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Evaluation
import Canon.Lemmas.FurtherNotions.AnnularCobordism.MovingZeroSet

/-!
# Surgery on dotted surfaces

The relation of the neck is about one shape of the caps.  Here it is proved for every tube of
revolution in a window and all caps of revolution that agree with the tube far out.

## Main results

* `FurtherNotions.AnnularCobordism.cls_eq_add_of_surgery`
-/

open Set TopologicalSpace Function Manifold
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

variable {M : Opens ℂ} {C D : Curve M} {k : Type*} [CommRing k]

/-- Surfaces of revolution whose squared radii have the same signs and agree far out are
isotopic. -/
theorem exists_isSupportedFamily_of_sign {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {b c : ℝ} (hfg : ∀ s, c ≤ |s| → f s = g s) (hneg : ∀ s, |s| < b → f s < 0 ∧ g s < 0)
    (hpos : ∀ s, b < |s| → 0 < f s ∧ 0 < g s)
    (hd : ∀ s, |s| = b → 0 < deriv f s * deriv g s) :
    ∃ Θ, IsSupportedFamily {q : ℂ × ℝ | |q.2| < c + 1} Θ ∧
      ∀ q, ‖(Θ 1 q).1‖ ^ 2 = g (Θ 1 q).2 ↔ ‖q.1‖ ^ 2 = f q.2 := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -c) (b := c)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  obtain ⟨B', hB'⟩ := (isCompact_Icc (a := -c) (b := c)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  let F : ℝ → ℝ → ℝ := fun t s => (1 - t) * f s + t * g s
  have hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2 :=
    ((contDiff_const.sub contDiff_fst).mul (hf.comp contDiff_snd)).add
      (contDiff_fst.mul (hg.comp contDiff_snd))
  have hFt : ∀ t s, HasDerivAt (F t) ((1 - t) * deriv f s + t * deriv g s) s := fun t s =>
    ((hf.differentiable (by simp) _).hasDerivAt.const_mul _).add
      ((hg.differentiable (by simp) _).hasDerivAt.const_mul _)
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => ‖p.2.1‖ ^ 2 - F p.1 p.2.2 :=
    ((contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd)).sub
      (hF.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  have hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 - F t q.2 = 0 →
      q ∈ Metric.closedBall (0 : ℂ) (1 + |B| + |B'|) ×ˢ Icc (-c) c ∨
        ∀ s, ‖q.1‖ ^ 2 - F s q.2 = 0 := fun t ht q hq => by
    have hq : ‖q.1‖ ^ 2 = (1 - t) * f q.2 + t * g q.2 := sub_eq_zero.1 hq
    rcases le_or_gt |q.2| c with hc | hc
    · refine Or.inl ⟨mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' ?_ (by positivity)).2,
        abs_le.1 hc⟩
      have h1 := (le_abs_self _).trans ((hB q.2 (abs_le.1 hc)).trans (le_abs_self B))
      have h2 := (le_abs_self _).trans ((hB' q.2 (abs_le.1 hc)).trans (le_abs_self B'))
      nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht.2),
        mul_le_mul_of_nonneg_left h2 ht.1, abs_nonneg B, abs_nonneg B',
        mul_nonneg ht.1 (abs_nonneg B), mul_nonneg (sub_nonneg.2 ht.2) (abs_nonneg B')]
    · refine Or.inr fun s => ?_
      rw [hfg _ hc.le] at hq
      simp only [F, hfg _ hc.le, hq]
      ring
  have hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Metric.closedBall (0 : ℂ) (1 + |B| + |B'|) ×ˢ Icc (-c) c,
      ‖q.1‖ ^ 2 - F t q.2 = 0 → fderiv ℝ (fun q : ℂ × ℝ => ‖q.1‖ ^ 2 - F t q.2) q ≠ 0 := by
    intro t ht q _ h0 h
    have hv : ∀ v, fderiv ℝ (fun q : ℂ × ℝ => ‖q.1‖ ^ 2 - F t q.2) q v =
        2 * inner ℝ q.1 v.1 - v.2 * ((1 - t) * deriv f q.2 + t * deriv g q.2) := fun v => by
      have h2 : HasFDerivAt (fun q : ℂ × ℝ => ‖q.1‖ ^ 2 - F t q.2) _ q :=
        (hasFDerivAt_fst (p := q)).norm_sq.sub ((hFt t q.2).hasFDerivAt.comp q hasFDerivAt_snd)
      rw [h2.fderiv]
      simp
      ring
    have conv : ∀ x y : ℝ, 0 < x * y → (1 - t) * x + t * y ≠ 0 := fun x y hxy h => by
      have hx : 0 < x ^ 2 := by
        have : x ≠ 0 := fun h0 => by simp [h0] at hxy
        positivity
      have h1 : (1 - t) * x ^ 2 + t * (x * y) = 0 := by linear_combination x * h
      rcases ht.1.eq_or_lt with rfl | h2
      · linarith
      · nlinarith [mul_pos h2 hxy, mul_nonneg (sub_nonneg.2 ht.2) hx.le]
    by_cases hz : q.1 = 0
    · rw [hz, norm_zero, zero_pow two_ne_zero, zero_sub, neg_eq_zero] at h0
      have h1 := hv (0, 1)
      rw [h] at h1
      rcases lt_trichotomy |q.2| b with h2 | h2 | h2
      · exact conv _ _ (mul_pos_of_neg_of_neg (hneg _ h2).1 (hneg _ h2).2) h0
      · exact conv _ _ (hd _ h2) (by
          simp only [hz, inner_zero_left, zero_apply] at h1
          linarith)
      · exact conv _ _ (mul_pos (hpos _ h2).1 (hpos _ h2).2) h0
    · have h1 := hv (q.1, 0)
      rw [h] at h1
      simp at h1
      exact hz h1
  have hO : IsOpen {q : ℂ × ℝ | |q.2| < c + 1} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨Θ, hΘ, h⟩ := exists_isSupportedFamily_of_regular
    (G := fun t q => ‖q.1‖ ^ 2 - F t q.2) hG hO ((isCompact_closedBall _ _).prod isCompact_Icc)
    (fun q hq => (abs_le.2 hq.2).trans_lt (lt_add_one c)) hfix hreg
  exact ⟨Θ, hΘ, fun q => by simpa [F, sub_eq_zero] using h q⟩

/-- The caps of a cut tube are path connected. -/
theorem joinedIn_caps {g : ℝ → ℝ} (hg : Continuous g) {b : ℝ} (hb : 0 < b)
    (hneg : ∀ s, |s| < b → g s < 0) (hpos : ∀ s, b < |s| → 0 < g s) {x y : ℂ × ℝ}
    (hxy : 0 < x.2 * y.2) (hx : ‖x.1‖ ^ 2 = g x.2) (hy : ‖y.1‖ ^ 2 = g y.2) :
    JoinedIn {q : ℂ × ℝ | ‖q.1‖ ^ 2 = g q.2} x y := by
  wlog h : 0 < x.2 generalizing g x y
  · have hn : Continuous fun q : ℂ × ℝ => (q.1, -q.2) := by fun_prop
    have h1 : 0 < -x.2 := neg_pos.2 ((not_lt.1 h).lt_of_ne fun h0 => by simp [h0] at hxy)
    have h2 := this (g := fun s => g (-s)) (x := (x.1, -x.2)) (y := (y.1, -y.2)) (by fun_prop)
      (fun s hs => hneg _ (by rwa [abs_neg])) (fun s hs => hpos _ (by rwa [abs_neg]))
      (by rwa [neg_mul_neg]) (by rwa [neg_neg]) (by rwa [neg_neg]) h1
    simpa using (h2.map_continuousOn hn.continuousOn).mono
      (image_subset_iff.2 fun q hq => hq : _ ⊆ {q : ℂ × ℝ | ‖q.1‖ ^ 2 = g q.2})
  have hy0 := (pos_iff_pos_of_mul_pos hxy).1 h
  have hle : ∀ {q : ℂ × ℝ}, 0 < q.2 → ‖q.1‖ ^ 2 = g q.2 → b ≤ q.2 := fun {q} hq hqg =>
    not_lt.1 fun h1 => absurd hqg ((hneg _ (by rwa [abs_of_pos hq])).trans_le (sq_nonneg _)).ne'
  have h0 : g b = 0 := by
    have h1 : Icc (-b) b ⊆ {s | g s ≤ 0} := by
      rw [← closure_Ioo (by linarith)]
      exact closure_minimal (fun s hs => (hneg s (abs_lt.2 hs)).le)
        (isClosed_le hg continuous_const)
    have h2 : Ici b ⊆ {s | 0 ≤ g s} := by
      rw [← closure_Ioi]
      exact closure_minimal (fun s hs => (hpos s (lt_abs.2 (.inl hs))).le)
        (isClosed_le continuous_const hg)
    exact (h1 ⟨by linarith, le_rfl⟩).antisymm (h2 self_mem_Ici)
  let R := revolutionHomeomorph (h := fun t => √(g t)) (t₀ := b) (by fun_prop) (by simp [h0])
    fun t ht => Real.sqrt_pos.2 (hpos t (lt_abs.2 (.inl ht)))
  have hc : PathConnectedSpace {q : ℂ × ℝ | b ≤ q.2 ∧ ‖q.1‖ = √(g q.2)} :=
    R.symm.surjective.pathConnectedSpace R.symm.continuous
  have hs : ∀ {q : ℂ × ℝ}, ‖q.1‖ ^ 2 = g q.2 → ‖q.1‖ = √(g q.2) := fun h => by
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  refine ((isPathConnected_iff_pathConnectedSpace.2 hc).joinedIn x ⟨hle h hx, hs hx⟩ y
    ⟨hle hy0 hy, hs hy⟩).mono fun q hq => ?_
  have h1 : 0 ≤ g q.2 := by
    rcases hq.1.eq_or_lt with h | h
    exacts [(h ▸ h0).ge, (hpos _ (lt_abs.2 (.inl h))).le]
  rw [mem_ofPred_eq, hq.2, Real.sq_sqrt h1]

/-- The caps of a cut tube are isotopic to a model. -/
theorem exists_isSupportedFamily_caps {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf0 : ∀ s, 0 < f s) {b c : ℝ} (hb : 0 < b) (hfg : ∀ s, c ≤ |s| → g s = f s)
    (hneg : ∀ s, |s| < b → g s < 0) (hpos : ∀ s, b < |s| → 0 < g s) (hd : 0 < deriv g b)
    (hd' : deriv g (-b) < 0) :
    ∃ d Θ, 2 * b ≤ d ∧ IsSupportedFamily {q : ℂ × ℝ | |q.2| < d} Θ ∧
      ∀ q, ‖(Θ 1 q).1‖ ^ 2 = g (Θ 1 q).2 ↔ ‖q.1‖ ^ 2 = f q.2 * capProfile ((4 * b)⁻¹ * q.2) := by
  let h : ℝ → ℝ := fun s => f s * capProfile ((4 * b)⁻¹ * s)
  have hh : ContDiff ℝ ∞ h := hf.mul (contDiff_capProfile.comp (contDiff_const.mul contDiff_id))
  have habs : ∀ s, |(4 * b)⁻¹ * s| = |s| / (4 * b) := fun s => by
    rw [abs_mul, abs_of_pos (by positivity), inv_mul_eq_div]
  have hhg : ∀ s, max c (2 * b) ≤ |s| → h s = g s := fun s hs => by
    have h1 : capProfile ((4 * b)⁻¹ * s) = 1 := capProfile_of_le_abs (by
      rw [habs, le_div_iff₀ (by positivity)]
      linarith [(le_max_right c (2 * b)).trans hs])
    rw [hfg s ((le_max_left _ _).trans hs)]
    show f s * _ = f s
    rw [h1, mul_one]
  have hhneg : ∀ s, |s| < b → h s < 0 := fun s hs => by
    have h1 : |(4 * b)⁻¹ * s| < 1 / 4 := by
      rw [habs, div_lt_iff₀ (by positivity)]
      linarith
    have h2 : ((4 * b)⁻¹ * s) ^ 2 < 1 / 16 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ((4 * b)⁻¹ * s)]
    refine mul_neg_of_pos_of_neg (hf0 s) ?_
    rw [capProfile_of_le (by linarith)]
    linarith
  have hhpos : ∀ s, b < |s| → 0 < h s := fun s hs => by
    have h1 : 1 / 4 < |(4 * b)⁻¹ * s| := by
      rw [habs, lt_div_iff₀ (by positivity)]
      linarith
    refine mul_pos (hf0 s) ?_
    rcases abs_choice ((4 * b)⁻¹ * s) with h2 | h2
    · exact capProfile_pos (h2 ▸ h1)
    · rw [← capProfile_neg]
      exact capProfile_pos (h2 ▸ h1)
  have hhd : ∀ s, |s| = b → deriv h s = f s * (2 * s / b ^ 2) := fun s hs => by
    have h1 : ((4 * b)⁻¹ * s) ^ 2 = 1 / 16 := by
      rw [mul_pow, ← sq_abs s, hs]
      field_simp
      norm_num
    have h2 : HasDerivAt capProfile (32 * ((4 * b)⁻¹ * s)) ((4 * b)⁻¹ * s) := by
      rw [← deriv_capProfile (by rw [h1]; norm_num)]
      exact (contDiff_capProfile.differentiable (by simp) _).hasDerivAt
    have h3 := (hf.differentiable (by simp) s).hasDerivAt.mul
      (h2.comp s ((hasDerivAt_id s).const_mul (4 * b)⁻¹))
    have h4 : capProfile ((4 * b)⁻¹ * s) = 0 := by
      rw [capProfile_of_le (by rw [h1]; norm_num), h1]
      norm_num
    refine h3.deriv.trans ?_
    simp only [comp_apply, h4, mul_zero, zero_add]
    field_simp
    ring
  obtain ⟨Θ, hΘ, hΘg⟩ := exists_isSupportedFamily_of_sign hh hg hhg
    (fun s hs => ⟨hhneg s hs, hneg s hs⟩) (fun s hs => ⟨hhpos s hs, hpos s hs⟩) fun s hs => by
      rw [hhd s hs]
      have h1 := hf0 s
      rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
      · positivity
      · have h2 : 0 < -deriv g (-b) := neg_pos.2 hd'
        have h3 : 0 < f (-b) * (2 * b / b ^ 2) * -deriv g (-b) := by positivity
        linear_combination h3
  exact ⟨_, Θ, by linarith [le_max_right c (2 * b)], hΘ, hΘg⟩

/-- **Surgery.**  In a window the surface `W` is a tube, and the surface `W'` consists of two caps.
Then `W` is the sum of the two surfaces `W'` with a dot on the component of one of the caps. -/
theorem cls_eq_add_of_surgery {W W' : DottedSurface C D} (hP : W.dots = ∅) (hP' : W'.dots = ∅)
    {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow (slab M) e) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hf0 : ∀ s, 0 < f s) {b c : ℝ} (hb : 0 < b)
    (hfg : ∀ s, c ≤ |s| → g s = f s) (hneg : ∀ s, |s| < b → g s < 0) (hpos : ∀ s, b < |s| → 0 < g s)
    (hd : 0 < deriv g b) (hd' : deriv g (-b) < 0)
    (hW : ∀ q, e q ∈ W.carrier ↔ ‖q.1‖ ^ 2 = f q.2)
    (hW' : ∀ q, e q ∈ W'.carrier ↔ ‖q.1‖ ^ 2 = g q.2)
    (hoff : W.carrier \ range e = W'.carrier \ range e) {p q x y : ℂ × ℝ}
    (hp : p ∈ W'.carrier ∩ univ ×ˢ Ioo 0 1) (hq : q ∈ W'.carrier ∩ univ ×ˢ Ioo 0 1)
    (hx : 0 < x.2) (hpx : JoinedIn W'.carrier p (e x)) (hy : y.2 < 0)
    (hqy : JoinedIn W'.carrier q (e y)) :
    cls k W = cls k (W'.addDot p hp) + cls k (W'.addDot q hq) := by
  -- in the coordinates `φ` the tube is the neck
  let φ : ℂ × ℝ → ℂ × ℝ := fun q => (√(f (4 * b * q.2)) • q.1, 4 * b * q.2)
  let ψ : ℂ × ℝ → ℂ × ℝ := fun q => ((√(f q.2))⁻¹ • q.1, (4 * b)⁻¹ * q.2)
  have hs : ∀ s, 0 < √(f s) := fun s => Real.sqrt_pos.2 (hf0 s)
  have hsf : ContDiff ℝ ∞ fun s => √(f s) := hf.sqrt fun s => (hf0 s).ne'
  have h4b : 4 * b ≠ 0 := by positivity
  have hφψ : RightInverse ψ φ := fun q => by
    refine Prod.ext ?_ (mul_inv_cancel_left₀ h4b _)
    show √(f (4 * b * ((4 * b)⁻¹ * q.2))) • (√(f q.2))⁻¹ • q.1 = q.1
    rw [mul_inv_cancel_left₀ h4b, smul_inv_smul₀ (hs _).ne']
  have he' : IsWindow (slab M) (e ∘ φ) := he.comp_of_inverse
    (((hsf.comp (contDiff_const.mul contDiff_snd)).smul contDiff_fst).prodMk
      (contDiff_const.mul contDiff_snd))
    ((((hsf.comp contDiff_snd).inv fun q => (hs _).ne').smul contDiff_fst).prodMk
      (contDiff_const.mul contDiff_snd))
    (fun q => Prod.ext (inv_smul_smul₀ (hs _).ne' _) (inv_mul_cancel_left₀ h4b _)) hφψ
  have hr : range (e ∘ φ) = range e := by
    rw [range_comp, hφψ.surjective.range_eq, image_univ]
  have hneck : W.LooksLike (e ∘ φ) neck ∅ := by
    refine ⟨Set.ext fun u => (hW (φ u)).trans ?_, by rw [hP, preimage_empty]⟩
    show ‖√(f (4 * b * u.2)) • u.1‖ ^ 2 = f (4 * b * u.2) ↔ ‖u.1‖ = 1
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (hs _).le, Real.sq_sqrt (hf0 _).le,
      mul_eq_left₀ (hf0 _).ne', pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  have hcaps : ∀ u, ψ u ∈ caps ↔ ‖u.1‖ ^ 2 = f u.2 * capProfile ((4 * b)⁻¹ * u.2) := fun u => by
    show ‖(√(f u.2))⁻¹ • u.1‖ ^ 2 = capProfile ((4 * b)⁻¹ * u.2) ↔ _
    rw [norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_of_nonneg (hs _).le,
      Real.sq_sqrt (hf0 _).le, inv_mul_eq_iff_eq_mul₀ (hf0 _).ne']
  -- an isotopy in the window moves the surfaces with a cut neck to `W'`
  obtain ⟨d, Θ, hd0, hΘ, hΘg⟩ := exists_isSupportedFamily_caps hf hg hf0 hb hfg hneg hpos hd hd'
  obtain ⟨R, hR, hRe⟩ := (hΘ.mono (subset_univ _)).exists_conj isOpen_univ he.contDiff.contDiffOn
    he.injective.injOn fun x _ => he.bijective_fderiv x
  rw [image_univ] at hR
  have key : ∀ (V : DottedSurface C D) (r : ℂ × ℝ), V.LooksLike (e ∘ φ) caps {r} →
      W.AgreeOff (e ∘ φ) V → d ≤ |(φ r).2| →
      ∃ hr : e (φ r) ∈ W'.carrier ∩ univ ×ˢ Ioo 0 1,
        cls k V = cls k (W'.addDot (e (φ r)) hr) := by
    intro V r hV hoV hrd
    have h1 : ∀ v, R 1 v ∈ W'.carrier ↔ v ∈ V.carrier := fun v => by
      by_cases hv : v ∈ range e
      · obtain ⟨u, rfl⟩ := hv
        rw [hRe 1 u (mem_univ u), hW', hΘg, ← hcaps, ← hV.1, mem_preimage, comp_apply, hφψ]
      · rw [hR.eq_of_notMem 1 hv]
        have h2 := hoV.1
        rw [hr, hoff] at h2
        simpa [hv] using Set.ext_iff.1 h2 v
    have h2 : V.dots = {e (φ r)} := by
      rw [eq_insert_of_preimage_eq he'.injective hneck.2 hV.2 hoV.2, hP, insert_empty_eq]
      rfl
    have h3 : R 1 (e (φ r)) = e (φ r) := by
      rw [hRe 1 _ (mem_univ _), hΘ.eq_of_notMem 1 (x := φ r) hrd.not_gt]
    have h4 := V.dots_subset (h2 ▸ mem_singleton (e (φ r)))
    refine ⟨⟨h3 ▸ (h1 _).2 h4.1, h4.2⟩, cls_eq_of_isotopy (hR.mono he.range_subset) ?_ ?_⟩
    · exact (congrArg _ (Set.ext fun v => (h1 v).symm)).trans
        ((hR.bijective 1).surjective.image_preimage W'.carrier)
    · show R 1 '' V.dots = insert (e (φ r)) W'.dots
      rw [h2, hP', image_singleton, h3, insert_empty_eq]
  -- there the dots move to the given points
  let T := d / (4 * b)
  have hT : 4 * b * T = d := mul_div_cancel₀ _ h4b
  have hT0 : 0 < T := div_pos (by linarith) (by positivity)
  have hT1 : capProfile T = 1 := capProfile_of_le_abs
    (((le_div_iff₀ (by positivity)).2 (by linarith)).trans (le_abs_self T))
  obtain ⟨W₁, W₂, h₁, h₂, a₁, a₂, h12⟩ := exists_neckCut (k := k) W he' hneck (p := (1, T))
    (q := (1, -T)) (by simp [caps, hT1]) hT0 (by simp [caps, capProfile_neg, hT1])
    (neg_lt_zero.2 hT0)
  obtain ⟨r₁, e₁⟩ := key W₁ _ h₁ a₁ (by simp [φ, hT, le_abs_self])
  obtain ⟨r₂, e₂⟩ := key W₂ _ h₂ a₂ (by simp [φ, hT, le_abs_self])
  have hev : ∀ {u v : ℂ × ℝ}, 0 < u.2 * v.2 → e u ∈ W'.carrier → e v ∈ W'.carrier →
      JoinedIn W'.carrier (e u) (e v) := fun h hu hv =>
    ((joinedIn_caps hg.continuous hb hneg hpos h ((hW' _).1 hu) ((hW' _).1 hv)).map_continuousOn
      he.contDiff.continuous.continuousOn).mono (image_subset_iff.2 fun q => (hW' q).2)
  have hbT : 0 < 4 * b * T := by positivity
  have hd : ∀ v, v ∉ W'.dots := hP' ▸ notMem_empty
  rw [h12, e₁, e₂, cls_addDot_eq W' hp r₁ (hd _) (hd _)
      (hpx.trans (hev (mul_pos hx hbT) hpx.target_mem r₁.1)),
    cls_addDot_eq W' hq r₂ (hd _) (hd _) (hqy.trans (hev (mul_pos_of_neg_of_neg hy
      (by simpa [φ] using hbT)) hqy.target_mem r₂.1))]

end FurtherNotions.AnnularCobordism
