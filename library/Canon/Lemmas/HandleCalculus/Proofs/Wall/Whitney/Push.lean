/-
A circle pushed off the frontier of the disc of a Whitney model.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Basic
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.PlanarDomain.Polar

/-!
# The pushed tube

The disc of the model is star shaped about its centre: a point in the direction `θ` is inside
when its distance times `edgeGauge θ` is less than one.  A smooth function just above this gauge
gives a circle just inside the frontier, and a thin tube about it lies in any neighbourhood of
the frontier.

## Main results

* `HandleCalculus.Wall.exists_isPushed`: such a tube.
* `HandleCalculus.Wall.IsPushed.isLocalDiffeomorph_pushedTube`,
  `HandleCalculus.Wall.IsPushed.injective_pushedTube`: it is a tube.
-/

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

attribute [local instance] finrank_real_complex_fact'

/-- The lower of the two arcs bounding the disc is a segment, the upper a parabola. -/
theorem whitneyEdge_eq : whitneyEdge = (fun s : ℝ => (⟨s, 0⟩ : ℂ)) '' Icc (-1) 1 ∪
    (fun s : ℝ => (⟨s, 1 - s ^ 2⟩ : ℂ)) '' Icc (-1) 1 := by
  ext x
  refine ⟨fun ⟨⟨h0, h1⟩, hx⟩ => ?_, ?_⟩
  · have hs : x.re ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    rcases hx with hx | hx
    · exact Or.inl ⟨x.re, hs, Complex.ext rfl hx.symm⟩
    · exact Or.inr ⟨x.re, hs, Complex.ext rfl hx.symm⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨⟨le_rfl, show (0 : ℝ) ≤ 1 - s ^ 2 by nlinarith [hs.1, hs.2]⟩, Or.inl rfl⟩
    · exact ⟨⟨show (0 : ℝ) ≤ 1 - s ^ 2 by nlinarith [hs.1, hs.2], le_rfl⟩, Or.inr rfl⟩

/-- The two arcs are compact. -/
theorem isCompact_whitneyEdge : IsCompact whitneyEdge := by
  rw [whitneyEdge_eq]
  have h : ∀ f : ℝ → ℝ, Continuous f → Continuous fun s : ℝ => (⟨s, f s⟩ : ℂ) := fun f hf =>
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk hf)
  exact (isCompact_Icc.image (h _ continuous_const)).union
    (isCompact_Icc.image (h _ (by fun_prop)))

/-- The two arcs make a preconnected set. -/
theorem isPreconnected_whitneyEdge : IsPreconnected whitneyEdge := by
  rw [whitneyEdge_eq]
  have h : ∀ f : ℝ → ℝ, Continuous f → Continuous fun s : ℝ => (⟨s, f s⟩ : ℂ) := fun f hf =>
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk hf)
  exact (isPreconnected_Icc.image _ (h _ continuous_const).continuousOn).union (⟨1, 0⟩ : ℂ)
    ⟨1, by norm_num, rfl⟩ ⟨1, by norm_num, Complex.ext rfl (by norm_num)⟩
    (isPreconnected_Icc.image _ (h _ (by fun_prop)).continuousOn)

/-- The gauge of the disc about its centre. -/
def edgeGauge (θ : Circle) : ℝ :=
  max (-2 * (θ : ℂ).im) ((θ : ℂ).im + √(1 + (θ : ℂ).re ^ 2))

/-- The gauge is at least one half. -/
theorem half_le_edgeGauge (θ : Circle) : 1 / 2 ≤ edgeGauge θ := by
  rw [edgeGauge, le_max_iff]
  have h : 1 ≤ √(1 + (θ : ℂ).re ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  by_cases hs : (θ : ℂ).im ≤ -1 / 4
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith [lt_of_not_ge hs])

/-- The gauge is positive. -/
theorem edgeGauge_pos (θ : Circle) : 0 < edgeGauge θ := by
  linarith [half_le_edgeGauge θ]

/-- The point in a direction at a distance, in coordinates. -/
theorem radialPoint_re_im (θ : Circle) (t : ℝ) :
    (radialPoint θ t).re = t * (θ : ℂ).re ∧ (radialPoint θ t).im = 1 / 2 + t * (θ : ℂ).im := by
  constructor <;> simp [radialPoint, whitneyCentre]

/-- The distance from the axis and from the parabola, through the gauge. -/
private theorem axis_and_parabola (θ : Circle) (t : ℝ) :
    2 * (radialPoint θ t).im = 1 - -2 * (θ : ℂ).im * t ∧
    2 * (1 - (radialPoint θ t).re ^ 2 - (radialPoint θ t).im) =
      (1 - ((θ : ℂ).im + √(1 + (θ : ℂ).re ^ 2)) * t) *
        ((√(1 + (θ : ℂ).re ^ 2) - (θ : ℂ).im) * t + 1) := by
  obtain ⟨hr, hi⟩ := radialPoint_re_im θ t
  have hsq : √(1 + (θ : ℂ).re ^ 2) ^ 2 = 1 + (θ : ℂ).re ^ 2 := Real.sq_sqrt (by positivity)
  have hc : (θ : ℂ).re ^ 2 + (θ : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe θ
    rw [Complex.normSq_apply] at this
    linarith
  rw [hr, hi]
  refine ⟨by ring, ?_⟩
  linear_combination (t ^ 2) * hsq - (t ^ 2) * hc

/-- The other factor is positive. -/
private theorem cofactor_pos (θ : Circle) {t : ℝ} (ht : 0 ≤ t) :
    0 < (√(1 + (θ : ℂ).re ^ 2) - (θ : ℂ).im) * t + 1 := by
  have h : 1 ≤ √(1 + (θ : ℂ).re ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  have hi : (θ : ℂ).im ≤ 1 := by
    have := Complex.abs_im_le_norm (θ : ℂ)
    rw [Circle.norm_coe] at this
    exact (le_abs_self _).trans this
  have := mul_nonneg (show 0 ≤ √(1 + (θ : ℂ).re ^ 2) - (θ : ℂ).im by linarith) ht
  linarith

/-- A point is inside the disc when its distance times the gauge is less than one. -/
theorem radialPoint_mem_interior (θ : Circle) {t : ℝ} (ht : 0 ≤ t) (h : t * edgeGauge θ < 1) :
    0 < (radialPoint θ t).im ∧ (radialPoint θ t).im < 1 - (radialPoint θ t).re ^ 2 := by
  obtain ⟨h1, h2⟩ := axis_and_parabola θ t
  have hA := mul_le_mul_of_nonneg_left
    (le_max_left (-2 * (θ : ℂ).im) ((θ : ℂ).im + √(1 + (θ : ℂ).re ^ 2))) ht
  have hB := mul_le_mul_of_nonneg_left
    (le_max_right (-2 * (θ : ℂ).im) ((θ : ℂ).im + √(1 + (θ : ℂ).re ^ 2))) ht
  rw [edgeGauge] at h
  refine ⟨by linarith, ?_⟩
  have := mul_pos (show 0 < 1 - ((θ : ℂ).im + √(1 + (θ : ℂ).re ^ 2)) * t by linarith)
    (cofactor_pos θ ht)
  linarith

/-- A point of the disc has distance times gauge at most one. -/
theorem mul_edgeGauge_le_one (θ : Circle) {t : ℝ} (ht : 0 ≤ t)
    (h : radialPoint θ t ∈ whitneyDisc) : t * edgeGauge θ ≤ 1 := by
  obtain ⟨h1, h2⟩ := axis_and_parabola θ t
  obtain ⟨ha, hb⟩ : 0 ≤ (radialPoint θ t).im ∧
      (radialPoint θ t).im ≤ 1 - (radialPoint θ t).re ^ 2 := h
  rw [edgeGauge, mul_max_of_nonneg _ _ ht]
  refine max_le (by linarith) (not_lt.1 fun hlt => ?_)
  have := mul_neg_of_neg_of_pos
    (show 1 - ((θ : ℂ).im + √(1 + (θ : ℂ).re ^ 2)) * t < 0 by linarith) (cofactor_pos θ ht)
  linarith

/-- The point at the inverse of the gauge is on one of the arcs. -/
theorem radialPoint_mem_edge (θ : Circle) : radialPoint θ (edgeGauge θ)⁻¹ ∈ whitneyEdge := by
  have hg := edgeGauge_pos θ
  obtain ⟨h1, h2⟩ := axis_and_parabola θ (edgeGauge θ)⁻¹
  have hA : -2 * (θ : ℂ).im * (edgeGauge θ)⁻¹ ≤ 1 :=
    (mul_inv_le_iff₀ hg).2 (by rw [one_mul]; exact le_max_left _ _)
  have hB : ((θ : ℂ).im + √(1 + (θ : ℂ).re ^ 2)) * (edgeGauge θ)⁻¹ ≤ 1 :=
    (mul_inv_le_iff₀ hg).2 (by rw [one_mul]; exact le_max_right _ _)
  have hcof := cofactor_pos θ (inv_nonneg.2 hg.le)
  refine ⟨⟨by linarith, ?_⟩, ?_⟩
  · have := mul_nonneg (sub_nonneg.2 hB) hcof.le
    linarith
  · rcases max_choice (-2 * (θ : ℂ).im) ((θ : ℂ).im + √(1 + (θ : ℂ).re ^ 2)) with h | h
    · refine Or.inl ?_
      have e : -2 * (θ : ℂ).im * (edgeGauge θ)⁻¹ = 1 := by
        rw [show -2 * (θ : ℂ).im = edgeGauge θ from h.symm, mul_inv_cancel₀ hg.ne']
      linarith
    · refine Or.inr ?_
      have e : ((θ : ℂ).im + √(1 + (θ : ℂ).re ^ 2)) * (edgeGauge θ)⁻¹ = 1 := by
        rw [show (θ : ℂ).im + √(1 + (θ : ℂ).re ^ 2) = edgeGauge θ from h.symm,
          mul_inv_cancel₀ hg.ne']
      rw [e, sub_self, zero_mul] at h2
      linarith

/-- Two points in one direction. -/
theorem norm_radialPoint_sub (θ : Circle) (t t' : ℝ) :
    ‖radialPoint θ t - radialPoint θ t'‖ = |t - t'| := by
  rw [radialPoint, radialPoint, add_sub_add_left_eq_sub, ← sub_mul, norm_mul, Circle.norm_coe,
    mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The coordinates of the squashed normal vector are small. -/
private theorem norm_normal_lt {r : ℝ} (hr : 0 < r) (a : EuclideanSpace ℝ (Fin 3)) :
    |squash r a 0| < r ∧ ‖(⟨squash r a 1, squash r a 2⟩ : ℂ)‖ < r := by
  have h := norm_squash_lt hr a
  have h2 : ‖squash r a‖ ^ 2 =
      squash r a 0 ^ 2 + squash r a 1 ^ 2 + squash r a 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hsq := mul_lt_mul'' h h (norm_nonneg _) (norm_nonneg _)
  refine ⟨abs_lt.2 ⟨by nlinarith, by nlinarith⟩, ?_⟩
  have h3 : ‖(⟨squash r a 1, squash r a 2⟩ : ℂ)‖ ^ 2 = squash r a 1 ^ 2 + squash r a 2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  nlinarith [norm_nonneg (⟨squash r a 1, squash r a 2⟩ : ℂ)]

/-- **A pushed tube** lies in every neighbourhood of the two arcs. -/
theorem exists_isPushed {N : Set (ℂ × ℂ)} (hN : IsOpen N) (he : whitneyEdge ×ˢ {0} ⊆ N) :
    ∃ ρ r, ∀ τ : ℂ ≃ₗᵢ[ℝ] ℂ, IsPushed ρ r τ N := by
  obtain ⟨δ, hδ, hδN⟩ :=
    (isCompact_whitneyEdge.prod isCompact_singleton).exists_thickening_subset_open hN he
  let A : Circle → ℝ := fun θ => -2 * (θ : ℂ).im
  let B : Circle → ℝ := fun θ => (θ : ℂ).im + √(1 + (θ : ℂ).re ^ 2)
  let ε := (δ / 8) ^ 2
  have hε : 0 < ε := by positivity
  let G : Circle → ℝ := fun θ => (A θ + B θ + √((A θ - B θ) ^ 2 + ε)) / 2
  have hG : ∀ θ, edgeGauge θ < G θ ∧ G θ ≤ edgeGauge θ + δ / 16 := fun θ => by
    have h1 : |A θ - B θ| < √((A θ - B θ) ^ 2 + ε) :=
      (Real.lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; linarith)
    have h2 : √((A θ - B θ) ^ 2 + ε) ≤ |A θ - B θ| + δ / 8 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have := mul_nonneg (abs_nonneg (A θ - B θ)) hδ.le
      simp only [ε]
      nlinarith [sq_abs (A θ - B θ)]
    have hm : edgeGauge θ = (A θ + B θ + |A θ - B θ|) / 2 := by
      show max (A θ) (B θ) = _
      rcases le_total (A θ) (B θ) with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
    simp only [G, hm]
    constructor <;> linarith
  have hGpos : ∀ θ, 0 < G θ := fun θ => (edgeGauge_pos θ).trans (hG θ).1
  let ρ : Circle → ℝ := fun θ => (G θ)⁻¹
  have hd : ContDiff ℝ ∞ fun z : ℂ => ((-2 * z.im + (z.im + √(1 + z.re ^ 2)) +
      √((-2 * z.im - (z.im + √(1 + z.re ^ 2))) ^ 2 + ε)) / 2) := by
    have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
    have him : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
    have hs : ContDiff ℝ ∞ fun z : ℂ => √(1 + z.re ^ 2) :=
      (contDiff_const.add (hre.pow 2)).sqrt fun z => by positivity
    refine (((contDiff_const.mul him).add (him.add hs)).add ?_).div_const 2
    exact ((((contDiff_const.mul him).sub (him.add hs)).pow 2).add contDiff_const).sqrt
      fun z => by positivity
  have hρs : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ ρ := fun θ =>
    ((contDiffAt_inv ℝ (hGpos θ).ne').contMDiffAt).comp θ
      (hd.contMDiff.contMDiffAt.comp θ Manifold.contMDiff_circle_coe.contMDiffAt)
  have hρ : ∀ θ, 0 < ρ θ ∧ ρ θ < (edgeGauge θ)⁻¹ ∧ (edgeGauge θ)⁻¹ ≤ ρ θ + δ / 4 := fun θ => by
    have hg := half_le_edgeGauge θ
    obtain ⟨hl, hu⟩ := hG θ
    refine ⟨inv_pos.2 (hGpos θ), inv_strictAnti₀ (edgeGauge_pos θ) hl, ?_⟩
    have hprod : 1 / 4 ≤ edgeGauge θ * G θ := by nlinarith
    have e : (edgeGauge θ)⁻¹ - ρ θ = (G θ - edgeGauge θ) / (edgeGauge θ * G θ) := by
      show (edgeGauge θ)⁻¹ - (G θ)⁻¹ = _
      field_simp [(edgeGauge_pos θ).ne', (hGpos θ).ne']
    have : (G θ - edgeGauge θ) / (edgeGauge θ * G θ) ≤ δ / 4 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hgc : Continuous edgeGauge := by unfold edgeGauge; fun_prop
  obtain ⟨θ₀, -, hθ₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (f := fun θ => min (ρ θ) ((edgeGauge θ)⁻¹ - ρ θ)) ((hρs.continuous.min
      ((hgc.inv₀ fun θ => (edgeGauge_pos θ).ne').sub hρs.continuous)).continuousOn)
  let r := min (δ / 8) (min (ρ θ₀) ((edgeGauge θ₀)⁻¹ - ρ θ₀) / 2)
  have hr : 0 < r := lt_min (by positivity)
    (half_pos (lt_min (hρ θ₀).1 (sub_pos.2 (hρ θ₀).2.1)))
  have hrθ : ∀ θ, r < ρ θ ∧ r < (edgeGauge θ)⁻¹ - ρ θ := fun θ => by
    have h1 : min (ρ θ₀) ((edgeGauge θ₀)⁻¹ - ρ θ₀) ≤ min (ρ θ) ((edgeGauge θ)⁻¹ - ρ θ) :=
      hθ₀ (mem_univ θ)
    have h2 : r < min (ρ θ) ((edgeGauge θ)⁻¹ - ρ θ) := lt_of_le_of_lt (min_le_right _ _)
      ((half_lt_self (lt_min (hρ θ₀).1 (sub_pos.2 (hρ θ₀).2.1))).trans_le h1)
    exact ⟨h2.trans_le (min_le_left _ _), h2.trans_le (min_le_right _ _)⟩
  have hin : ∀ θ t, 0 ≤ t → t < (edgeGauge θ)⁻¹ → t * edgeGauge θ < 1 := fun θ t _ ht =>
    (lt_mul_inv_iff₀ (edgeGauge_pos θ)).1 (by rwa [one_mul])
  have hnear : ∀ θ (t : ℝ) (y : ℂ), |t - (edgeGauge θ)⁻¹| < δ → ‖y‖ < δ →
      (radialPoint θ t, y) ∈ N := fun θ t y ht hy =>
    hδN (mem_thickening_iff.2 ⟨(radialPoint θ (edgeGauge θ)⁻¹, 0),
      ⟨radialPoint_mem_edge θ, rfl⟩, by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, norm_radialPoint_sub, sub_zero]
        exact max_lt ht hy⟩)
  refine ⟨ρ, r, fun τ => ⟨hρs, hr, fun θ => (hrθ θ).1, fun θ t ht htρ =>
    radialPoint_mem_interior θ ht (hin θ t ht (htρ.trans_lt (hρ θ).2.1)), ?_, ?_⟩⟩
  · rintro _ ⟨⟨a, θ⟩, rfl⟩
    obtain ⟨ha0, hy⟩ := norm_normal_lt hr a
    obtain ⟨hl, hu⟩ := abs_lt.1 ha0
    obtain ⟨hrρ, hrg⟩ := hrθ θ
    have ht0 : 0 ≤ ρ θ + squash r a 0 := by linarith
    have hint := radialPoint_mem_interior θ ht0 (hin θ _ ht0 (by linarith))
    refine ⟨hnear θ _ _ ?_ ?_, ?_⟩
    · have := (hρ θ).2.2
      have hrδ : r ≤ δ / 8 := min_le_left _ _
      rw [abs_lt]
      constructor <;> linarith [(hρ θ).2.1]
    · rw [τ.norm_map]
      exact hy.trans_le ((min_le_left _ _).trans (by linarith))
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact hint.1.ne' h
      · exact hint.2.ne h
  · intro θ t ht hdisc
    have h0 : 0 ≤ t := (hρ θ).1.le.trans ht
    have h1 : t ≤ (edgeGauge θ)⁻¹ := by
      rw [← one_mul (edgeGauge θ)⁻¹, le_mul_inv_iff₀ (edgeGauge_pos θ)]
      exact mul_edgeGauge_le_one θ h0 hdisc
    refine hnear θ t 0 ?_ (by simpa using hδ)
    rw [abs_lt]
    constructor <;> linarith [(hρ θ).2.2]

variable {ρ : Circle → ℝ} {r : ℝ} {τ : ℂ ≃ₗᵢ[ℝ] ℂ} {N : Set (ℂ × ℂ)}

/-- The tube before squashing. -/
private def radialTube (ρ : Circle → ℝ) (τ : ℂ ≃ₗᵢ[ℝ] ℂ) (p : CircleModel) : ℂ × ℂ :=
  (radialPoint p.2 (ρ p.2 + p.1 0), τ ⟨p.1 1, p.1 2⟩)

/-- Its inverse off the centre. -/
private def radialTubeInv (ρ : Circle → ℝ) (τ : ℂ ≃ₗᵢ[ℝ] ℂ) (z : ℂ × ℂ) : CircleModel :=
  (WithLp.toLp 2 ![‖z.1 - whitneyCentre‖ - ρ (PlanarDomain.dir (z.1 - whitneyCentre)),
    (τ.symm z.2).re, (τ.symm z.2).im], PlanarDomain.dir (z.1 - whitneyCentre))

/-- The inverse undoes the tube. -/
private theorem radialTubeInv_radialTube {p : CircleModel} (h : 0 < ρ p.2 + p.1 0) :
    radialTubeInv ρ τ (radialTube ρ τ p) = p := by
  have hsub : (radialTube ρ τ p).1 - whitneyCentre = ((ρ p.2 + p.1 0 : ℝ) : ℂ) * p.2 :=
    add_sub_cancel_left _ _
  have hdir : PlanarDomain.dir ((radialTube ρ τ p).1 - whitneyCentre) = p.2 := by
    rw [hsub]
    refine Circle.ext ?_
    rw [PlanarDomain.coe_dir (mul_ne_zero (Complex.ofReal_ne_zero.2 h.ne') (Circle.coe_ne_zero _)),
      norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h.le,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 h.ne')]
  refine Prod.ext (PiLp.ext fun i => ?_) hdir
  fin_cases i
  · show ‖(radialTube ρ τ p).1 - whitneyCentre‖ -
      ρ (PlanarDomain.dir ((radialTube ρ τ p).1 - whitneyCentre)) = p.1 0
    rw [hdir, hsub, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h.le]
    ring
  · show (τ.symm (τ ⟨p.1 1, p.1 2⟩)).re = p.1 1
    rw [τ.symm_apply_apply]
  · show (τ.symm (τ ⟨p.1 1, p.1 2⟩)).im = p.1 2
    rw [τ.symm_apply_apply]

/-- The tube before squashing is smooth. -/
private theorem contMDiff_radialTube (hρ : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ ρ) :
    ContMDiff ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ (radialTube ρ τ) := by
  have hc : ∀ i : Fin 3, ContMDiff ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ) ∞ fun p : CircleModel => p.1 i :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff.comp
      contMDiff_fst
  refine ContMDiff.prodMk_space ?_ ?_
  · refine contMDiff_const.add ?_
    exact ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      ((Complex.ofRealCLM.contDiff.contMDiff.comp ((hρ.comp contMDiff_snd).add (hc 0))).prodMk_space
        (Manifold.contMDiff_circle_coe.comp contMDiff_snd)))
  · exact (τ.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ).contDiff.contMDiff.comp
      ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.contMDiff.comp
        ((hc 1).prodMk_space (hc 2)))

/-- The inverse is smooth off the centre. -/
private theorem contMDiffAt_radialTubeInv (hρ : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ ρ) {z : ℂ × ℂ}
    (hz : z.1 ≠ whitneyCentre) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) ((𝓡 3).prod (𝓡 1)) ∞ (radialTubeInv ρ τ) z := by
  have hsub : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ × ℂ => z.1 - whitneyCentre) z :=
    (contDiff_fst.sub contDiff_const).contMDiff.contMDiffAt
  have hdir := (PlanarDomain.contMDiffAt_dir (sub_ne_zero.2 hz)).comp z hsub
  refine ContMDiffAt.prodMk ?_ hdir
  have h2 : ContDiff ℝ ∞ fun z : ℂ × ℂ => τ.symm z.2 :=
    τ.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd
  have hv : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun z : ℂ × ℂ =>
      ![‖z.1 - whitneyCentre‖ - ρ (PlanarDomain.dir (z.1 - whitneyCentre)),
        (τ.symm z.2).re, (τ.symm z.2).im]) z := by
    refine contMDiffAt_pi_space.2 fun i => ?_
    fin_cases i
    · exact ((contDiffAt_norm ℝ (sub_ne_zero.2 hz)).contMDiffAt.comp z hsub).sub
        (hρ.contMDiffAt.comp z hdir)
    · exact (Complex.reCLM.contDiff.comp h2).contMDiff.contMDiffAt
    · exact (Complex.imCLM.contDiff.comp h2).contMDiff.contMDiffAt
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.contMDiffAt.comp z hv

/-- The tube is the radial one squashed. -/
private theorem pushedTube_eq (ρ : Circle → ℝ) (r : ℝ) (τ : ℂ ≃ₗᵢ[ℝ] ℂ) :
    pushedTube ρ r τ = radialTube ρ τ ∘ Prod.map (squash r) id :=
  rfl

/-- The squashed normal keeps the tube off the centre. -/
private theorem radius_add_pos (h : IsPushed ρ r τ N) (p : CircleModel) :
    0 < ρ p.2 + squash r p.1 0 := by
  linarith [(abs_lt.1 (norm_normal_lt h.pos p.1).1).1, h.radius_lt p.2]

/-- **The pushed tube is injective.** -/
theorem IsPushed.injective_pushedTube (h : IsPushed ρ r τ N) :
    Injective (pushedTube ρ r τ) := fun p q hpq => by
  have e := congrArg (radialTubeInv ρ τ) hpq
  rw [pushedTube_eq, comp_apply, comp_apply,
    radialTubeInv_radialTube (radius_add_pos h p),
    radialTubeInv_radialTube (radius_add_pos h q)] at e
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  exact Prod.ext (injective_squash h.pos e₁) e₂

/-- **The pushed tube is a local diffeomorphism.** -/
theorem IsPushed.isLocalDiffeomorph_pushedTube (h : IsPushed ρ r τ N) :
    IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ (pushedTube ρ r τ) := fun p => by
  rw [pushedTube_eq]
  refine IsLocalDiffeomorphAt.comp _ _
    ((isLocalDiffeomorph_squash (E := EuclideanSpace ℝ (Fin 3)) h.pos p.1).prodMap
      ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.2)) ?_
  set q : CircleModel := Prod.map (squash r) id p
  have hq : 0 < ρ q.2 + q.1 0 := radius_add_pos h p
  have hs := contMDiff_radialTube (τ := τ) h.contMDiff
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint' q) (Eventually.of_forall fun y => hs y) ?_
  have hopen : IsOpen {y : CircleModel | 0 < ρ y.2 + y.1 0} :=
    isOpen_lt continuous_const ((h.contMDiff.continuous.comp continuous_snd).add
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst))
  have hev : radialTubeInv ρ τ ∘ radialTube ρ τ =ᶠ[𝓝 q] id :=
    eventually_of_mem (hopen.mem_nhds hq) fun y hy => radialTubeInv_radialTube hy
  have hne : (radialTube ρ τ q).1 ≠ whitneyCentre := fun e => by
    have e' : ((ρ q.2 + q.1 0 : ℝ) : ℂ) * q.2 = 0 := by
      show _ = (0 : ℂ)
      rw [← sub_eq_zero] at e
      exact (add_sub_cancel_left _ _).symm.trans e
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hq.ne') (Circle.coe_ne_zero _) e'
  have hcomp := mfderiv_comp q
    ((contMDiffAt_radialTubeInv (τ := τ) h.contMDiff hne).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (x := q) (by simp))
  rw [hev.mfderiv_eq, mfderiv_id] at hcomp
  let L : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ × ℂ :=
    mfderiv ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) (radialTube ρ τ) q
  have hinj : Injective L := fun u v huv => by
    have hu := DFunLike.congr_fun hcomp u
    have hv := DFunLike.congr_fun hcomp v
    exact hu.trans ((congrArg _ huv).trans hv.symm)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℂ × ℂ))
    (by simp [Complex.finrank_real_complex])).1 hinj⟩

end HandleCalculus.Wall
