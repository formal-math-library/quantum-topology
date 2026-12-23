/-
Circles which cross the unit circle of a ring on the left only become rays there.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.Squeeze
import Canon.Lemmas.FloerAnalysis.BP.BandTranslate
import Canon.Lemmas.FloerAnalysis.HS.RoundBand
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings
import Canon.Lemmas.FloerAnalysis.SURG.BandStraighten
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.Manifold.SupportedPerturbationFibre
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SlidePlace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Circles which become rays

In a ring of a surface, read in the plane, disjoint circles lie left of the lines of slope one half
through the origin and cross the unit circle transversally. An isotopy which moves points only in
the left quarter of the ring makes them rays in the ring of a slide. In logarithmic coordinates the
circles are graphs over a short interval; a family of the plane carries the horizontal lines over a
long interval into these graphs, and the isotopy is its inverse.

## Main results

* `exists_supportedFamily_graphs`: lines over a long interval go into graphs over a short one.
* `exists_ambientIsotopy_rays`: the isotopy of the surface.
-/

open Set Metric Function Filter
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy HeegaardFloer
open scoped Manifold ContDiff ComplexConjugate Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- A supported family read through a linear equivalence. -/
theorem isSupportedFamily_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {U : Set E} {Θ : ℝ → E → E}
    (h : Manifold.IsSupportedFamily U Θ) :
    Manifold.IsSupportedFamily (e '' U) fun t x => e (Θ t (e.symm x)) := by
  obtain ⟨h1, h2, ⟨Θ', h3, h4⟩, C, hC, hCU, hid⟩ := h
  have hs : ∀ {T : ℝ → E → E}, ContDiff ℝ ∞ (uncurry T) →
      ContDiff ℝ ∞ (uncurry fun t x => e (T t (e.symm x))) := fun hT =>
    e.contDiff.comp (hT.comp (contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)))
  refine ⟨hs h1, fun x => by simp [h2], ⟨fun t x => e (Θ' t (e.symm x)), hs h3, fun t x => ?_⟩,
    e '' C, hC.image e.continuous, image_mono hCU, fun t x hx => ?_⟩
  · simp [(h4 t (e.symm x)).1, (h4 t (e.symm x)).2]
  · show e (Θ t (e.symm x)) = x
    rw [hid t (e.symm x) fun h => hx ⟨_, h, e.apply_symm_apply x⟩, e.apply_symm_apply]

/-- **Lines go into graphs.** At time one a family supported in a rectangle carries the horizontal
lines at the heights `y ∈ [-y₁, y₁]` over `[x₀, x₁]` into the graphs `x ↦ σ (y, p x)` over the set
`|p x| < 1`, and keeps the points at the other heights at heights above `y₀` in absolute value. -/
theorem exists_supportedFamily_graphs {σ : ℝ × ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ0 : ∀ y, σ (y, 0) = y) {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hp0 : p 0 = 0)
    {X₀ x₀ x₁ X₁ y₀ y₁ y₂ : ℝ} (h0 : X₀ < x₀) (h00 : x₀ < 0) (h01 : 0 < x₁) (h1 : x₁ < X₁)
    (hy : y₀ < y₁) (hy' : y₁ < y₂) :
    ∃ Ξ : ℝ → ℝ × ℝ → ℝ × ℝ, Manifold.IsSupportedFamily (Ioo X₀ X₁ ×ˢ Ioo (-y₂) y₂) Ξ ∧
      (∀ x ∈ Icc x₀ x₁, ∀ y ∈ Icc (-y₁) y₁, ∃ x', |p x'| < 1 ∧ Ξ 1 (x, y) = (x', σ (y, p x'))) ∧
      ∀ x ∈ Ioo X₀ X₁, ∀ y ∈ Ioo (-y₂) y₂, y₁ < |y| → y₀ < |(Ξ 1 (x, y)).2| := by
  obtain ⟨β, hβ, hβr, hβ1, C, hC, hCU, hβ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_Icc (a := -y₁) (b := y₁)) (isOpen_Ioo (a := -y₂) (b := y₂))
    fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hβ1' : ∀ y ∈ Icc (-y₁) y₁, β y = 1 := fun y hy => hβ1.self_of_nhdsSet y hy
  obtain ⟨δ₀, hδ₀, hfam⟩ := Manifold.exists_forall_isSupportedFamily_add_fibre (A := ℝ)
    (O := Ioo (-y₂) y₂) (G := fun (q : ℝ) (y : ℝ) => β y * (σ (y, q) - y))
    ((hβ.comp contDiff_snd).mul ((hσ.comp (contDiff_snd.prodMk contDiff_fst)).sub contDiff_snd))
    (fun y => by simp [hσ0]) hC hCU fun q y hy => by simp [hβ0 y hy]
  -- the graphs are near the lines
  have hnear : ∀ᶠ q in 𝓝 (0 : ℝ), ∀ y ∈ C, |σ (y, q) - y| < y₁ - y₀ := by
    refine hC.eventually_forall_of_forall_eventually fun y _ => ?_
    have hc : ContinuousAt (fun z : ℝ × ℝ => |σ (z.2, z.1) - z.2|) (0, y) :=
      (((hσ.continuous.comp (continuous_snd.prodMk continuous_fst)).sub
        continuous_snd).abs).continuousAt
    exact hc.eventually_lt continuousAt_const (by simp [hσ0, hy])
  obtain ⟨δ₁, hδ₁, hnear⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  have hpn : ∀ᶠ x in 𝓝 (0 : ℝ), |p x| < min δ₀ (min δ₁ 1) := by
    have h := hp.continuous.abs.tendsto 0
    rw [hp0, abs_zero] at h
    exact h.eventually (Iio_mem_nhds (lt_min hδ₀ (lt_min hδ₁ one_pos)))
  obtain ⟨r, hr, hrp⟩ := Metric.eventually_nhds_iff_ball.1
    (hpn.and (Ioo_mem_nhds (h0.trans h00) (h01.trans h1)))
  have hrp' : ∀ x ∈ Ioo (-r) r, |p x| < min δ₀ (min δ₁ 1) ∧ x ∈ Ioo X₀ X₁ := fun x hx =>
    hrp x (by
      rw [mem_ball, Real.dist_0_eq_abs]
      exact abs_lt.2 hx)
  obtain ⟨χ, hχ, hχr, hχ1, D, hD, hDr, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_Icc (a := -(r / 2)) (b := r / 2)) (isOpen_Ioo (a := -r) (b := r))
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set q : ℝ → ℝ → ℝ := fun t x => Real.smoothTransition t * (χ x * p x) with hq
  have hq1 : ∀ t x, |q t x| < min δ₀ (min δ₁ 1) := fun t x => by
    by_cases hx : x ∈ D
    · rw [hq, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t), abs_mul,
        abs_of_nonneg (hχr x).1]
      exact (mul_le_of_le_one_left (mul_nonneg (hχr x).1 (abs_nonneg _))
        (Real.smoothTransition.le_one t)).trans_lt
        ((mul_le_of_le_one_left (abs_nonneg _) (hχr x).2).trans_lt (hrp' x (hDr hx)).1)
    · simp [hq, hχ0 x hx, hδ₀, hδ₁]
  have hshear := hfam (V := Ioo X₀ X₁) (D := D) q
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hχ.comp contDiff_snd).mul (hp.comp contDiff_snd)))
    (fun x => by simp [hq]) hD (fun x hx => (hrp' x (hDr hx)).2)
    (fun t x hx => by simp [hq, hχ0 x hx]) fun t x => (hq1 t x).trans_le (min_le_left _ _)
  -- the long interval goes into the short one
  obtain ⟨θ, hθ, hmaps⟩ := FarFloer.Signs.exists_supportedFamily_mapsTo (E := ℝ)
    (isCompact_Icc (a := X₀) (b := X₁)) (convex_Icc X₀ X₁) (isCompact_Icc (a := x₀) (b := x₁))
    (by
      rw [interior_Icc]
      exact fun x hx => ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩)
    (isOpen_Ioo (a := -(r / 2)) (b := r / 2)) (z := 0)
    (by
      rw [interior_Icc]
      exact ⟨h0.trans h00, h01.trans h1⟩) ⟨by linarith, by linarith⟩
  rw [interior_Icc] at hθ
  have hpush := hθ.fibre_fst hβ hC hCU hβ0
  refine ⟨_, hshear.comp hpush, fun x hx y hy => ⟨θ 1 x, ?_, ?_⟩, fun x hx y hyU hy => ?_⟩
  · have h := hmaps hx
    exact (hrp' _ ⟨by linarith [h.1], by linarith [h.2]⟩).1.trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
  · have h := hχ1.self_of_nhdsSet _ (Ioo_subset_Icc_self (hmaps hx))
    simp [hβ1' y hy, hq, h]
  · set x' := θ (1 * β y) x
    show y₀ < |y + β y * (σ (y, q 1 x') - y)|
    by_cases hyC : y ∈ C
    · have h2 := hnear (q 1 x') (by
        rw [mem_ball, Real.dist_0_eq_abs]
        exact (hq1 1 x').trans_le ((min_le_right _ _).trans (min_le_left _ _))) y hyC
      have h3 : |β y * (σ (y, q 1 x') - y)| ≤ |σ (y, q 1 x') - y| := by
        rw [abs_mul, abs_of_nonneg (hβr y).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hβr y).2
      have h4 := abs_sub_abs_le_abs_sub y (-(β y * (σ (y, q 1 x') - y)))
      rw [sub_neg_eq_add, abs_neg] at h4
      linarith
    · rw [hβ0 y hyC, zero_mul, add_zero]
      linarith

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {n : ℕ} {κ : ℂ → S}

/-- Away from the left the cosine is at most twice the sine. -/
theorem cos_le_two_mul_abs_sin {y : ℝ} (h : Real.pi / 6 ≤ |y|) (h' : |y| ≤ Real.pi) :
    Real.cos y ≤ 2 * |Real.sin y| := by
  have hs : |Real.sin y| = Real.sin |y| := by
    rcases abs_cases y with ⟨e, hy⟩ | ⟨e, hy⟩
    · rw [e, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy (e ▸ h'))]
    · rw [e, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hy.le
        (by rw [e] at h'; linarith))]
  rw [hs, ← Real.cos_abs]
  rcases le_total |y| (Real.pi / 2) with h2 | h2
  · have h3 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h' h
    have h4 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2 h
    rw [Real.sin_pi_div_six] at h4
    linarith [Real.cos_le_one (Real.pi / 6)]
  · have h3 := Real.cos_nonpos_of_pi_div_two_le_of_le h2 (by linarith)
    have h4 := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg y) h'
    linarith

/-- In the left quarter the sine is smaller than the cosine. -/
theorem abs_sin_lt_cos {y : ℝ} (h : |y| < Real.pi / 4) : |Real.sin y| < Real.cos y := by
  have h1 := Real.cos_pos_of_mem_Ioo (x := y)
    ⟨by linarith [(abs_lt.1 h).1, Real.pi_pos], by linarith [(abs_lt.1 h).2, Real.pi_pos]⟩
  have h2 := Real.cos_pos_of_mem_Ioo (x := 2 * y)
    ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩
  rw [Real.cos_two_mul] at h2
  refine abs_lt_of_sq_lt_sq ?_ h1.le
  linarith [Real.sin_sq_add_cos_sq y]

omit [CompactSpace S] in
/-- The unit circle of the ring is the core of a band. -/
theorem isBand_unitRing (hκ : BP.IsDisc κ {v | 2 / 5 < ‖v‖ ∧ ‖v‖ < 12}) :
    IsBand (roundBand κ 0 1 (1 / 4)) := by
  refine isBand_roundBand hκ one_pos (by norm_num) fun θ y hy => ?_
  have h := norm_roundPoint_sub (k := 0) (δ := 1 / 4) (R := 1) one_pos (θ, y)
  rw [Complex.ofReal_zero, sub_zero] at h
  have h2 := abs_le.1 hy
  have h3 : (1 : ℝ) ≤ Real.sqrt (1 ^ 2 + (1 / 4 * y) ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (1 / 4 * y)])
  have h4 : Real.sqrt (1 ^ 2 + (1 / 4 * y) ^ 2) ≤ 2 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  show _ < ‖_‖ ∧ ‖_‖ < _
  rw [h, roundRadius]
  constructor <;> linarith

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] in
/-- The band in logarithmic coordinates. -/
theorem roundBand_sinh (κ : ℂ → S) {x : ℝ} (s : ℝ) (hx : |4 * Real.sinh x| ≤ 1) :
    roundBand κ 0 1 (1 / 4) (s, 4 * Real.sinh x) = κ (Complex.exp (x + s * Complex.I)) := by
  have h : roundRadius 1 (1 / 4) (4 * Real.sinh x) = Real.exp x := by
    rw [roundRadius, show (1 / 4 : ℝ) * (4 * Real.sinh x) = Real.sinh x by ring, one_pow,
      add_comm 1, ← Real.cosh_sq, Real.sqrt_sq (Real.cosh_pos x).le, Real.sinh_add_cosh]
  simp only [roundBand, roundPoint, heightClamp_of_abs_le hx, h, Complex.ofReal_zero, zero_add,
    Complex.ofReal_exp, Complex.exp_add]

/-- **Circles become rays.** Disjoint circles which lie on the left in a ring and cross its unit
circle transversally are carried by an isotopy, which moves points only in the left quarter of the
ring, into circles which meet the ring of a slide in finitely many rays. -/
theorem exists_ambientIsotopy_rays
    (hκ : BP.IsDisc κ {v | 2 / 5 < ‖v‖ ∧ ‖v‖ < 12}) {a : Fin n → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hoff : ∀ i, Disjoint (range (a i))
      (κ '' {v | 9 / 20 ≤ ‖v‖ ∧ ‖v‖ ≤ 11 ∧ -v.re ≤ 2 * |v.im|}))
    {c : Circle → S} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hcκ : range c = κ '' sphere 0 1)
    (hx : ∀ i s t, a i s = c t → (conj (velocity (a i) s) * velocity c t).im ≠ 0) :
    ∃ C : Set ℂ, IsCompact C ∧ C ⊆ {v | 2 / 5 < ‖v‖ ∧ ‖v‖ < 12 ∧ |v.im| < -v.re} ∧
      ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (κ '' C)ᶜ, ∀ i, ∃ T : Set ℂ, T.Finite ∧ T ⊆ sphere 0 1 ∧
        (∀ v ∈ T, |v.im| < -v.re) ∧ Φ.map 1 '' range (a i) ∩ κ '' slideRing =
          κ '' {w ∈ slideRing | ∃ r : ℝ, 0 < r ∧ ∃ v ∈ T, w = r • v} := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  set ring : Set ℂ := {v | 2 / 5 < ‖v‖ ∧ ‖v‖ < 12} with hring
  set G := roundBand κ 0 1 (1 / 4) with hG
  have hGb : IsBand G := isBand_unitRing hκ
  have hG0 : ∀ s : ℝ, G (s, 0) = κ (Complex.exp (s * Complex.I)) := fun s => by
    have h := roundBand_sinh κ (x := 0) s (by simp)
    rwa [Real.sinh_zero, mul_zero, Complex.ofReal_zero, zero_add] at h
  have hcore : range (BP.bandTranslate hGb 0) = range c := by
    rw [BP.range_bandTranslate, hcκ]
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, by simp [Complex.norm_exp_ofReal_mul_I], (hG0 s).symm⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v.arg, ?_⟩
      show G (v.arg, 0) = _
      rw [hG0]
      have := Complex.norm_mul_exp_arg_mul_I v
      rw [mem_sphere_zero_iff_norm.1 hv, Complex.ofReal_one, one_mul] at this
      rw [this]
  -- near the core the circles are graphs
  obtain ⟨η, hη, hη1, G', hG'b, hG'0, ⟨σ, hσ, -, hσ0, hGσ⟩, hrad⟩ := hGb.exists_straighten ha
    (fun i j s hi hj => by
      by_contra hij
      exact disjoint_left.1 (had hij) hi hj)
    fun i u s hu => by
      have h1 : BP.bandTranslate hGb 0 (Circle.exp s) = G (s, 0) :=
        Manifold.circleDescent_exp (fun θ => hGb.periodic θ 0) s
      have h2 := transverse_of_range_eq (ha i) hc
        (BP.isSmoothEmbedding_bandTranslate hGb (a := 0) (by simp)) hcore (hx i)
        (hu.trans h1.symm)
      have h3 := hGb.velocity_eq (c := BP.bandTranslate hGb 0) (q := fun φ => (φ, 0)) (v := (1, 0))
        (((BP.isSmoothEmbedding_bandTranslate hGb (a := 0) (by simp)).contMDiff.comp
          contMDiff_circleExp).of_le (by simp))
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))) (Eventually.of_forall fun φ =>
          Manifold.circleDescent_exp (fun θ => hGb.periodic θ 0) φ)
      rwa [h3] at h2
  -- the isotopy in logarithmic coordinates about the left
  have h4 : ∀ {u v : ℝ}, 0 < u → u < v → Real.log u < Real.log v := fun hu huv =>
    Real.log_lt_log hu huv
  obtain ⟨Ξ, hΞ, hin, hout⟩ := exists_supportedFamily_graphs
    (σ := fun z => σ (z.1 + Real.pi, z.2) - Real.pi)
    ((hσ.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)).sub contDiff_const)
    (fun y => by simp [hσ0]) (p := fun x => 4 * Real.sinh x / η)
    ((contDiff_const.mul Real.contDiff_sinh).div_const η) (by simp)
    (h4 (by norm_num : (0 : ℝ) < 9 / 20) (by norm_num : (9 / 20 : ℝ) < 1 / 2))
    (Real.log_neg (by norm_num) (by norm_num) : Real.log (1 / 2) < 0)
    (Real.log_pos (by norm_num) : 0 < Real.log 10)
    (h4 (by norm_num) (by norm_num : (10 : ℝ) < 11))
    (show Real.pi / 6 < Real.pi / 5 by linarith [Real.pi_pos])
    (show Real.pi / 5 < Real.pi / 4 by linarith [Real.pi_pos])
  set V : Set (ℝ × ℝ) := Ioo (Real.log (9 / 20)) (Real.log 11) ×ˢ Ioo (-(Real.pi / 4)) (Real.pi / 4)
    with hV
  set e : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm with he
  have heV : e '' V = {z : ℂ | (z.re, z.im) ∈ V} := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa [he] using hp
    · intro hz
      exact ⟨(z.re, z.im), hz, Complex.ext (by simp [he]) (by simp [he])⟩
  set φ : ℂ → ℂ := fun z => -Complex.exp z with hφ
  have hVπ : ∀ z ∈ e '' V, -Real.pi < z.im ∧ z.im ≤ Real.pi := fun z hz => by
    rw [heV] at hz
    constructor <;> linarith [hz.2.1, hz.2.2, Real.pi_pos]
  obtain ⟨R, hR, hRφ⟩ := (isSupportedFamily_equiv e hΞ).exists_conj (φ := φ)
    (e.toHomeomorph.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo))
    (Complex.contDiff_exp.neg.contDiffOn) (fun z hz w hw h =>
      Complex.exp_inj_of_neg_pi_lt_of_le_pi (hVπ z hz).1 (hVπ z hz).2 (hVπ w hw).1 (hVπ w hw).2
        (neg_injective h)) fun z _ => by
      have hd := (Complex.hasDerivAt_exp z).neg.complexToReal_fderiv.fderiv
      rw [show φ = -Complex.exp from rfl, hd]
      refine bijective_iff_has_inverse.2 ⟨fun w => (-Complex.exp z)⁻¹ * w, fun w => ?_, fun w => ?_⟩
      · simp [Complex.exp_ne_zero]
      · simp [Complex.exp_ne_zero]
  have hφn : ∀ z : ℂ, ‖φ z‖ = Real.exp z.re := fun z => by rw [hφ, norm_neg, Complex.norm_exp]
  have hφre : ∀ z : ℂ, -(φ z).re = Real.exp z.re * Real.cos z.im := fun z => by
    rw [hφ, Complex.neg_re, neg_neg, Complex.exp_re]
  have hφim : ∀ z : ℂ, |(φ z).im| = Real.exp z.re * |Real.sin z.im| := fun z => by
    rw [hφ, Complex.neg_im, abs_neg, Complex.exp_im, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hφV : φ '' (e '' V) ⊆ {v | 2 / 5 < ‖v‖ ∧ ‖v‖ < 12 ∧ |v.im| < -v.re} := by
    rintro _ ⟨z, hz, rfl⟩
    rw [heV] at hz
    have h1 := (Real.log_lt_iff_lt_exp (by norm_num)).1 hz.1.1
    have h2 := (Real.lt_log_iff_exp_lt (by norm_num)).1 hz.1.2
    refine ⟨by rw [hφn]; linarith, by rw [hφn]; linarith, ?_⟩
    rw [hφre, hφim]
    exact mul_lt_mul_of_pos_left (abs_sin_lt_cos (abs_lt.2 hz.2)) (Real.exp_pos _)
  have hsub : {v : ℂ | 2 / 5 < ‖v‖ ∧ ‖v‖ < 12 ∧ |v.im| < -v.re} ⊆ ring := fun v hv => ⟨hv.1, hv.2.1⟩
  obtain ⟨R', hR', hinv⟩ := hR.exists_inverse
  obtain ⟨hR1, hR2, hR3, C, hC, hCV, hid⟩ := hR'
  obtain ⟨Φ, hΦ⟩ := hκ.exists_ambientIsotopy (hCV.trans (hφV.trans hsub))
    ⟨hR1, hR2, hR3, C, hC, Subset.rfl, hid⟩
  -- where the circles are not
  have hoff' : ∀ i (v : ℂ), 9 / 20 ≤ ‖v‖ → ‖v‖ ≤ 11 → κ v ∈ range (a i) → 2 * |v.im| < -v.re :=
    fun i v h1 h2 hv => not_le.1 fun h => disjoint_left.1 (hoff i) hv ⟨v, ⟨h1, h2, h⟩, rfl⟩
  have hoffz : ∀ i (z : ℂ), 9 / 20 ≤ Real.exp z.re → Real.exp z.re ≤ 11 → Real.pi / 6 ≤ |z.im| →
      |z.im| ≤ Real.pi → κ (φ z) ∉ range (a i) := fun i z h1 h2 h3 h4 hz => by
    have h := hoff' i (φ z) (by rwa [hφn]) (by rwa [hφn]) hz
    rw [hφre, hφim] at h
    have := mul_le_mul_of_nonneg_left (cos_le_two_mul_abs_sin h3 h4) (Real.exp_pos z.re).le
    linarith
  have hturn : ∀ x s : ℝ, φ (e (x, s - Real.pi)) = Complex.exp (x + s * Complex.I) := fun x s => by
    rw [show e (x, s - Real.pi) = x + s * Complex.I - Real.pi * Complex.I from
      Complex.ext (by simp [he]) (by simp [he])]
    show -Complex.exp _ = _
    rw [Complex.exp_sub_pi_mul_I, neg_neg]
  have hkey : ∀ i, ∀ w ∈ slideRing,
      (κ (R 1 w) ∈ range (a i) ↔ κ (‖w‖⁻¹ • w) ∈ range (a i)) := fun i w hw => by
    have hw0 : w ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num) hw.1)
    obtain ⟨z, hzπ, rfl⟩ : ∃ z : ℂ, (-Real.pi < z.im ∧ z.im ≤ Real.pi) ∧ φ z = w :=
      ⟨Complex.log (-w), ⟨Complex.neg_pi_lt_log_im _, Complex.log_im_le_pi _⟩, by
        show -Complex.exp _ = w
        rw [Complex.exp_log (neg_ne_zero.2 hw0), neg_neg]⟩
    have hzabs : |z.im| ≤ Real.pi := abs_le.2 ⟨hzπ.1.le, hzπ.2⟩
    obtain ⟨hw1, hw2⟩ := hw
    rw [hφn] at hw1 hw2
    have hunit : ‖φ z‖⁻¹ • φ z = φ (z.im * Complex.I) := by
      have h := Complex.exp_add (z.re : ℂ) (z.im * Complex.I)
      rw [Complex.re_add_im] at h
      rw [hφn, hφ, smul_neg, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_exp, h,
        inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
    rw [hunit]
    have hfar : Real.pi / 6 ≤ |z.im| → κ (φ (z.im * Complex.I)) ∉ range (a i) := fun h =>
      hoffz i _ (by simp; norm_num) (by simp) (by simpa using h) (by simpa using hzabs)
    have hesymm : e.symm z = (z.re, z.im) := by simp [he]
    by_cases hz : |z.im| < Real.pi / 4
    · have hzV : z ∈ e '' V := by
        rw [heV]
        exact ⟨⟨(Real.log_lt_iff_lt_exp (by norm_num)).2 (by linarith),
          (Real.lt_log_iff_exp_lt (by norm_num)).2 (by linarith)⟩, abs_lt.1 hz⟩
      rw [hRφ 1 z hzV]
      have hlo : Real.log (1 / 2) ≤ z.re := (Real.log_le_iff_le_exp (by norm_num)).2 hw1.le
      have hhi : z.re ≤ Real.log 10 := (Real.le_log_iff_exp_le (by norm_num)).2 hw2.le
      by_cases hz' : |z.im| ≤ Real.pi / 5
      · obtain ⟨x', hx', hΞ1⟩ := hin z.re ⟨hlo, hhi⟩ z.im (abs_le.1 hz')
        rw [hesymm, hΞ1]
        have h1 : |4 * Real.sinh x'| ≤ 1 := by
          rw [abs_div, abs_of_pos hη, div_lt_one hη] at hx'
          exact (hx'.trans hη1).le
        have h2 := roundBand_sinh κ (σ (z.im + Real.pi, 4 * Real.sinh x' / η)) h1
        have h3 := hGσ (z.im + Real.pi, 4 * Real.sinh x' / η) hx'
        rw [show η * (z.im + Real.pi, 4 * Real.sinh x' / η).2 = 4 * Real.sinh x' from
          mul_div_cancel₀ _ hη.ne', hG, h2] at h3
        rw [hturn, ← h3, hrad.mem_iff i _ hx', show φ (z.im * Complex.I) =
          Complex.exp ((z.im + Real.pi : ℝ) * Complex.I) by
            rw [Complex.ofReal_add, add_mul, Complex.exp_add_pi_mul_I]]
        show G (z.im + Real.pi, 0) ∈ range (a i) ↔ _
        rw [hG0]
      · have h1 := hout z.re ⟨(h4 (by norm_num) (by norm_num)).trans_le hlo,
          hhi.trans_lt (h4 (by norm_num) (by norm_num))⟩ z.im (abs_lt.1 hz) (not_le.1 hz')
        have h2 := hΞ.mapsTo 1 (heV.subset hzV)
        have h3 := abs_lt.2 h2.2
        rw [hesymm]
        refine iff_of_false (hoffz i _ ?_ ?_ ?_ ?_) (hfar (by linarith [Real.pi_pos]))
        · simpa [he] using ((Real.log_lt_iff_lt_exp (by norm_num)).1 h2.1.1).le
        · simpa [he] using ((Real.lt_log_iff_exp_lt (by norm_num)).1 h2.1.2).le
        · simpa [he] using h1.le
        · simp only [he, Complex.equivRealProdCLM_symm_apply_im]
          linarith [Real.pi_pos]
    · have h1 : φ z ∉ φ '' (e '' V) := by
        rintro ⟨y, hy, hyz⟩
        have := Complex.exp_inj_of_neg_pi_lt_of_le_pi (hVπ y hy).1 (hVπ y hy).2 hzπ.1 hzπ.2
          (neg_injective hyz)
        rw [heV] at hy
        exact hz (this ▸ abs_lt.2 hy.2)
      rw [hR.eq_of_notMem 1 h1]
      exact iff_of_false (hoffz i z (by linarith) (by linarith) (by linarith [Real.pi_pos]) hzabs)
        (hfar (by linarith [Real.pi_pos]))
  have hΦR : ∀ w ∈ slideRing, Φ.map 1 (κ (R 1 w)) = κ w := fun w hw => by
    rw [hΦ 1 _ ((hR.mono (hφV.trans hsub)).mapsTo 1 ⟨by linarith [hw.1], by linarith [hw.2]⟩),
      (hinv 1 w).1]
  refine ⟨C, hC, hCV.trans hφV, Φ, fun i => ⟨{v | ‖v‖ = 1 ∧ κ v ∈ range (a i)}, ?_,
    fun v hv => mem_sphere_zero_iff_norm.2 hv.1, fun v hv => ?_, ?_⟩⟩
  · have hfin : (Icc (-Real.pi) Real.pi ∩ {s | G (s, 0) ∈ range (a i)}).Finite := by
      refine (isCompact_Icc.inter_right ((isCompact_range
        (ha i).contMDiff.continuous).isClosed.preimage
          (hGb.contMDiff.continuous.comp (by fun_prop)))).finite ?_
      rw [isDiscrete_iff_nhdsNE]
      intro x hx
      rw [← empty_mem_iff_bot]
      refine mem_inf_of_inter (sdiff_mem_nhdsWithin_compl (hrad.discrete i x hx.2) _)
        (mem_principal_self _) ?_
      rintro y ⟨⟨h1, h2⟩, -, h3⟩
      exact h2 (h1 h3)
    refine (hfin.image fun s : ℝ => Complex.exp (s * Complex.I)).subset fun v hv => ?_
    have h := Complex.norm_mul_exp_arg_mul_I v
    rw [hv.1, Complex.ofReal_one, one_mul] at h
    exact ⟨v.arg, ⟨⟨(Complex.neg_pi_lt_arg v).le, Complex.arg_le_pi v⟩, by
      show G (v.arg, 0) ∈ range (a i)
      rw [hG0, h]
      exact hv.2⟩, h⟩
  · have h := hoff' i v (by rw [hv.1]; norm_num) (by rw [hv.1]; norm_num) hv.2
    linarith [abs_nonneg v.im]
  · ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, w, hw, hwy⟩
      have hw0 : 0 < ‖w‖ := lt_trans (by norm_num) hw.1
      have h : κ (R 1 w) = y := (Φ.map 1).injective ((hΦR w hw).trans hwy)
      refine ⟨w, ⟨hw, ‖w‖, hw0, ‖w‖⁻¹ • w, ⟨?_, (hkey i w hw).1 (h ▸ hy)⟩, ?_⟩, hwy⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
      · rw [smul_smul, mul_inv_cancel₀ hw0.ne', one_smul]
    · rintro ⟨_, ⟨hw, r, hr, v, ⟨hv1, hv2⟩, rfl⟩, rfl⟩
      have hn : ‖r • v‖ = r := by rw [norm_smul, hv1, mul_one, Real.norm_of_nonneg hr.le]
      refine ⟨⟨_, (hkey i _ hw).2 ?_, hΦR _ hw⟩, _, hw, rfl⟩
      rwa [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

end FurtherProofs.KuperbergFramed
