/-
Pushes of the middle circle of a band.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.SidePush
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates

/-!
# Pushes of the middle circle of a band

The middle circle of a band of a Riemann surface, pushed a little along a field that crosses it, is
a closed curve of the band on one side of the circle, close to it in the coordinates.

## Main results

* `FloerAnalysis.TriangleSpinClass.exists_annulus`: a band in the plane.
* `FloerAnalysis.TriangleSpinClass.eventually_push_band`: the pushed circle.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function FloerAnalysis.Isotopy FloerAnalysis.TransverseField

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}

/-- Polar coordinates about the unit circle of radius `2`. -/
def polar (q : ℝ × ℝ) : ℂ := (2 + q.2) * Complex.exp (q.1 * Complex.I)

/-- The polar coordinates are smooth. -/
theorem contDiff_polar : ContDiff ℝ ∞ polar := by
  unfold polar
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact (contDiff_const.add h2).mul (h1.mul contDiff_const).cexp

/-- **A band in the plane**: its coordinates are polar coordinates of an annulus. -/
theorem exists_annulus (hG : IsBand G) : ∃ ψ : S → ℂ, ∀ q : ℝ × ℝ, |q.2| < 1 →
    ψ (G q) = polar q ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ (G q) := by
  classical
  let ψ : S → ℂ := fun p => if h : ∃ q : ℝ × ℝ, |q.2| < 1 ∧ G q = p then polar h.choose else 0
  have hψ : ∀ q : ℝ × ℝ, |q.2| < 1 → ψ (G q) = polar q := fun q hq => by
    have h : ∃ q' : ℝ × ℝ, |q'.2| < 1 ∧ G q' = G q := ⟨q, hq, rfl⟩
    obtain ⟨h2, k, hk⟩ := hG.injective _ _ h.choose_spec.1 hq h.choose_spec.2
    show (if h : ∃ q' : ℝ × ℝ, |q'.2| < 1 ∧ G q' = G q then polar h.choose else 0) = _
    rw [dif_pos h, polar, polar, h2, sub_eq_iff_eq_add.1 hk]
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
    push_cast
    ring
  refine ⟨ψ, fun q hq => ⟨hψ q hq, ?_⟩⟩
  obtain ⟨Φ, hqΦ, hΦ⟩ := hG.isLocalDiffeomorphAt q hq
  have hmem : G q ∈ Φ.target := hΦ hqΦ ▸ Φ.map_source hqΦ
  have hs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ Φ.symm (G q) :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hmem)
  have hsq : Φ.symm (G q) = q := by rw [hΦ hqΦ]; exact Φ.left_inv hqΦ
  refine (contDiff_polar.contMDiff.contMDiffAt.comp (G q) hs).congr_of_eventuallyEq ?_
  have hopen : IsOpen {q : ℝ × ℝ | |q.2| < 1} := isOpen_lt (by fun_prop) continuous_const
  filter_upwards [hs.continuousAt.preimage_mem_nhds (hopen.mem_nhds (hsq.symm ▸ hq)),
    Φ.open_target.mem_nhds hmem] with p hp hpt
  have e : G (Φ.symm p) = p := (hΦ (Φ.map_target hpt)).trans (Φ.right_inv hpt)
  conv_lhs => rw [← e]
  exact hψ _ hp

/-- The derivative of the polar coordinates on the middle circle. -/
theorem fderiv_polar (t : ℝ) (v : ℝ × ℝ) : fderiv ℝ polar (t, 0) v =
    (v.2 + 2 * v.1 * Complex.I : ℂ) * Complex.exp (t * Complex.I) := by
  have h1 : HasDerivAt (fun s : ℝ => polar ((t, 0) + s • v)) (fderiv ℝ polar (t, 0) v) 0 := by
    have hl : HasDerivAt (fun s : ℝ => ((t, 0) : ℝ × ℝ) + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ((t, 0) : ℝ × ℝ)
    exact (contDiff_polar.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
      (by simp)
  have hc : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => ((a + s * b : ℝ) : ℂ)) (b : ℂ) 0 := fun a b => by
    have h : HasDerivAt (fun s : ℝ => a + s * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    exact h.ofReal_comp
  have h2 := ((hc 0 v.2).const_add (2 : ℂ)).mul (((hc t v.1).mul_const Complex.I).cexp)
  refine h1.unique ((h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  · simp
    ring
  · simp [polar]

/-- The derivative of the drawing of a band on a vector of the band. -/
theorem mfderiv_annulus {ψ : S → ℂ} (hG : IsBand G)
    (hψ : ∀ q : ℝ × ℝ, |q.2| < 1 → ψ (G q) = polar q ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ (G q))
    (t : ℝ) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (G (t, 0)) : ℂ →L[ℝ] ℂ) (bandDeriv G (t, 0) v) =
      (v.2 + 2 * v.1 * Complex.I : ℂ) * Complex.exp (t * Complex.I) := by
  have h0 : |((t, 0) : ℝ × ℝ).2| < 1 := by simp
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ψ ∘ G) (t, 0) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (G (t, 0))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (t, 0)) :=
    mfderiv_comp (t, 0) ((hψ _ h0).2.mdifferentiableAt (by simp))
      (hG.contMDiff.mdifferentiableAt (by simp))
  have hopen : IsOpen {q : ℝ × ℝ | |q.2| < 1} := isOpen_lt (by fun_prop) continuous_const
  have h3 : fderiv ℝ (ψ ∘ G) (t, 0) = fderiv ℝ polar (t, 0) := Filter.EventuallyEq.fderiv_eq (by
    filter_upwards [hopen.mem_nhds h0] with q hq using (hψ q hq).1)
  rw [mfderiv_eq_fderiv, h3] at h1
  exact (congrArg (fun K : ℝ × ℝ →L[ℝ] ℂ => K v) h1).symm.trans (fderiv_polar t v)

variable [RiemannSurface S] {Φ : ℝ → S → S} {V : S → ℂ}

/-- **The side of the push**: the points of the middle circle move to the side of the field. -/
theorem eventually_side_push (hG : IsBand G) {ψ : S → ℂ}
    (hψ : ∀ q : ℝ × ℝ, |q.2| < 1 → ψ (G q) = polar q ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ (G q))
    (hΦ : IsPush Φ V) {o : ℝ} {t : ℝ} {v : ℝ × ℝ} (hv : V (G (t, 0)) = bandDeriv G (t, 0) v)
    (ho : 0 < o * v.2) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), G (t, 0)), z.1 ≠ 0 →
      0 < z.1 * o * (‖ψ (Φ z.1 z.2)‖ ^ 2 - ‖ψ z.2‖ ^ 2) := by
  have h0 : |((t, 0) : ℝ × ℝ).2| < 1 := by simp
  have hs := (hψ _ h0).2
  set w : ℂ := (v.2 + 2 * v.1 * Complex.I : ℂ) * Complex.exp (t * Complex.I)
  have hw : w = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (G (t, 0)) : ℂ →L[ℝ] ℂ) (V (G (t, 0))) := by
    rw [hv, mfderiv_annulus hG hψ]
  have hq := FloerTheory.AbsoluteGrading.tendsto_pushQuotient hΦ (hs.of_le (by simp)) hw
  have hψc : Tendsto (fun z : ℝ × S => ψ z.2) ((𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 (G (t, 0)))
      (𝓝 (ψ (G (t, 0)))) := hs.continuousAt.tendsto.comp tendsto_snd
  have hz0 : Tendsto (fun z : ℝ × S => (z.1 : ℂ)) ((𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 (G (t, 0))) (𝓝 0) := by
    have h : Tendsto (fun z : ℝ × S => z.1) ((𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 (G (t, 0))) (𝓝 0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    exact ((Complex.continuous_ofReal.tendsto 0).comp h).trans_eq (by simp)
  -- the limit of the quotient of the squares
  have hlim : Tendsto (fun z : ℝ × S => o * (conj (2 * ψ z.2 + z.1 *
      (z.1⁻¹ • (ψ (Φ z.1 z.2) - ψ z.2))) * (z.1⁻¹ • (ψ (Φ z.1 z.2) - ψ z.2))).re)
      ((𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 (G (t, 0))) (𝓝 (o * (conj (2 * ψ (G (t, 0)) + 0 * w) * w).re)) :=
    ((Complex.continuous_re.tendsto _).comp (((Complex.continuous_conj.tendsto _).comp
      ((hψc.const_mul 2).add (hz0.mul hq))).mul hq)).const_mul o
  have hval : o * (conj (2 * ψ (G (t, 0)) + 0 * w) * w).re = 4 * (o * v.2) := by
    have he : conj (Complex.exp (t * Complex.I)) * Complex.exp (t * Complex.I) = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I]
      simp
    have e : conj (2 * ψ (G (t, 0)) + 0 * w) * w =
        ((4 * v.2 : ℝ) : ℂ) + (8 * v.1 : ℝ) * Complex.I := by
      rw [(hψ _ h0).1]
      simp only [polar, w, zero_mul, add_zero, map_mul, map_ofNat, Complex.ofReal_zero]
      push_cast
      linear_combination (4 * v.2 + 8 * v.1 * Complex.I : ℂ) * he
    rw [e]
    simp
    ring
  rw [hval] at hlim
  have hev := hlim.eventually_const_lt (by linarith : (0 : ℝ) < 4 * (o * v.2))
  rw [nhds_prod_eq]
  rw [eventually_prod_iff] at hev ⊢
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hev
  refine ⟨fun u => u ≠ 0 → P u, eventually_nhdsWithin_iff.1 hP, Q, hQ, fun {u} hu {x} hx hu0 => ?_⟩
  have h := hPQ (hu hu0) hx
  simp only [Complex.real_smul] at h
  set D := ψ (Φ u x) - ψ x
  have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu0
  have e1 : (u : ℂ) * (((u⁻¹ : ℝ) : ℂ) * D) = D := by
    rw [Complex.ofReal_inv]
    field_simp
  rw [e1] at h
  have e2 : ‖ψ (Φ u x)‖ ^ 2 - ‖ψ x‖ ^ 2 = u * (conj (2 * ψ x + D) * (((u⁻¹ : ℝ) : ℂ) * D)).re := by
    rw [← Complex.re_ofReal_mul, show (u : ℂ) * (conj (2 * ψ x + D) * (((u⁻¹ : ℝ) : ℂ) * D)) =
      conj (2 * ψ x + D) * D by linear_combination conj (2 * ψ x + D) * e1,
      show ψ (Φ u x) = ψ x + D by simp only [D]; ring, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, Complex.mul_re]
    ring
  rw [e2, show u * o * (u * (conj (2 * ψ x + D) * (((u⁻¹ : ℝ) : ℂ) * D)).re) =
    u ^ 2 * (o * (conj (2 * ψ x + D) * (((u⁻¹ : ℝ) : ℂ) * D)).re) by ring]
  exact mul_pos (by positivity) h

/-- **The pushed middle circle** in the coordinates of the band: it is close to the middle circle,
on the side of the field. -/
theorem eventually_push_band (hG : IsBand G) (hΦ : IsPush Φ V) {o : ℝ}
    (hV : ∀ t, ∃ v : ℝ × ℝ, V (G (t, 0)) = bandDeriv G (t, 0) v ∧ 0 < o * v.2) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (0 : ℝ), u ≠ 0 → ∃ T D : ℝ → ℝ, Continuous T ∧ Continuous D ∧
      (∀ t, T (t + 2 * π) = T t + 2 * π) ∧ Periodic D (2 * π) ∧
      ∀ t, |D t| < ε ∧ 0 < u * o * D t ∧ Φ u (G (t, 0)) = G (T t, D t) := by
  obtain ⟨ψ, hψ⟩ := exists_annulus hG
  have h0 : ∀ t : ℝ, |((t, 0) : ℝ × ℝ).2| < 1 := fun t => by simp
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  set C : Set S := (fun t : ℝ => G (t, 0)) '' Icc 0 (2 * π)
  have hC : IsCompact C := isCompact_Icc.image (hG.contMDiff.continuous.comp (by fun_prop))
  have hCmem : ∀ t, G (t, 0) ∈ C := fun t => by
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 t
    refine ⟨toIcoMod Real.two_pi_pos 0 t, ⟨hmem.1, by linarith [hmem.2]⟩, ?_⟩
    conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t, zsmul_eq_mul]
    exact (hG.periodic_int _ _ _).symm
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ p ∈ C, (u ≠ 0 → 0 < u * o * (‖ψ (Φ u p)‖ ^ 2 - ‖ψ p‖ ^ 2)) ∧
      (∃ q : ℝ × ℝ, |q.2| < ε' ∧ G q = Φ u p) ∧ ‖ψ (Φ u p) - ψ p‖ < 1 := by
    refine hC.eventually_forall_of_forall_eventually
      (P := fun u p => (u ≠ 0 → 0 < u * o * (‖ψ (Φ u p)‖ ^ 2 - ‖ψ p‖ ^ 2)) ∧
        (∃ q : ℝ × ℝ, |q.2| < ε' ∧ G q = Φ u p) ∧ ‖ψ (Φ u p) - ψ p‖ < 1) ?_
    rintro _ ⟨t, -, rfl⟩
    obtain ⟨v, hv, hov⟩ := hV t
    have hΦc : ContinuousAt (fun z : ℝ × S => Φ z.1 z.2) (0, G (t, 0)) := hΦ.continuous.continuousAt
    refine (eventually_side_push hG hψ hΦ hv hov).and (Filter.Eventually.and ?_ ?_)
    · obtain ⟨Ψ, hqΨ, hΨ⟩ := hG.isLocalDiffeomorphAt (t, 0) (h0 t)
      have hopen : IsOpen {q : ℝ × ℝ | |q.2| < ε'} := isOpen_lt (by fun_prop) continuous_const
      have ho := Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (hopen.inter Ψ.open_source) inter_subset_right
      filter_upwards [hΦc.preimage_mem_nhds (ho.mem_nhds ⟨(t, 0), ⟨by simpa using hε'0, hqΨ⟩, by
        show Ψ (t, 0) = Φ 0 (G (t, 0))
        rw [hΦ.apply_zero, hΨ hqΨ]⟩)] with z hz
      obtain ⟨q, hq, e⟩ := hz
      exact ⟨q, hq.1, (hΨ hq.2).trans e⟩
    · have hs := (hψ _ (h0 t)).2.continuousAt
      have h1 : ContinuousAt (fun z : ℝ × S => ψ (Φ z.1 z.2) - ψ z.2) (0, G (t, 0)) := by
        refine ContinuousAt.sub (ContinuousAt.comp_of_eq (g := ψ) hs hΦc (hΦ.apply_zero _))
          (ContinuousAt.comp_of_eq (g := ψ) hs continuousAt_snd rfl)
      have h2 := h1.norm.eventually_lt_const (u := 1) (by simp [hΦ.apply_zero])
      exact h2
  filter_upwards [hev] with u hu hu0
  set f : ℝ → ℂ := fun t => ψ (Φ u (G (t, 0)))
  have hf : ∀ t, ∃ q : ℝ × ℝ, |q.2| < ε' ∧ G q = Φ u (G (t, 0)) ∧ f t = polar q := fun t => by
    obtain ⟨q, hq, e⟩ := (hu _ (hCmem t)).2.1
    exact ⟨q, hq, e, by rw [← (hψ q (hq.trans_le (min_le_right _ _))).1, e]⟩
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => by
    obtain ⟨q, hq, e, -⟩ := hf t
    have h1 := (hψ q (hq.trans_le (min_le_right _ _))).2.continuousAt
    rw [e] at h1
    exact ContinuousAt.comp (g := ψ) (f := fun t => Φ u (G (t, 0))) h1 (hΦ.continuous.comp
      (continuous_const.prodMk (hG.contMDiff.continuous.comp (by fun_prop)))).continuousAt
  have hfp : ∀ t, f (t + 2 * π) = f t := fun t => by simp only [f, hG.periodic]
  set g : ℝ → ℂ := fun t => f t * Complex.exp (-(t : ℂ) * Complex.I)
  have hgc : Continuous g := hfc.mul (by fun_prop)
  have hexp : ∀ t : ℝ, Complex.exp (t * Complex.I) * Complex.exp (-(t : ℂ) * Complex.I) = 1 :=
    fun t => by rw [← Complex.exp_add]; simp
  have hg : ∀ t, g t ∈ Complex.slitPlane := fun t => by
    have h1 : ‖f t - polar (t, 0)‖ < 1 := by
      rw [← (hψ _ (h0 t)).1]
      exact (hu _ (hCmem t)).2.2
    have h2 : g t - 2 = (f t - polar (t, 0)) * Complex.exp (-(t : ℂ) * Complex.I) := by
      simp only [g, polar]
      push_cast
      linear_combination 2 * hexp t
    have h3 : ‖g t - 2‖ < 1 := by
      rw [h2, norm_mul, show (-(t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; rfl,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact h1
    refine Or.inl ?_
    have := (abs_le.1 ((Complex.abs_re_le_norm (g t - 2)).trans h3.le)).1
    simp at this
    linarith
  refine ⟨fun t => t + (g t).arg, fun t => ‖f t‖ - 2, ?_, hfc.norm.sub continuous_const,
    fun t => ?_, fun t => by simp only [hfp], fun t => ?_⟩
  · exact continuous_id.add (continuous_iff_continuousAt.2 fun t =>
      (Complex.continuousAt_arg (hg t)).comp hgc.continuousAt)
  · have : g (t + 2 * π) = g t := by
      simp only [g, hfp]
      congr 1
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, ?_⟩
      push_cast
      ring
    simp only [this]
    ring
  · obtain ⟨q, hq, e, he⟩ := hf t
    have hq1 : |q.2| < 1 := hq.trans_le (min_le_right _ _)
    have hn : ‖f t‖ = 2 + q.2 := by
      rw [he, polar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        show (2 + (q.2 : ℂ)) = ((2 + q.2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [(abs_lt.1 hq1).1])]
    have hD : ‖f t‖ - 2 = q.2 := by rw [hn]; ring
    beta_reduce
    refine ⟨by rw [hD]; exact hq.trans_le (min_le_left _ _), ?_, ?_⟩
    · have h1 := (hu _ (hCmem t)).1 hu0
      have h2 : ‖ψ (G (t, 0))‖ = 2 := by
        rw [(hψ _ (h0 t)).1, polar, norm_mul, Complex.norm_exp_ofReal_mul_I]
        simp
      rw [h2, show ψ (Φ u (G (t, 0))) = f t from rfl, hn] at h1
      rw [hD]
      have h3 : (2 + q.2) ^ 2 - 2 ^ 2 = q.2 * (4 + q.2) := by ring
      rw [h3, ← mul_assoc] at h1
      exact pos_of_mul_pos_left h1 (by linarith [(abs_lt.1 hq1).1])
    · rw [← e, hD]
      have h1 : g t = (2 + q.2 : ℝ) * Complex.exp ((q.1 - t : ℝ) * Complex.I) := by
        simp only [g, he, polar]
        rw [mul_assoc, ← Complex.exp_add]
        push_cast
        ring_nf
      have h2 : Complex.exp ((g t).arg * Complex.I) = Complex.exp ((q.1 - t : ℝ) * Complex.I) := by
        have h3 := Complex.norm_mul_exp_arg_mul_I (g t)
        have h4 : ‖g t‖ = 2 + q.2 := by
          rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [(abs_lt.1 hq1).1])]
        rw [h4] at h3
        conv_rhs at h3 => rw [h1]
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith [(abs_lt.1 hq1).1])) h3
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
      have h5 : (g t).arg = q.1 - t + k * (2 * π) := by
        have h6 := congrArg Complex.im hk
        simpa using h6
      rw [h5, show t + (q.1 - t + k * (2 * π)) = q.1 + k * (2 * π) by ring, hG.periodic_int]

end FloerAnalysis.TriangleSpinClass

end
