/-
Necks in a tube.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CollarPlane
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.TubePiece
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Necks in a tube

A tube joins two holes of a cut cylinder.  It contains a neck around its middle, and the neck around
the hole which remains.

## Main results

* `FurtherProofs.PropertyP.exists_outerNeck`: the neck in the middle of the tube.
* `FurtherProofs.PropertyP.exists_innerNeck`: the neck around the hole which remains.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Manifold Module TopologicalSpace
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b E : N → ℂ} {r δ : ℝ}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}
  (H : IsStack a b [(0, E)])
  {e : Fin 4 → (p : Circle × N) → TangentSpace ((𝓡 1).prod (𝓡 3)) p}
  (he : IsLocalFrameOn ((𝓡 1).prod (𝓡 3)) (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))
    ∞ e univ)
  (hev : ∀ p : ℝ × N, IsPlaneAt (cylinderFrame f) e (v p.2) (complexMatrix (Circle.exp p.1))
    (fun p => (Circle.exp p.1, p.2)) p)
  {K : SurfaceNeck} {J : K × ℝ → N} (hJ : IsCollar E J r)
  (h : IsProductCollar J r K.normal K.tangent f v a b)
  (ha : ∀ s, a (J (s, 0)) = K.left s) (hb : ∀ s, b (J (s, 0)) = K.right s)

include hev hJ h ha hb

/-- A neck in the tube is given by a map `(u, η)` from the annulus to the product of the circle and
an interval. -/
theorem exists_neck_of_plane {u : ℂ → Circle} {η : ℂ → ℝ} {B : ℂ → Matrix (Fin 2) (Fin 2) ℝ}
    {c k : ℂ → ℂ} {A : Set ℂ} (hA : A = {z | Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1})
    (hγ : ∀ z ∈ A, ∃ γ : ℂ → ℂ, ContDiffAt ℝ ∞ γ z ∧
      (∀ᶠ w in 𝓝 z, u w = Circle.exp (γ w).re ∧ η w = (γ w).im) ∧
      B z = planeDeriv γ z * complexMatrix (u z))
    (hη : ∀ z ∈ A, |η z| < r)
    (hu : ∀ z ∈ A, 0 < (u z : ℂ).re ∨ Real.cos (δ / 4) < Real.cos (η z + 2 * δ))
    (hinj : ∀ z ∈ A, ∀ w ∈ A, u z = u w → η z = η w → z = w)
    (hB : ∀ z ∈ A, 0 < (B z).det ∧ 0 ≤ (B z * complexMatrix (conj (c z * c z))).trace)
    (hc : ∀ z ∈ A, ContDiffAt ℝ ∞ c z ∧ c z ≠ 0) (hk : ContinuousOn k A)
    (hF : ∀ z ∈ A, 0 < (holeFunction (u z : ℂ).im (Complex.exp (η z * Complex.I)) * u z *
      conj (k z ^ 2 * z)).re) :
    ∃ m : K.piece → (isLabelling_tube H δ).piece finrank_tube he,
      (∀ x, (isLabelling_tube H δ).base finrank_tube he (m x) =
        (u (K.plane x), J ((K.base x).2, η (K.plane x)))) ∧ Piece.IsPart m ∧
      Piece.CarriesField m (fun x => normalField K.normal (K.base x).2)
        fun x => v ((isLabelling_tube H δ).base finrank_tube he x).2 := by
  have hAK : ∀ p ∈ K.region, p.1 ∈ A := fun p hp => hA ▸ hp
  have hE : ∀ p ∈ K.region, E (J (p.2, η p.1)) = Complex.exp (η p.1 * Complex.I) := fun p hp =>
    hJ.apply_eq p.2 _ (abs_lt.1 (hη _ (hAK p hp)))
  have hc' : ∀ p ∈ K.region, ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun p => c p.1) p :=
    fun p hp => (hc _ (hAK p hp)).1.comp_contMDiffAt contMDiffAt_fst
  refine IsLabelling.exists_map_of_plane (hA := K.isLabelling) (hE := SurfaceNeck.finrank_neck)
    (he := K.isLocalFrameOn) (hA' := isLabelling_tube H δ)
    (g := fun p : ℂ × K => (u p.1, J (p.2, η p.1))) (B := fun p => B p.1)
    (s := fun p => normalField K.normal p.2) (s' := fun p => v p.2) (c := fun p => c p.1)
    (a := ![fun p => k p.1, fun _ => 1]) (fun p hp => ⟨?_, fun h0 => ?_⟩) ?_
    (fun p _ => K.isStableFrame.normal_mul_self p.2)
    (fun p hp => ?_) (fun p hp q hq hpq => ?_) (fun p hp => (hB _ (hAK p hp)).1)
    (fun p hp => (hc' p hp).contMDiffWithinAt) (fun p hp => (hc _ (hAK p hp)).2)
    (fun p hp => (hB _ (hAK p hp)).2) (fun p hp => h.field_eq p.2 _ (abs_lt.1 (hη _ (hAK p hp))))
    (Fin.forall_fin_two.2 ⟨?_, continuousOn_const⟩)
    (Fin.forall_fin_two.2 ⟨fun p hp => ?_, fun p hp => ?_⟩)
  · refine (hu _ (hAK p hp)).imp_right fun h1 => ?_
    rw [hE p hp, ← Complex.exp_add]
    convert h1 using 1
    rw [← Complex.exp_ofReal_mul_I_re]
    push_cast
    ring_nf
  · have h1 := hF _ (hAK p hp)
    rw [← hE p hp, h0] at h1
    simp at h1
  · exact (K.isStableFrame.contMDiff_normalField.comp contMDiff_snd).contMDiffOn
  · obtain ⟨γ, hγ1, hγ2, hγ3⟩ := hγ _ (hAK p hp)
    have h0 := hγ2.self_of_nhds
    have h1 := hη _ (hAK p hp)
    have h2 := h.isPlaneAt_plane hJ hγ1 (h0.2 ▸ h1) p.2
    have h3 := hev ((γ p.1).re, J (p.2, (γ p.1).im))
    rw [← h0.1, h.field_eq p.2 _ (abs_lt.1 (h0.2 ▸ h1))] at h3
    rw [hγ3]
    refine (IsPlaneAt.comp (g := fun p : ℂ × K => ((γ p.1).re, J (p.2, (γ p.1).im))) (x := p)
      (K.isStableFrame.normal_mul_self p.2) h3 h2).congr ?_
    filter_upwards [continuousAt_fst.eventually hγ2] with q hq
    simp [hq.1, hq.2]
  · have h1 := hη _ (hAK p hp)
    have h2 := hη _ (hAK q hq)
    have h3 := hJ.injOn ⟨mem_univ _, abs_lt.1 h1⟩ ⟨mem_univ _, abs_lt.1 h2⟩ (congrArg Prod.snd hpq)
    exact Prod.ext (hinj _ (hAK p hp) _ (hAK q hq) (congrArg Prod.fst hpq) (congrArg Prod.snd h3))
      (congrArg Prod.fst h3)
  · exact hk.comp continuousOn_fst hAK
  · have h1 : a (J (p.2, η p.1)) = K.left p.2 :=
      (h.left_eq p.2 _ (abs_lt.1 (hη _ (hAK p hp)))).trans (ha p.2)
    have h2 : K.left p.2 * conj (K.left p.2) = 1 := by simp [Complex.mul_conj', K.norm_left]
    show 0 < (a (J (p.2, η p.1)) * holeFunction (u p.1 : ℂ).im (E (J (p.2, η p.1))) * u p.1 *
      conj (k p.1 ^ 2 * (K.left p.2 * p.1))).re
    rw [hE p hp, h1]
    convert hF _ (hAK p hp) using 2
    simp only [map_mul]
    linear_combination (holeFunction (u p.1 : ℂ).im (Complex.exp (η p.1 * Complex.I)) * u p.1 *
      conj (k p.1 ^ 2) * conj p.1) * h2
  · show 0 < (b (J (p.2, η p.1)) * conj ((1 : ℂ) ^ 2 * K.right p.2)).re
    rw [h.right_eq p.2 _ (abs_lt.1 (hη _ (hAK p hp))), hb, one_pow, one_mul, Complex.mul_conj',
      K.norm_right]
    simp

variable (hδ : δ ∈ Ioo 0 1) (hδr : 3 * δ < r)
include hδ hδr

/-- The neck around the hole which remains. -/
theorem exists_innerNeck : ∃ c : K.piece → (isLabelling_tube H δ).piece finrank_tube he,
    (∀ x, (isLabelling_tube H δ).base finrank_tube he (c x) =
      (Circle.exp (δ / 8 * (K.plane x).re), J ((K.base x).2, δ / 8 * (K.plane x).im))) ∧
    Piece.IsPart c ∧ Piece.CarriesField c (fun x => normalField K.normal (K.base x).2)
      fun x => v ((isLabelling_tube H δ).base finrank_tube he x).2 := by
  have h0 : 0 < δ / 8 := by linarith [hδ.1]
  have h1 : ∀ z : ℂ, Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1 →
      |δ / 8 * z.re| < δ / 2 ∧ |δ / 8 * z.im| < δ / 2 := fun z hz => by
    have h2 := hz.2.trans Real.exp_one_lt_three
    rw [abs_mul, abs_mul, abs_of_pos h0]
    exact ⟨by nlinarith [Complex.abs_re_le_norm z], by nlinarith [Complex.abs_im_le_norm z]⟩
  have hpi := Real.two_le_pi
  have hsq : ∀ θ : ℝ, Complex.exp ((θ / 2 : ℝ) * Complex.I) *
      Complex.exp ((θ / 2 : ℝ) * Complex.I) = Circle.exp θ := fun θ => by
    rw [← Complex.exp_add, Circle.coe_exp]
    push_cast
    ring_nf
  have hone : ∀ u : Circle, (u : ℂ) * conj (u : ℂ) = 1 := fun u => by
    rw [Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow]
  have hsin : ∀ {c x : ℝ}, 0 < c → |c * x| < 1 → x ≠ 0 → 0 < Real.sin (c * x) * x :=
    fun {c x} hc hx hx0 => by
      obtain ⟨h2, h3⟩ := abs_lt.1 hx
      rcases lt_or_gt_of_ne hx0 with h4 | h4
      · exact mul_pos_of_neg_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg hc h4)
          (by linarith)) h4
      · exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hc h4) (by linarith)) h4
  refine exists_neck_of_plane H he hev hJ h ha hb (u := fun z => Circle.exp (δ / 8 * z.re))
    (η := fun z => δ / 8 * z.im)
    (B := fun z => complexMatrix (δ / 8 : ℝ) * complexMatrix (Circle.exp (δ / 8 * z.re)))
    (c := fun z => Complex.exp ((δ / 8 * z.re / 2 : ℝ) * Complex.I))
    (k := fun z => Complex.I * Complex.exp ((δ / 8 * z.im / 4 : ℝ) * Complex.I) *
      Complex.exp ((δ / 8 * z.re / 2 : ℝ) * Complex.I)) rfl
    (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_) (fun z hz w hw hzw hzw' => ?_)
    (fun z hz => ?_) (fun z hz => ?_) ?_ fun z hz => ?_
  · have h2 : HasDerivAt (fun z : ℂ => (δ / 8 : ℝ) * z) (δ / 8 : ℝ) z := by
      simpa using (hasDerivAt_id z).const_mul ((δ / 8 : ℝ) : ℂ)
    refine ⟨fun z => (δ / 8 : ℝ) * z, contDiffAt_const.mul contDiffAt_id,
      .of_forall fun w => ?_, ?_⟩
    · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      exact ⟨rfl, rfl⟩
    · rw [planeDeriv_eq_complexMatrix h2]
  · linarith [(h1 z hz).2, hδ.1]
  · refine .inl ?_
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have h2 := abs_lt.1 (h1 z hz).1
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hδ.2], by linarith [hδ.2]⟩
  · have h2 := abs_lt.1 (h1 z hz).1
    have h3 := abs_lt.1 (h1 w hw).1
    have h4 := Circle.exp_injOn_Icc (a := -1) (b := 1) (by linarith)
      ⟨by linarith [hδ.2], by linarith [hδ.2]⟩ ⟨by linarith [hδ.2], by linarith [hδ.2]⟩ hzw
    exact Complex.ext (mul_left_cancel₀ h0.ne' h4) (mul_left_cancel₀ h0.ne' hzw')
  · rw [← complexMatrix_mul, det_complexMatrix, ← complexMatrix_mul, hsq, mul_assoc, hone, mul_one,
      norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    exact ⟨pow_pos (norm_pos_iff.2 h0.ne') 2, by simp [complexMatrix, h0.le]⟩
  · exact ⟨(Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul Complex.reCLM.contDiff).div_const 2)).mul contDiff_const)).contDiffAt,
      Complex.exp_ne_zero _⟩
  · exact Continuous.continuousOn (by fun_prop)
  · have h2 : (Complex.I * Complex.exp ((δ / 8 * z.im / 4 : ℝ) * Complex.I) *
        Complex.exp ((δ / 8 * z.re / 2 : ℝ) * Complex.I)) ^ 2 =
        -(Circle.exp (δ / 8 * z.im / 2) * Circle.exp (δ / 8 * z.re)) := by
      rw [← hsq, ← hsq, mul_pow, mul_pow, Complex.I_sq, div_div]
      norm_num
      ring
    have h3 : Complex.exp ((δ / 8 * z.im : ℝ) / 2 * Complex.I) = Circle.exp (δ / 8 * z.im / 2) := by
      rw [Circle.coe_exp]
      push_cast
      rfl
    set T : ℂ := ⟨(Circle.exp (δ / 8 * z.re) : ℂ).im * Real.cos (δ / 8 * z.im / 2),
      Real.sin (δ / 8 * z.im / 2)⟩ with hT
    have h4 : holeFunction (Circle.exp (δ / 8 * z.re) : ℂ).im
        (Complex.exp ((δ / 8 * z.im : ℝ) * Complex.I)) * Circle.exp (δ / 8 * z.re) *
        conj (-(Circle.exp (δ / 8 * z.im / 2) * Circle.exp (δ / 8 * z.re)) * z) =
        (2 : ℝ) * (T * conj z) := by
      rw [holeFunction_exp, h3, ← hT]
      simp only [map_mul, map_neg, Complex.ofReal_ofNat]
      linear_combination 2 * T * conj z * Circle.exp (δ / 8 * z.im / 2) *
        conj (Circle.exp (δ / 8 * z.im / 2) : ℂ) * hone (Circle.exp (δ / 8 * z.re)) +
          2 * T * conj z * hone (Circle.exp (δ / 8 * z.im / 2))
    have h5 : (T * conj z).re = Real.sin (δ / 8 * z.re) * z.re * Real.cos (δ / 8 * z.im / 2) +
        Real.sin (δ / 8 / 2 * z.im) * z.im := by
      rw [hT, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      ring_nf
    obtain ⟨h6, h7⟩ := h1 z hz
    have h8 := abs_lt.1 h7
    have h9 : 0 < Real.cos (δ / 8 * z.im / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hδ.2], by linarith [hδ.2]⟩
    have h10 : |δ / 8 / 2 * z.im| < 1 := by
      rw [div_mul_eq_mul_div, abs_div, abs_two]
      linarith [hδ.2]
    rw [h2, h4, Complex.re_ofReal_mul, h5]
    refine mul_pos two_pos ?_
    by_cases h11 : z.re = 0
    · have h12 : z.im ≠ 0 := fun h12 => by
        have := (Real.exp_pos _).trans hz.1
        rw [show z = 0 from Complex.ext h11 h12, norm_zero] at this
        exact lt_irrefl _ this
      simpa [h11] using hsin (half_pos h0) h10 h12
    · refine add_pos_of_pos_of_nonneg (mul_pos (hsin h0 (h6.trans (by linarith [hδ.2])) h11) h9) ?_
      by_cases h12 : z.im = 0
      · simp [h12]
      · exact (hsin (half_pos h0) h10 h12).le

/-- The neck in the middle of the tube. -/
theorem exists_outerNeck : ∃ c : K.piece → (isLabelling_tube H δ).piece finrank_tube he,
    (∀ x, (isLabelling_tube H δ).base finrank_tube he (c x) =
      (Circle.exp (Complex.arg (-K.plane x)),
        J ((K.base x).2, -(2 * δ + δ / 4 * Real.log ‖K.plane x‖)))) ∧ Piece.IsPart c ∧
    Piece.CarriesField c (fun x => normalField K.normal (K.base x).2)
      fun x => v ((isLabelling_tube H δ).base finrank_tube he x).2 := by
  have hd : 0 < δ / 4 := by linarith [hδ.1]
  obtain ⟨A, hA⟩ : ∃ A, A = {z : ℂ | Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1} := ⟨_, rfl⟩
  have h0 : ∀ z ∈ A, 0 < ‖z‖ := fun z hz => (Real.exp_pos _).trans (hA ▸ hz).1
  have hlog : ∀ z ∈ A, |δ / 4 * Real.log ‖z‖| < δ / 4 := fun z hz => by
    rw [abs_mul, abs_of_pos hd]
    refine mul_lt_of_lt_one_right hd (abs_lt.2 ⟨?_, ?_⟩)
    · exact (Real.lt_log_iff_exp_lt (h0 z hz)).2 (hA ▸ hz).1
    · exact (Real.log_lt_iff_lt_exp (h0 z hz)).2 (hA ▸ hz).2
  have hexp : ∀ z : ℂ, z ≠ 0 → (Circle.exp (Complex.arg z) : ℂ) = z / ‖z‖ := fun z hz => by
    rw [eq_div_iff (by simpa using hz), Circle.coe_exp, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z
  set η : ℂ → ℝ := fun z => -(2 * δ + δ / 4 * Real.log ‖z‖) with hη
  set F : ℂ → ℂ := fun z => holeFunction (Circle.exp (Complex.arg (-z)) : ℂ).im
    (Complex.exp (η z * Complex.I)) with hF
  have hηA : ∀ z ∈ A, η z ∈ Ioo (-(3 * δ)) 0 := fun z hz => by
    have h1 := abs_lt.1 (hlog z hz)
    constructor <;> simp only [hη] <;> linarith [hδ.1]
  have hFA : ∀ z ∈ A, F z ∈ Complex.slitPlane := fun z hz => by
    have h1 := (abs_le.1 ((Complex.abs_im_le_norm _).trans_eq
      (Circle.norm_coe (Circle.exp (Complex.arg (-z)))))).1
    have h2 := hηA z hz
    rcases h1.eq_or_lt with h3 | h3
    · refine .inl ?_
      simp only [hF, holeFunction, ← h3]
      norm_num
    · refine .inr ?_
      rw [hF, im_holeFunction_exp]
      have h4 := Real.sin_neg_of_neg_of_neg_pi_lt h2.2 (by linarith [h2.1, hδ.2, Real.pi_gt_three])
      nlinarith
  refine exists_neck_of_plane H he hev hJ h ha hb (u := fun z => Circle.exp (Complex.arg (-z)))
    (η := η) (B := fun z => !![(z⁻¹).im, -(δ / 4 * (z⁻¹).re); (z⁻¹).re, δ / 4 * (z⁻¹).im] *
      complexMatrix (Circle.exp (Complex.arg (-z))))
    (c := fun _ => 1 + Complex.I) (k := fun z => Complex.I * F z ^ (2⁻¹ : ℂ)) hA
    (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_) (fun z hz w hw hzw hzw' => ?_)
    (fun z hz => ?_) (fun z hz => ?_) ?_ fun z hz => ?_
  · have hz0 := norm_pos_iff.1 (h0 z hz)
    let L : ℂ →L[ℝ] ℂ :=
      Complex.imCLM.smulRight (1 : ℂ) - (δ / 4) • Complex.reCLM.smulRight Complex.I
    have hL : ∀ w, (L w).re = w.im ∧ (L w).im = -(δ / 4 * w.re) := fun w => by simp [L]
    have h1 : z / z ∈ Complex.slitPlane := by
      rw [div_self hz0]
      exact Complex.one_mem_slitPlane
    have h2 : HasDerivAt (fun w => Complex.log (w / z)) z⁻¹ z := by
      simpa [hz0] using ((hasDerivAt_id z).div_const z).clog h1
    let γ : ℂ → ℂ := fun w => L (Complex.log (w / z)) + ⟨Complex.arg (-z), η z⟩
    have h3 : HasFDerivAt γ (L.comp ((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ))
        z := (L.hasFDerivAt.comp z (h2.hasFDerivAt.restrictScalars ℝ)).add_const _
    have h4 : ContDiffAt ℝ ∞ (fun w => Complex.log (w / z)) z :=
      ContDiffAt.comp (f := fun w => w / z) (g := Complex.log) z
        ((Complex.contDiffAt_log h1).restrict_scalars ℝ) (contDiffAt_id.div_const z)
    refine ⟨γ, (L.contDiff.contDiffAt.comp z h4).add contDiffAt_const, ?_, ?_⟩
    · filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      have h5 : (γ w).re = Complex.arg (w / z) + Complex.arg (-z) := by
        simp [γ, (hL _).1, Complex.log_im]
      have h6 : (γ w).im = η w := by
        simp only [γ, Complex.add_im, (hL _).2, Complex.log_re, norm_div, hη]
        rw [Real.log_div (norm_ne_zero_iff.2 hw) (norm_ne_zero_iff.2 hz0)]
        ring
      refine ⟨Circle.ext ?_, h6.symm⟩
      rw [h5, Circle.exp_add, Circle.coe_mul, hexp _ (neg_ne_zero.2 hw),
        hexp _ (neg_ne_zero.2 hz0), hexp _ (div_ne_zero hw hz0)]
      have h7 : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
      have h8 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz0
      simp only [norm_neg, norm_div]
      push_cast
      field_simp
    · congr 1
      rw [planeDeriv, h3.fderiv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [(hL _).1, (hL _).2]
  · exact abs_lt.2 ⟨by linarith [(hηA z hz).1], by linarith [(hηA z hz).2, hδ.1]⟩
  · refine .inr ?_
    rw [show η z + 2 * δ = -(δ / 4 * Real.log ‖z‖) by simp only [hη]; ring, Real.cos_neg,
      ← Real.cos_abs (δ / 4 * Real.log ‖z‖)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [hδ.2, Real.pi_gt_three])
      (hlog z hz)
  · have h1 : ‖z‖ = ‖w‖ := by
      have h2 : δ / 4 * Real.log ‖z‖ = δ / 4 * Real.log ‖w‖ := by simpa [hη] using hzw'
      exact Real.log_injOn_pos (h0 z hz) (h0 w hw) (mul_left_cancel₀ hd.ne' h2)
    have h2 := congrArg (fun u : Circle => (u : ℂ)) hzw
    simp only [hexp _ (neg_ne_zero.2 (norm_pos_iff.1 (h0 z hz))),
      hexp _ (neg_ne_zero.2 (norm_pos_iff.1 (h0 w hw))), norm_neg, h1] at h2
    exact neg_injective ((div_left_inj' (by simpa using (h0 w hw).ne')).1 h2)
  · have hz0 := norm_pos_iff.1 (h0 z hz)
    have h1 : ∀ w : ℂ, (!![(z⁻¹).im, -(δ / 4 * (z⁻¹).re); (z⁻¹).re, δ / 4 * (z⁻¹).im] *
        complexMatrix w).trace = (1 + δ / 4) * (z⁻¹ * w).im := fun w => by
      simp [complexMatrix, Matrix.trace_fin_two]
      ring
    have h2 : z⁻¹ * (Circle.exp (Complex.arg (-z)) * conj ((1 + Complex.I) * (1 + Complex.I))) =
        (2 / ‖z‖ : ℝ) * Complex.I := by
      have h3 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz0
      have h4 : conj ((1 + Complex.I) * (1 + Complex.I)) = -2 * Complex.I := by
        simp only [map_mul, map_add, map_one, Complex.conj_I]
        linear_combination Complex.I_sq
      rw [hexp _ (neg_ne_zero.2 hz0), norm_neg, h4]
      push_cast
      field_simp
    have h3 : 0 < (z⁻¹).re * (z⁻¹).re + (z⁻¹).im * (z⁻¹).im :=
      Complex.normSq_pos.2 (inv_ne_zero hz0)
    rw [Matrix.det_mul, det_complexMatrix, Circle.norm_coe, mul_assoc, ← complexMatrix_mul, h1, h2,
      Matrix.det_fin_two_of, Complex.im_ofReal_mul]
    exact ⟨by nlinarith, by simp; positivity⟩
  · exact ⟨contDiffAt_const, fun h1 => by simpa using congrArg Complex.im h1⟩
  · have h1 : ContinuousOn (fun z : ℂ => (Circle.exp (Complex.arg (-z)) : ℂ)) A :=
      (continuousOn_neg.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
        fun z hz => by simpa using (h0 z hz).ne').congr fun z hz => by
          rw [hexp _ (neg_ne_zero.2 (norm_pos_iff.1 (h0 z hz))), norm_neg]
          rfl
    have h2 : ContinuousOn η A := (continuousOn_const.add (continuousOn_const.mul
      (continuous_norm.continuousOn.log fun z hz => (h0 z hz).ne'))).neg
    have h3 : Continuous fun p : ℝ × ℝ => holeFunction p.1 (Complex.exp (p.2 * Complex.I)) := by
      unfold holeFunction
      fun_prop
    have h4 : ContinuousOn F A :=
      h3.comp_continuousOn ((Complex.continuous_im.comp_continuousOn h1).prodMk h2)
    exact continuousOn_const.mul (h4.cpow continuousOn_const hFA)
  · have h1 : (Complex.I * F z ^ (2⁻¹ : ℂ)) ^ 2 = -F z := by
      have h2 : (F z ^ (2⁻¹ : ℂ)) ^ 2 = F z := Complex.cpow_nat_inv_pow (F z) two_ne_zero
      rw [mul_pow, h2, Complex.I_sq, neg_one_mul]
    have h2 : F z * Circle.exp (Complex.arg (-z)) * conj (-F z * z) =
        (‖F z‖ ^ 2 * ‖z‖ : ℝ) := by
      have h3 : (‖z‖ : ℂ) ≠ 0 := by simpa using (h0 z hz).ne'
      have h4 := Complex.mul_conj' (F z)
      have h5 := Complex.mul_conj' z
      rw [hexp _ (neg_ne_zero.2 (norm_pos_iff.1 (h0 z hz))), norm_neg, ← mul_right_inj' h3]
      push_cast
      rw [← h4, map_mul, map_neg]
      field_simp
      linear_combination F z * conj (F z) * h5
    rw [h1]
    refine (congrArg Complex.re h2).symm ▸ ?_
    rw [Complex.ofReal_re]
    exact mul_pos (pow_pos (norm_pos_iff.2 (Complex.slitPlane_ne_zero (hFA z hz))) 2) (h0 z hz)

end FurtherProofs.PropertyP
