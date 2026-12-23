/-
Coordinates of a middle ball that suit an insertion.
-/
import Canon.Lemmas.Analysis.GermPush
import Canon.Lemmas.Lasagna.GlTwo.Coned.ChainPole
import Canon.Lemmas.Lasagna.GlTwo.Coned.Join.Moebius
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coordinates of a middle ball

Two adjustments of the coordinates of a ball into which a diagram is inserted.  A change of the
ball gathers the points over a link near a given point of the sphere.  After that a change with
the same values on the sphere takes a small concentric ball over a given compact part of the open
ball and takes a prescribed germ at the centre.

## Main definitions and results

* `Lasagna.GlTwo.spreadMap`, `Lasagna.GlTwo.spreadBack`: a radial diffeomorphism of the ball.
* `Lasagna.GlTwo.exists_gatherChange`: the first adjustment.
* `Lasagna.GlTwo.isotopyChange`: the end of an isotopy supported in the open ball, as a change.
* `BallChange.exists_adjustedChange`: the second.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric CompactFamily

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] fact_finrank_four

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The radial map of the ball that pushes the points outwards, more so for larger `k`. -/
def spreadMap (k : ℝ) (y : E4) : E4 := (√(1 + k) / √(1 + k * ‖y‖ ^ 2)) • y

/-- Its inverse, where the root is real. -/
def spreadBack (k : ℝ) (y : E4) : E4 := (√(1 + k - k * ‖y‖ ^ 2))⁻¹ • y

variable {k : ℝ}

theorem one_add_mul_sq_pos (hk : 0 ≤ k) (y : E4) : 0 < 1 + k * ‖y‖ ^ 2 :=
  lt_add_of_pos_of_le one_pos (mul_nonneg hk (sq_nonneg _))

theorem contDiff_spreadMap (hk : 0 ≤ k) : ContDiff ℝ ∞ (spreadMap k) :=
  (contDiff_const.div ((contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).sqrt
      fun y => (one_add_mul_sq_pos hk y).ne') fun y =>
    (Real.sqrt_pos.2 (one_add_mul_sq_pos hk y)).ne').smul contDiff_id

theorem contDiffOn_spreadBack (k : ℝ) :
    ContDiffOn ℝ ∞ (spreadBack k) {y | 0 < 1 + k - k * ‖y‖ ^ 2} := fun y hy =>
  (((((contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffAt (x := y)).sqrt
    (ne_of_gt hy)).inv (Real.sqrt_pos.2 hy).ne').smul contDiffAt_id).contDiffWithinAt

theorem norm_spreadMap_sq (hk : 0 ≤ k) (y : E4) :
    ‖spreadMap k y‖ ^ 2 = (1 + k) * ‖y‖ ^ 2 / (1 + k * ‖y‖ ^ 2) := by
  rw [spreadMap, norm_smul, mul_pow, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, div_pow, sq_abs,
    sq_abs, Real.sq_sqrt (by linarith), Real.sq_sqrt (one_add_mul_sq_pos hk y).le]
  ring

theorem one_add_sub_norm_spreadMap (hk : 0 ≤ k) (y : E4) :
    1 + k - k * ‖spreadMap k y‖ ^ 2 = (1 + k) / (1 + k * ‖y‖ ^ 2) := by
  have h := one_add_mul_sq_pos hk y
  rw [norm_spreadMap_sq hk]
  field_simp
  ring

theorem spreadBack_spreadMap (hk : 0 ≤ k) (y : E4) : spreadBack k (spreadMap k y) = y := by
  have h := one_add_mul_sq_pos hk y
  have h1 : 0 < √(1 + k) := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < √(1 + k * ‖y‖ ^ 2) := Real.sqrt_pos.2 h
  rw [spreadBack, one_add_sub_norm_spreadMap hk, Real.sqrt_div (by linarith), spreadMap, smul_smul,
    inv_div, div_mul_div_comm, mul_comm (√(1 + k * _)), div_self (by positivity), one_smul]

theorem spreadMap_spreadBack (hk : 0 ≤ k) {y : E4} (hy : 0 < 1 + k - k * ‖y‖ ^ 2) :
    spreadMap k (spreadBack k y) = y := by
  set s := 1 + k - k * ‖y‖ ^ 2 with hs
  have hk1 : 0 < 1 + k := by linarith
  have e : 1 + k * ‖spreadBack k y‖ ^ 2 = (1 + k) / s := by
    rw [spreadBack, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt hy.le]
    field_simp
    rw [hs]
    ring
  have h1 : 0 < √(1 + k) := Real.sqrt_pos.2 hk1
  rw [spreadMap, e, Real.sqrt_div hk1.le, spreadBack, smul_smul, div_div_cancel₀ h1.ne',
    mul_inv_cancel₀ (Real.sqrt_pos.2 hy).ne', one_smul]

theorem spreadMap_of_norm_eq_one (hk : 0 ≤ k) {y : E4} (hy : ‖y‖ = 1) : spreadMap k y = y := by
  rw [spreadMap, hy, one_pow, mul_one, div_self (Real.sqrt_pos.2 (by linarith)).ne', one_smul]

theorem norm_spreadMap_le (hk : 0 ≤ k) {y : E4} (hy : ‖y‖ ≤ 1) : ‖spreadMap k y‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_spreadMap_sq hk,
    div_le_one (one_add_mul_sq_pos hk y)]
  nlinarith [norm_nonneg y]

theorem norm_spreadBack_le (hk : 0 ≤ k) {y : E4} (hy : ‖y‖ ≤ 1) :
    0 < 1 + k - k * ‖y‖ ^ 2 ∧ ‖spreadBack k y‖ ≤ 1 := by
  have h : ‖y‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).2 hy
  have h' : 0 < 1 + k - k * ‖y‖ ^ 2 := by nlinarith
  refine ⟨h', ?_⟩
  rw [← sq_le_one_iff₀ (norm_nonneg _), spreadBack, norm_smul, mul_pow, norm_inv,
    Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt h'.le, inv_mul_le_iff₀ h', mul_one]
  nlinarith

theorem det_fderiv_spreadMap_pos (hk : 0 ≤ k) :
    0 < (fderiv ℝ (spreadMap k) (0 : E4)).det := by
  have hc : ContinuousAt (fun y : E4 => √(1 + k) / √(1 + k * ‖y‖ ^ 2)) 0 :=
    (continuous_const.div (continuous_const.add (continuous_const.mul
      (continuous_norm.pow 2))).sqrt fun y =>
        (Real.sqrt_pos.2 (one_add_mul_sq_pos hk y)).ne').continuousAt
  have hd : DifferentiableAt ℝ (fun y : E4 => √(1 + k) / √(1 + k * ‖y‖ ^ 2)) 0 := by
    refine ((contDiff_const (c := √(1 + k))).div ((contDiff_const.add (contDiff_const.mul
      (contDiff_norm_sq ℝ (n := 1)))).sqrt fun y => (one_add_mul_sq_pos hk y).ne') fun y =>
        (Real.sqrt_pos.2 (one_add_mul_sq_pos hk y)).ne').differentiable (by simp) _
  have h := hd.hasFDerivAt.smul (hasFDerivAt_id (0 : E4))
  rw [show spreadMap k = fun y : E4 => (√(1 + k) / √(1 + k * ‖y‖ ^ 2)) • id y from rfl,
    HasFDerivAt.fderiv (f := fun y : E4 => (√(1 + k) / √(1 + k * ‖y‖ ^ 2)) • id y) h]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, Real.sqrt_one, div_one, id_eq, ContinuousLinearMap.smulRight_zero]
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
  rw [ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one]
  exact pow_pos (Real.sqrt_pos.2 (by linarith)) _

/-- The radial diffeomorphism as a change of the ball. -/
def spreadChange (hk : 0 ≤ k) : BallChange P :=
  BallChange.ofMaps (fun x => spreadMap k x.2) (fun x => spreadBack k x.2)
    (U := univ) (V := {x | 0 < 1 + k - k * ‖x.2‖ ^ 2}) isOpen_univ
    (isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul
      (continuous_snd.norm.pow 2))))
    (((contDiff_spreadMap hk).comp contDiff_snd).contDiffOn)
    ((contDiffOn_spreadBack k).comp contDiffOn_snd fun _ hx => hx)
    (fun x _ => ⟨by
      show 0 < 1 + k - k * ‖spreadMap k x.2‖ ^ 2
      rw [one_add_sub_norm_spreadMap hk]
      exact div_pos (by linarith) (one_add_mul_sq_pos hk _), spreadBack_spreadMap hk x.2⟩)
    (fun x hx => ⟨mem_univ _, spreadMap_spreadBack hk hx⟩)
    (fun _ y hy => ⟨mem_univ _, norm_spreadMap_le hk hy⟩)
    (fun _ y hy => norm_spreadBack_le hk hy)
    fun _ => det_fderiv_spreadMap_pos hk

theorem spreadChange_coord (hk : 0 ≤ k) (x : P × E4) :
    (spreadChange hk : BallChange P).coord x = spreadMap k x.2 := rfl

/-- A compact part of the open ball is covered by the image of a small ball. -/
theorem exists_spread {C : Set E4} (hC : IsCompact C) (hCb : C ⊆ ball 0 1) {a : ℝ} (ha : 0 < a) :
    ∃ k : ℝ, 0 ≤ k ∧ C ⊆ spreadMap k '' ball 0 a := by
  obtain ⟨b, hb0, hb1, hb⟩ : ∃ b, 0 ≤ b ∧ b < 1 ∧ ∀ y ∈ C, ‖y‖ ≤ b := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, one_pos, by simp⟩
    · obtain ⟨y, hy, hmax⟩ := hC.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖y‖, norm_nonneg y, mem_ball_zero_iff.1 (hCb hy), fun z hz => hmax hz⟩
  obtain ⟨k, hk⟩ := exists_gt (max 0 (b ^ 2 / (a ^ 2 * (1 - b ^ 2))))
  have hk0 : 0 ≤ k := (le_max_left _ _).trans hk.le
  have hb2 : b ^ 2 < 1 := by nlinarith
  have hk' : b ^ 2 < k * (a ^ 2 * (1 - b ^ 2)) :=
    (div_lt_iff₀ (mul_pos (pow_pos ha 2) (by linarith))).1 ((le_max_right _ _).trans_lt hk)
  refine ⟨k, hk0, fun y hy => ⟨spreadBack k y, ?_, ?_⟩⟩
  · have hy2 : ‖y‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg y) (hb y hy) 2
    have hs : 0 < 1 + k - k * ‖y‖ ^ 2 := by nlinarith
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) ha.le, spreadBack, norm_smul, mul_pow,
      norm_inv, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt hs.le, inv_mul_lt_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_left hy2 (mul_nonneg hk0 (sq_nonneg a)), sq_nonneg a]
  · exact spreadMap_spreadBack hk0
      (norm_spreadBack_le hk0 ((hb y hy).trans hb1.le)).1

/-- **Gathering a link**: a change of the ball under which only points near a given point of the
sphere are over the link. -/
theorem exists_gatherChange (K : SphereLink) (q : S3) {W : Set S3} (hW : W ∈ 𝓝 q) :
    ∃ A : BallChange P, ∀ p x, A.sphereDiffeo p x ∈ K.carrier → x ∈ W := by
  obtain ⟨e, heK, heq⟩ := exists_notMem_carrier_of_finite K (finite_singleton q)
  have hne : (q : E4) ≠ e := fun h => heq (Subtype.ext h.symm)
  obtain ⟨U, hU, hUW⟩ := (mem_nhds_subtype _ q W).1 hW
  obtain ⟨n, L, hL⟩ := exists_link_carrier K
  have hK : IsCompact ((↑) '' K.carrier : Set E4) := by
    refine IsCompact.image ?_ continuous_subtype_val
    rw [← hL]
    exact L.isCompact_carrier
  have he : (e : E4) ∉ ((↑) '' K.carrier : Set E4) := by
    rintro ⟨x, hx, h⟩
    exact heK (Subtype.ext h ▸ hx)
  obtain ⟨s, hs⟩ := (Real.tendsto_exp_atBot.eventually
    (eventually_dilMap_mem hne hK he hU)).exists
  set A₀ := dilation (mem_sphere_zero_iff_norm.1 e.2) (inner_dilAxis
    (mem_sphere_zero_iff_norm.1 e.2) (mem_sphere_zero_iff_norm.1 q.2) hne)
  refine ⟨((A₀.comap (fun _ : P => s) contDiff_const)).symm, fun p x hx => hUW ?_⟩
  set B := A₀.comap (fun _ : P => s) contDiff_const
  have hxn := mem_sphere_zero_iff_norm.1 x.2
  have h := hs _ ⟨_, hx, rfl⟩
  have e1 : B.coord (p, (B.symm.sphereDiffeo p x : E4)) = x := by
    rw [BallChange.coe_sphereDiffeo, BallChange.symm_coord]
    exact B.coord_coordInv (B.mem_target p hxn.le)
  rw [BallChange.comap_coord, dilation_coord] at e1
  show (x : E4) ∈ U
  rw [← e1]
  exact h

/-- The end of an isotopy supported in the open ball, as a change. -/
def isotopyChange {C : Set E4} {φ : ℝ → E4 → E4} (h : IsIsotopy C φ) (hC : C ⊆ ball 0 1) :
    BallChange P :=
  BallChange.ofMaps (fun x => φ 1 x.2) (fun x => invFun (φ 1) x.2) (U := univ) (V := univ)
    isOpen_univ isOpen_univ ((h.contDiff_apply 1).comp contDiff_snd).contDiffOn
    ((h.inverse.contDiff_apply 1).comp contDiff_snd).contDiffOn
    (fun _ _ => ⟨mem_univ _, leftInverse_invFun (h.bijective 1).1 _⟩)
    (fun _ _ => ⟨mem_univ _, rightInverse_invFun (h.bijective 1).2 _⟩)
    (fun _ y hy => ⟨mem_univ _, by
      by_cases hm : y ∈ C
      · exact (mem_ball_zero_iff.1 (hC (h.apply_mem hm))).le
      · show ‖φ 1 y‖ ≤ 1
        rwa [h.eq_self 1 y hm]⟩)
    (fun _ y hy => ⟨mem_univ _, by
      by_cases hm : y ∈ C
      · exact (mem_ball_zero_iff.1 (hC (h.inverse.apply_mem hm))).le
      · show ‖invFun (φ 1) y‖ ≤ 1
        rwa [h.inverse.eq_self 1 y hm]⟩)
    fun _ => h.det_pos 1 0

/-- A germ at the origin fixing it extends to a smooth map of the whole space. -/
theorem exists_contDiff_germ {g : E4 → E4} {O : Set E4} (hO : O ∈ 𝓝 0)
    (hg : ContDiffOn ℝ ∞ g O) : ∃ f : E4 → E4, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 0] g := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hO
  let χ : ContDiffBump (0 : E4) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun y => χ y • g y, contDiff_iff_contDiffAt.2 fun y => ?_, ?_⟩
  · by_cases hy : ‖y‖ < r
    · exact χ.contDiffAt.smul (hg.contDiffAt (mem_of_superset
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)) hball))
    · refine (contDiffAt_const (c := (0 : E4))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show r / 2 < ‖y‖ by linarith [not_lt.1 hy])] with z hz
      rw [χ.zero_of_le_dist (by simpa using le_of_lt hz), zero_smul]
  · filter_upwards [χ.eventuallyEq_one] with y hy
    simp [hy]

/-- **Adjusting coordinates**: a change with the values of `A` on the sphere and at the centre, a
prescribed germ at the centre and a small ball over a given compact part of the open ball. -/
theorem BallChange.exists_adjustedChange (A : BallChange P) (p₀ : P) {C : Set E4}
    (hC : IsCompact C) (hCb : C ⊆ ball 0 1) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {g : E4 → E4}
    {O : Set E4} (hO : O ∈ 𝓝 0) (hg : ContDiffOn ℝ ∞ g O) (hg0 : g 0 = A.coord (p₀, 0))
    (hdet : 0 < (fderiv ℝ g 0).det) :
    ∃ c : BallChange P, (∀ p (x : S3), c.sphereDiffeo p x = A.sphereDiffeo p₀ x) ∧
      (∀ p, c.coord (p, 0) = A.coord (p₀, 0)) ∧
      (∀ p, ∀ᶠ v in 𝓝 0, c.coord (p, v) = g v) ∧
      ∀ p, C ⊆ (fun y => c.coord (p, y)) '' ball 0 a := by
  set A' := A.comap (fun _ : P => p₀) contDiff_const
  have hC' : IsCompact ((fun y => A.coordInv (p₀, y)) '' C) :=
    hC.image_of_continuousOn fun y hy => ((A.contDiffAt_coordInv
      (A.mem_target p₀ (mem_ball_zero_iff.1 (hCb hy)).le)).continuousAt.comp
        (f := fun y => (p₀, y))
          (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hC'b : (fun y => A.coordInv (p₀, y)) '' C ⊆ ball 0 1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_ball_zero_iff.2 (A.symm.norm_coord_lt_one p₀ (mem_ball_zero_iff.1 (hCb hy)))
  obtain ⟨k, hk, hsub⟩ := exists_spread hC' hC'b ha
  set B : BallChange P := (spreadChange hk).trans A'
  have hB : ∀ p y, B.coord (p, y) = A.coord (p₀, spreadMap k y) := fun p y =>
    (spreadChange hk).trans_coord A' p y
  have hB0 : B.coord (p₀, 0) = A.coord (p₀, 0) := by
    rw [hB, spreadMap, smul_zero]
  -- the germ read before the spreading
  set f₀ : E4 → E4 := fun v => B.coordInv (p₀, g v)
  have hs0 : (p₀, (0 : E4)) ∈ B.chart.source := B.mem_source' p₀ 0 (by simp)
  have ht : (p₀, g 0) ∈ B.chart.target := by
    rw [hg0, ← hB0, ← B.chart_eq hs0]
    exact B.chart.map_source hs0
  have hO' : interior O ∈ 𝓝 (0 : E4) := interior_mem_nhds.2 hO
  have hpre : IsOpen (interior O ∩ (fun v => (p₀, g v)) ⁻¹' B.chart.target) :=
    (continuousOn_const.prodMk (hg.continuousOn.mono interior_subset)).isOpen_inter_preimage
      isOpen_interior B.chart.open_target
  have hmem : interior O ∩ (fun v => (p₀, g v)) ⁻¹' B.chart.target ∈ 𝓝 (0 : E4) :=
    hpre.mem_nhds ⟨mem_of_mem_nhds hO', ht⟩
  obtain ⟨f, hf, hfe⟩ := exists_contDiff_germ (g := f₀) hmem fun v hv =>
    ((B.contDiffAt_coordInv (show (p₀, g v) ∈ B.chart.target from hv.2)).comp v
      (f := fun v => (p₀, g v)) (contDiffAt_const.prodMk (hg.contDiffAt
        (mem_of_superset (isOpen_interior.mem_nhds hv.1) interior_subset)))).contDiffWithinAt
  have hf0 : f 0 = 0 := by
    rw [hfe.eq_of_nhds]
    show B.coordInv (p₀, g 0) = 0
    rw [hg0, ← hB0, B.coordInv_coord hs0]
  have hfd : 0 < (fderiv ℝ f 0).det := by
    have hgd := (hg.contDiffAt hO).differentiableAt (n := ∞) (by simp)
    have hc := (B.hasFDerivAt_coordInv ht).comp (0 : E4) hgd.hasFDerivAt
    rw [hfe.fderiv_eq, show fderiv ℝ f₀ 0 = _ from hc.fderiv, ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    refine mul_pos ?_ hdet
    rw [hg0, ← hB0]
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos
      ((B.det_fderiv_coordInv_mul hs0).symm ▸ zero_lt_one) with h | h
    · exact h.1
    · exact absurd (B.positive' p₀) (not_lt.2 h.2.le)
  obtain ⟨S, φ, hφ, hS, hφe⟩ := exists_isIsotopy_germ (f := id) (g := f) (x₀ := (0 : E4))
    contDiff_id hf hf0.symm
    (by simp [ContinuousLinearMap.det, hfd]) (O := ball 0 a) (ball_mem_nhds _ ha)
  have hS1 : S ⊆ ball 0 1 := hS.trans (ball_subset_ball ha1)
  set c : BallChange P := (isotopyChange hφ hS1).trans B
  have hc : ∀ p y, c.coord (p, y) = A.coord (p₀, spreadMap k (φ 1 y)) := fun p y =>
    ((isotopyChange hφ hS1).trans_coord B p y).trans (hB p _)
  refine ⟨c, fun p x => Subtype.ext ?_, fun p => ?_, fun p => ?_, fun p y hy => ?_⟩
  · rw [coe_sphereDiffeo, coe_sphereDiffeo, hc, hφ.eq_self 1 _ fun hm => ?_,
      spreadMap_of_norm_eq_one hk (mem_sphere_zero_iff_norm.1 x.2)]
    exact ((mem_ball_zero_iff.1 (hS1 hm)).ne) (mem_sphere_zero_iff_norm.1 x.2)
  · have h0 : φ 1 0 = 0 := (hφe.self_of_nhds).trans hf0
    rw [hc, h0, ← hB p, hB, ← hB p₀, hB0]
  · filter_upwards [hφe, hfe, hmem] with v h1 h2 h3
    rw [hc, show φ 1 v = f v from h1, h2, ← hB p₀]
    exact B.coord_coordInv h3.2
  · obtain ⟨z, hz, e⟩ := hsub ⟨y, hy, rfl⟩
    refine ⟨invFun (φ 1) z, ?_, ?_⟩
    · by_cases hm : z ∈ S
      · exact hS (hφ.inverse.apply_mem hm)
      · show invFun (φ 1) z ∈ ball 0 a
        rw [hφ.inverse.eq_self 1 z hm]
        exact hz
    · show c.coord (p, invFun (φ 1) z) = y
      rw [hc, rightInverse_invFun (hφ.bijective 1).2 z, e]
      exact A.coord_coordInv (A.mem_target p₀ (mem_ball_zero_iff.1 (hCb hy)).le)

end Lasagna.GlTwo

end
