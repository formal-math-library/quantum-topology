/-
Lower bounds for the linearised equation at nearly constant connections on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Isolated
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CylinderInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.DualCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.MovedDualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends

/-!
# The linearised equation at nearly constant connections

If all critical connections on a closed three-manifold are non-degenerate, the linearised equation
is an isomorphism at the constant connections on the cylinder.  There are finitely many classes, and
the perturbation acts slice by slice.  So the equation is bounded below, with one constant, on the
forms with support where a connection is near a constant one up to a gauge transformation.  Its
solutions on a long piece of this kind, cut off slowly, are small in the middle of the piece.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.exists_eLpNorm_le_of_calm`: the lower bound.
* `FurtherProofs.InstantonKnot.SliceDatum.exists_eLpNorm_middle_le`: solutions of the equation.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace formBracket neckLeft neckLeft_eq_one neckLeft_eq_zero
  contDiff_neckLeft)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceDatum

open QuaternionBundle (conjForm)

/-- Bijective operators are bounded below. -/
private theorem exists_enorm_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {f : X →L[ℝ] Y}
    (hf : Function.Bijective f) : ∃ c : ℝ≥0, ∀ x, ‖x‖ₑ ≤ c * ‖f x‖ₑ := by
  obtain ⟨c, hc⟩ := f.antilipschitz_of_injective_of_isClosed_range hf.1
    (hf.2.range_eq ▸ isClosed_univ)
  exact ⟨c, fun x => by simpa using hc x 0⟩

/-- A bound up to a small multiple of the bounded quantity. -/
private theorem le_two_mul {X Y : ℝ≥0∞} {c ε : ℝ≥0} (hX : X ≠ ⊤) (h : X ≤ c * (Y + ε * X))
    (hε : c * ε ≤ 1 / 2) : X ≤ 2 * c * Y := by
  have h1 : X ≤ c * Y + X / 2 := by
    refine h.trans ?_
    rw [mul_add, ← mul_assoc, ← ENNReal.coe_mul, ENNReal.div_eq_inv_mul]
    gcongr
    exact (ENNReal.coe_le_coe.2 hε).trans (by simp)
  rw [← tsub_le_iff_right, ENNReal.sub_half hX] at h1
  rw [mul_assoc, ← ENNReal.mul_div_cancel (a := 2) (b := X) two_ne_zero ENNReal.ofNat_ne_top]
  gcongr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] (N : SliceDatum J)

/-- The linearised equation on the cylinder. -/
private def linear (A a : ℝ × N.Slice → FormSpace) (p : ℝ × N.Slice) : FormSpace :=
  N.bundle.cylinder.deformation A a p + N.perturbation.deriv A a p

/-- The bound at a constant connection. -/
private theorem exists_eLpNorm_le_liftForm (hN : N.term.IsRegular) (s : N.CriticalClass) :
    ∃ c : ℝ≥0, ∀ a, N.bundle.cylinder.IsConnection a → HasCompactSupport a →
      eLpNorm a 2 N.frame.cylinder.volume ≤
        c * eLpNorm (N.linear (fun p => liftForm (s.out.1 p.2)) a) 2 N.frame.cylinder.volume := by
  have hA : N.bundle.cylinder.IsConnection fun p => liftForm (s.out.1 p.2) :=
    s.out.2.1.path.isConnection_pathForm
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    s.out.2.1.1.continuous_norm.continuousOn
  have hb : ∃ K, ∀ p : ℝ × N.Slice, ‖liftForm (s.out.1 p.2)‖ ≤ K := ⟨K, fun p => by
    have h := hK p.2 (mem_univ _)
    rw [norm_norm] at h
    simpa [liftForm, PiLp.norm_eq_of_L2, Fin.sum_univ_succ] using h⟩
  obtain ⟨C, hC⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hC
  have hL := (isInvertible_sliceDeriv s.out.2.1 (hN _ s.out.2) hA hb (fun _ => rfl) hC).bijective
  have hc := exists_enorm_le hL
  obtain ⟨c, hc⟩ := hc
  refine ⟨c, fun a ha hac => ?_⟩
  obtain ⟨K, hK⟩ := ha.isSmooth_imaginaryPart.exists_isJet
    (hac.comp_left (map_zero imaginaryPart))
  have h1 : (fun y => toForm (imaginaryPart (a y))) = a :=
    funext fun y => toForm_imaginaryPart (ha.2 y)
  have h2 := N.perturbation.toForm_sliceDeriv hA hb hC hK
  rw [h1] at h2
  have h3 : eLpNorm a 2 N.frame.cylinder.volume =
      ‖N.bundle.cylinder.imaginaryForms.jetValue K‖ₑ := by
    rw [Lp.enorm_def]
    refine eLpNorm_congr_norm_ae ?_
    filter_upwards [hK.fst_ae_eq] with p hp
    rw [← congrFun h1 p, toForm.norm_map]
    exact congrArg norm hp.symm
  have h4 : eLpNorm (N.linear (fun p => liftForm (s.out.1 p.2)) a) 2 N.frame.cylinder.volume =
      ‖N.perturbation.sliceDeriv hA hb hC 0 K‖ₑ := by
    rw [Lp.enorm_def]
    refine eLpNorm_congr_norm_ae ?_
    filter_upwards [h2] with p hp
    exact (congrArg norm hp.symm).trans (toForm.norm_map _)
  exact h3.trans_le ((ENNReal.coe_le_coe.2 (MetricBundle.norm_jetValue_le K)).trans
    ((hc K).trans_eq (congrArg _ h4.symm)))

variable {N}

/-- The linearised equations at two connections which are near where a form does not vanish. -/
private theorem eLpNorm_linear_sub_le {A B a : ℝ × N.Slice → FormSpace}
    (hA : N.bundle.cylinder.IsConnection A) (hB : N.bundle.cylinder.IsConnection B)
    (ha : N.bundle.cylinder.IsConnection a) {Θ : Set ℝ} {δ : ℝ≥0}
    (hAB : ∀ t ∈ Θ, ∀ y, ‖A (t, y) - B (t, y)‖ ≤ δ) (h0 : ∀ p, p.1 ∉ Θ → a p = 0) :
    eLpNorm (fun p => N.linear A a p - N.linear B a p) 2 N.frame.cylinder.volume ≤
      ((32 + N.perturbation.majorant.bound ^ 2) * δ : ℝ≥0) *
        eLpNorm a 2 N.frame.cylinder.volume := by
  set J := N.perturbation.majorant
  have hw : N.bundle.cylinder.IsConnection (A - B) := hA.sub hB
  have mw : Measurable fun p => min ‖A p - B p‖ₑ δ :=
    hw.1.stronglyMeasurable.enorm.min measurable_const
  have ma : Measurable fun p => ‖a p‖ₑ := ha.1.stronglyMeasurable.enorm
  have hδ {p : ℝ × N.Slice} (hp : p.1 ∈ Θ) : ‖A p - B p‖ₑ ≤ δ := by
    rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
    exact hAB p.1 hp p.2
  have h1 : ∀ᵐ p ∂N.frame.cylinder.volume, J.toFun (fun p => min ‖A p - B p‖ₑ δ) p ≤
      J.bound * δ := by
    have h2 := (J.eLpNorm_le mw (p := ⊤) le_top).trans (mul_le_mul_right
      (eLpNormEssSup_le_of_ae_enorm_bound (C := δ) (ae_of_all _ fun p => min_le_right _ _)) _)
    filter_upwards [ae_le_eLpNormEssSup (μ := N.frame.cylinder.volume)
      (f := J.toFun fun p => min ‖A p - B p‖ₑ δ)] with p hp using hp.trans h2
  have h2 : ∀ᵐ p ∂N.frame.cylinder.volume, ‖N.linear A a p - N.linear B a p‖ₑ ≤
      32 * δ * ‖a p‖ₑ + J.bound * δ * J.toFun (fun q => ‖a q‖ₑ) p := by
    filter_upwards [h1] with p hp
    have h3 := N.perturbation.enorm_deriv_sub_le p hB ha hw
    rw [add_sub_cancel] at h3
    have h4 : N.linear A a p - N.linear B a p = formBracket (A p - B p) (a p) +
        (N.perturbation.deriv A a p - N.perturbation.deriv B a p) := by
      rw [linear, linear, QuaternionBundle.deformation_eq, QuaternionBundle.deformation_eq, map_sub,
        sub_apply]
      abel
    rw [h4]
    refine (enorm_add_le _ _).trans (add_le_add ((PropertyP.enorm_formBracket_le _ _).trans ?_)
      (h3.trans ?_))
    · by_cases hp : p.1 ∈ Θ
      · rw [mul_assoc]
        gcongr
        exact hδ hp
      · simp [h0 p hp]
    · by_cases hpΘ : p.1 ∈ Θ
      · refine mul_le_mul_left (le_trans (le_of_eq ?_) hp) _
        exact N.term.majorant_perturbation_congr _ _ fun _ y =>
          (min_eq_left (hδ (p := (p.1, y)) hpΘ)).symm
      · have h5 : J.toFun (fun q => ‖a q‖ₑ) p = J.toFun (fun q => (0 : ℝ≥0) * ‖a q‖ₑ) p :=
          N.term.majorant_perturbation_congr _ _ fun _ y => by simp [h0 (p.1, y) hpΘ]
        rw [h5, J.smul 0 ma]
        simp
  have h3 (r : ℝ≥0) (f : ℝ × N.Slice → ℝ≥0∞) :
      eLpNorm (fun x => r * f x) 2 N.frame.cylinder.volume ≤
        r * eLpNorm f 2 N.frame.cylinder.volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (ae_of_all _ fun x => le_rfl) 2
  refine (eLpNorm_mono_enorm_ae h2).trans ((eLpNorm_add_le (ma.const_mul _).aestronglyMeasurable
    ((J.measurable ma).const_mul _).aestronglyMeasurable one_le_two).trans ?_)
  refine (add_le_add (h3 (32 * δ) _) ((h3 (J.bound * δ) _).trans
    (mul_le_mul_right (J.eLpNorm_le ma one_le_two) _))).trans_eq ?_
  rw [eLpNorm_enorm]
  push_cast
  ring

variable (N)

/-- **The linearised equation at nearly constant connections** is bounded below on the forms which
vanish where the connection is not nearly constant. -/
theorem exists_eLpNorm_le_of_calm [ConnectedSpace N.Slice] (hN : N.term.IsRegular) :
    ∃ (c : ℝ≥0) (δ : ℝ), 0 < δ ∧
      ∀ (A : ℝ × N.Slice → FormSpace) (s : N.CriticalClass) (Θ : Set ℝ),
        N.bundle.cylinder.IsConnection A → (∃ g ∈ N.bundle.cylinder.gaugeGroup, ∀ t ∈ Θ, ∀ y,
          ‖N.bundle.cylinder.gaugeTransform g A (t, y) - liftForm (s.out.1 y)‖ ≤ δ) →
        ∀ a, N.bundle.cylinder.IsConnection a → HasCompactSupport a → (∀ p, p.1 ∉ Θ → a p = 0) →
          eLpNorm a 2 N.frame.cylinder.volume ≤ c * eLpNorm (fun p =>
            N.bundle.cylinder.deformation A a p + N.perturbation.deriv A a p) 2
              N.frame.cylinder.volume := by
  have := N.term.finite_criticalClass hN
  have := Fintype.ofFinite N.CriticalClass
  choose c hc using N.exists_eLpNorm_le_liftForm hN
  set b := 32 + N.perturbation.majorant.bound ^ 2
  set d := ∑ s, c s
  refine ⟨2 * d, (2 * (d + 1) * b : ℝ≥0)⁻¹, by positivity,
    fun A s Θ hA ⟨g, hg, h⟩ a ha hac h0 => ?_⟩
  have hn (v : ℝ × N.Slice → FormSpace) (p : ℝ × N.Slice) : ‖conjForm g v p‖ = ‖v p‖ := by
    simp [conjForm, PiLp.norm_eq_of_L2, hg.2 p]
  have h1 := eLpNorm_linear_sub_le (hA.gaugeTransform hg) s.out.2.1.path.isConnection_pathForm
    (ha.conjForm hg) (δ := (2 * (d + 1) * b)⁻¹) h fun p hp => norm_eq_zero.1 (by
      rw [hn, h0 p hp, norm_zero])
  have h2 := hc s (conjForm g a) (ha.conjForm hg) (hac.mono fun p hp h => hp (norm_eq_zero.1 (by
    rw [hn, show a p = 0 from h, norm_zero])))
  have h3 : N.linear (N.bundle.cylinder.gaugeTransform g A) (conjForm g a)
      =ᵐ[N.frame.cylinder.volume] conjForm g (N.linear A a) := by
    filter_upwards [Perturbation.ae_majorant_ne_top (P := N.perturbation) ha.1
      (ha.1.memLp 2 hac).eLpNorm_ne_top] with p hp
    rw [linear, QuaternionBundle.deformation_gaugeTransform (hg.1.isSmoothAt p)
      (QuaternionBundle.ne_zero_of_mem_gaugeGroup hg p) (ha.1.isDiffAt p),
      Perturbation.deriv_gaugeTransform hA ha hg hp]
    ext i : 1
    simp [conjForm, linear, mul_add, add_mul]
  have hs {A b : ℝ × N.Slice → FormSpace} (hA : N.bundle.cylinder.IsConnection A)
      (hb : N.bundle.cylinder.IsConnection b) :
      AEStronglyMeasurable (N.linear A b) N.frame.cylinder.volume :=
    (N.perturbation.isSmooth_deformation_add_deriv hA hb).stronglyMeasurable.aestronglyMeasurable
  have hA' := hs (hA.gaugeTransform hg) (ha.conjForm hg)
  have h4 := eLpNorm_sub_le hA' (hA'.sub
    (hs s.out.2.1.path.isConnection_pathForm (ha.conjForm hg))) one_le_two
  rw [sub_sub_cancel, eLpNorm_congr_ae h3, eLpNorm_congr_norm_ae (ae_of_all _ (hn _))] at h4
  rw [eLpNorm_congr_norm_ae (ae_of_all _ (hn a))] at h1 h2
  have hd : c s ≤ d := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ s)
  refine (le_two_mul (ha.1.memLp 2 hac).eLpNorm_ne_top
    (h2.trans (mul_le_mul_right (h4.trans (add_le_add_right h1 _)) _)) ?_).trans
      (mul_le_mul_left (by exact_mod_cast mul_le_mul_right hd 2) _)
  have hb : b ≠ 0 := by positivity
  rw [mul_inv, mul_comm _ b⁻¹, mul_inv_cancel_left₀ hb, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) two_pos, one_mul, mul_comm]
  exact mul_le_mul_right (hd.trans le_self_add) _

variable {N} in
/-- The product rule for functions of the time. -/
private theorem linear_smul {A a : ℝ × N.Slice → FormSpace} (hA : N.bundle.cylinder.IsConnection A)
    (ha : N.bundle.cylinder.IsConnection a) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (p : ℝ × N.Slice) :
    N.linear A (fun q => χ q.1 • a q) p = χ p.1 • N.linear A a p + deriv χ p.1 • a p := by
  have hd : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × N.Slice => χ q.1 :=
    hχ.contMDiff.comp contMDiff_fst
  have h1 := QuaternionBundle.deformation_smul A hd (ha.1.isDiffAt p)
  have h2 : N.perturbation.deriv A (fun q => χ q.1 • a q) p =
      χ p.1 • N.perturbation.deriv A a p := by
    refine Eq.trans ?_ (smul_comm (1 : ℝ) (χ p.1) _)
    rw [← map_smul]
    exact congrArg (fun b => (1 : ℝ) • headForm 3 ℍ[ℝ] b) (congrFun (N.term.deriv_smul (χ p.1)
      (hA.isConnectionPath_timeSlice.isConnection p.1)
        (ha.isConnectionPath_timeSlice.isConnection p.1)) p.2)
  have h3 : ∑ k, frameDeriv N.frame.cylinder.frame k (fun q : ℝ × N.Slice => χ q.1) p •
      valueSymbol ℍ[ℝ] k (a p) = deriv χ p.1 • a p := by
    have hd := hd.mdifferentiableAt (x := p) (by simp)
    rw [Fin.sum_univ_succ, valueSymbol_zero, Finset.sum_eq_zero fun i _ => ?_, add_zero]
    · exact congrArg (· • a p) (frameDeriv_cylinderFrame_zero hd)
    · have h5 : frameDeriv N.frame.cylinder.frame i.succ (fun q : ℝ × N.Slice => χ q.1) p = 0 :=
        (frameDeriv_cylinderFrame_succ hd i).trans (frameDeriv_fun_const _ i (χ p.1) _)
      rw [h5, zero_smul]
  rw [linear, h1, h2, h3, linear, smul_add]
  abel

/-- **Solutions of the linearised equation on a calm piece of the cylinder** are small in the middle
of this piece. -/
theorem exists_eLpNorm_middle_le [ConnectedSpace N.Slice] (hN : N.term.IsRegular) :
    ∃ (c : ℝ≥0) (δ : ℝ), 0 < δ ∧ ∀ (A : ℝ × N.Slice → FormSpace) (s : N.CriticalClass) (m D : ℝ),
      0 < D → N.bundle.cylinder.IsConnection A →
      (∃ g ∈ N.bundle.cylinder.gaugeGroup, ∀ t, |t| ≤ m → ∀ y,
        ‖N.bundle.cylinder.gaugeTransform g A (t, y) - liftForm (s.out.1 y)‖ ≤ δ) →
      ∀ a, N.bundle.cylinder.IsConnection a → (∀ p, |p.1| ≤ m →
        N.bundle.cylinder.deformation A a p + N.perturbation.deriv A a p = 0) →
          eLpNorm a 2 (N.frame.cylinder.volume.restrict {p | |p.1| ≤ m - D}) ≤
            ENNReal.ofReal (c / D) *
              eLpNorm a 2 (N.frame.cylinder.volume.restrict {p | |p.1| ≤ m}) := by
  obtain ⟨c, δ, hδ, h⟩ := N.exists_eLpNorm_le_of_calm hN
  have hS : 0 ≤ 2 * neckSlope := mul_nonneg zero_le_two neckSlope_nonneg
  refine ⟨c * ⟨2 * neckSlope, hS⟩, δ, hδ, fun A s m D hD hA hg a ha h0 => ?_⟩
  let χ (t : ℝ) : ℝ := neckLeft ((t - m) / D + 1 / 2) * neckLeft ((-t - m) / D + 1 / 2)
  have hχ : ContDiff ℝ ∞ χ :=
    (contDiff_neckLeft.comp (by fun_prop)).mul (contDiff_neckLeft.comp (by fun_prop))
  have hχ1 (t : ℝ) (ht : |t| ≤ m - D) : χ t = 1 := by
    have := abs_le.1 ht
    refine (congrArg₂ (· * ·) (neckLeft_eq_one ?_) (neckLeft_eq_one ?_)).trans (one_mul 1)
    · rw [← le_sub_iff_add_le, div_le_iff₀ hD]
      linarith
    · rw [← le_sub_iff_add_le, div_le_iff₀ hD]
      linarith
  have hχ0 (t : ℝ) (ht : m ≤ |t|) : χ t = 0 := by
    rcases le_abs.1 ht with h | h
    · exact mul_eq_zero_of_left (neckLeft_eq_zero (by
        rw [le_add_iff_nonneg_left]
        exact div_nonneg (by linarith) hD.le)) _
    · exact mul_eq_zero_of_right _ (neckLeft_eq_zero (by
        rw [le_add_iff_nonneg_left]
        exact div_nonneg (by linarith) hD.le))
  have hχD (t : ℝ) : |deriv χ t| ≤ 2 * neckSlope / D := by
    have hL (u : ℝ) := (contDiff_neckLeft.differentiable (by simp) u).hasDerivAt
    have h1 := (hL _).comp t ((((hasDerivAt_id t).sub_const m).div_const D).add_const (1 / 2))
    have h2 := (hL _).comp t ((((hasDerivAt_id t).neg.sub_const m).div_const D).add_const (1 / 2))
    have h3 (u v : ℝ) : |deriv neckLeft u * (1 / D) * neckLeft v| ≤ neckSlope / D := by
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hD), mul_one_div]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
        (div_le_div_of_nonneg_right (abs_deriv_neckLeft_le u) hD.le)
    refine (congrArg abs (h1.mul h2).deriv).trans_le ((abs_add_le _ _).trans
      ((add_le_add (h3 _ _) (le_trans (le_of_eq ?_) (h3 ((-t - m) / D + 1 / 2)
        ((t - m) / D + 1 / 2)))).trans_eq (by ring)))
    rw [← abs_neg]
    refine congrArg abs ?_
    simp only [Function.comp_apply, id_eq, Pi.neg_apply]
    ring
  have hm (r : ℝ) : MeasurableSet {p : ℝ × N.Slice | |p.1| ≤ r} :=
    measurableSet_le (by fun_prop) measurable_const
  have h1 (p : ℝ × N.Slice) (hp : m < |p.1|) : χ p.1 • a p = 0 := by rw [hχ0 _ hp.le, zero_smul]
  have h2 := h A s {t | |t| ≤ m} hA hg (fun p => χ p.1 • a p)
    (ha.smul (hχ.contMDiff.comp contMDiff_fst))
    (.intro ((isCompact_closedBall (0 : ℝ) m).prod isCompact_univ) fun p hp => h1 p (not_le.1
      fun h => hp ⟨mem_closedBall_zero_iff.2 h, mem_univ _⟩)) fun p hp => h1 p (not_le.1 hp)
  have h3 (p : ℝ × N.Slice) : ‖N.linear A (fun p => χ p.1 • a p) p‖ ≤
      2 * neckSlope / D * ‖{p : ℝ × N.Slice | |p.1| ≤ m}.indicator a p‖ := by
    rw [linear_smul hA ha hχ]
    by_cases hp : |p.1| ≤ m
    · rw [linear, h0 p hp, smul_zero, zero_add, norm_smul, indicator_of_mem (by exact hp)]
      exact mul_le_mul_of_nonneg_right (hχD _) (norm_nonneg _)
    · have h4 : χ =ᶠ[𝓝 p.1] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (not_le.1 hp)]
          with t ht using hχ0 t (le_of_lt ht)
      rw [h4.deriv_eq, h4.self_of_nhds, deriv_const, zero_smul, zero_smul, add_zero, norm_zero]
      exact mul_nonneg (div_nonneg hS hD.le) (norm_nonneg _)
  have h4 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all N.frame.cylinder.volume h3) 2
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (hm m)] at h4
  refine (eLpNorm_congr_ae (ae_restrict_of_forall_mem (hm _) fun p hp => ?_)).trans_le
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h2.trans
      ((mul_le_mul_right h4 _).trans_eq ?_)))
  · rw [hχ1 p.1 hp, one_smul]
  · rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg,
      mul_div_assoc']
    rfl

end FurtherProofs.InstantonKnot.SliceDatum
