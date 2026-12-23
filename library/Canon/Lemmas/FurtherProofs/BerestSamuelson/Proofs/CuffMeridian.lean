/-
Circles round the caps of a plat are meridians.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.Outline

/-!
# Circles round the caps of a plat are meridians

In cylindrical coordinates about the `y`-axis a cap is a line along the angle, so a circle round it
is a meridian of the plat beside every link that misses its disc.

## Main results

* `Canon.PlatModel.apply_spaceClass_eq_union_cuff`: adding a cuff is adding a meridian.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

/-- An injective immersion of a part of space carries the framed knots in this part to framed
knots. -/
theorem isSpaceKnot_comp {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hΦ : ContDiff ℝ ∞ Φ) (hi : InjOn Φ W)
    (hd : ∀ q ∈ W, Injective (fderiv ℝ Φ q)) {P V : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSpaceKnot P V) (hP : ∀ t, P t ∈ W) :
    IsSpaceKnot (fun t => Φ (P t)) fun t => fderiv ℝ Φ (P t) (V t) where
  smooth := hΦ.comp h.smooth
  smooth_framing := ((hΦ.fderiv_right (by simp)).comp h.smooth).clm_apply h.smooth_framing
  periodic t := by simp only [(h.periodic t).1, (h.periodic t).2, and_self]
  injective s t e := h.injective s t (hi (hP s) (hP t) e)
  independent t := by
    have e : HasDerivAt (fun t => Φ (P t)) (fderiv ℝ Φ (P t) (deriv P t)) t :=
      (hΦ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (h.smooth.differentiable (by simp) t).hasDerivAt
    rw [e.deriv, LinearIndependent.pair_iff]
    refine fun a b hab => LinearIndependent.pair_iff.1 (h.independent t) a b
      ((injective_iff_map_eq_zero _).1 (hd _ (hP t)) _ ?_)
    simpa using hab

/-! ### Coordinates about a cap -/

/-- Coordinates about the cap in the plane `y = y₀`: the cap is the vertical axis, and the height is
the angle, counted from `φ`. -/
def capChart (y₀ φ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  straighten (axialPoint (φ + q 2) (1 + q 0) (y₀ + q 1))

variable {y₀ φ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}

theorem contDiff_capChart : ContDiff ℝ ∞ (capChart y₀ φ) :=
  straighten.contDiff.comp (contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [axialPoint] <;> fun_prop)

theorem fderiv_capChart (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (capChart y₀ φ) q v =
      fderiv ℝ straighten (axialPoint (φ + q 2) (1 + q 0) (y₀ + q 1))
        (axialPoint (φ + q 2) (v 0) (v 1) +
          ((1 + q 0) * v 2) • !₂[-sin (φ + q 2), 0, cos (φ + q 2)]) := by
  have hc : ∀ (j : Fin 3) (c : ℝ), HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) => c + u j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) q := fun j c =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.const_add c
  have hG : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) =>
      axialPoint (φ + q 2) (1 + q 0) (y₀ + q 1)) q :=
    differentiableAt_euclidean.2 fun i => by fin_cases i <;> simp [axialPoint] <;> fun_prop
  refine (DFunLike.congr_fun (fderiv_comp q (straighten.contDiff.differentiable (by simp) _) hG)
    v).trans (congrArg (fderiv ℝ straighten _) ?_)
  ext i
  refine (DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q
    hG.hasFDerivAt).fderiv v).symm.trans ?_
  fin_cases i
  · refine (DFunLike.congr_fun ((hc 0 1).mul (hc 2 φ).cos).fderiv v).trans ?_
    simp [axialPoint]; ring
  · exact (DFunLike.congr_fun (hc 1 y₀).fderiv v).trans (by simp [axialPoint])
  · refine (DFunLike.congr_fun ((hc 0 1).mul (hc 2 φ).sin).fderiv v).trans ?_
    simp [axialPoint]; ring

theorem abs_lt_of_mem_ball (hq : q ∈ Metric.ball 0 (1 / 16)) (i : Fin 3) : |q i| < 1 / 16 :=
  (PiLp.norm_apply_le q i).trans_lt (mem_ball_zero_iff.1 hq)

theorem injective_fderiv_capChart (hq : q ∈ Metric.ball 0 (1 / 16)) :
    Injective (fderiv ℝ (capChart y₀ φ) q) := by
  have hs : ∀ p, Injective (fderiv ℝ straighten p) := fun p => by
    rw [← mfderiv_eq_fderiv]
    exact (straighten.mfderivToContinuousLinearEquiv (by simp) p).injective
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_capChart] at hv
  replace hv := (injective_iff_map_eq_zero _).1 (hs _) _ hv
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) hv
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) hv
  have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) hv
  simp [axialPoint] at h0 h1 h2
  have e := sin_sq_add_cos_sq (φ + q 2)
  have e2 : (1 + q 0) * v 2 = 0 := by
    linear_combination cos (φ + q 2) * h2 - sin (φ + q 2) * h0 - (1 + q 0) * v 2 * e
  have e0 : v 0 = 0 := by
    linear_combination cos (φ + q 2) * h0 + sin (φ + q 2) * h2 - v 0 * e
  have := abs_lt.1 (abs_lt_of_mem_ball hq 0)
  ext i
  fin_cases i
  exacts [e0, h1, (mul_eq_zero.1 e2).resolve_left (by linarith [this.1])]

theorem injOn_capChart : InjOn (capChart y₀ φ) (Metric.ball 0 (1 / 16)) := by
  intro p hp q hq h
  replace h := straighten.injective h
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) h
  have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h
  simp [axialPoint] at h0 h1 h2
  have hp0 := abs_lt.1 (abs_lt_of_mem_ball hp 0)
  have hp2 := abs_lt.1 (abs_lt_of_mem_ball hp 2)
  have hq2 := abs_lt.1 (abs_lt_of_mem_ball hq 2)
  have e : (1 + p 0) * sin (φ + p 2 - (φ + q 2)) = 0 := by
    rw [sin_sub]
    linear_combination cos (φ + q 2) * h2 - sin (φ + q 2) * h0
  have e2 := (sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_gt_three, hp2.1, hq2.2])
    (by linarith [pi_gt_three, hp2.2, hq2.1])).1
    ((mul_eq_zero.1 e).resolve_left (by linarith [hp0.1]))
  have e2' : p 2 = q 2 := by linarith
  rw [e2'] at h0 h2
  ext i
  fin_cases i
  · show p 0 = q 0
    linear_combination cos (φ + q 2) * h0 + sin (φ + q 2) * h2 -
      (p 0 - q 0) * sin_sq_add_cos_sq (φ + q 2)
  exacts [h1, e2']

/-- Near the axis of the coordinates about a cap the plat is the axis. -/
theorem capChart_mem_platSet {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} (hf : f '' endPoints = endPoints)
    (hy : y₀ ^ 2 = 1) (hφ : φ ∈ Icc 0 (π + 1 / 16)) (hq : q ∈ Metric.ball 0 (1 / 16)) :
    capChart y₀ φ q ∈ platSet f ↔ horizontalPart q = 0 := by
  have h0 := abs_lt.1 (abs_lt_of_mem_ball hq 0)
  have h1 := abs_lt.1 (abs_lt_of_mem_ball hq 1)
  have h2 := abs_lt.1 (abs_lt_of_mem_ball hq 2)
  have hz : capChart y₀ φ q 2 = (1 + q 0) * sin (φ + q 2) := by simp [capChart, axialPoint]
  have hs : -(1 / 8) ≤ sin (φ + q 2) := by
    rcases le_total 0 (φ + q 2) with h | h
    · rcases le_total (φ + q 2) π with h' | h'
      · exact (sin_nonneg_of_nonneg_of_le_pi h h').trans' (by norm_num)
      · have := sin_le (sub_nonneg.2 h')
        rw [sin_sub_pi] at this
        linarith [hφ.2, h2.2]
    · have := sin_le (neg_nonneg.2 h)
      rw [sin_neg] at this
      linarith [hφ.1, h2.1]
  have hK : capChart y₀ φ q ∈ platSet f ↔ capChart y₀ φ q ∈ straighten '' cups := by
    rcases le_total 0 (capChart y₀ φ q 2) with h | h
    · exact mem_platSet_iff_of_nonneg hf h
    · rw [mem_platSet_iff_of_le hf (h.trans (by norm_num)), straighten_mem_image_iff hf]
      rw [abs_of_nonpos h, hz]
      nlinarith
  rw [hK, capChart, (show Injective straighten from straighten.injective).mem_set_image,
    horizontalPart_apply, Complex.ext_iff]
  have e : ((1 + q 0) * cos (φ + q 2)) ^ 2 + ((1 + q 0) * sin (φ + q 2)) ^ 2 = (1 + q 0) ^ 2 := by
    linear_combination (1 + q 0) ^ 2 * sin_sq_add_cos_sq (φ + q 2)
  show ((1 + q 0) * cos (φ + q 2)) ^ 2 + ((1 + q 0) * sin (φ + q 2)) ^ 2 = 1 ∧
    (y₀ + q 1) ^ 2 = 1 ↔ q 0 = 0 ∧ q 1 = 0
  rw [e]
  refine and_congr ⟨fun h => ?_, fun h => by norm_num [h]⟩ ⟨fun h => ?_, fun h => by simp [h, hy]⟩
  · exact (mul_eq_zero.1 (show q 0 * (2 + q 0) = 0 by linear_combination h)).resolve_right
      (by linarith)
  · have h' : q 1 * (2 * y₀ + q 1) = 0 := by linear_combination h - hy
    refine (mul_eq_zero.1 h').resolve_right fun h => ?_
    rcases sq_eq_one_iff.1 hy with rfl | rfl <;> linarith

/-- A cuff is a horizontal circle of the coordinates about its cap, framed radially. -/
theorem cuff_eq_range (ρ : ℝ) : cuff y₀ φ ρ = range fun t =>
    spaceFramedPoint (capChart y₀ φ (horizontalVec ((ρ : ℂ) * unitLoop t)))
      (fderiv ℝ (capChart y₀ φ) (horizontalVec ((ρ : ℂ) * unitLoop t))
        (horizontalVec (unitLoop t))) := by
  refine congrArg range (funext fun t => ?_)
  have h : ∀ r : ℝ, horizontalVec ((r : ℂ) * unitLoop t) =
      !₂[r * cos (2 * π * t), r * sin (2 * π * t), 0] := fun r => by
    ext i
    fin_cases i <;> simp [horizontalVec, unitLoop_eq, Complex.exp_re, Complex.exp_im]
  have h1 := h 1
  rw [Complex.ofReal_one, one_mul] at h1
  rw [fderiv_capChart, h, h1]
  show spaceFramedPoint _ (mfderiv (𝓡 3) (𝓡 3) straighten _ _) = _
  rw [mfderiv_eq_fderiv]
  simp [capChart]
  rfl

variable {R : Type*} [CommRing R] {K : Canon.Knot} {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}
  {S : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}

/-- **A cuff is a meridian** of the plat, beside a link off its disc. -/
theorem apply_spaceClass_eq_union_cuff (A : Rˣ) (hf : IsFootFixing f)
    (hK : K.1.image = platSet (quarterTurn.trans f))
    {x : Module.End R (SkeinModule K.complementOrientation R A)}
    (hx : ∀ L U, K.IsMeridianExtension L U →
      x (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A U)
    (hS : IsLinkIn K.1.imageᶜ S) {y₀ φ ρ : ℝ} (hy : y₀ ^ 2 = 1) (hφ : φ ∈ Icc 0 (π + 1 / 16))
    (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 50))
    (hd : ∀ σ ∈ Icc (0 : ℝ) ρ, ∀ t, ∀ v ∈ S,
      v.proj ≠ straighten (axialPoint φ (1 + σ * cos t) (y₀ + σ * sin t))) :
    x (spaceClass K R A S) = spaceClass K R A (S ∪ cuff y₀ φ ρ) := by
  have hf' : quarterTurn.trans f '' endPoints = endPoints := by
    rw [Diffeomorph.coe_trans, image_comp]
    refine Eq.trans (congrArg _ ?_) hf.image_endPoints
    ext p
    constructor
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      exact ⟨by simpa using h2, by simpa using h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(p.2, -p.1), ⟨h2, by simpa using h1⟩, by simp⟩
  let W : Set (EuclideanSpace ℝ (Fin 3)) :=
    Metric.ball 0 (1 / 16) ∩ capChart y₀ φ ⁻¹' (Bundle.TotalSpace.proj '' S)ᶜ
  have hW : IsOpen W := Metric.isOpen_ball.inter
    (hS.isCompact.isClosed.isOpen_compl.preimage contDiff_capChart.continuous)
  have hdisc : ∀ z : ℂ, ‖z‖ ≤ ρ → 0 + horizontalVec z ∈ W := fun z hz => by
    rw [zero_add]
    refine ⟨mem_ball_zero_iff.2 (by rw [norm_horizontalVec]; linarith [hρ.2]), ?_⟩
    rintro ⟨v, hv, e⟩
    refine hd ‖z‖ ⟨norm_nonneg z, hz⟩ z.arg v hv (e.trans ?_)
    simp [capChart, horizontalVec, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  have hline : ∀ q ∈ W, (capChart y₀ φ q ∈ K.1.image ↔ horizontalPart (q - 0) = 0) :=
    fun q hq => by
      rw [hK, sub_zero]
      exact capChart_mem_platSet hf' hy hφ hq.1
  -- the circle with all framings
  let P : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => horizontalVec ((ρ : ℂ) * unitLoop t)
  have hP : ∀ t, P t ∈ W := fun t => by
    have := hdisc ((ρ : ℂ) * unitLoop t) (by simp [norm_unitLoop, abs_of_pos hρ.1])
    rwa [zero_add] at this
  have hknot : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → IsSpaceKnot (fun t => capChart y₀ φ (P t))
      fun t => fderiv ℝ (capChart y₀ φ) (P t) (a • P t + b • vertical) := fun a b hab => by
    have h := isSpaceKnot_circle 0 (z := (ρ : ℂ)) (by exact_mod_cast hρ.1.ne') (ε := 1)
      (.inl rfl) hab
    simp only [one_mul, zero_add] at h
    exact isSpaceKnot_comp contDiff_capChart injOn_capChart
      (fun q hq => injective_fderiv_capChart hq) h fun t => (hP t).1
  have hPK : ∀ t, capChart y₀ φ (P t) ∉ K.1.image := fun t h => by
    have e := (hline _ (hP t)).1 h
    rw [sub_zero, horizontalPart_horizontalVec] at e
    have := congrArg norm e
    simp [norm_unitLoop, hρ.1.ne'] at this
  -- the meridian
  obtain ⟨L, hL⟩ := hS.exists_complementLink
  have h01 := hknot 0 1 (.inr one_ne_zero)
  obtain ⟨μ, hμ⟩ := IsLinkIn.exists_complementLink (K := K)
    ⟨spaceKnot h01, support_spaceKnot h01, image_spaceKnot h01 ▸ range_subset_iff.2 hPK⟩
  rw [← range_comp] at hμ
  have hoff : ∀ p ∈ L.image, ∀ q ∈ W, toSphereThree (capChart y₀ φ q) ≠ p.1 := by
    rintro _ ⟨w, hw, rfl⟩ q hq e
    obtain ⟨v, hv, e'⟩ := hL.le (mem_image_of_mem _ hw)
    exact hq.2 ⟨v, hv, toSphereThree_injective ((congrArg Bundle.TotalSpace.proj e').trans e.symm)⟩
  have hdis : Disjoint L.image μ.image := by
    refine disjoint_left.2 fun p hp => ?_
    rintro ⟨w, hw, rfl⟩
    obtain ⟨t, e⟩ := hμ.le (mem_image_of_mem _ hw)
    exact hoff _ hp _ (hP t) (congrArg Bundle.TotalSpace.proj e)
  obtain ⟨U, hU, hiso⟩ := K.exists_isMeridianExtension_union_chartCircle hW
    contDiff_capChart.contDiffOn (injOn_capChart.mono inter_subset_left)
    (fun q hq => injective_fderiv_capChart hq.1) hρ.1 hdisc hline hoff
    (by simpa [Function.comp_def, P] using hμ) hdis
  -- its framing turns
  have hPs : ContDiff ℝ ∞ fun p : ℝ × ℝ => P p.2 :=
    horizontalVec.contDiff.comp (contDiff_const.mul (contDiff_unitLoop.comp contDiff_snd))
  have hu := spaceClass_union_eq_of_family (R := R) (A := A) hS
    (P := fun p => capChart y₀ φ (P p.2))
    (W := fun p => fderiv ℝ (capChart y₀ φ) (P p.2) ((p.1 / ρ) • P p.2 + (1 - p.1) • vertical))
    (contDiff_capChart.comp hPs)
    (((contDiff_capChart.fderiv_right (by simp)).comp hPs).clm_apply
      (((contDiff_fst.div_const ρ).smul hPs).add
        ((contDiff_const.sub contDiff_fst).smul contDiff_const)))
    (fun u _ => hknot (u / ρ) (1 - u) (by
      by_contra! h
      rw [div_eq_zero_iff, or_iff_left hρ.1.ne'] at h
      linarith)) (fun _ _ => hPK) fun _ _ t v hv e => (hP t).2 ⟨v, hv, e⟩
  rw [spaceClass_eq hL, hx L U hU, ← SkeinModule.mk_eq_mk_of_isIsotopic hiso, cuff_eq_range]
  refine (spaceClass_eq ?_).symm.trans (hu.trans ?_)
  · rw [FramedLink.support_union, image_union, image_union, hL, hμ, ← range_comp]
    simp [Function.comp_def]
  · have e : ∀ t, (1 / ρ) • P t = horizontalVec (unitLoop t) := fun t => by
      rw [← map_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        one_div_mul_cancel hρ.1.ne', Complex.ofReal_one, one_mul]
    simp only [e, sub_self, zero_smul, add_zero, P]

end Canon.PlatModel

end
