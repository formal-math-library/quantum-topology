/-
Solutions of a gauged problem that are exponentially small at the ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugeEquiv
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Spaces
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Targets
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Regularity

/-!
# Decaying solutions

A section of a weighted space whose weight grows at all ends is exponentially small there.  If it
solves the linear problem with an admitted right-hand side, it is smooth and decays with all
derivatives, so it is an admitted section.

## Main results

* `KnotContact.DiscProblem.IsGaugedBy.isExpDecaying_of_equation`: small solutions decay with all
  derivatives.
* `KnotContact.DiscProblem.IsGaugedBy.exists_mem_sections_of_decay`: solutions in weighted spaces.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff
open ScaledHalfPlane (area scale jet realBoundary)
open FloerAnalysis (CR.realSubspace)

noncomputable section

namespace KnotContact

open Gluing (endWeight)

variable {P : DiscProblem} {Φ : ℂ → Vec →L[ℂ] Vec} {T : Option (Fin P.arity) → ℝ → Vec →L[ℝ] Vec}
  {X : Finset ℂ}

/-- Inside the half plane there are no punctures. -/
theorem puncturedHalf_mem_nhds {k : ℕ} {x : Fin k → ℝ} {z : ℂ} (hz : 0 < z.im) :
    puncturedHalf x ∈ 𝓝 z :=
  Filter.mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
    fun y (hy : 0 < y.im) => ⟨hy.le, fun i hi => hy.ne' (by rw [hi, Complex.ofReal_im])⟩

/-- A weight with positive exponents grows exponentially at the ends. -/
theorem DiscProblem.IsMarkedBy.exists_exp_le_endWeight (hX : P.IsMarkedBy X) {δ δ' : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 2 * δ') (e : Option (Fin P.arity)) : ∃ κ > 0, ∃ c > 0, ∃ R, ∀ w ∈ endStrip,
      R ≤ endSign e * w.re →
        c * Real.exp (κ * (endSign e * w.re)) ≤ endWeight X δ δ' (endPoint P.puncture e w) := by
  obtain ⟨R, hR⟩ := hX.exists_scale_le e
  obtain ⟨R', hR'⟩ := exists_mapsTo_endPoint P.puncture e
  have h1 : ∀ w ∈ endStrip, max R (R' + 1) ≤ endSign e * w.re → 2 ^ (-δ) * Real.exp (-δ * w.re) ≤
      scale X (endPoint P.puncture e w) ^ (-δ) := fun w hw hN => by
    have h2 : endPoint P.puncture e w ∈ upperHalf \ X := hX.sdiff_eq ▸ hR' ⟨hw, by
      show R' < _
      linarith [le_of_max_le_right hN]⟩
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_nonpos
      (ScaledHalfPlane.scale_pos hX.1.1 h2.2) (hR w (le_of_max_le_left hN)) (by linarith))
    rw [Complex.norm_exp, Real.mul_rpow zero_le_two (Real.exp_pos _).le, ← Real.exp_mul,
      mul_comm (-δ)]
  cases e with
  | some i =>
    refine ⟨δ, hδ, 2 ^ (-δ), by positivity, _, fun w hw hN => (le_of_eq ?_).trans
      ((h1 w hw hN).trans (le_mul_of_one_le_right (Real.rpow_nonneg
        (inv_nonneg.2 (Real.sqrt_nonneg _)) _) (Real.one_le_rpow ?_ (by linarith))))⟩
    · rw [endSign, Option.elim_some]
      ring_nf
    · nlinarith [sq_nonneg ‖endPoint P.puncture (some i) w‖]
  | none =>
    refine ⟨2 * δ' - δ, by linarith, 2 ^ (-δ), by positivity, _, fun w hw hN => (le_of_eq ?_).trans
      (mul_le_mul (h1 w hw hN) (Real.rpow_le_rpow (z := δ') (x := ‖Complex.exp w‖ ^ 2)
        (by positivity) ?_ (by linarith)) (by positivity) (Real.rpow_nonneg
          (inv_nonneg.2 (Real.sqrt_nonneg _)) _))⟩
    · rw [endSign, Option.elim_none, Complex.norm_exp, ← Real.rpow_natCast,
        ← Real.rpow_mul (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc, ← Real.exp_add]
      congr 2
      push_cast
      ring
    · rw [endPoint_none]
      linarith

/-- The Cauchy-Riemann operator in the strip coordinate of an end. -/
theorem fderivWithin_endPoint {k : ℕ} {x : Fin k → ℝ} {e : Option (Fin k)} {v : ℂ → Vec} {w : ℂ}
    (hw : w ∈ endStrip)
    (h : DifferentiableWithinAt ℝ (fun w => v (endPoint x e w)) endStrip w) :
    fderivWithin ℝ (fun w => v (endPoint x e w)) endStrip w 1 +
      Complex.I • fderivWithin ℝ (fun w => v (endPoint x e w)) endStrip w Complex.I =
    (starRingEnd ℂ) (Complex.exp w) • (fderivWithin ℝ v upperHalf (endPoint x e w) 1 +
      Complex.I • fderivWithin ℝ v upperHalf (endPoint x e w) Complex.I) := by
  set A := fderivWithin ℝ v upperHalf (endPoint x e w)
  have h1 (ζ : ℂ) : fderivWithin ℝ (fun w => v (endPoint x e w)) endStrip w ζ =
      A (Complex.exp w * ζ) := fderivWithin_comp_exp (x := e.elim 0 x) hw h ζ
  have hA (z : ℂ) : A z = (z.re : ℂ) • A 1 + (z.im : ℂ) • A Complex.I := by
    rw [Complex.coe_smul, Complex.coe_smul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    exact Complex.ext (by simp) (by simp)
  have h2 : (starRingEnd ℂ) (Complex.exp w) =
      (Complex.exp w).re - (Complex.exp w).im * Complex.I := Complex.ext (by simp) (by simp)
  rw [h1, h1, hA (Complex.exp w * 1), hA (Complex.exp w * Complex.I), h2]
  generalize Complex.exp w = p
  simp only [Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im]
  match_scalars
  · ring
  · linear_combination (p.im : ℂ) * Complex.I_sq

namespace DiscProblem.IsGaugedBy

variable (h : P.IsGaugedBy Φ T) (hX : P.IsMarkedBy X)
include h

/-- The term of order zero in the frame, in the strip coordinate of an end. -/
theorem isEndBounded_gaugePotential (hX : P.IsMarkedBy X) (e : Option (Fin P.arity)) :
    IsEndBounded (endSign e) fun w => (starRingEnd ℂ) (Complex.exp w) •
      gaugePotential Φ P.potential (endPoint P.puncture e w) := by
  obtain ⟨R, hR⟩ := exists_mapsTo_endPoint P.puncture e
  exact (h.isExpDecaying_term e).isEndBounded_of_sub (endSign_eq e) (h.contDiffOn_term e)
    (contDiff_conj_exp.contDiffOn.smul ((hX.sdiff_eq ▸ h.contDiffOn_gaugePotential hX).comp
      (contDiff_endPoint _ _).contDiffOn hR))

/-- The inverse of the frame is complex linear. -/
theorem inverse_smul {z : ℂ} (hz : z ∈ puncturedHalf P.puncture) (c : ℂ) (v : Vec) :
    ((Φ z).restrictScalars ℝ).inverse (c • v) = c • ((Φ z).restrictScalars ℝ).inverse v := by
  rw [(restrictScalars_inverse (h.bijective z hz)).2.2]
  exact map_smul (Φ z).inverse c v

include hX

/-- A smooth solution with real boundary values that is exponentially small at an end decays there
with all derivatives. -/
theorem isExpDecaying_of_equation {g v : ℂ → Vec} (hg : g ∈ discTargets P.puncture)
    (hv : ContDiffOn ℝ ∞ v (upperHalf \ X))
    (hreal : ∀ s : ℝ, (s : ℂ) ∉ X → v s ∈ CR.realSubspace 3)
    (heq : ∀ z ∈ upperHalf \ X, fderivWithin ℝ v upperHalf z 1 +
      Complex.I • fderivWithin ℝ v upperHalf z Complex.I + gaugePotential Φ P.potential z (v z) =
        ((Φ z).restrictScalars ℝ).inverse (g z)) (e : Option (Fin P.arity))
    {κ M N : ℝ} (hκ : 0 < κ) (hs : ∀ w ∈ endStrip, N ≤ endSign e * w.re →
      ‖v (endPoint P.puncture e w)‖ ≤ M * Real.exp (-κ * (endSign e * w.re))) :
    IsExpDecaying (endSign e) fun w => v (endPoint P.puncture e w) := by
  obtain ⟨R, hR⟩ := exists_mapsTo_endPoint P.puncture e
  obtain ⟨R', hR'⟩ := h.isEndBounded_gaugePotential hX e
  have hge : IsExpDecaying (endSign e) fun w =>
      (starRingEnd ℂ) (Complex.exp w) • g (endPoint P.puncture e w) := by
    cases e with
    | none => simpa only [endPoint_none, endSign, Option.elim_none] using hg.2.2.2
    | some i => exact hg.2.2.1 i
  have hgs : ContDiffOn ℝ ∞ (fun w =>
      (starRingEnd ℂ) (Complex.exp w) • g (endPoint P.puncture e w)) (stripTail (endSign e) R) :=
    contDiff_conj_exp.contDiffOn.smul (hg.2.1.comp (contDiff_endPoint _ _).contDiffOn hR)
  have hi : ContDiffOn ℝ ∞ (fun w => ((Φ (endPoint P.puncture e w)).restrictScalars ℝ).inverse)
      (stripTail (endSign e) R) := h.contDiffOn_inverse.comp (contDiff_endPoint _ _).contDiffOn hR
  have hsub : {w ∈ endStrip | max (max R R') N + 1 ≤ endSign e * w.re} ⊆
      stripTail (endSign e) R ∩ stripTail (endSign e) R' := fun w hw => by
    have h1 : max (max R R') N + 1 ≤ endSign e * w.re := hw.2
    have h2 := le_max_left (max R R') N
    exact ⟨⟨hw.1, by show R < _; linarith [le_max_left R R']⟩,
      hw.1, by show R' < _; linarith [le_max_right R R']⟩
  have hvs : ContDiffOn ℝ ∞ (fun w => v (endPoint P.puncture e w)) (stripTail (endSign e) R) :=
    (hX.sdiff_eq ▸ hv).comp (contDiff_endPoint _ _).contDiffOn hR
  refine ScaledHalfPlane.isExpDecaying_of_equation (R := max (max R R') N + 1) (endSign_eq e)
    ((hR'.1 ()).mono fun w hw => (hsub hw).2) (fun n => ?_)
    ((h.isEndBounded_inverse e).clm_apply (endSign_eq e) hge hgs)
    ((hi.clm_apply hgs).mono fun w hw => (hsub hw).1) (hvs.mono fun w hw => (hsub hw).1)
    (fun w hw hN him => ?_) (fun w hw hN => ?_) hκ fun w hw hN => hs w hw (by
      linarith [le_max_right (max R R') N])
  · obtain ⟨C, hC⟩ := hR'.2 n le_top
    refine ⟨C, fun w hw hN => ?_⟩
    rw [← iteratedFDerivWithin_stripTail _ n (hsub ⟨hw, hN.le⟩).2]
    exact hC () w (hsub ⟨hw, hN.le⟩).2
  · have h1 : endPoint P.puncture e w ∈ upperHalf \ X := hX.sdiff_eq ▸ hR (hsub ⟨hw, hN⟩).1
    have h2 : (((endPoint P.puncture e w).re : ℝ) : ℂ) = endPoint P.puncture e w := by
      refine Complex.ext rfl ?_
      rw [Complex.ofReal_im, endPoint, Complex.add_im, Complex.ofReal_im, Complex.exp_im]
      rcases him with him | him <;> simp [him]
    rw [← h2]
    exact hreal _ (h2 ▸ h1.2)
  · have h1 : endPoint P.puncture e w ∈ puncturedHalf P.puncture := hR (hsub ⟨hw, hN.le⟩).1
    have h2 := (hsub ⟨hw, hN.le⟩).1
    rw [fderivWithin_endPoint hw (((hvs w h2).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _
      ((isOpen_endSide _ _).mem_nhds h2.2))).differentiableWithinAt (by simp)), h.inverse_smul h1,
      ← heq _ (hX.sdiff_eq ▸ h1)]
    exact (smul_add _ _ _).symm

/-- **Solutions in the spaces of sections that decay** at all ends are admitted sections, if their
right-hand sides are admitted. -/
theorem exists_mem_sections_of_decay {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : δ < 2 * δ') {g : ℂ → Vec}
    (hg : g ∈ discTargets P.puncture)
    {ξ : ScaledHalfPlane.sections X (endWeight X δ δ') fun s => (P.frame s).range}
    (hξ : (ScaledHalfPlane.operator X (endWeight X δ δ') (fun s => (P.frame s).range)
      P.potential ξ : ℂ → _) =ᵐ[area X (endWeight X δ δ')] fun z => scale X z • g z) :
    ∃ v ∈ P.sections, P.operator v = g ∧ (ξ.1 : ℂ → _) =ᵐ[area X (endWeight X δ δ')] jet X v := by
  obtain ⟨C, hw⟩ := Gluing.isWeight_endWeight hX.1 δ δ'
  obtain ⟨M, N, hM, hN, hMN⟩ := h.exists_equiv hX hw
  obtain ⟨ζ, rfl⟩ := M.surjective ξ
  have hg' : ContDiffOn ℝ ∞ (fun z => ((Φ z).restrictScalars ℝ).inverse (g z)) (upperHalf \ X) :=
    hX.sdiff_eq ▸ h.contDiffOn_inverse.clm_apply hg.2.1
  obtain ⟨C', hC'⟩ := h.exists_norm_gaugePotential_le hX
  have hB := ScaledHalfPlane.isBoundedField_symbol (w := endWeight X δ δ') hX.1
    (h.contDiffOn_gaugePotential hX).continuousOn hC'
  have hζ : (ScaledHalfPlane.operator X (endWeight X δ δ') (realBoundary 3)
      (gaugePotential Φ P.potential) ζ : ℂ → _) =ᵐ[area X (endWeight X δ δ')]
        fun z => scale X z • ((Φ z).restrictScalars ℝ).inverse (g z) := by
    filter_upwards [hN (ScaledHalfPlane.operator X (endWeight X δ δ') (realBoundary 3)
      (gaugePotential Φ P.potential) ζ), hξ, ScaledHalfPlane.ae_mem_area X (endWeight X δ δ')]
      with z e₁ e₂ hz
    rw [hMN, e₁] at e₂
    rw [← map_smul, ← e₂, (h.frame_inverse (hX.sdiff_eq ▸ hz) _).2]
  obtain ⟨C₀, -, hC₀⟩ := ScaledHalfPlane.exists_representative 3 X.card C
  obtain ⟨v, hv, hreal, hvζ, hvC, -, -⟩ := hC₀ X _ hX.1 le_rfl hw (realBoundary 3) ζ
  obtain ⟨hvs, -, heq⟩ := ScaledHalfPlane.contDiffOn_of_operator_eq hX.1 hw
    (h.contDiffOn_gaugePotential hX) hB hg' hζ hv hreal hvζ
  have hve (e : Option (Fin P.arity)) :
      IsExpDecaying (endSign e) fun w => v (endPoint P.puncture e w) := by
    obtain ⟨κ, hκ, c, hc, R, hR⟩ := hX.exists_exp_le_endWeight hδ hδ' e
    obtain ⟨R', hR'⟩ := exists_mapsTo_endPoint P.puncture e
    refine h.isExpDecaying_of_equation hX hg hvs hreal heq e hκ (M := C₀ * ‖ζ‖ / c)
      (N := max R (R' + 1)) fun w hw hN => ?_
    have h1 := hR w hw (le_of_max_le_left hN)
    have h2 := hvC (endPoint P.puncture e w) (hX.sdiff_eq ▸ hR' ⟨hw, by
      show R' < _
      linarith [le_of_max_le_right hN]⟩)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans h2
  classical
  let u (z : ℂ) : Vec := if z ∈ puncturedHalf P.puncture then Φ z (v z) else 0
  have hu : EqOn u (fun z => (Φ z).restrictScalars ℝ (v z)) (puncturedHalf P.puncture) :=
    fun z hz => if_pos hz
  have hvs' : ContDiffOn ℝ ∞ v (puncturedHalf P.puncture) := hX.sdiff_eq ▸ hvs
  have hus : ContDiffOn ℝ ∞ u (puncturedHalf P.puncture) :=
    (h.contDiffOn_frame.clm_apply hvs').congr hu
  have hue (e : Option (Fin P.arity)) :
      IsExpDecaying (endSign e) fun w => u (endPoint P.puncture e w) := by
    obtain ⟨R, hR⟩ := exists_mapsTo_endPoint P.puncture e
    exact ((h.isEndBounded_frame e).clm_apply (endSign_eq e) (hve e)
      (hvs'.comp (contDiff_endPoint _ _).contDiffOn hR)).congr (R := R) fun w hw hwR =>
        hu (hR ⟨hw, hwR⟩)
  refine ⟨u, ⟨fun z hz => if_neg hz, hus, fun s hs => ?_, fun i => hue (some i), 0, ?_⟩, ?_, ?_⟩
  · have hs' : (s : ℂ) ∈ puncturedHalf P.puncture :=
      ⟨by simp, fun i hi => hs i (Complex.ofReal_injective hi)⟩
    rw [hu hs', h.range_frame s hs]
    exact ⟨v s, hreal s (hX.sdiff_eq ▸ hs' : (s : ℂ) ∈ upperHalf \ X).2, rfl⟩
  · simpa only [endPoint_none, endSign, Option.elim_none, zero_smul, sub_zero] using hue none
  · ext1 z
    by_cases hz : z ∈ puncturedHalf P.puncture
    · have h1 : HasFDerivWithinAt (fun z => (Φ z).restrictScalars ℝ) _ upperHalf z :=
        (((h.contDiffOn_frame z hz).mono_of_mem_nhdsWithin
          (puncturedHalf_mem_nhdsWithin hz)).differentiableWithinAt (by simp)).hasFDerivWithinAt
      have h2 := (differentiableWithinAt_upperHalf hvs' hz).hasFDerivWithinAt
      have h3 := ((h1.clm_apply h2).congr_of_eventuallyEq (f₁ := u) (Filter.mem_of_superset
        (puncturedHalf_mem_nhdsWithin hz) hu) (hu hz)).fderivWithin (uniqueDiffOn_upperHalf z hz.1)
      rw [operator, dbarOperator, if_pos hz, h3, hu hz]
      have h4 := congrArg (Φ z) (heq z (hX.sdiff_eq ▸ hz))
      rw [map_add, map_add, map_smul, (h.frame_inverse hz _).1, h.map_gaugePotential hz] at h4
      rw [← h4]
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.coe_restrictScalars', smul_add]
      abel
    · rw [operator, dbarOperator, if_neg hz, hg.1 z hz]
  · refine ScaledHalfPlane.ae_eq_jet hX.1 hw ?_ fun z hz => ?_
    · filter_upwards [hM ζ, hvζ, ScaledHalfPlane.ae_mem_area X (endWeight X δ δ')] with z e₁ e₂ hz
      rw [e₁, e₂, hu (hX.sdiff_eq ▸ hz)]
      rfl
    · exact hus.contDiffAt (puncturedHalf_mem_nhds hz)

end DiscProblem.IsGaugedBy

end KnotContact

end
