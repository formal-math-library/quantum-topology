/-
The level set of a regular direction of a complex function is a compact surface with edge.
-/
import Canon.Knot.Seifert
import Canon.Lemmas.Knot.RayLevel
import Canon.Lemmas.Knot.SeifertLevelSet

/-!
# The level surface of a regular direction

Let `Φ` be a smooth complex function on `ℝ³` with zero set `C`, and let `u` be a unit complex
number.  The union of `C` with the set `Knot.rayLevel Φ u`, where `Φ` lies on the open ray
`ℝ_{>0} u`, is the set given by the equation `Im (conj u * Φ) = 0` and the inequality
`Re (conj u * Φ) ≥ 0` (`Knot.union_rayLevel_eq`).  If `Φ` has positive real part far away and
`u` has negative real part, this set is compact; if the differential of `Φ` is onto along `C`
and the differential of `Im (conj u * Φ)` does not vanish on the ray level, it is a smooth
surface with edge `C` (`Knot.isCompact_union_rayLevel_and_charts`).
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set

namespace Knot

/-- For a complex number `u` of modulus `1`, a complex number `z` is the real multiple `r • u`
exactly when `conj u * z = r`. -/
theorem eq_smul_iff_conj_mul_eq {u : ℂ} (hu : ‖u‖ = 1) {z : ℂ} {r : ℝ} :
    z = r • u ↔ conj u * z = r := by
  have h1 : conj u * u = 1 := by
    rw [Complex.conj_mul', hu]
    simp
  rw [Complex.real_smul]
  constructor
  · rintro rfl
    rw [mul_left_comm, h1, mul_one]
  · intro h
    calc z = conj u * z * u := by rw [mul_right_comm, h1, one_mul]
      _ = r * u := by rw [h]

/-- The zero set of `Φ` together with the points where `Φ` lies on the open ray `ℝ_{>0} u` is
given by the equation `Im (conj u * Φ) = 0` and the inequality `Re (conj u * Φ) ≥ 0`. -/
theorem union_rayLevel_eq {Φ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hzero : ∀ x, Φ x = 0 ↔ x ∈ C) {u : ℂ}
    (hu : ‖u‖ = 1) :
    C ∪ rayLevel Φ u = {x | (conj u * Φ x).im = 0 ∧ 0 ≤ (conj u * Φ x).re} := by
  ext x
  constructor
  · rintro (hx | ⟨r, hr, hxr⟩)
    · rw [mem_ofPred_eq, (hzero x).2 hx, mul_zero]
      simp
    · rw [mem_ofPred_eq, (eq_smul_iff_conj_mul_eq hu).1 hxr]
      exact ⟨Complex.ofReal_im r, by rw [Complex.ofReal_re]; exact hr.le⟩
  · rintro ⟨h1, h2⟩
    have h3 : Φ x = (conj u * Φ x).re • u :=
      (eq_smul_iff_conj_mul_eq hu).2 (Complex.ext (by simp) (by simp [h1]))
    rcases h2.eq_or_lt with h0 | h0
    · left
      rw [← hzero x, h3, ← h0, zero_smul]
    · exact Or.inr ⟨_, h0, h3⟩

/-- The zero set of `Φ` is given by the equations `Im (conj u * Φ) = 0` and
`Re (conj u * Φ) = 0`, for `u` of modulus `1`. -/
theorem eq_setOf_conj_mul_eq_zero {Φ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hzero : ∀ x, Φ x = 0 ↔ x ∈ C) {u : ℂ}
    (hu : ‖u‖ = 1) :
    C = {x | (conj u * Φ x).im = 0 ∧ (conj u * Φ x).re = 0} := by
  ext x
  rw [← hzero x, mem_ofPred_eq]
  constructor
  · intro hx
    rw [hx, mul_zero]
    simp
  · rintro ⟨h1, h2⟩
    have h3 : Φ x = (0 : ℝ) • u :=
      (eq_smul_iff_conj_mul_eq hu).2 (Complex.ext (by simp [h2]) (by simp [h1]))
    rw [h3, zero_smul]

/-- **The level surface of a regular direction.**  Let `Φ` be a smooth complex function on `ℝ³`
with zero set `C`, with positive real part far away and with surjective differential along `C`,
and let `u` be a unit complex number with negative real part such that the differential of
`Im (conj u * Φ)` does not vanish where `Φ` lies on the open ray `ℝ_{>0} u`.  Then the union of
`C` and that set is compact, it is a smooth surface near each of its points off `C` and a smooth
surface with edge `C` near each point of `C`, and the differential of `Im (conj u * Φ)` does not
vanish on `C` either. -/
theorem isCompact_union_rayLevel_and_charts {Φ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hΦ : ContDiff ℝ ∞ Φ)
    (hzero : ∀ x, Φ x = 0 ↔ x ∈ C) (hfar : ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → 0 < (Φ x).re)
    (hsub : ∀ p ∈ C, Function.Surjective (fderiv ℝ Φ p)) {u : ℂ} (hu : ‖u‖ = 1)
    (hu' : u.re < 0)
    (hreg : ∀ p ∈ rayLevel Φ u, fderiv ℝ (fun x => (conj u * Φ x).im) p ≠ 0) :
    IsCompact (C ∪ rayLevel Φ u) ∧
      (∀ p ∈ (C ∪ rayLevel Φ u) \ C, IsSurfaceAt (C ∪ rayLevel Φ u) p) ∧
      (∀ p ∈ C, IsSurfaceWithEdgeAt (C ∪ rayLevel Φ u) C p) ∧
      ∀ p ∈ C, fderiv ℝ (fun x => (conj u * Φ x).im) p ≠ 0 := by
  have h1 : conj u * u = 1 := by
    rw [Complex.conj_mul', hu]
    simp
  have hf : ContDiff ℝ ∞ fun x => (conj u * Φ x).im :=
    Complex.imCLM.contDiff.comp (contDiff_const.mul hΦ)
  have hh : ContDiff ℝ ∞ fun x => (conj u * Φ x).re :=
    Complex.reCLM.contDiff.comp (contDiff_const.mul hΦ)
  have hG := union_rayLevel_eq hzero hu
  have hC := eq_setOf_conj_mul_eq_zero hzero hu
  -- vectors on which the differentials are independent
  have hvec : ∀ p ∈ C, ∃ v w : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun x => (conj u * Φ x).im) p v = 1 ∧
      fderiv ℝ (fun x => (conj u * Φ x).im) p w = 0 ∧
      fderiv ℝ (fun x => (conj u * Φ x).re) p w = 1 := by
    intro p hp
    obtain ⟨w, hw⟩ := hsub p hp u
    obtain ⟨v, hv⟩ := hsub p hp (Complex.I * u)
    refine ⟨v, w, ?_, ?_, ?_⟩
    · rw [fderiv_im_const_mul (hΦ.differentiable (by simp) p), hv, mul_left_comm, h1, mul_one,
        Complex.I_im]
    · rw [fderiv_im_const_mul (hΦ.differentiable (by simp) p), hw, h1, Complex.one_im]
    · rw [fderiv_re_const_mul (hΦ.differentiable (by simp) p), hw, h1, Complex.one_re]
  refine ⟨?_, fun p hp => ?_, fun p hp => ?_, fun p hp h0 => ?_⟩
  · -- compactness
    obtain ⟨R, hR⟩ := hfar
    have hclosed : IsClosed (C ∪ rayLevel Φ u) := by
      rw [hG]
      exact (isClosed_eq hf.continuous continuous_const).inter
        (isClosed_le continuous_const hh.continuous)
    refine Metric.isCompact_of_isClosed_isBounded hclosed
      ((Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := R)).subset ?_)
    intro x hx
    rw [mem_ball_zero_iff]
    by_contra hlt
    have hpos := hR x (not_lt.1 hlt)
    rw [hG] at hx
    have h3 : Φ x = (conj u * Φ x).re • u :=
      (eq_smul_iff_conj_mul_eq hu).2 (Complex.ext (by simp) (by simp [hx.1]))
    rw [h3, Complex.smul_re, smul_eq_mul] at hpos
    nlinarith [hx.2]
  · -- charts off the zero set
    have hpG : p ∈ {x | (conj u * Φ x).im = 0 ∧ 0 ≤ (conj u * Φ x).re} := hG ▸ hp.1
    have hpos : 0 < (conj u * Φ p).re := by
      refine lt_of_le_of_ne hpG.2 fun h0 => hp.2 ?_
      rw [hC]
      exact ⟨hpG.1, h0.symm⟩
    refine isSurfaceAt_of_levelSet (U := {x | 0 < (conj u * Φ x).re})
      (f := fun x => (conj u * Φ x).im) (isOpen_lt continuous_const hh.continuous) hpos
      hf.contMDiff.contMDiffOn ?_ ?_
    · rw [mfderiv_eq_fderiv]
      exact hreg p (hp.1.resolve_left hp.2)
    · rw [hG]
      ext x
      exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, le_of_lt hx.2⟩, hx.2⟩⟩
  · -- charts along the zero set
    obtain ⟨v, w, hv, hw, hw'⟩ := hvec p hp
    refine isSurfaceWithEdgeAt_of_levelSet (U := univ) (f := fun x => (conj u * Φ x).im)
      (h := fun x => (conj u * Φ x).re) (v := v) (w := w) isOpen_univ (mem_univ p)
      hf.contMDiff.contMDiffOn hh.contMDiff.contMDiffOn ?_ ?_ ?_ ?_ ?_
    · rw [mfderiv_eq_fderiv]
      exact hv.trans_ne (one_ne_zero : (1 : ℝ) ≠ 0)
    · rw [mfderiv_eq_fderiv]
      exact hw
    · rw [mfderiv_eq_fderiv]
      exact hw'.trans_ne (one_ne_zero : (1 : ℝ) ≠ 0)
    · rw [hG]
    · rw [← hC]
  · obtain ⟨v, w, hv, -, -⟩ := hvec p hp
    rw [h0] at hv
    exact zero_ne_one hv

end Knot
