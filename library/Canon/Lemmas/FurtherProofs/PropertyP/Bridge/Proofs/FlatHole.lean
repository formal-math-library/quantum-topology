/-
A hole which is a graph off a small disc makes all numbers zero.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.BandPleat
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.BoxRoot
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HandleGenus
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.InvisibleHandle
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RealHoles
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SaddleChart
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Descend

/-!
# The hole along the last pleated surface

The zeros of `flatPleat` over a band next to the saddle are an annulus with a small handle.  So a
cylinder with this hole is invisible.

## Main definitions

* `FurtherProofs.PropertyP.levelHole r φ`: the hole along the zeros of the real function `φ`.

## Main results

* `FurtherProofs.PropertyP.HoledCylinder.isInvisible_of_annulusHandle`
* `FurtherProofs.PropertyP.HoledCylinder.isInvisible_of_flatPleat`
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- A hole which is given by a function `φ` on the three-manifold at the time `1 / 2`. -/
def levelHole {N : Type} (r : ℝ × N → ℂ) (φ : N → ℝ) (p : ℝ × N) : ℂ :=
  r p * ((p.1 - 1 / 2 : ℝ) + φ p.2 * Complex.I)

/-- The window of the time. -/
def window : Set ℝ := Ioo (1 / 2 - 2 / 5) (1 / 2 + 2 / 5)

theorem contMDiffOn_levelHole {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {r : ℝ × N → ℂ} {φ : N → ℝ} {U : Set (ℝ × N)}
    (hr : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ r U)
    (hφ : ∀ p ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ φ p.2) :
    ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (levelHole r φ) U := by
  have h1 : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (fun p : ℝ × N => φ p.2) U := fun p hp =>
    ((hφ p hp).comp p contMDiffAt_snd).contMDiffWithinAt
  have h2 : ContDiff ℝ ∞ fun a : ℝ × ℝ => ((a.1 - 1 / 2 : ℝ) + a.2 * Complex.I : ℂ) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.sub contDiff_const)).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  exact contMDiffOn_complex_mul hr (h2.contMDiff.comp_contMDiffOn (contMDiffOn_fst.prodMk_space h1))

/-- The handle in logarithmic coordinates. -/
theorem annulusHandle_exp {w : ℂ} (hw : -Real.pi < w.im) (hw' : w.im ≤ Real.pi) (t : ℝ) :
    annulusHandle (Complex.exp w, t) = planeHandle (2 * w, 5 * t) / 5 := by
  rw [annulusHandle, Complex.log_exp hw hw']

namespace HoledCylinder

variable {n : Counting} {C : HoledCylinder}

/-- **A small handle**: next to the saddle the hole is the handle in the annulus. -/
theorem isInvisible_of_annulusHandle (hn : IsInvariant n) (hn4 : HasFourfold n)
    {ρ : ℝ} {g : S → ℂ} {J : S × ℝ → C} {B E : C → ℂ} (hJ : IsSheetPair ρ g J B E)
    (hρ : 2 * Real.pi ≤ ρ) {p : ℂ → S} (hp : IsMarkedTorus p)
    (hb : IsSquareTimes {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < 4} (fun ζ => ζ)
      fun ζ => C.right (saddleChart J p (ζ, 0)))
    (hC : (C.region : Set (ℝ × C)) = window ×ˢ (saddleChart J p '' handleBox)) {r : ℝ × C → ℂ}
    (hr : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ r C.region) (hr0 : ∀ p ∈ C.region, r p ≠ 0)
    (hole : ∀ s ∈ window, ∀ y ∈ handleBox, C.hole (s, saddleChart J p y) =
      r (s, saddleChart J p y) * ((s - 1 / 2 : ℝ) + (annulusHandle y / 10 : ℝ) * Complex.I)) :
    C.IsInvisible n C.region := by
  set κ := saddleChart J p
  have hκ : ∀ y ∈ handleBox, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ κ y := fun y hy =>
    hp.isLocalDiffeomorphAt_saddleChart hJ hρ hy
  have hκc : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ κ handleBox := fun y hy =>
    (hκ y hy).contMDiffAt.contMDiffWithinAt
  have hw : ∀ {σ : ℝ}, |σ| < 4 → 1 / 2 + 1 / 10 * σ ∈ window := fun {σ} hσ =>
    ⟨by linarith [(abs_lt.1 hσ).1], by linarith [(abs_lt.1 hσ).2]⟩
  have hmem : ∀ {σ : ℝ} {y : ℂ × ℝ}, |σ| < 4 → y ∈ handleBox →
      (1 / 2 + 1 / 10 * σ, κ y) ∈ C.region := fun hσ hy =>
    hC.symm.subset ⟨hw hσ, mem_image_of_mem κ hy⟩
  have hole' : ∀ {σ : ℝ} {y : ℂ × ℝ}, |σ| < 4 → y ∈ handleBox →
      C.hole (1 / 2 + 1 / 10 * σ, κ y) =
        r (1 / 2 + 1 / 10 * σ, κ y) / 10 * (σ + annulusHandle y * Complex.I) := fun hσ hy => by
    rw [hole _ (hw hσ) _ hy]
    push_cast
    ring
  have h1 : C.IsHandleChart κ (1 / 2) (1 / 10) annulusHandle :=
    { pos := by norm_num
      contMDiffOn := hκc
      injOn := hp.injOn_saddleChart hJ hρ
      isLocalDiffeomorphAt := fun hy => hκ _ hy
      mem_region := hmem
      exists_right := by
        obtain ⟨s, hs, h⟩ := isSquareTimes_box (C.contMDiff_right.continuous.comp_continuousOn
          hκc.continuousOn) (fun y _ => C.right_ne_zero _) hb
        exact ⟨s, hs, fun y hy => (h y hy).2⟩
      exists_left := by
        have h1 : ContinuousOn (fun q : ℝ × ℂ × ℝ => (1 / 2 + 1 / 10 * q.1, κ q.2))
            {q | |q.1| < 4 ∧ q.2 ∈ handleBox} := (by fun_prop : Continuous fun q : ℝ × ℂ × ℝ =>
              1 / 2 + 1 / 10 * q.1).continuousOn.prodMk
          (hκc.continuousOn.comp continuousOn_snd fun q hq => hq.2)
        obtain ⟨s, m, hs, h⟩ := exists_box_root (f := fun q =>
          C.left (κ q.2) * (r (1 / 2 + 1 / 10 * q.1, κ q.2) / 10))
          ((C.contMDiff_left.continuous.comp_continuousOn (hκc.continuousOn.comp continuousOn_snd
            fun q hq => hq.2)).mul
              ((hr.continuousOn.comp h1 fun q hq => hmem hq.1 hq.2).div_const _))
          fun σ hσ y hy => mul_ne_zero (C.left_ne_zero _) (div_ne_zero (hr0 _ (hmem hσ hy))
            (by norm_num))
        refine ⟨s, m, hs.mono fun q hq => ⟨hq.1, hq.2.1⟩, fun σ hσ y hy _ => ?_⟩
        rw [hole' hσ hy, ← mul_assoc, h σ hσ y hy, mul_assoc]
      hole_eq_zero := fun {σ y} hσ hy => by
        rw [hole' hσ hy, mul_eq_zero, or_iff_right (div_ne_zero (hr0 _ (hmem hσ hy)) (by norm_num)),
          Complex.ext_iff]
        simp }
  have h2 : (fun p : ℝ × ℂ × ℝ => (1 / 2 + 1 / 10 * p.1, κ p.2)) ''
      {p | |p.1| < 4 ∧ p.2 ∈ handleBox} ⊆ C.region := by
    rintro _ ⟨q, hq, rfl⟩
    exact hmem hq.1 hq.2
  intro v hv hv1 X j hj hX l hl hlj
  exact h1.isInvisible hn hn4 isHandle_annulusHandle hv hv1 hj hX l hl fun q hq =>
    (hlj q hq).mono_right (image_mono (preimage_mono h2))

/-- **The last pleated surface**: next to the saddle it is moved to a small handle. -/
theorem isInvisible_of_flatPleat (hn : IsInvariant n) (hn4 : HasFourfold n)
    {ρ : ℝ} {g : S → ℂ} {J : S × ℝ → C} {B E : C → ℂ} (hJ : IsSheetPair ρ g J B E)
    (hρ : 2 * Real.pi ≤ ρ) {p : ℂ → S} (hp : IsMarkedTorus p) {c : ℂ → ℝ} (hc : IsRimmed c)
    (hb : IsSquareTimes {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < 4} (fun ζ => ζ)
      fun ζ => C.right (saddleChart J p (ζ, 0)))
    (hC : (C.region : Set (ℝ × C)) = window ×ˢ (saddleChart J p '' handleBox)) {r : ℝ × C → ℂ}
    (hr : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ r C.region) (hr0 : ∀ p ∈ C.region, r p ≠ 0)
    (hole : ∀ s ∈ window, ∀ w : ℂ, |w.re| < 4 → ∀ t : ℝ, |t| < 4 →
      C.hole (s, bandChart J p (w, t)) = r (s, bandChart J p (w, t)) *
        ((s - 1 / 2 : ℝ) + flatPleat c (saddleBand w, 3 / 2 * t) * Complex.I)) :
    C.IsInvisible n C.region := by
  set D : Set (ℂ × ℝ) := {q | |q.1.re| < 4 ∧ |q.2| < 4}
  have hD : IsOpen D := (isOpen_lt (f := fun q : ℂ × ℝ => |q.1.re|) (by fun_prop)
    continuous_const).inter (isOpen_lt (f := fun q : ℂ × ℝ => |q.2|) (by fun_prop) continuous_const)
  have hκ : ∀ q ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (bandChart J p) q := fun q hq =>
    hp.isLocalDiffeomorphAt_bandChart hJ hρ hq.1 hq.2
  have hexp : ∀ q ∈ D, (Complex.exp q.1, q.2) ∈ handleBox := fun q hq =>
    ⟨Complex.exp_ne_zero _, by rw [Complex.norm_exp, Real.log_exp]; exact hq.1, hq.2⟩
  have hlog : ∀ y ∈ handleBox, (Complex.log y.1, y.2) ∈ D := fun y hy =>
    ⟨by rw [Complex.log_re]; exact hy.2.1, hy.2.2⟩
  have hDκ : bandChart J p '' D = saddleChart J p '' handleBox := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, hexp q hq, hp.saddleChart_exp J hq.1 q.2⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, hlog y hy, rfl⟩
  -- the last function
  obtain ⟨φ, hφ, -, hφs⟩ := exists_descend (K := 𝓘(ℝ)) (F := fun y => annulusHandle y / 10)
    (isOpen_handleBox) (fun y hy => hp.isLocalDiffeomorphAt_saddleChart hJ hρ hy)
    ((isHandle_annulusHandle.contDiffOn.div_const 10).contMDiffOn.mono fun y hy => hy.1)
    (fun y hy y' hy' h => by rw [hp.injOn_saddleChart hJ hρ hy hy' h]) 0
  have hφ' : ∀ q ∈ D, φ (bandChart J p q) = annulusHandle (Complex.exp q.1, q.2) / 10 :=
    fun q hq => by rw [← hp.saddleChart_exp J hq.1 q.2, hφ _ (hexp q hq)]
  have hF' : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (levelHole r φ) C.region :=
    contMDiffOn_levelHole hr fun q hq => by
      obtain ⟨-, y, hy, hyq⟩ := hC.subset hq
      exact hyq ▸ hφs y hy
  have h1 := isInvisible_of_annulusHandle (C := C.withHole (levelHole r φ) hF') hn hn4 hJ hρ hp hb
    hC hr hr0 fun s _ y hy => congrArg (fun a : ℝ => r (s, saddleChart J p y) *
      ((s - 1 / 2 : ℝ) + a * Complex.I)) (hφ y hy)
  have hK : IsCompact ((Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    (isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc
  refine IsInvisible.of_realPath (F := C.hole) (F' := levelHole r φ) (t₀ := 1 / 2) (δ := 2 / 5)
    (r := r) (f := fun q => flatPleat c (saddleBand q.1, 3 / 2 * q.2))
    (f' := fun q => annulusHandle (Complex.exp q.1, q.2) / 10) hD hκ (hC.trans (by rw [hDκ]; rfl))
    (by norm_num) hr hr0 ?_ ?_ hK ?_ ?_ ?_ C.contMDiffOn_hole hF' ?_ rfl h1
  · exact hc.contDiffOn_flatPleat.comp (((contDiff_saddleBand.comp contDiff_fst).prodMk
      (contDiff_const.mul contDiff_snd)).contDiffOn) fun q hq => saddleBand_mem hq.1
  · exact (isHandle_annulusHandle.contDiffOn.comp ((Complex.contDiff_exp.comp contDiff_fst).prodMk
      contDiff_snd).contDiffOn fun q _ => Complex.exp_ne_zero _).div_const 10
  · rintro ⟨w, t⟩ ⟨⟨h2, -⟩, h3⟩
    exact ⟨abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩,
      abs_lt.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩⟩
  · rintro u hu q ⟨⟨h2, h3⟩, h4⟩ h0
    have h5 : (fun q : ℂ × ℝ => (1 - u) * flatPleat c (saddleBand q.1, 3 / 2 * q.2) +
        u * (annulusHandle (Complex.exp q.1, q.2) / 10)) =ᶠ[𝓝 q] fun q =>
        (1 - u) * flatPleat c (saddlePoint q.1, 3 / 2 * q.2) +
          u / 50 * planeHandle (2 * q.1, 5 * q.2) := by
      have h6 : ContinuousAt (fun q : ℂ × ℝ => q.1.im) q := by fun_prop
      have h7 : q.1.im ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [h3.1, Real.pi_gt_three], by linarith [h3.2, Real.pi_gt_three]⟩
      filter_upwards [h6.eventually (isOpen_Ioo.mem_nhds h7)] with q' hq'
      have h8 : saddleBand q'.1 = saddlePoint q'.1 := by
        have h9 := Real.cos_pos_of_mem_Ioo hq'
        rw [saddleBand, Real.smoothTransition.zero_of_nonpos (by linarith), saddlePoint, zero_div,
          add_zero]
      rw [h8, annulusHandle_exp (by linarith [hq'.1, Real.pi_pos])
        (by linarith [hq'.2, Real.pi_pos])]
      ring
    rw [h5.fderiv_eq]
    refine fderiv_saddle_ne_zero (sub_nonneg.2 hu.2) (by linarith [hu.1]) ?_
      (abs_le.2 h2) (abs_le.2 h3) (abs_le.2 h4) (h5.self_of_nhds.symm.trans h0)
    intro h6
    linarith [hu.1, hu.2]
  · intro q hq hqK
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (Complex.exp_log (Complex.exp_ne_zero q.1))
    have h2 := Complex.neg_pi_lt_log_im (Complex.exp q.1)
    have h3 := Complex.log_im_le_pi (Complex.exp q.1)
    have h4 : bandChart J p (Complex.log (Complex.exp q.1), q.2) = bandChart J p q :=
      hp.saddleChart_exp J hq.1 q.2
    have h5 : annulusHandle (Complex.exp q.1, q.2) =
        planeHandle (2 * Complex.log (Complex.exp q.1), 5 * q.2) / 5 := rfl
    have h6 : |(Complex.log (Complex.exp q.1)).re| < 4 := by
      rw [Complex.log_re, Complex.norm_exp, Real.log_exp]
      exact hq.1
    have h7 : flatPleat c (saddleBand (Complex.log (Complex.exp q.1)), 3 / 2 * q.2) =
        flatPleat c (saddleBand q.1, 3 / 2 * q.2) := by
      have h7 := hc.flatPleat_add (saddleBand_mem hq.1) 0 k (3 / 2 * q.2)
      rw [Int.cast_zero] at h7
      rw [hk, saddleBand_add, h7]
    rw [← h7]
    simp only [h5]
    generalize Complex.log (Complex.exp q.1) = w at h2 h3 h4 h6
    have h8 : 1 ≤ |w.re| ∨ 1 ≤ |w.im| ∨ 1 / 2 ≤ |q.2| := by
      by_contra! h8
      exact hqK ⟨(w, q.2), ⟨⟨abs_le.1 h8.1.le, abs_le.1 h8.2.1.le⟩, abs_le.1 h8.2.2.le⟩, h4⟩
    have h9 : planeHandle (2 * w, 5 * q.2) = 5 * q.2 := planeHandle_of_le (by
      have h10 := Complex.abs_re_le_norm w
      have h11 := Complex.abs_im_le_norm w
      have h12 : ‖2 * w‖ = 2 * ‖w‖ := by rw [norm_mul, Complex.norm_two]
      rcases h8 with h8 | h8 | h8
      · exact .inl (by simp only [h12]; nlinarith)
      · exact .inl (by simp only [h12]; nlinarith)
      · exact .inr (by simp only [← sq_abs (5 * q.2), abs_mul, Nat.abs_ofNat]; nlinarith))
    rw [h9]
    rcases mul_flatPleat_saddleBand_pos (c := c) h6 (abs_le.2 ⟨h2.le, h3⟩) h8 with ⟨h10, h11⟩ | h10
    · exact .inl (by rw [h11, h10]; ring)
    · exact .inr (by linarith)
  · intro s hs q hq
    refine ⟨hole s hs q.1 hq.1 q.2 hq.2, ?_⟩
    show r (s, bandChart J p q) * ((s - 1 / 2 : ℝ) + φ (bandChart J p q) * Complex.I) = _
    rw [hφ' q hq]

end HoledCylinder

end FurtherProofs.PropertyP
