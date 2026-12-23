/-
The sheets swept in a pane by the zero curves of an equation of level and place.
-/
import Canon.Lemmas.FurtherNotions.Models.CableDots.Pane.Sheets
import Canon.Lemmas.FurtherNotions.Models.CableDots.Relations.Stack

/-!
# Curves and sheets

If the zeros of an equation in level and place between the levels `0` and `2` are plane curves,
run so that the equation grows on the proper side, the sheet of the equation in the pane is the
sheet swept by the curves, with its orientation and the framing `(0, I)`.

## Main results

* `FoamCat.KirbyColour.paneLevel_paneBase'`, `paneMap_paneBase'`: the pane near its edges.
* `FoamCat.KirbyColour.fderiv_paneMap_apply`: its differential.
* `FoamCat.KirbyColour.paneSheet_of_curves`: curves sweep the sheet of their equation.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace FoamCat.KirbyColour

open Lasagna.LevelSheet (Slice lift proj levelFrames normalVec sliceDet liftVec)

theorem paneLevel_paneBase' {l : ℝ} (h : levelRadius 2 l ∈ Icc (3 / 20 : ℝ) (41 / 40)) (t : ℝ) :
    paneLevel (paneBase l t) = l := by
  have hn := norm_paneBase (l := l) (by linarith [h.2]) t
  rw [paneLevel_eq (by linarith [h.2]) (by linarith [h.1]), hn, sub_sub_cancel, levelRadius,
    Real.log_exp, mul_div_assoc, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', mul_one]
  ring

theorem turnedField_zero (j : ℕ) (G : Slice → ℝ) : turnedField j 0 G = fun _ => normalVec := by
  funext q
  simp [turnedField]

/-- The coordinates of level, angle and place of the slice. -/
def levelPoint (p : ℝ × ℝ × ℝ) : Slice := (paneBase p.1 p.2.1, p.2.2)

/-- The differential of `levelPoint` at `p`. -/
def levelVec (p v : ℝ × ℝ × ℝ) : Slice :=
  (((-(levelRadius 2 p.1 * Real.log 2 * v.1) : ℝ) + ((2 - levelRadius 2 p.1) * v.2.1 : ℝ) *
      Complex.I) * Complex.exp (p.2.1 * Complex.I), v.2.2)

theorem hasFDerivAt_levelPoint (p : ℝ × ℝ × ℝ) :
    ∃ D : ℝ × ℝ × ℝ →L[ℝ] Slice, HasFDerivAt levelPoint D p ∧ ∀ v, D v = levelVec p v := by
  have hR : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (2 - levelRadius 2 q.1 : ℝ)) _ p :=
    ((hasDerivAt_levelRadius 2 p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).const_sub 2
  have hA : HasFDerivAt (fun q : ℝ × ℝ × ℝ => ((q.2.1 : ℂ) * Complex.I)) _ p :=
    ((Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt (x := p)).mul_const Complex.I
  refine ⟨_, ((Complex.ofRealCLM.hasFDerivAt.comp p hR).mul
    hA.cexp).prodMk
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt, fun v => ?_⟩
  refine Prod.ext ?_ rfl
  simp [levelVec, smul_eq_mul]
  ring

theorem levelVec_smul_add (p u v : ℝ × ℝ × ℝ) (a b : ℝ) :
    levelVec p (a • u + b • v) = a • levelVec p u + b • levelVec p v := by
  obtain ⟨D, -, hD⟩ := hasFDerivAt_levelPoint p
  simp only [← hD, map_add, map_smul]

/-- The determinant in the coordinates of level, angle and place. -/
theorem sliceDet_levelVec (p a b c : ℝ × ℝ × ℝ) :
    sliceDet (levelVec p a) (levelVec p b) (levelVec p c) =
      -(levelRadius 2 p.1 * Real.log 2 * (2 - levelRadius 2 p.1)) *
        (a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) - a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1) +
          a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)) := by
  simp only [Lasagna.LevelSheet.sliceDet_apply, levelVec, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination -(levelRadius 2 p.1 * Real.log 2 * (2 - levelRadius 2 p.1)) *
    (a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) - a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1) +
      a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)) * Real.sin_sq_add_cos_sq p.2.1

/-- Every vector of the slice at a point of the pane is one in these coordinates. -/
theorem exists_levelVec_eq {p : ℝ × ℝ × ℝ} (hp : levelRadius 2 p.1 < 2) (u : Slice) :
    ∃ v, levelVec p v = u := by
  set z : ℂ := u.1 * Complex.exp (-(p.2.1 * Complex.I))
  have hρ : levelRadius 2 p.1 * Real.log 2 ≠ 0 :=
    mul_ne_zero (levelRadius_pos 2 p.1).ne' (Real.log_pos (by norm_num)).ne'
  refine ⟨(-z.re / (levelRadius 2 p.1 * Real.log 2), z.im / (2 - levelRadius 2 p.1), u.2),
    Prod.ext ?_ rfl⟩
  have e : z * Complex.exp (p.2.1 * Complex.I) = u.1 := by
    simp only [z]
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  conv_rhs => rw [← e, ← Complex.re_add_im z]
  simp only [levelVec]
  rw [mul_div_cancel₀ _ hρ, neg_neg, mul_div_cancel₀ _ (by linarith : (2 - levelRadius 2 p.1) ≠ 0)]

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L) (i : Fin n)

theorem paneMap_paneBase' {l : ℝ} (h : levelRadius 2 l < 2) (t : ℝ) (z : ℂ) :
    paneMap T i (paneBase l t, z) = Lasagna.shellMap T.toSphere i (levelRadius 2 l, t, z) := by
  have hn := norm_paneBase (l := l) h.le t
  have hw : Lasagna.TwistModel.spin (-1) (paneBase l t) = paneBase l t := by
    rw [Lasagna.TwistModel.spin_apply]; apply Complex.ext <;> simp
  rw [paneMap, Lasagna.TwistModel.sheetMap, hw, id_eq, Lasagna.radialTube, hn, sub_sub_cancel,
    Lasagna.shellMap, Lasagna.BraidShell.chart]
  congr 2
  have hpos : (0 : ℝ) < 2 - levelRadius 2 l := by linarith
  rw [paneBase, Complex.arg_real_mul _ hpos, Complex.arg_exp_mul_I]
  exact T.toSphere.apply_eq_iff.2 ⟨rfl, rfl, -toIocDiv Real.two_pi_pos (-Real.pi) t, by
    rw [toIocMod, zsmul_eq_mul]; push_cast; ring⟩

theorem paneMap_lift_levelPoint {p : ℝ × ℝ × ℝ} (h : levelRadius 2 p.1 < 2) :
    paneMap T i (lift (levelPoint p)) =
      Lasagna.shellMap T.toSphere i (levelRadius 2 p.1, p.2.1, (p.2.2 : ℂ)) :=
  paneMap_paneBase' T i h p.2.1 _

theorem lift_levelPoint_mem_radialDomain {p : ℝ × ℝ × ℝ} (h : levelRadius 2 p.1 < 2) :
    lift (levelPoint p) ∈ Lasagna.radialDomain := by
  have hn := norm_paneBase (l := p.1) h.le p.2.1
  refine ⟨fun e => ?_, ?_⟩
  · rw [show paneBase p.1 p.2.1 = 0 from e, norm_zero] at hn
    linarith
  · change ‖paneBase p.1 p.2.1‖ < 2
    linarith [levelRadius_pos 2 p.1]

/-- **The differential of the pane** in level, angle, place and height. -/
theorem fderiv_paneMap_apply {p : ℝ × ℝ × ℝ} (h : levelRadius 2 p.1 < 2) (v : ℝ × ℝ × ℝ)
    (η : ℝ) :
    fderiv ℝ (paneMap T i) (lift (levelPoint p)) (lift (levelVec p v) + η • normalVec) =
      fderiv ℝ (Lasagna.shellMap T.toSphere i) (levelRadius 2 p.1, p.2.1, (p.2.2 : ℂ))
        (levelRadius 2 p.1 * Real.log 2 * v.1, v.2.1, (v.2.2 : ℂ) + η * Complex.I) := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_levelPoint p
  set F : (ℝ × ℝ × ℝ) × ℝ → ℂ × ℂ := fun q => lift (levelPoint q.1) + q.2 • normalVec
  set S : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℂ := fun q =>
    (levelRadius 2 q.1.1, q.1.2.1, (q.1.2.2 : ℂ) + q.2 * Complex.I)
  have h1 : HasFDerivAt (fun q : (ℝ × ℝ × ℝ) × ℝ => q.1) _ (p, 0) :=
    hasFDerivAt_fst (𝕜 := ℝ) (p := (p, (0 : ℝ)))
  have hF : HasFDerivAt F _ (p, 0) :=
    (lift.hasFDerivAt.comp (p, (0 : ℝ))
      (HasFDerivAt.comp (g := levelPoint) (g' := D) (p, (0 : ℝ)) hD h1)).fun_add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (p, (0 : ℝ)))).smul_const normalVec)
  have hρ : HasFDerivAt (fun q : ℝ × ℝ × ℝ => levelRadius 2 q.1) _ p :=
    (hasDerivAt_levelRadius 2 p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hS : HasFDerivAt S _ (p, 0) :=
    (HasFDerivAt.comp (g := fun q : ℝ × ℝ × ℝ => levelRadius 2 q.1) (p, (0 : ℝ)) hρ h1).prodMk
      ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ)).hasFDerivAt.prodMk
        (((Complex.ofRealCLM.comp (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
              (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ))).hasFDerivAt).fun_add
          (((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ℝ)).hasFDerivAt
            (x := (p, (0 : ℝ)))).mul_const Complex.I)))
  have hF0 : F (p, 0) = lift (levelPoint p) := by simp [F]
  have hS0 : S (p, 0) = (levelRadius 2 p.1, p.2.1, (p.2.2 : ℂ)) := by simp [S]
  have he : (paneMap T i ∘ F) =ᶠ[𝓝 (p, 0)] Lasagna.shellMap T.toSphere i ∘ S := by
    have hc : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => levelRadius 2 q.1.1 :=
      (continuous_iff_continuousAt.2 fun x => (hasDerivAt_levelRadius 2 x).continuousAt).comp
        (continuous_fst.comp continuous_fst)
    filter_upwards [hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with q hq
    simp only [comp_apply, F, S]
    rw [show lift (levelPoint q.1) + q.2 • normalVec =
      (paneBase q.1.1 q.1.2.1, (q.1.2.2 : ℂ) + q.2 * Complex.I) from
      Prod.ext (by simp [levelPoint, normalVec, Lasagna.LevelSheet.lift_apply])
        (by simp [levelPoint, normalVec, Lasagna.LevelSheet.lift_apply])]
    exact paneMap_paneBase' T i hq _ _
  have hP : HasFDerivAt (paneMap T i) (fderiv ℝ (paneMap T i) (lift (levelPoint p))) (F (p, 0)) := by
    rw [hF0]
    exact ((contDiffAt_paneMap (lift_levelPoint_mem_radialDomain h)).differentiableAt
      (by simp)).hasFDerivAt
  have hQ : HasFDerivAt (Lasagna.shellMap T.toSphere i)
      (fderiv ℝ (Lasagna.shellMap T.toSphere i) (levelRadius 2 p.1, p.2.1, (p.2.2 : ℂ)))
      (S (p, 0)) := by
    rw [hS0]
    exact ((Lasagna.contDiff_shellMap T.toSphere i).differentiable (by simp) _).hasFDerivAt
  have hl := hP.comp (p, (0 : ℝ)) hF
  have hr := hQ.comp (p, (0 : ℝ)) hS
  have key := DFunLike.congr_fun (hl.unique (hr.congr_of_eventuallyEq he)) (v, η)
  simp [hDv, smul_eq_mul] at key
  rw [map_add, map_smul, mul_comm (η : ℂ)]
  exact key

variable {T i} {κ : Type} {e : κ → ℝ → ℝ × ℝ} {g : ℝ × ℝ → ℝ}

/-- An equation of level and place on the slice. -/
def levelEquation (g : ℝ × ℝ → ℝ) (q : Slice) : ℝ := g (paneLevel q.1, q.2)

theorem fderiv_levelEquation (hg : Differentiable ℝ g) {p : ℝ × ℝ × ℝ}
    (h : levelRadius 2 p.1 ∈ Ioo (3 / 20 : ℝ) (41 / 40)) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (levelEquation g) (levelPoint p) (levelVec p v) =
      fderiv ℝ g (p.1, p.2.2) (v.1, v.2.2) := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_levelPoint p
  have hG : DifferentiableAt ℝ (levelEquation g) (levelPoint p) :=
    (hg _).comp (f := fun q : Slice => (paneLevel q.1, q.2)) _
      (((contDiff_paneLevel.differentiable (by simp) _).comp _ differentiableAt_fst).prodMk
        differentiableAt_snd)
  have he : (levelEquation g ∘ levelPoint) =ᶠ[𝓝 p] fun q => g (q.1, q.2.2) := by
    have hc : Continuous fun q : ℝ × ℝ × ℝ => levelRadius 2 q.1 :=
      (continuous_iff_continuousAt.2 fun x => (hasDerivAt_levelRadius 2 x).continuousAt).comp
        continuous_fst
    filter_upwards [hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h.1 h.2)] with q hq
    simp only [comp_apply, levelEquation, levelPoint]
    rw [paneLevel_paneBase' (Ioo_subset_Icc_self hq)]
  have hr : HasFDerivAt (fun q : ℝ × ℝ × ℝ => g (q.1, q.2.2)) _ p :=
    (hg (p.1, p.2.2)).hasFDerivAt.comp p
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt (x := p))
  have key := DFunLike.congr_fun
    ((hG.hasFDerivAt.comp p hD).unique (hr.congr_of_eventuallyEq he)) v
  simpa [hDv] using key

theorem levelRadius_mem_Ioo {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 2) :
    levelRadius 2 l ∈ Ioo (3 / 20 : ℝ) (41 / 40) ∧ levelRadius 2 l < 2 := by
  obtain ⟨h1, h2⟩ := levelRadius_mem hl
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- A point of the sheet in the coordinates of level, angle and place. -/
theorem exists_levelPoint_eq {G : Slice → ℝ} {q : Slice} (hq : q ∈ paneSheet G) :
    ∃ l ∈ Icc (0 : ℝ) 2, ∃ t, levelPoint (l, t, q.2) = q := by
  obtain ⟨l, hl, t, ht⟩ := exists_paneBase_eq (paneWindow_nonneg_iff.1 hq.2)
  exact ⟨l, hl, t, Prod.ext ht rfl⟩

/-- The points of the sheet of an equation of level and place. -/
theorem levelPoint_mem_paneSheet_iff {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 2) (t x : ℝ) :
    levelPoint (l, t, x) ∈ paneSheet (levelEquation g) ↔ g (l, x) = 0 := by
  obtain ⟨h1, h2⟩ := levelRadius_mem hl
  have hw : 0 ≤ paneWindow (levelPoint (l, t, x)) := by
    refine paneWindow_nonneg_iff.2 ?_
    rw [show (levelPoint (l, t, x)).1 = paneBase l t from rfl,
      norm_paneBase (by linarith) t]
    constructor <;> linarith
  simp only [paneSheet, mem_ofPred_eq, levelEquation, levelPoint] at hw ⊢
  rw [paneLevel_paneBase hl]
  exact and_iff_left hw

/-- The pane sends the vectors of the slice to those of the shell. -/
theorem tangentMap_paneMap_liftVec {p : ℝ × ℝ × ℝ} (h : levelRadius 2 p.1 < 2) (v : ℝ × ℝ × ℝ) :
    tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (paneMap T i) (liftVec (levelPoint p) (levelVec p v)) =
      Lasagna.shellVector T.toSphere i (levelRadius 2 p.1, (p.2.2 : ℂ)) p.2.1
        (levelRadius 2 p.1 * Real.log 2 * v.1, v.2.1, (v.2.2 : ℂ)) := by
  have hk := fderiv_paneMap_apply T i h v 0
  simp only [zero_smul, add_zero, Complex.ofReal_zero, zero_mul] at hk
  rw [Lasagna.shellVector, liftVec]
  exact tangentMap_eq_of_fderiv _ _ _ (paneMap_lift_levelPoint T i h) hk

/-- The pane sends `(0, I)` to the framing of the shell. -/
theorem tangentMap_paneMap_normalVec {p : ℝ × ℝ × ℝ} (h : levelRadius 2 p.1 < 2) :
    tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (paneMap T i) ⟨lift (levelPoint p), normalVec⟩ =
      Lasagna.shellVector T.toSphere i (levelRadius 2 p.1, (p.2.2 : ℂ)) p.2.1
        (0, 0, Complex.I) := by
  have hk := fderiv_paneMap_apply T i h 0 1
  rw [show levelVec p 0 = 0 by simp [levelVec], map_zero, zero_add, one_smul] at hk
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, Complex.ofReal_zero, Complex.ofReal_one,
    one_mul, zero_add] at hk
  rw [Lasagna.shellVector]
  exact tangentMap_eq_of_fderiv _ _ _ (paneMap_lift_levelPoint T i h) hk

/-- **Curves sweep the sheet of their equation.** -/
theorem paneSheet_of_curves (hg : Differentiable ℝ g) (he : ∀ α, ContDiff ℝ ∞ (e α))
    (hlev : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, (e α u).1 ∈ Icc (0 : ℝ) 2)
    (hzero : ∀ l ∈ Icc (0 : ℝ) 2, ∀ x,
      g (l, x) = 0 ↔ ∃ α, ∃ u ∈ Icc (0 : ℝ) 1, e α u = (l, x))
    (hdir : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1,
      0 < fderiv ℝ g (e α u) (1, 0) * (deriv (e α) u).2 -
        fderiv ℝ g (e α u) (0, 1) * (deriv (e α) u).1) :
    Lasagna.Shape.carrier T.toSphere (planarShape 2 (fun _ : κ => i) e) =
        paneCarrier T i (levelEquation g) ∧
      Lasagna.Shape.frames T.toSphere (planarShape 2 (fun _ : κ => i) e) =
        paneFrames T i (levelEquation g) ∧
      Lasagna.Shape.normal T.toSphere (planarShape 2 (fun _ : κ => i) e) =
        paneNormal T i (levelEquation g) fun _ => normalVec := by
  have hd : ∀ α, Differentiable ℝ (e α) := fun α => (he α).differentiable (by simp)
  have hr : ∀ α u, stripCurve (radialCurve 2 (e α)) 0 u =
      (levelRadius 2 (e α u).1, ((e α u).2 : ℂ)) := fun α u => by
    simp [stripCurve, radialCurve]
  have hker : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, fderiv ℝ g (e α u) (deriv (e α) u) = 0 := by
    intro α u hu
    have hc : HasDerivAt (g ∘ e α) (fderiv ℝ g (e α u) (deriv (e α) u)) u :=
      (hg _).hasFDerivAt.comp_hasDerivAt u (hd α u).hasDerivAt
    have h0 : EqOn (g ∘ e α) (fun _ => 0) (Icc 0 1) := fun v hv =>
      (hzero _ (hlev α v hv) _).2 ⟨α, v, hv, rfl⟩
    exact (uniqueDiffOn_Icc zero_lt_one u hu).eq_deriv _ hc.hasDerivWithinAt
      ((hasDerivWithinAt_const u _ (0 : ℝ)).congr h0 (h0 hu))
  have hlin : ∀ (q : ℝ × ℝ) (a b : ℝ),
      fderiv ℝ g q (a, b) = a * fderiv ℝ g q (1, 0) + b * fderiv ℝ g q (0, 1) := fun q a b => by
    rw [show ((a, b) : ℝ × ℝ) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) by simp, map_add,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  -- the points
  have hpt : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      levelPoint ((e α u).1, t, (e α u).2) ∈ paneSheet (levelEquation g) := fun α u hu t =>
    (levelPoint_mem_paneSheet_iff (hlev α u hu) t _).2
      ((hzero _ (hlev α u hu) _).2 ⟨α, u, hu, rfl⟩)
  have hcurve : ∀ q ∈ paneSheet (levelEquation g), ∃ α, ∃ u ∈ Icc (0 : ℝ) 1, ∃ t,
      levelPoint ((e α u).1, t, (e α u).2) = q := by
    intro q hq
    obtain ⟨l, hl, t, hlt⟩ := exists_levelPoint_eq hq
    obtain ⟨α, u, hu, h⟩ :=
      (hzero l hl _).1 ((levelPoint_mem_paneSheet_iff hl t q.2).1 (hlt.symm ▸ hq))
    exact ⟨α, u, hu, t, by rw [h]; exact hlt⟩
  refine ⟨?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨_, _, _, ⟨α, u, hu, c, -, h⟩, t, rfl⟩
      simp only [hr, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨_, mem_image_of_mem lift (hpt α u hu t),
        paneMap_lift_levelPoint T _ (levelRadius_mem_Ioo (hlev α u hu)).2⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨α, u, hu, t, rfl⟩ := hcurve q hq
      exact ⟨_, _, _, ⟨α, u, hu, 1, one_pos, rfl⟩, t, by
        rw [paneMap_lift_levelPoint T _ (levelRadius_mem_Ioo (hlev α u hu)).2]
        simp only [hr]⟩
  · ext x
    constructor
    · rintro ⟨_, _, _, ⟨α, u, hu, c₀, hc₀, h⟩, t, a, b, c, d, hdet, rfl⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hl, hl2⟩ := levelRadius_mem_Ioo (hlev α u hu)
      set p : ℝ × ℝ × ℝ := ((e α u).1, t, (e α u).2)
      set U : ℝ → ℝ → ℝ × ℝ × ℝ := fun a b =>
        (a * c₀ * (deriv (e α) u).1, b, a * c₀ * (deriv (e α) u).2)
      have hU : ∀ a b, fderiv ℝ (levelEquation g) (levelPoint p) (levelVec p (U a b)) = 0 := by
        intro a b
        rw [fderiv_levelEquation hg hl]
        simp only [U, p]
        rw [show ((a * c₀ * (deriv (e α) u).1, a * c₀ * (deriv (e α) u).2) : ℝ × ℝ) =
          (a * c₀) • deriv (e α) u from rfl, map_smul, hker α u hu, smul_zero]
      refine ⟨(liftVec (levelPoint p) (levelVec p (U a b)),
        liftVec (levelPoint p) (levelVec p (U c d))), ⟨levelPoint p, _, _, hpt α u hu t,
          (hpt α u hu t).1, hU a b, hU c d, ?_, rfl⟩, ?_⟩
      · set gl := fderiv ℝ g (e α u) (1, 0) with hgl
        set gx := fderiv ℝ g (e α u) (0, 1) with hgx
        have hne : 0 < gl * gl + gx * gx := by
          rcases eq_or_ne gl 0 with h0 | h0
          · rcases eq_or_ne gx 0 with h1 | h1
            · have := hdir α u hu
              simp only [← hgl, ← hgx, h0, h1, zero_mul, sub_zero, lt_self_iff_false] at this
            · nlinarith [mul_self_pos.2 h1, mul_self_nonneg gl]
          · nlinarith [mul_self_pos.2 h0, mul_self_nonneg gx]
        refine (Lasagna.LevelSheet.sliceDet_pos_iff (n := levelVec p (gl, 0, gx)) ?_ (hU a b)
          (hU c d)).2 ?_
        · rw [fderiv_levelEquation hg hl, hlin]
          exact hne
        · rw [sliceDet_levelVec]
          simp only [U, p]
          have hk : 0 < levelRadius 2 (e α u).1 * Real.log 2 * (2 - levelRadius 2 (e α u).1) :=
            mul_pos (mul_pos (levelRadius_pos _ _) (Real.log_pos (by norm_num))) (by linarith)
          have hpos := mul_pos (mul_pos (mul_pos hk hc₀) hdet) (hdir α u hu)
          simp only [← hgl, ← hgx] at hpos
          linear_combination hpos
      · rw [Prod.map_apply, tangentMap_paneMap_liftVec hl2, tangentMap_paneMap_liftVec hl2,
          IsStacked.deriv_strip (hd α), hr]
        simp only [U, p, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        refine Prod.ext ?_ ?_ <;>
          simp [Complex.real_smul, mul_assoc, mul_left_comm]
    · rintro ⟨_, ⟨q, U, V, hq, -, hU, hV, hdet, rfl⟩, rfl⟩
      obtain ⟨α, u, hu, t, rfl⟩ := hcurve q hq
      obtain ⟨hl, hl2⟩ := levelRadius_mem_Ioo (hlev α u hu)
      obtain ⟨⟨a₁, b, a₂⟩, rfl⟩ := exists_levelVec_eq (p := ((e α u).1, t, (e α u).2)) hl2 U
      obtain ⟨⟨c₁, d, c₂⟩, rfl⟩ := exists_levelVec_eq (p := ((e α u).1, t, (e α u).2)) hl2 V
      rw [fderiv_levelEquation hg hl, hlin] at hU hV
      set gl := fderiv ℝ g (e α u) (1, 0) with hgl
      set gx := fderiv ℝ g (e α u) (0, 1) with hgx
      set δ := gl * (deriv (e α) u).2 - gx * (deriv (e α) u).1 with hδdef
      have hδ : 0 < δ := hdir α u hu
      have hk0 : (deriv (e α) u).1 * gl + (deriv (e α) u).2 * gx = 0 := by
        have := hlin (e α u) (deriv (e α) u).1 (deriv (e α) u).2
        rw [Prod.mk.eta, hker α u hu] at this
        exact this.symm
      have hcoef : ∀ x y : ℝ, x * gl + y * gx = 0 →
          x = (gl * y - gx * x) / δ * (deriv (e α) u).1 ∧
            y = (gl * y - gx * x) / δ * (deriv (e α) u).2 := by
        intro x y hxy
        constructor <;> rw [div_mul_eq_mul_div, eq_div_iff hδ.ne', hδdef]
        · linear_combination (deriv (e α) u).2 * hxy - y * hk0
        · linear_combination -(deriv (e α) u).1 * hxy + x * hk0
      obtain ⟨ha₁, ha₂⟩ := hcoef a₁ a₂ hU
      obtain ⟨hc₁, hc₂⟩ := hcoef c₁ c₂ hV
      set A := (gl * a₂ - gx * a₁) / δ
      set C := (gl * c₂ - gx * c₁) / δ
      refine ⟨_, _, _, ⟨α, u, hu, 1, one_pos, rfl⟩, t, A, b, C, d, ?_, ?_⟩
      · have hh := hdet (levelVec ((e α u).1, t, (e α u).2) (gl, 0, gx)) (by
          rw [fderiv_levelEquation hg hl, hlin]
          change 0 < gl * gl + gx * gx
          rcases eq_or_ne gl 0 with h0 | h0
          · rcases eq_or_ne gx 0 with h1 | h1
            · exact absurd hδ (by simp [hδdef, h0, h1])
            · nlinarith [mul_self_pos.2 h1, mul_self_nonneg gl]
          · nlinarith [mul_self_pos.2 h0, mul_self_nonneg gx])
        rw [sliceDet_levelVec] at hh
        simp only at hh
        rw [ha₁, ha₂, hc₁, hc₂] at hh
        have hk : 0 < levelRadius 2 (e α u).1 * Real.log 2 * (2 - levelRadius 2 (e α u).1) :=
          mul_pos (mul_pos (levelRadius_pos _ _) (Real.log_pos (by norm_num))) (by linarith)
        refine pos_of_mul_pos_left (b := levelRadius 2 (e α u).1 * Real.log 2 *
          (2 - levelRadius 2 (e α u).1) * δ) ?_ (mul_pos hk hδ).le
        simp only [hδdef]
        linear_combination hh
      · rw [Prod.map_apply, tangentMap_paneMap_liftVec hl2, tangentMap_paneMap_liftVec hl2,
          IsStacked.deriv_strip (hd α)]
        simp only [hr, one_smul, Complex.real_smul]
        rw [ha₁, ha₂, hc₁, hc₂]
        refine Prod.ext ?_ ?_ <;> simp [mul_assoc, mul_left_comm]
  · ext x
    constructor
    · rintro ⟨_, _, _, ⟨α, u, hu, c, -, h⟩, t, rfl⟩
      simp only [hr, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨_, hpt α u hu t, tangentMap_paneMap_normalVec (levelRadius_mem_Ioo (hlev α u hu)).2⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨α, u, hu, t, rfl⟩ := hcurve q hq
      exact ⟨_, _, _, ⟨α, u, hu, 1, one_pos, rfl⟩, t, by
        show tangentMap _ _ _ _ = _
        rw [tangentMap_paneMap_normalVec (levelRadius_mem_Ioo (hlev α u hu)).2]
        simp only [hr]⟩

end FoamCat.KirbyColour

end
