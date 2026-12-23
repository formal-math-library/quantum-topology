/-
A four-chain for the toric brane of ℂ³.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Lagrangian
import Canon.Lemmas.FurtherProofs.SkeinCount.UpwardField
import Mathlib.Analysis.Normed.Module.Connected

/-!
# A four-chain for the toric brane

The rays from the toric brane in the directions `J ∂/∂x₃` and `-J ∂/∂x₃` are a four-chain for the
standard complex structure `J` of `ℂ³`.

## Main definitions

* `SkeinCount.ToricDisc.punctured`: the plane without the origin.
* `SkeinCount.ToricDisc.torus`: the toric brane, as a map of its thickening.
* `SkeinCount.ToricDisc.sheet`: the rays.
* `SkeinCount.ToricDisc.chain`: the four-chain.
-/

open Set SkeinsOnBranes.Flat
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace SkeinCount.ToricDisc

/-- The plane without the origin. -/
def punctured : Set ℂ := {0}ᶜ

/-- The thickened punctured plane is the complement of the vertical axis. -/
theorem mem_thickening_punctured {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ thickening punctured ↔ horizontal x ≠ 0 := by
  have h : x ∈ thickening punctured ↔ Homfly.shadow x ∈ interior punctured := Iff.rfl
  rw [h, punctured, isOpen_compl_singleton.interior_eq, horizontal_apply]
  exact Iff.rfl

/-- The complement of the vertical axis is a tube. -/
theorem isTube_punctured : IsTube (thickening punctured) where
  horizontal_ne_zero _ := mem_thickening_punctured.1
  mem _ _ h := mem_thickening_punctured.2 (norm_ne_zero_iff.1 (h.trans_ne one_ne_zero))

instance : ConnectedSpace (thickening punctured) := by
  have h : (thickening punctured : Set (EuclideanSpace ℝ (Fin 3))) =
      (fun q : ℂ × ℝ => !₂[q.1.re, q.1.im, q.2]) '' {0}ᶜ ×ˢ univ := by
    ext x
    refine mem_thickening_punctured.trans ⟨fun hx => ⟨(horizontal x, x 2), ⟨hx, trivial⟩, ?_⟩, ?_⟩
    · ext k
      fin_cases k <;> simp [horizontal_apply]
    · rintro ⟨q, ⟨hq, -⟩, rfl⟩
      simpa [horizontal_apply] using hq
  refine isConnected_iff_connectedSpace.1 (h ▸ IsConnected.image ?_ _ ?_)
  · exact (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 0).prod
      isConnected_univ
  · fun_prop

/-- The toric brane, as a map of the thickened punctured plane. -/
abbrev torus : thickening punctured → ℂ × ℂ × ℂ := brane (thickening punctured)

/-- The derivative of the brane in the vertical direction. -/
def riser (x : EuclideanSpace ℝ (Fin 3)) : ℂ × ℂ × ℂ := fderiv ℝ braneFormula x field

/-- The derivative of the brane in the vertical direction, in coordinates. -/
theorem riser_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : horizontal x ≠ 0) :
    riser x = (horizontal x / ‖horizontal x‖ * (x 2 / √(1 + ‖level x‖ ^ 2)), 1,
      conj (horizontal x / ‖horizontal x‖)) := by
  have h : horizontal field = 0 * horizontal x := by
    rw [horizontal_apply]
    apply Complex.ext <;> simp [field]
  rw [riser, fderiv_braneFormula hx h]
  simp [level, field]

/-- The projection `ℝ⁴ → ℝ³` along the first coordinate. -/
def tail : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => EuclideanSpace.proj k.succ)

/-- The projection in coordinates. -/
theorem tail_apply (v : EuclideanSpace ℝ (Fin 4)) (k : Fin 3) : tail v k = v k.succ := rfl

/-- The rays from the brane in the direction `e J ∂/∂x₃`. -/
def sheetFormula (e : ℝ) (v : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ × ℂ :=
  braneFormula (tail v) + (e * v 0) • Complex.I • riser (tail v)

/-- Off the axis the rays from the brane depend smoothly on the point. -/
theorem contDiffAt_sheetFormula (e : ℝ) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : horizontal (tail v) ≠ 0) : ContDiffAt ℝ ∞ (sheetFormula e) v := by
  have h1 : ContDiffAt ℝ ∞ riser (tail v) :=
    ((contDiffAt_braneFormula hv).fderiv_right le_rfl).clm_apply contDiffAt_const
  exact ((contDiffAt_braneFormula hv).comp v tail.contDiff.contDiffAt).add
    ((contDiffAt_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt).smul
      ((h1.comp v tail.contDiff.contDiffAt).const_smul Complex.I))

/-- The second coordinate of the rays. -/
theorem sheetFormula_snd_fst (e : ℝ) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : horizontal (tail v) ≠ 0) :
    (sheetFormula e v).2.1 = level (tail v) + (e * v 0 : ℝ) * Complex.I := by
  simp [sheetFormula, braneFormula, riser_eq hv]

/-- The length of the third coordinate of the rays. -/
theorem norm_sheetFormula_snd_snd (e : ℝ) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : horizontal (tail v) ≠ 0) :
    ‖(sheetFormula e v).2.2‖ = ‖level (tail v) - (e * v 0 : ℝ) * Complex.I‖ := by
  have h1 : (sheetFormula e v).2.2 = conj (horizontal (tail v) / ‖horizontal (tail v)‖ *
      (level (tail v) - (e * v 0 : ℝ) * Complex.I)) := by
    simp [sheetFormula, braneFormula, riser_eq hv]
    ring
  rw [h1, Complex.norm_conj, norm_mul, norm_div, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.2 hv), one_mul]

/-- The length of the first coordinate of the rays. -/
theorem sq_norm_sheetFormula_fst (e : ℝ) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : horizontal (tail v) ≠ 0) :
    ‖(sheetFormula e v).1‖ ^ 2 = 1 + ‖level (tail v)‖ ^ 2 +
      (e * v 0) ^ 2 * (v 3 ^ 2 / (1 + ‖level (tail v)‖ ^ 2)) := by
  have h1 : (sheetFormula e v).1 = horizontal (tail v) / ‖horizontal (tail v)‖ *
      (√(1 + ‖level (tail v)‖ ^ 2) + (e * v 0 * (v 3 / √(1 + ‖level (tail v)‖ ^ 2)) : ℝ) *
        Complex.I) := by
    simp [sheetFormula, braneFormula, riser_eq hv, tail_apply]
    ring
  have h2 : 0 < 1 + ‖level (tail v)‖ ^ 2 := by positivity
  rw [h1, norm_mul, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hv),
    one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, Real.sq_sqrt h2.le, mul_pow,
    div_pow, Real.sq_sqrt h2.le]

/-- The projection of the half-space to its edge forgets the first coordinate. -/
theorem edgeInv_eq_tail (p : EuclideanHalfSpace 4) : edgeInv p = tail p.1 := by
  ext k
  fin_cases k <;> rfl

/-- The rays from the brane, as a map of `[0, ∞) × U`. -/
def sheet (e : ℝ) (p : wall (thickening punctured)) : ℂ × ℂ × ℂ := sheetFormula e p.1.1

/-- The points of the sheets lie over points off the axis. -/
theorem horizontal_tail_ne_zero (p : wall (thickening punctured)) : horizontal (tail p.1.1) ≠ 0 :=
  edgeInv_eq_tail p.1 ▸ mem_thickening_punctured.1 p.2

/-- The sheets of the chain are smooth. -/
theorem contMDiff_sheet (e : ℝ) : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ (sheet e) := fun p =>
  (contDiffAt_sheetFormula e (horizontal_tail_ne_zero p)).contMDiffAt.comp p
    ((ModelWithCorners.contMDiff (I := 𝓡∂ 4)).comp contMDiff_subtype_val p)

/-- The sheets of the chain are proper. -/
theorem isProperMap_sheet {e : ℝ} (he : |e| = 1) : IsProperMap (sheet e) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨(contMDiff_sheet e).continuous, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  -- a compact set of parameters
  let A : Set (EuclideanSpace ℝ (Fin 4)) := {v | v 0 ∈ Icc 0 R ∧ v 3 ∈ Icc (-R) R ∧
    ‖horizontal (tail v)‖ ∈ Icc (Real.exp (-R)) (Real.exp R)}
  have hA : IsCompact A := by
    have hc : ∀ k, Continuous fun v : EuclideanSpace ℝ (Fin 4) => v k := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    have hB := (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc (a := -max R (Real.exp R))
      (b := max R (Real.exp R))).image (PiLp.continuous_toLp 2 fun _ : Fin 4 => ℝ)
    refine hB.of_isClosed_subset ((isClosed_Icc.preimage (hc 0)).inter
      ((isClosed_Icc.preimage (hc 3)).inter (isClosed_Icc.preimage
        (horizontal.continuous.comp tail.continuous).norm))) fun v hv =>
      ⟨v.ofLp, fun k _ => abs_le.1 ?_, rfl⟩
    have h1 := hv.2.2.2
    rw [horizontal_apply] at h1
    fin_cases k
    · exact (abs_of_nonneg hv.1.1).trans_le (hv.1.2.trans (le_max_left _ _))
    · exact (Complex.abs_re_le_norm _).trans (h1.trans (le_max_right _ _))
    · exact (Complex.abs_im_le_norm _).trans (h1.trans (le_max_right _ _))
    · exact (abs_le.2 hv.2.1).trans (le_max_left _ _)
  have hφ : Topology.IsInducing fun p : wall (thickening punctured) => p.1.1 :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  refine (hφ.isCompact_preimage' hA fun v hv => ?_).of_isClosed_subset
    (hK.isClosed.preimage (contMDiff_sheet e).continuous) fun p hp => ?_
  · refine ⟨⟨⟨v, hv.1.1⟩, ?_⟩, rfl⟩
    show edgeInv _ ∈ thickening punctured
    rw [edgeInv_eq_tail]
    exact mem_thickening_punctured.2 (norm_pos_iff.1 ((Real.exp_pos _).trans_le hv.2.2.1))
  · have hv := horizontal_tail_ne_zero p
    have h1 := (norm_snd_le (sheet e p)).trans (hR _ hp)
    have h2 := (norm_fst_le (sheet e p).2).trans h1
    have h3 := (norm_snd_le (sheet e p).2).trans h1
    rw [sheet, sheetFormula_snd_fst e hv] at h2
    rw [sheet, norm_sheetFormula_snd_snd e hv] at h3
    have h4 := abs_le.1 ((Complex.abs_im_le_norm _).trans h2)
    have h5 := abs_le.1 ((Complex.abs_im_le_norm _).trans h3)
    have h6 := abs_le.1 ((Complex.abs_re_le_norm _).trans h2)
    simp only [level, tail_apply, Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.add_re,
      Complex.im_ofReal_mul, Complex.re_ofReal_mul, Complex.I_im, Complex.I_re, Complex.ofReal_re,
      mul_one, mul_zero, zero_add, add_zero] at h4 h5 h6
    have h7 : p.1.1 0 ≤ R := by
      rcases (abs_eq zero_le_one).1 he with rfl | rfl <;> linarith [h4.1, h4.2, h5.1, h5.2]
    refine ⟨⟨p.1.2, h7⟩, h6, ?_⟩
    rw [← Real.exp_log (norm_pos_iff.2 hv)]
    exact ⟨Real.exp_le_exp.2 (by linarith [h4.1, h5.1]),
      Real.exp_le_exp.2 (by linarith [h4.2, h5.2])⟩

/-- The edge of the product `[0, ∞) × U` is `U`. -/
theorem tail_wallEdge (m : thickening punctured) : tail (wallEdge _ m).1.1 = m.1 :=
  (edgeInv_eq_tail _).symm.trans (edgeInv_edge _)

/-- The sheets begin at the brane. -/
theorem sheet_wallEdge (e : ℝ) (m : thickening punctured) : sheet e (wallEdge _ m) = torus m := by
  have h2 : (wallEdge _ m).1.1 0 = 0 := congrFun (edgeLinear_apply m.1) 0
  rw [sheet, sheetFormula, tail_wallEdge, h2, mul_zero, zero_smul, add_zero]
  rfl

/-- The sheets meet the brane in their edge only. -/
theorem apply_zero_of_sheet_mem_range {e : ℝ} (he : e ≠ 0) {p : wall (thickening punctured)}
    (hp : sheet e p ∈ range torus) : p.1.1 0 = 0 := by
  obtain ⟨m, hm⟩ := hp
  have h0 : (wallEdge _ m).1.1 0 = 0 := congrFun (edgeLinear_apply m.1) 0
  have h1 : sheetFormula e p.1.1 = sheetFormula e (wallEdge _ m).1.1 :=
    hm.symm.trans (sheet_wallEdge e m).symm
  have hv := horizontal_tail_ne_zero p
  have hv' := horizontal_tail_ne_zero (wallEdge _ m)
  have h2 := congrArg (fun b => b.2.1) h1
  have h3 := congrArg (fun b => ‖b.2.2‖ ^ 2) h1
  have h4 := congrArg (fun b => ‖b.1‖ ^ 2) h1
  simp only [sheetFormula_snd_fst e hv, sheetFormula_snd_fst e hv', norm_sheetFormula_snd_snd e hv,
    norm_sheetFormula_snd_snd e hv', sq_norm_sheetFormula_fst e hv, sq_norm_sheetFormula_fst e hv',
    h0, mul_zero, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, zero_pow two_ne_zero]
    at h2 h3 h4
  rw [← h2] at h3 h4
  have h5 : (level (tail p.1.1)).re = p.1.1 3 := by
    simp [level, tail_apply]
  rw [← h5] at h4
  generalize level (tail p.1.1) = w at h3 h4
  have h6 : ∀ s : ℝ, ‖w + s * Complex.I‖ ^ 2 = w.re ^ 2 + (w.im + s) ^ 2 := fun s => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h7 : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have h8 := h6 0
  have h9 := h6 (-(e * p.1.1 0))
  rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, h3, h6] at h9
  rw [Complex.ofReal_zero, zero_mul, add_zero] at h8
  rw [h6] at h4
  have h10 : (e * p.1.1 0) ^ 2 * w.re ^ 2 = (e * p.1.1 0) ^ 2 * (1 + ‖w‖ ^ 2) := by
    refine (div_eq_iff h7.ne').1 ?_
    rw [mul_div_assoc]
    nlinarith
  have h11 : (e * p.1.1 0) ^ 2 = 0 := by
    nlinarith [mul_nonneg (sq_nonneg (e * p.1.1 0)) (sq_nonneg w.im), sq_nonneg (e * p.1.1 0)]
  exact (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h11)).resolve_left he

/-- The derivative of a map that is affine on a line. -/
theorem fderiv_apply_of_line {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {g : V → W} {x v : V} {w : W}
    (hg : DifferentiableAt ℝ g x) (h : ∀ t : ℝ, g (x + t • v) = g x + t • w) :
    fderiv ℝ g x v = w := by
  rw [← hg.lineDeriv_eq_fderiv]
  refine HasLineDerivAt.lineDeriv ?_
  simpa [HasLineDerivAt, h] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (g x)

/-- The derivative of the rays across the edge. -/
theorem mfderiv_sheet (e : ℝ) (m : thickening punctured) :
    (show ℂ × ℂ × ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ × ℂ) (sheet e) (wallEdge _ m)
      (EuclideanSpace.single 0 1 + edgeLinear 0)) = e • Complex.I • riser m.1 := by
  have hd := (contDiffAt_sheetFormula e (horizontal_tail_ne_zero (wallEdge _ m))).differentiableAt
    (by simp)
  have h0 : (EuclideanSpace.single 0 1 + edgeLinear 0 : EuclideanSpace ℝ (Fin 4)) =
      EuclideanSpace.single 0 1 := by
    rw [map_zero, add_zero]
  refine (DFunLike.congr_fun (hasMFDerivAt_wall hd.hasFDerivAt).mfderiv _).trans
    ((congrArg (fderiv ℝ (sheetFormula e) (wallEdge _ m).1.1) h0).trans ?_)
  have h1 : tail (EuclideanSpace.single 0 1) = 0 := by
    ext k
    simp [tail_apply]
  have h3 : ∀ t : ℝ, ((wallEdge _ m).1.1 + t • EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin 4)) 0 = (wallEdge _ m).1.1 0 + t := fun t => by
    simp
  refine fderiv_apply_of_line (V := EuclideanSpace ℝ (Fin 4)) (W := ℂ × ℂ × ℂ) hd fun t => ?_
  simp only [sheetFormula, map_add, map_smul, h1, smul_zero, add_zero, tail_wallEdge, h3, mul_add,
    add_smul, add_assoc, smul_smul, mul_comm]

/-- The field `J ∂/∂x₃` along the brane. -/
theorem turnedField_torus (m : thickening punctured) :
    turnedField (acs 0) torus (upward _) m = Complex.I • riser m.1 := by
  refine (congrArg (structureMap 0 (torus m).2.2) (DFunLike.congr_fun
    (braneDeriv_eq (mem_thickening_punctured.1 m.2)) field)).trans ?_
  simp [structureMap_apply, Prod.smul_def, riser]

/-- The rays from the brane in the directions `J ∂/∂x₃` and `-J ∂/∂x₃` are a four-chain. -/
theorem isFourChain_sheets : IsFourChain (acs 0) torus (thickeningOrientation punctured) (upward _)
    ((halfOrientation.restrictOpens (wall (thickening punctured))).sum
      (halfOrientation.restrictOpens (wall (thickening punctured))))
    (Sum.elim (sheet 1) (sheet (-1)))
    (Sum.map (wallEdge (thickening punctured)) (wallEdge (thickening punctured))) :=
  isFourChain_sumElim (isAlmostComplexStructure_acs 0) isTamed_acs_zero
    (isLagrangianEmbedding_brane isTube_punctured) (contMDiff_upward _) (fun _ => field_ne_zero)
    (contMDiff_sheet 1) (contMDiff_sheet (-1))
    (isProperMap_sheet abs_one) (isProperMap_sheet (by simp)) (sheet_wallEdge 1)
    (sheet_wallEdge (-1)) (fun _ => apply_zero_of_sheet_mem_range one_ne_zero)
    (fun _ => apply_zero_of_sheet_mem_range (neg_ne_zero.2 one_ne_zero))
    (fun m => ⟨0, (mfderiv_sheet 1 m).trans ((one_smul _ _).trans (turnedField_torus m).symm)⟩)
    fun m => ⟨0, (mfderiv_sheet (-1) m).trans ((neg_one_smul _ _).trans
      (congrArg Neg.neg (turnedField_torus m).symm))⟩

/-- The four-chain of the rays. -/
def chain : FourChain (acs 0) torus (thickeningOrientation punctured) (upward _) :=
  .ofSheets isFourChain_sheets

end SkeinCount.ToricDisc
