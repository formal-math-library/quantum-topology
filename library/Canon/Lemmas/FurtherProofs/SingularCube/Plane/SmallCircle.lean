/-
A small circle beside a point of a circle in the plane.
-/
import Canon.Lemmas.Manifold.ChartFunctions
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.BandSaddle
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.CircleFactor
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Discs
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Order
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Saddle

/-!
# A small circle

A circle in the plane passes through an open set along a line.  There is a small circle inside it
which contains a part of this line, and functions which become larger from the curves without these
circles to those with the small circle and to those with the large one.

## Main definition

* `FurtherProofs.SingularCube.IsBandDisc`: the disc which the small circle bounds.

## Main results

* `FurtherProofs.SingularCube.exists_isBandDisc`
* `FurtherProofs.SingularCube.exists_small_circle`
-/

open Set Filter Function Manifold Jordan
open Real (smoothTransition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-! ### The disc -/

private theorem bandMap_re_lt {w : ℂ} (h : w.re < 0) : (bandMap w).re < 1 / 2 := by
  rw [← bandMap_re w] at h
  linarith [neg_of_mul_neg_left h (Real.sqrt_nonneg _)]

private theorem bandSaddle_zero_le (w : ℂ) :
    bandSaddle 0 w ≤ 4 * (bandMap w).re * ((bandMap w).re - 1) * (1 + w.im ^ 2) := by
  rw [bandSaddle_zero]
  linarith [bandMap_re_sq w, bandProfile_le w.re]

/-- The disc lies over the points with a negative coordinate. -/
theorem bandMap_re_nonpos {w : ℂ} (h : w.re < 0) (h' : 0 ≤ bandSaddle 0 w) :
    (bandMap w).re ≤ 0 := by
  have h1 := nonneg_of_mul_nonneg_left (h'.trans (bandSaddle_zero_le w)) (by positivity)
  nlinarith [bandMap_re_lt h]

private theorem bandMap_re_neg {w : ℂ} (h : w.re < 0) (h' : 0 < bandSaddle 0 w) :
    (bandMap w).re < 0 := by
  refine (bandMap_re_nonpos h h'.le).lt_of_ne fun h1 => (h'.trans_le (bandSaddle_zero_le w)).ne' ?_
  rw [h1]
  ring

private theorem isCompact_disc : IsCompact {w : ℂ | w.re ≤ 0 ∧ 0 ≤ bandSaddle 0 w} := by
  refine ((isCompact_Icc (a := (-21 : ℝ)) (b := 0)).reProdIm
    (isCompact_Icc (a := (-21 : ℝ)) (b := 21))).of_isClosed_subset ?_ fun w ⟨h1, h2⟩ => ?_
  · exact (isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le continuous_const (contDiff_bandSaddle_const 0).continuous)
  · rw [bandSaddle_zero] at h2
    have h3 : -21 ≤ w.re := by
      by_contra! h3
      rw [bandProfile, smoothTransition.one_of_one_le (by linarith)] at h2
      nlinarith
    have h4 := bandProfile_le w.re
    exact Complex.mem_reProdIm.2 ⟨⟨h3, h1⟩, by nlinarith, by nlinarith⟩

/-- The disc in the chart `φ` of the plane which the circle beside the strand bounds. -/
structure IsBandDisc (φ : ℂ → ℂ) (f p : ℂ → ℝ) : Prop extends IsDisc f p where
  eq_iff {r : ℝ} {z : ℂ} : 1 ≤ r →
    (p z = r ↔ ∃ w : ℂ, (w.re < 0 ∧ Real.exp (bandSaddle 0 w) = r) ∧ φ w = z)

/-- **The disc** in a chart. -/
theorem exists_isBandDisc {φ : ℂ → ℂ} (hφ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ)
    (hφi : Injective φ) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ z, f z = 0 → fderiv ℝ f z ≠ 0)
    (hfφ : ∀ w : ℂ, w.re < 0 → f (φ w) < 0) : ∃ p, IsBandDisc φ f p := by
  obtain ⟨χ, hχ, hχ', hχ₁, C, hC, hC', hχ₀⟩ := Manifold.exists_contDiff_eq_one_near isCompact_disc
    (isOpen_lt Complex.continuous_re (continuous_const (y := (0 : ℝ)))) fun w ⟨h1, h2⟩ => by
      rw [bandSaddle_zero] at h2
      have h3 := bandProfile_le w.re
      exact h1.lt_of_ne fun h4 => by nlinarith [h4]
  let q (w : ℂ) : ℝ := χ w * Real.exp (bandSaddle 0 w)
  have hb := contDiff_bandSaddle_const 0
  have hqC (w) (hw : w ∉ C) : q w = 0 := by simp [q, hχ₀ w hw]
  have hqc : HasCompactSupport q := .intro hC hqC
  have hqs : ContDiff ℝ ∞ q := hχ.mul hb.exp
  have hχ1 {w : ℂ} (h : w.re < 0) (h' : 0 ≤ bandSaddle 0 w) : ∀ᶠ v in 𝓝 w, χ v = 1 :=
    mem_nhdsSet_iff_forall.1 hχ₁ w ⟨h.le, h'⟩
  have hq {r : ℝ} (hr : 1 ≤ r) (w) : q w = r ↔ w.re < 0 ∧ Real.exp (bandSaddle 0 w) = r := by
    constructor
    · intro h
      have h1 : w.re < 0 := hC' (by_contra fun h1 => by linarith [hqC w h1])
      have h2 : 1 ≤ Real.exp (bandSaddle 0 w) := (hr.trans h.ge).trans
        (mul_le_of_le_one_left (Real.exp_pos _).le (hχ' w).2)
      rw [← h]
      simp [q, h1, (hχ1 h1 (Real.one_le_exp_iff.1 h2)).self_of_nhds]
    · rintro ⟨h1, rfl⟩
      simp [q, (hχ1 h1 (Real.one_le_exp_iff.1 hr)).self_of_nhds]
  have hqφ (w) : extend φ q 0 (φ w) = q w := hφi.extend_apply _ _ _
  have hq0 {z} (hz : ∀ w, φ w ≠ z) : extend φ q 0 z = 0 :=
    extend_apply' _ _ _ fun ⟨w, hw⟩ => hz w hw
  have hqr {r : ℝ} (hr : 1 ≤ r) (z) :
      extend φ q 0 z = r ↔ ∃ w : ℂ, (w.re < 0 ∧ Real.exp (bandSaddle 0 w) = r) ∧ φ w = z := by
    simp only [← hq hr]
    constructor
    · intro h
      by_contra! h1
      linarith [hq0 fun w hw => h1 w (by rw [← hqφ, hw, h]) hw]
    · rintro ⟨w, h, rfl⟩
      exact (hqφ w).trans h
  have hc := contDiff_extend_zero hφ hφi hqs hqc
  have hs := tsupport_extend_zero_subset hφ.contMDiff.continuous hφi hqc
  refine ⟨extend φ q 0, ⟨hf, hc, (hqc.isCompact.image
    hφ.contMDiff.continuous).of_isClosed_subset (isClosed_tsupport _) hs, fun z => ?_, hf0 _,
    fun {z} hz h => ?_, fun hz => ?_⟩, fun hr => hqr hr _⟩
  · by_cases hz : ∃ w, φ w = z
    · obtain ⟨w, rfl⟩ := hz
      exact (mul_nonneg (hχ' w).1 (Real.exp_pos _).le).trans_eq (hqφ w).symm
    · exact (hq0 fun w hw => hz ⟨w, hw⟩).ge
  · obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := (hqr le_rfl z).1 hz
    rw [Real.exp_eq_one_iff] at h2
    have h3 := (h ▸ (hc.differentiable (by simp) (φ w)).hasFDerivAt :
      HasFDerivAt (extend φ q 0) (0 : ℂ →L[ℝ] ℝ) (φ w)).comp w
        (hφ.contMDiff.contDiff.differentiable (by simp) w).hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at h3
    have h4 : extend φ q 0 ∘ φ =ᶠ[𝓝 w] fun v => Real.exp (bandSaddle 0 v) := by
      filter_upwards [hχ1 h1 h2.ge] with v hv
      simp [hqφ, q, hv]
    have h5 := h4.fderiv_eq.symm.trans h3.fderiv
    rw [fderiv_exp (hb.differentiable (by simp) w)] at h5
    exact fderiv_bandSaddle_const_ne_zero le_rfl (by norm_num) h2
      ((smul_eq_zero.1 h5).resolve_left (Real.exp_pos _).ne')
  · obtain ⟨w, hw, rfl⟩ := hs hz
    exact hfφ w (hC' (closure_minimal (fun v (hv : q v ≠ 0) => by_contra fun h => hv (hqC v h))
      hC.isClosed hw))

/-! ### The circle -/

/-- The circle beside the strand is connected. -/
private theorem isPreconnected_circle : IsPreconnected {w : ℂ | w.re < 0 ∧ bandSaddle 0 w = 0} := by
  have h0 (w : ℂ) : bandSaddle 0 w = 0 ↔ w.im ^ 2 = bandProfile w.re := by
    rw [bandSaddle_zero, sub_eq_zero, eq_comm]
  have hI : IsPreconnected {x : ℝ | x < 0 ∧ 0 ≤ bandProfile x} := by
    refine OrdConnected.isPreconnected ⟨fun x hx z hz y hy => ⟨hy.2.trans_lt hz.1, ?_⟩⟩
    have h1 : y ≤ -1 := by nlinarith [hy.2, hz.1, hz.2, bandProfile_le z]
    have h2 := smoothTransition.monotone (show -y - 20 ≤ -x - 20 by linarith [hy.1])
    have h3 := hx.2
    rw [bandProfile] at h3 ⊢
    rcases h1.eq_or_lt with rfl | h4
    · norm_num
    · have h5 := nonneg_of_mul_nonneg_right h3 (by nlinarith [hy.1])
      exact mul_nonneg (by nlinarith) (by linarith)
  have hs : Continuous fun x : ℝ => √(bandProfile x) := contDiff_bandProfile.continuous.sqrt
  have hA := hI.image (fun x : ℝ => (⟨x, √(bandProfile x)⟩ : ℂ))
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk hs)).continuousOn
  have hB := hI.image (fun x : ℝ => (⟨x, -√(bandProfile x)⟩ : ℂ))
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk hs.neg)).continuousOn
  have hAB := fun h => IsPreconnected.union' h hA hB
  have h1 : bandProfile (-1) = 0 := by norm_num [bandProfile]
  convert hAB ⟨⟨-1, 0⟩, ⟨-1, ⟨by norm_num, h1.ge⟩, by simp [h1]⟩,
    ⟨-1, ⟨by norm_num, h1.ge⟩, by simp [h1]⟩⟩ using 1
  ext w
  rw [mem_ofPred, h0]
  constructor
  · rintro ⟨h2, h3⟩
    have h4 : w.re ∈ {x : ℝ | x < 0 ∧ 0 ≤ bandProfile x} := ⟨h2, h3 ▸ sq_nonneg _⟩
    rcases le_total 0 w.im with h5 | h5
    · exact .inl ⟨w.re, h4, Complex.ext rfl ((h3 ▸ Real.sqrt_sq h5 :))⟩
    · exact .inr ⟨w.re, h4, Complex.ext rfl (by
        simp only
        rw [← h3, ← neg_sq, Real.sqrt_sq (neg_nonneg.2 h5), neg_neg])⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨hx.1, Real.sq_sqrt hx.2⟩
    · exact ⟨hx.1, (neg_sq _).trans (Real.sq_sqrt hx.2)⟩

/-- A compact and connected smooth curve is a Jordan curve. -/
private theorem isJordanCurve_of_isCurveAt {X : Set ℂ} (hX : IsCompact X) (hX' : IsConnected X)
    (h : ∀ p ∈ X, PlaneCurve.IsCurveAt X p) : IsJordanCurve X := by
  obtain ⟨𝒞, h𝒞, rfl, hd, h𝒞'⟩ := PlaneCurve.exists_circles hX h
  have hJ (C) (hC : C ∈ 𝒞) : IsJordanCurve C := (h𝒞' C hC).1
  obtain ⟨z, C, hC, hz⟩ := hX'.nonempty
  have h1 : IsClosed (⋃₀ (𝒞 \ {C})) := by
    rw [sUnion_eq_biUnion]
    exact (h𝒞.subset sdiff_subset).isClosed_biUnion fun D hD => (hJ D hD.1).isCompact.isClosed
  have h2 : Disjoint C (⋃₀ (𝒞 \ {C})) :=
    disjoint_sUnion_right.2 fun D hD => hd hC hD.1 fun h => hD.2 h.symm
  have h3 := (isPreconnected_iff_subset_of_disjoint_closed.1 hX'.isPreconnected C _
    (hJ C hC).isCompact.isClosed h1
    (by rw [← sUnion_insert, insert_sdiff_singleton, insert_eq_of_mem hC])
    (by rw [h2.inter_eq, inter_empty])).resolve_right fun h3 => h2.le_bot ⟨hz, h3 ⟨C, hC, hz⟩⟩
  exact h3.antisymm (subset_sUnion_of_mem hC) ▸ hJ C hC

variable {o f F p : ℂ → ℝ} {φ : ℂ → ℂ}

/-- **The small circle** bounds the disc. -/
theorem IsBandDisc.isJordanCurve (h : IsBandDisc φ f p) (hφ : Continuous φ) :
    IsJordanCurve (p ⁻¹' {1}) ∧ cell (p ⁻¹' {1}) ⊆ {z | 1 ≤ p z} := by
  have h1 : p ⁻¹' {1} = φ '' {w : ℂ | w.re < 0 ∧ bandSaddle 0 w = 0} := by
    ext z
    exact (h.eq_iff le_rfl).trans (by simp only [Real.exp_eq_one_iff]; rfl)
  have hc := h.contDiff'.continuous
  have hs {z} (hz : 0 < p z) : z ∈ tsupport p := subset_tsupport p hz.ne'
  have h2 : IsJordanCurve (p ⁻¹' {1}) := by
    refine isJordanCurve_of_isCurveAt (h.hasCompactSupport.isCompact.of_isClosed_subset
      (isClosed_singleton.preimage hc) fun z hz => hs (one_pos.trans_eq (Eq.symm hz))) ⟨?_, ?_⟩
      fun z hz => ⟨univ, fun z => p z - 1, isOpen_univ, trivial,
        (h.contDiff'.sub contDiff_const).contDiffOn, ?_, ?_⟩
    · exact h1 ▸ ⟨_, mem_image_of_mem _ (⟨by norm_num, by norm_num [bandSaddle, bandProfile]⟩ :
        (-1 : ℂ).re < 0 ∧ bandSaddle 0 (-1) = 0)⟩
    · exact h1 ▸ isPreconnected_circle.image _ hφ.continuousOn
    · rw [fderiv_sub_const]
      exact h.fderiv_ne_zero' hz
    · ext z
      simp [sub_eq_zero]
  have h3 : 0 < bandSaddle 0 (-2) := by
    rw [bandSaddle, bandProfile_of_le (by norm_num)]
    norm_num
  have h4 : 1 < p (φ (-2)) := by
    rw [(h.eq_iff (Real.one_lt_exp_iff.2 h3).le).2 ⟨-2, ⟨by norm_num, rfl⟩, rfl⟩]
    exact Real.one_lt_exp_iff.2 h3
  obtain ⟨-, h5⟩ := mem_inside_of_frontier_subset h2 (isOpen_lt continuous_const hc)
    (h.hasCompactSupport.isCompact.isBounded.subset fun z hz => hs (one_pos.trans hz))
    ((frontier_lt_subset_eq continuous_const hc).trans fun z hz => hz.symm) h4 h4.ne'
  exact ⟨h2, union_subset (fun z hz => (show 1 < p z from h5 hz).le) fun z hz => hz.ge⟩

/-! ### The functions -/

variable {e : ℂ → ℂ}

/-- A function whose zeros in a chart of the plane are the imaginary axis changes its sign there. -/
theorem pos_iff_re_neg_or (hF : Continuous F) (hd : fderiv ℝ F (e 0) ≠ 0) (he : Continuous e)
    (hO : IsOpen (range e)) (h : ∀ z, F (e z) = 0 ↔ z.re = 0) :
    (∀ z, 0 < F (e z) ↔ z.re < 0) ∨ ∀ z, 0 < F (e z) ↔ 0 < z.re := by
  have hl := forall_pos_or_forall_neg (hF.comp he) (convex_halfSpace_re_lt 0).isPreconnected
    (disjoint_left.2 fun z hz hz' => hz.ne ((h z).1 hz'))
  have hr := forall_pos_or_forall_neg (hF.comp he) (convex_halfSpace_re_gt 0).isPreconnected
    (disjoint_left.2 fun z hz hz' => hz.ne' ((h z).1 hz'))
  have hV : range e ∈ 𝓝 (e 0) := hO.mem_nhds ⟨0, rfl⟩
  have h0 : F (e 0) = 0 := (h 0).2 rfl
  rcases hl with hl | hl <;> rcases hr with hr | hr
  · refine (hd (IsLocalMin.fderiv_eq_zero (mem_of_superset hV ?_))).elim
    rintro _ ⟨z, rfl⟩
    rcases lt_trichotomy z.re 0 with h1 | h1 | h1
    exacts [h0.trans_le (hl z h1).le, (h0.trans ((h z).2 h1).symm).le, h0.trans_le (hr z h1).le]
  · refine .inl fun z => ⟨fun hz => ?_, hl z⟩
    rcases lt_trichotomy z.re 0 with h1 | h1 | h1
    exacts [h1, (hz.ne' ((h z).2 h1)).elim, (hz.not_gt (hr z h1)).elim]
  · refine .inr fun z => ⟨fun hz => ?_, hr z⟩
    rcases lt_trichotomy z.re 0 with h1 | h1 | h1
    exacts [(hz.not_gt (hl z h1)).elim, (hz.ne' ((h z).2 h1)).elim, h1]
  · refine (hd (IsLocalMax.fderiv_eq_zero (mem_of_superset hV ?_))).elim
    rintro _ ⟨z, rfl⟩
    rcases lt_trichotomy z.re 0 with h1 | h1 | h1
    exacts [(hl z h1).le.trans_eq h0.symm, (((h z).2 h1).trans h0.symm).le,
      (hr z h1).le.trans_eq h0.symm]

/-- The disc contains the points inside near the line. -/
private theorem IsBandDisc.apply_eq (h : IsBandDisc (e ∘ bandMap) f p) {z : ℂ}
    (hz : z ∈ Ioo (-1) 1 ×ℂ Ioo (-5) 5) (hz' : z.re ≤ 0) :
    p (e z) = Real.exp (4 * z.re * (z.re - 1) * (1 + z.im ^ 2)) := by
  obtain ⟨⟨h1, -⟩, h2, h3⟩ := Complex.mem_reProdIm.1 hz
  have h4 : 0 ≤ 4 * z.re * (z.re - 1) * (1 + z.im ^ 2) := mul_nonneg (by nlinarith) (by positivity)
  have h5 : (bandMap.symm z).re = (2 * z.re - 1) * √(1 + z.im ^ 2) := rfl
  have h6 : 0 < √(1 + z.im ^ 2) := by positivity
  have h7 : √(1 + z.im ^ 2) < 6 := (Real.sqrt_lt' (by norm_num)).2 (by nlinarith)
  have h8 := bandMap.apply_symm_apply z
  refine (h.eq_iff (Real.one_le_exp h4)).2 ⟨bandMap.symm z, ⟨?_, ?_⟩, congrArg e h8⟩
  · rw [h5]
    exact mul_neg_of_neg_of_pos (by linarith) h6
  · rw [bandSaddle_eq_bandEquation (by rw [h5]; nlinarith), h8, bandEquation]
    simp

/-- The circles of a curve and one more circle. -/
private theorem finite_isCircleOf_union {Z C : Set ℂ} (h : {D | IsCircleOf Z D}.Finite)
    (hZ : IsClosed Z) (hC : IsJordanCurve C) (hCZ : Disjoint C Z) :
    {D | IsCircleOf (Z ∪ C) D}.Finite := by
  have h1 : (Z ∪ C) \ C = Z := by rw [union_sdiff_right, hCZ.symm.sdiff_eq_left]
  have h2 : IsCircleOf (Z ∪ C) C := ⟨hC, subset_union_right, h1.symm ▸ hZ⟩
  refine (h.insert C).subset fun D hD => or_iff_not_imp_left.2 fun h3 => ?_
  exact h1 ▸ h2.sdiff_iff.2 ⟨hD, h3⟩

variable {C : Set ℂ}

/-- **A small circle** inside the circle `C`, which is the imaginary axis in the chart `e`.  The
function `g` is that of the other curves, `q` that with the small circle and `k` that with `C`. -/
theorem exists_small_circle (hf : IsPicture o f) (hF : IsPicture o F) (hfF : f ≤ F)
    (hC : IsJordanCurve C) (hCf : Disjoint (cell C) (f ⁻¹' {0})) (hFC : F ⁻¹' {0} = f ⁻¹' {0} ∪ C)
    (hi : ∀ z ∈ inside C, 0 < F z) (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (hei : Injective e) (hF0 : ∀ z, F (e z) = 0 ↔ z.re = 0) (heC : ∀ z, z.re = 0 → e z ∈ C)
    (hFe : ∀ z, 0 < F (e z) ↔ z.re < 0) : (∀ z, f (e z) < 0) ∧
    ∃ p g q k, IsBandDisc (e ∘ bandMap) f p ∧ cell (p ⁻¹' {1}) ⊆ cell C ∧
      IsPicture o g ∧ IsPicture o q ∧ IsPicture o k ∧ g ⁻¹' {0} = f ⁻¹' {0} ∧
      q ⁻¹' {0} = f ⁻¹' {0} ∪ p ⁻¹' {1} ∧ k ⁻¹' {0} = f ⁻¹' {0} ∪ C ∧ g ≤ q ∧ q ≤ k ∧
      ∀ z ∈ Ioo (-1) 1 ×ℂ Ioo (-5) 5, ∀ s ∈ Icc (0 : ℝ) 1,
        q (e z) + s * (k (e z) - q (e z)) = 0 ↔ z.re = 0 := by
  have hec := he.contMDiff.continuous
  have hfe (z) : f (e z) < 0 := by
    refine ((forall_pos_or_forall_neg hf.contDiff.continuous (isPreconnected_range hec)
      ?_).resolve_left fun h => ?_) _ (mem_range_self z)
    · rw [disjoint_left]
      rintro _ ⟨w, rfl⟩ hw
      exact hCf.le_bot ⟨subset_cell C (heC w ((hF0 w).1 (hFC.superset (.inl hw)))), hw⟩
    · exact ((h _ (mem_range_self 0)).trans_le ((hfF _).trans_eq ((hF0 0).2 rfl))).false
  refine ⟨hfe, ?_⟩
  have hfc : IsClosed (f ⁻¹' {0}) := isClosed_singleton.preimage hf.contDiff.continuous
  have hFCf : F ⁻¹' {0} \ C = f ⁻¹' {0} := by
    rw [hFC, union_sdiff_right, (hCf.mono_left (subset_cell C)).symm.sdiff_eq_left]
  have hCF : IsCircleOf (F ⁻¹' {0}) C := ⟨hC, hFC ▸ subset_union_right, hFCf ▸ hfc⟩
  -- the points inside
  have hcell (z : ℂ) (hz : z.re ≤ 0) : e z ∈ cell C := by
    rcases hz.eq_or_lt with hz | hz
    · exact subset_cell C (heC z hz)
    have h1 : (0 : ℂ) ∈ closure {z : ℂ | z.re < 0} := by simp [Complex.closure_setOfPred_re_lt]
    obtain ⟨w, hw, hw'⟩ := ((mem_closure_iff_frequently.1 h1).and_eventually
      (hec.continuousAt.eventually (hF.eventually_neg_or_mem hCF hi (heC 0 rfl)))).exists
    have h2 {w : ℂ} (hw : w.re < 0) : e w ∉ C := fun h => hw.ne ((hF0 w).1 (hCF.subset h))
    refine .inl (subset_inside_of_isPreconnected ((convex_halfSpace_re_lt 0).isPreconnected.image e
      hec.continuousOn) (disjoint_left.2 ?_) (mem_image_of_mem e hw)
        ((hw'.resolve_left ((hFe w).2 hw).not_gt).resolve_right (h2 hw)) (mem_image_of_mem e hz))
    rintro _ ⟨w, hw, rfl⟩
    exact h2 hw
  -- the disc
  obtain ⟨p, hp⟩ := exists_isBandDisc (φ := e ∘ bandMap)
    (fun w => .comp _ _ (bandMap.isLocalDiffeomorph w) (he _)) (hei.comp bandMap.injective)
    hf.contDiff (fun z => hf.fderiv_ne_zero) fun _ _ => hfe _
  obtain ⟨hJ, hJ'⟩ := hp.isJordanCurve (hec.comp contDiff_bandMap.continuous)
  obtain ⟨g, hg, hgf, hgs, hg1⟩ := hp.exists_eq_neg_one
  have hg0 (z) : g z = 0 ↔ f z = 0 := by
    rcases hgs z with h | h
    exacts [by rw [h], iff_of_false h.1.ne h.2.ne]
  have hgp : IsPicture o g := ⟨hg.contDiff, hg.fderiv_ne_zero, hgf.trans hf.eventuallyEq,
    (show g ⁻¹' {0} = f ⁻¹' {0} from ext hg0) ▸ hf.finite⟩
  have hq0 : (g + p) ⁻¹' {0} = f ⁻¹' {0} ∪ p ⁻¹' {1} := by
    ext z
    have h1 := IsDisc.add_mul_eq_zero_iff hg1 1 z
    rw [one_mul, hg0] at h1
    exact h1
  have hq : IsPicture o (g + p) := by
    refine ⟨hg.contDiff.add hg.contDiff', hg.fderiv_add_ne_zero hg1, ?_, hq0 ▸
      finite_isCircleOf_union hf.finite hfc hJ ?_⟩
    · filter_upwards [hgp.eventuallyEq, hp.hasCompactSupport.isCompact.compl_mem_cocompact]
        with z hz hz'
      rw [Pi.add_apply, hz, image_eq_zero_of_notMem_tsupport hz', add_zero]
    · exact disjoint_left.2 fun z hz hz' => (hp.neg (subset_tsupport p
        (ne_of_eq_of_ne hz one_ne_zero))).ne hz'
  have hcell' {z} (hz : 1 ≤ p z) : ∃ w : ℂ, w.re ≤ 0 ∧ (w.re = 0 → p z = 1) ∧ e w = z := by
    obtain ⟨w, ⟨hw, hw'⟩, h1⟩ := (hp.eq_iff hz).1 rfl
    rw [← hw', Real.one_le_exp_iff] at hz
    refine ⟨_, bandMap_re_nonpos hw hz, fun h2 => ?_, h1⟩
    rw [← hw', Real.exp_eq_one_iff]
    exact (hz.eq_or_lt.resolve_right fun h3 => (bandMap_re_neg hw h3).ne h2).symm
  -- the functions in order
  have hqF (z) : (F z ≤ 0 → g z + p z ≤ 0) ∧ (F z < 0 → g z + p z < 0) := by
    by_cases hz : p z = 0
    · rw [hz, add_zero]
      have h1 := hfF z
      rcases hgs z with h2 | h2
      · rw [h2]
        exact ⟨h1.trans, h1.trans_lt⟩
      · exact ⟨fun _ => h2.1.le, fun _ => h2.1⟩
    rw [hg1 z hz]
    rcases lt_or_ge (p z) 1 with h1 | h1
    · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    obtain ⟨w, hw, hw', rfl⟩ := hcell' h1
    rcases hw.eq_or_lt with h2 | h2
    · exact ⟨fun _ => by linarith [hw' h2], fun h3 => (h3.ne ((hF0 w).2 h2)).elim⟩
    · have h3 := (hFe w).2 h2
      exact ⟨fun h4 => (h3.not_ge h4).elim, fun h4 => (h3.not_gt h4).elim⟩
  obtain ⟨k, hk, hk0, hkq⟩ := hF.neg.exists_le hq.neg fun z => by
    simpa only [Pi.neg_apply, Pi.add_apply, neg_nonneg, neg_pos] using hqF z
  have hk0 (z) : k z = 0 ↔ F z = 0 := (hk0 z).trans neg_eq_zero
  have hqk (z) : g z + p z ≤ -k z := le_neg_of_le_neg (hkq z)
  have hkp : IsPicture o (-k) := neg_neg o ▸ hk.neg
  have hk1 (z : ℂ) : (-k) (e z) = 0 ↔ z.re = 0 := neg_eq_zero.trans ((hk0 _).trans (hF0 z))
  -- their signs near the line
  have hq1 {z} (hz : z ∈ Ioo (-1) 1 ×ℂ Ioo (-5) 5) (hz' : z.re ≤ 0) :
      g (e z) + p (e z) = Real.exp (4 * z.re * (z.re - 1) * (1 + z.im ^ 2)) - 1 := by
    rw [hg1 _ (hp.apply_eq hz hz' ▸ (Real.exp_pos _).ne'), hp.apply_eq hz hz']
    ring
  have hq2 {z : ℂ} (hz : z ∈ Ioo (-1) 1 ×ℂ Ioo (-5) 5) (hz' : z.re < 0) :
      0 < g (e z) + p (e z) := by
    rw [hq1 hz hz'.le, sub_pos, Real.one_lt_exp_iff]
    exact mul_pos (by nlinarith) (by positivity)
  have hk2 (z : ℂ) : 0 < -k (e z) ↔ z.re < 0 := by
    refine (pos_iff_re_neg_or hkp.contDiff.continuous (hkp.fderiv_ne_zero ((hk1 0).2 rfl)) hec
      he.isOpen_range hk1).resolve_right (fun h => ?_) z
    have h1 : (-1 / 2 : ℂ) ∈ Ioo (-1) 1 ×ℂ Ioo (-5) 5 := by norm_num [Complex.mem_reProdIm]
    have h2 := (h _).1 ((hq2 h1 (by norm_num)).trans_le (hqk _))
    norm_num at h2
  refine ⟨p, g, g + p, -k, hp, fun z hz => ?_, hgp, hq, hkp, ext hg0, hq0,
    (preimage_neg_zero k).trans ((ext hk0).trans hFC), le_add_of_nonneg_right hp.nonneg, hqk,
    fun z hz s hs => ?_⟩
  · obtain ⟨w, hw, -, rfl⟩ := hcell' (hJ' hz)
    exact hcell w hw
  have h1 := hqk (e z)
  have h2 := mul_nonneg hs.1 (sub_nonneg.2 h1)
  have h3 := mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h1)
  rw [Pi.add_apply, Pi.neg_apply]
  rcases lt_trichotomy z.re 0 with h | h | h
  · exact iff_of_false (by linarith [hq2 hz h]) h.ne
  · have h4 : k (e z) = 0 := neg_eq_zero.1 ((hk1 z).2 h)
    rw [hq1 hz h.le, h, h4]
    simp
  · have h4 : -k (e z) ≤ 0 := not_lt.1 ((hk2 z).not.2 h.not_gt)
    exact iff_of_false (by linarith [h4.lt_of_ne ((hk1 z).not.2 h.ne')]) h.ne'

end FurtherProofs.SingularCube
