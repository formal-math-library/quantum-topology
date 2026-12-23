/-
The zeros of a flow changed near discs are linear.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Reverse
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Sheets
import Canon.Trisection.Proofs.Node.NormalLine

/-!
# Linear coordinates at the zeros of the space model

At its source, and at the points of the unit circle where the function `c` vanishes and grows, the
field of the space model is linear in suitable coordinates.  The other zeros are of this kind for
the reversed flow.

## Main definitions

* `RimField.sourceMap`, `RimField.rimMap`: the coordinates.

## Main results

* `RimField.fderiv_sourceMap_linField`, `RimField.fderiv_rimMap_linField`: the field is linear;
* `RimField.FlowBoxes.isLinearZero_point`: so the changed field has linear zeros.
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The denominator of the coordinates at the source. -/
def denominator (y : Space) : ℝ := (1 - y 2) ^ 2 - (y 0 ^ 2 + y 1 ^ 2)

/-- Coordinates at the source of the space model in which the field is linear. -/
def sourceMap (y : Space) : ℂ × ℝ :=
  (((2 / denominator y : ℝ) : ℂ) * ((y 0 : ℂ) + y 1 * I),
    (1 - y 2 ^ 2 + (y 0 ^ 2 + y 1 ^ 2)) / denominator y)

/-- Coordinates at a point `w` of the unit circle in which the field is linear. -/
def rimMap (w : ℂ) (y : Space) : ℂ × ℝ :=
  sheetPoint (w * exp (y 2 * I)) (cayley (y 1)) (cayley (y 0))

theorem contDiff_coordinate (l : Fin 3) : ContDiff ℝ ∞ fun y : Space => y l :=
  (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff

theorem contDiffAt_rimMap (w : ℂ) {y : Space} (h0 : y 0 ≠ 1) (h1 : y 1 ≠ 1) :
    ContDiffAt ℝ ∞ (rimMap w) y := by
  have hr : ∀ {f : Space → ℝ}, ContDiffAt ℝ ∞ f y → ContDiffAt ℝ ∞ (fun p => (f p : ℂ)) y :=
    fun hf => Complex.ofRealCLM.contDiff.contDiffAt.comp y hf
  have hc0 : ContDiffAt ℝ ∞ (fun y : Space => cayley (y 0)) y :=
    ContDiffAt.comp y (contDiffAt_cayley h0) (contDiff_coordinate 0).contDiffAt
  have hc1 : ContDiffAt ℝ ∞ (fun y : Space => cayley (y 1)) y :=
    ContDiffAt.comp y (contDiffAt_cayley h1) (contDiff_coordinate 1).contDiffAt
  exact ((hr ((hc1.add hc0).div_const 2)).mul (contDiffAt_const.mul
    ((hr (contDiff_coordinate 2).contDiffAt).mul contDiffAt_const).cexp)).prodMk
      ((hc1.sub hc0).div_const 2)

/-- The derivative of the coordinates along a line. -/
theorem fderiv_rimMap (w : ℂ) {y : Space} (h0 : y 0 ≠ 1) (h1 : y 1 ≠ 1) (v : Space) :
    fderiv ℝ (rimMap w) y v =
      (((((v 1 * (2 / (1 - y 1) ^ 2) + v 0 * (2 / (1 - y 0) ^ 2)) / 2 : ℝ) : ℂ) +
        (((cayley (y 1) + cayley (y 0)) / 2 : ℝ) : ℂ) * (v 2 * I)) * (w * exp (y 2 * I)),
        (v 1 * (2 / (1 - y 1) ^ 2) - v 0 * (2 / (1 - y 0) ^ 2)) / 2) := by
  have hl : ∀ l, HasDerivAt (fun s : ℝ => (y + s • v) l) (v l) 0 := fun l => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v l)).const_add (y l)
  have h00 : ∀ l, (y + (0 : ℝ) • v) l = y l := fun l => by simp
  have hc : ∀ l, y l ≠ 1 → HasDerivAt (fun s : ℝ => cayley ((y + s • v) l))
      (v l * (2 / (1 - y l) ^ 2)) 0 := fun l h => by
    have h2 := (hasDerivAt_cayley (a := (y + (0 : ℝ) • v) l) (by rwa [h00])).comp 0 (hl l)
    rw [h00] at h2
    exact h2.congr_deriv (mul_comm _ _)
  have hd : HasLineDerivAt ℝ (rimMap w) _ y v :=
    ((((hc 1 h1).add (hc 0 h0)).div_const 2).ofReal_comp.mul
      ((((hl 2).ofReal_comp.mul_const I).cexp).const_mul w)).prodMk
        (((hc 1 h1).sub (hc 0 h0)).div_const 2)
  rw [← (contDiffAt_rimMap w h0 h1).differentiableAt (by simp) |>.lineDeriv_eq_fderiv,
    hd.lineDeriv]
  simp only [Pi.add_apply, h00]
  refine Prod.ext ?_ rfl
  push_cast
  ring

/-- A linear map from three-space to the space of the model is bijective if it is injective. -/
theorem bijective_of_ker {L : Space →L[ℝ] ℂ × ℝ} (h : ∀ v, L v = 0 → v = 0) :
    Function.Bijective L := by
  have hi : Function.Injective (L : Space →ₗ[ℝ] ℂ × ℝ) :=
    (injective_iff_map_eq_zero (L : Space →ₗ[ℝ] ℂ × ℝ)).2 h
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hi⟩
  simp [Complex.finrank_real_complex]

theorem bijective_fderiv_rimMap {w : ℂ} (hw : w ≠ 0) :
    Function.Bijective (fderiv ℝ (rimMap w) 0) := by
  refine bijective_of_ker fun v hv => ?_
  rw [fderiv_rimMap w (by simp) (by simp)] at hv
  have h1 := congrArg Prod.fst hv
  have h2 := congrArg Prod.snd hv
  simp [cayley, hw, Complex.ext_iff] at h1 h2
  ext l
  fin_cases l <;> simp <;> linarith [h1.1, h1.2]

theorem rimMap_zero (w : ℂ) : rimMap w 0 = (w, 0) := by
  simp [rimMap, sheetPoint, cayley]

/-- **At a zero on the unit circle where the function `c` grows** the field is linear with one
negative rate. -/
theorem fderiv_rimMap_linField {ε M : ℝ} (hε : 0 < ε) {c : ℂ → ℝ} (hc : IsTurning c) {w : ℂ}
    (hw : ‖w‖ = 1) (h : ∀ᶠ θ : ℝ in 𝓝 0, c (w * exp (θ * I)) = θ) :
    ∀ᶠ y : Space in 𝓝 0, fderiv ℝ (rimMap w) y (linField 1 y) = spaceField ε M c (rimMap w y) := by
  have hcont : ∀ l, Tendsto (fun y : Space => y l) (𝓝 0) (𝓝 0) := fun l =>
    (contDiff_coordinate l).continuous.tendsto' 0 0 rfl
  have hw0 : Tendsto (rimMap w) (𝓝 0) (𝓝 (w, 0)) :=
    rimMap_zero w ▸ (contDiffAt_rimMap w (y := 0) (by simp) (by simp)).continuousAt
  have hlev : ∀ᶠ y : Space in 𝓝 0, level (toPlane (rimMap w y)) < 1 + ε :=
    (((contDiff_level.comp contDiff_toPlane).continuous.tendsto (w, 0)).comp hw0).eventually
      (gt_mem_nhds (by simp [level, toPlane, normSq_eq_norm_sq, hw, hε]))
  have hr : ∀ᶠ y : Space in 𝓝 0, 1 / 2 < (cayley (y 1) + cayley (y 0)) / 2 := by
    have h1 : Tendsto (fun y : Space => (cayley (y 1) + cayley (y 0)) / 2) (𝓝 0) (𝓝 1) := by
      have h2 : ∀ l, Tendsto (fun y : Space => cayley (y l)) (𝓝 0) (𝓝 1) := fun l => by
        have h3 := (contDiffAt_cayley (a := 0) (by norm_num)).continuousAt.tendsto.comp (hcont l)
        rwa [show cayley 0 = 1 by simp [cayley]] at h3
      simpa using ((h2 1).add (h2 0)).div_const 2
    exact h1.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hlev, hr, (hcont 2).eventually h,
    (hcont 0).eventually (gt_mem_nhds (one_pos : (0 : ℝ) < 1)),
    (hcont 1).eventually (gt_mem_nhds (one_pos : (0 : ℝ) < 1))] with y h1 h2 h3 h4 h5
  rw [fderiv_rimMap w h4.ne h5.ne]
  have hcz : c (rimMap w y).1 = y 2 := by
    rw [rimMap, sheetPoint, hc.apply_mul_unit (by simp [hw, Complex.norm_exp_ofReal_mul_I]) h2.le,
      h3]
  have hn : normSq (rimMap w y).1 = ((cayley (y 1) + cayley (y 0)) / 2) ^ 2 := by
    rw [rimMap, sheetPoint, normSq_eq_norm_sq, norm_mul, norm_mul, hw,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real, one_mul, mul_one, Real.norm_eq_abs, sq_abs]
  have e0 := mul_two_div_sq h4.ne
  have e1 := mul_two_div_sq h5.ne
  have f0 : linField 1 y 0 = -y 0 := by simp [linField_apply, morseSign]
  have f1 : linField 1 y 1 = y 1 := by simp [linField_apply, morseSign]
  have f2 : linField 1 y 2 = y 2 := by simp [linField_apply, morseSign]
  rw [spaceField, cut_eq_one hε h1.le, lift_eq hε h1.le, hcz, f0, f1, f2, neg_mul, e0, e1]
  refine Prod.ext ?_ ?_
  · simp only [rimMap, sheetPoint]
    push_cast
    ring
  · simp only [level, toPlane, hn]
    simp only [rimMap, sheetPoint]
    ring

theorem contDiff_denominator : ContDiff ℝ ∞ denominator :=
  ((contDiff_const.sub (contDiff_coordinate 2)).pow 2).sub
    (((contDiff_coordinate 0).pow 2).add ((contDiff_coordinate 1).pow 2))

theorem contDiffAt_sourceMap {y : Space} (h : denominator y ≠ 0) : ContDiffAt ℝ ∞ sourceMap y := by
  have hr : ∀ {f : Space → ℝ}, ContDiffAt ℝ ∞ f y → ContDiffAt ℝ ∞ (fun p => (f p : ℂ)) y :=
    fun hf => Complex.ofRealCLM.contDiff.contDiffAt.comp y hf
  have hc := fun l => (contDiff_coordinate l).contDiffAt (x := y)
  have hD := contDiff_denominator.contDiffAt (x := y)
  exact ((hr (contDiffAt_const.div hD h)).mul ((hr (hc 0)).add ((hr (hc 1)).mul contDiffAt_const))
    ).prodMk (((contDiffAt_const.sub ((hc 2).pow 2)).add (((hc 0).pow 2).add ((hc 1).pow 2))).div
      hD h)

/-- The derivative of the coordinates at the source along a line. -/
theorem fderiv_sourceMap {y : Space} (h : denominator y ≠ 0) (v : Space) :
    fderiv ℝ sourceMap y v =
      (((2 * (2 * (v 2 * (1 - y 2) + (v 0 * y 0 + v 1 * y 1))) / denominator y ^ 2 : ℝ) : ℂ) *
        ((y 0 : ℂ) + y 1 * I) + ((2 / denominator y : ℝ) : ℂ) * ((v 0 : ℂ) + v 1 * I),
        (2 * (v 0 * y 0 + v 1 * y 1 - v 2 * y 2) * denominator y +
          (1 - y 2 ^ 2 + (y 0 ^ 2 + y 1 ^ 2)) *
            (2 * (v 2 * (1 - y 2) + (v 0 * y 0 + v 1 * y 1)))) / denominator y ^ 2) := by
  have hl : ∀ l, HasDerivAt (fun s : ℝ => (y + s • v) l) (v l) 0 := fun l => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v l)).const_add (y l)
  have h00 : ∀ l, (y + (0 : ℝ) • v) l = y l := fun l => by simp
  have h0 : y + (0 : ℝ) • v = y := by simp
  have hs : HasDerivAt (fun s : ℝ => (y + s • v) 0 ^ 2 + (y + s • v) 1 ^ 2)
      (2 * (v 0 * y 0 + v 1 * y 1)) 0 := by
    refine (((hl 0).pow 2).add ((hl 1).pow 2)).congr_deriv ?_
    rw [h00, h00]
    push_cast
    ring
  have hD : HasDerivAt (fun s : ℝ => denominator (y + s • v))
      (-(2 * (v 2 * (1 - y 2) + (v 0 * y 0 + v 1 * y 1)))) 0 := by
    refine ((((hl 2).const_sub 1).pow 2).sub hs).congr_deriv ?_
    rw [h00]
    push_cast
    ring
  have h' : denominator (y + (0 : ℝ) • v) ≠ 0 := by rwa [h0]
  have hd : HasLineDerivAt ℝ sourceMap _ y v :=
    ((((hasDerivAt_const (0 : ℝ) (2 : ℝ)).div hD h').ofReal_comp.mul
      ((hl 0).ofReal_comp.add ((hl 1).ofReal_comp.mul_const I)))).prodMk
        (((((hl 2).pow 2).const_sub 1).add hs).div hD h')
  rw [← (contDiffAt_sourceMap h).differentiableAt (by simp) |>.lineDeriv_eq_fderiv, hd.lineDeriv]
  simp only [Pi.add_apply, Pi.div_apply, Pi.pow_apply, h0]
  refine Prod.ext ?_ ?_
  · push_cast
    ring
  · push_cast
    ring

theorem denominator_zero : denominator 0 = 1 := by simp [denominator]

theorem sourceMap_zero : sourceMap 0 = (0, 1) := by simp [sourceMap, denominator_zero]

theorem bijective_fderiv_sourceMap : Function.Bijective (fderiv ℝ sourceMap 0) := by
  refine bijective_of_ker fun v hv => ?_
  rw [fderiv_sourceMap (by simp [denominator_zero])] at hv
  have h1 := congrArg Prod.fst hv
  have h2 := congrArg Prod.snd hv
  simp [denominator_zero, Complex.ext_iff] at h1 h2
  ext l
  fin_cases l <;> simp [h1.1, h1.2, h2]

/-- **At the source** the field is linear. -/
theorem fderiv_sourceMap_linField {ε M : ℝ} (hε : 0 < ε) {c : ℂ → ℝ}
    (h : ∀ᶠ z in 𝓝 0, c z = 0) :
    ∀ᶠ y : Space in 𝓝 0, fderiv ℝ sourceMap y (linField 0 y) =
      spaceField ε M c (sourceMap y) := by
  have hw0 : Tendsto sourceMap (𝓝 0) (𝓝 (0, 1)) :=
    sourceMap_zero ▸ (contDiffAt_sourceMap (y := 0) (by simp [denominator_zero])).continuousAt
  have hlev : ∀ᶠ y : Space in 𝓝 0, level (toPlane (sourceMap y)) < 1 + ε :=
    (((contDiff_level.comp contDiff_toPlane).continuous.tendsto (0, 1)).comp hw0).eventually
      (gt_mem_nhds (by simp [level, toPlane, hε]))
  have hD : ∀ᶠ y : Space in 𝓝 0, denominator y ≠ 0 :=
    contDiff_denominator.continuous.continuousAt.eventually_ne (by simp [denominator_zero])
  filter_upwards [hlev, hD, ((continuous_fst.tendsto _).comp hw0).eventually h] with y h1 h2 h3
  have hcz : c (sourceMap y).1 = 0 := h3
  have hn : normSq (sourceMap y).1 = (2 / denominator y) ^ 2 * (y 0 ^ 2 + y 1 ^ 2) := by
    rw [show (sourceMap y).1 = ((2 / denominator y : ℝ) : ℂ) * ((y 0 : ℂ) + y 1 * I) from rfl,
      normSq_mul, normSq_ofReal, normSq_add_mul_I, ← sq]
  have f : linField 0 y = y := by
    ext l
    simp [linField_apply, morseSign]
  rw [fderiv_sourceMap h2, spaceField, cut_eq_one hε h1.le, lift_eq hε h1.le, hcz, f]
  have hden : (1 - y 2) ^ 2 - (y 0 ^ 2 + y 1 ^ 2) = denominator y := rfl
  refine Prod.ext ?_ ?_
  · simp only [sourceMap]
    have h4 : (denominator y : ℂ) ≠ 0 := by exact_mod_cast h2
    push_cast
    field_simp
    rw [← hden]
    push_cast
    ring
  · simp only [level, toPlane, hn]
    simp only [sourceMap]
    field_simp
    rw [← hden]
    ring

namespace FlowBoxes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}
  (B : FlowBoxes M N)

/-- Coordinates of the model in which its field is linear give a linear zero. -/
theorem isLinearZero_point (i : Fin N) {k : ℕ} (hk : k ≤ 3) {L : Space → ℂ × ℝ}
    (h0 : L 0 ∈ box B.thickness) (hL : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ L y)
    (hb : Function.Bijective (fderiv ℝ L 0))
    (h : ∀ᶠ y in 𝓝 0, fderiv ℝ L y (linField k y) =
      spaceField B.thickness (2 / B.halfHeight) (B.turning i) (L y)) :
    IsLinearZero B.newField (B.point i (L 0)) k := by
  have hr := B.radius_pos.ne'
  have hδ := B.halfHeight_pos.ne'
  set A : ℂ × ℝ →L[ℝ] Space := ofModel B.radius B.halfHeight
  set g : Space → Space := fun y => A (L y)
  have hgd : ∀ {y}, ContDiffAt ℝ ∞ L y → HasFDerivAt g (A.comp (fderiv ℝ L y)) y := fun hy =>
    A.hasFDerivAt.comp _ (hy.differentiableAt (by simp)).hasFDerivAt
  have hgc : ∀ {y}, ContDiffAt ℝ ∞ L y → ContDiffAt ℝ ∞ g y := fun hy =>
    A.contDiff.contDiffAt.comp _ hy
  have hg0 : g 0 ∈ (B.chart i).target := B.subset_target i ⟨_, h0, rfl⟩
  have hAb : Function.Bijective A := by
    refine Function.bijective_iff_has_inverse.2 ⟨toModel B.radius B.halfHeight,
      fun p => toModel_ofModel hr hδ p, fun y => ofModel_toModel hr hδ y⟩
  have hloc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g 0 := by
    refine _root_.Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (hL.mono fun y hy => (hgc hy).contMDiffAt) ?_
    rw [mfderiv_eq_fderiv, (hgd hL.self_of_nhds).fderiv]
    exact hAb.comp hb
  have he : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ((B.chart i).symm ∘ g) 0 :=
    IsLocalDiffeomorphAt.comp (𝓡 3) M hloc
      (_root_.Manifold.isLocalDiffeomorphAt_chart_symm (B.chart_mem i) hg0)
  obtain ⟨U, hU, hUo, h0U⟩ := _root_.eventually_nhds_iff.1 (h.and (hL.and
    ((hgc hL.self_of_nhds).continuousAt.eventually ((B.chart i).open_target.mem_nhds hg0))))
  refine (HandleCalculus.isLinearZero_linField (n := 3) hk).map hUo h0U he fun y hy => ?_
  obtain ⟨h1, h2, h3⟩ := hU y hy
  have hsm := (_root_.Manifold.isLocalDiffeomorphAt_chart_symm (B.chart_mem i) h3
    ).mdifferentiableAt (by simp)
  have hd : differential (𝓡 3) (𝓡 3) ((B.chart i).symm ∘ g) y (linField k y) =
      differential (𝓡 3) (𝓡 3) (B.chart i).symm (g y) (A (fderiv ℝ L y (linField k y))) := by
    have h4 := mfderiv_comp y hsm (hgd h2).differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, (hgd h2).fderiv] at h4
    exact DFunLike.congr_fun h4 (linField k y)
  have hx := (B.chart i).map_target h3
  have hc : B.coord i ((B.chart i).symm (g y)) = L y := by
    rw [coord, (B.chart i).right_inv h3]
    exact toModel_ofModel hr hδ _
  have h5 := mfderiv_symm_differential (B.chart_mem i) hx (B.newField ((B.chart i).symm (g y)))
  rw [B.differential_newField i hx, hc, (B.chart i).right_inv h3, ← h1] at h5
  exact h5.symm.trans hd.symm

end FlowBoxes

end FurtherProofs.TautFoliation.RimField

end
