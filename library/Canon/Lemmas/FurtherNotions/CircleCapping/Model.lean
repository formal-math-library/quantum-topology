/-
An annulus in the closed half-plane in cylindrical coordinates.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Basic
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.HalfSpaceCoordinates
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.HalfTurn
import Canon.Lemmas.Surface.MeridianCut

/-!
# The half-plane outside a disc as a collar

The part of the closed upper half-plane outside the disc of radius `1` about `9 i`, with the point
at infinity, is an annulus. The boundary line is one of its ends, and a Möbius map makes it round.

## Main definitions

* `FurtherNotions.CircleCapping.cylinderPoint`: the cylindrical coordinates.
* `FurtherNotions.CircleCapping.planePoint`: their inverse.
-/

open Set Filter Topology Function Manifold Complex StatementNotions.OpenModuli
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.CircleCapping

/-- The height of the centre of the round coordinates. -/
def focus : ℝ := √80

theorem focus_sq : focus ^ 2 = 80 := Real.sq_sqrt (by norm_num)

theorem focus_pos : 0 < focus := Real.sqrt_pos.2 (by norm_num)

theorem focus_lt : focus < 9 := by
  nlinarith [focus_sq, focus_pos]

/-- The round coordinate of the half-plane. -/
def cayley (z : ℂ) : ℂ := (z - focus * I) / (z + focus * I)

theorem add_focus_ne_zero {z : ℂ} (hz : 0 ≤ z.im) : z + focus * I ≠ 0 := fun h => by
  have := congrArg im h
  simp at this
  linarith [focus_pos]

theorem normSq_add_focus (z : ℂ) :
    normSq (z + focus * I) = normSq (z - focus * I) + 4 * focus * z.im := by
  simp [normSq_apply]
  ring

/-- The height of a point over the boundary: `1` on the circle of radius `1` about `9 i`. -/
def height (z : ℂ) : ℝ := 2 * (9 - focus) * z.im / normSq (z - focus * I)

/-- The cylindrical coordinates of a point of the half-plane. -/
def cylinderPoint (z : ℂ) : Cylinder := (halfLineMk (height z), Circle.exp (arg (cayley z)))

/-- The radius of the points at a given height. -/
def roundRadius (t : ℝ) : ℝ := (√(1 + 2 * focus / (9 - focus) * t))⁻¹

/-- The round coordinate of a point of the cylinder. -/
def roundPoint (q : Cylinder) : ℂ := roundRadius (halfLineCoord q.1) * q.2

theorem height_nonneg {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ height z :=
  div_nonneg (mul_nonneg (by linarith [focus_lt]) hz) (normSq_nonneg _)

theorem sub_focus_ne_zero {z : ℂ} (h : z ≠ focus * I) : z - focus * I ≠ 0 := sub_ne_zero.2 h

theorem roundRadius_height {z : ℂ} (h : z ≠ focus * I) :
    roundRadius (height z) = ‖cayley z‖ := by
  have h1 : 0 < normSq (z - focus * I) := normSq_pos.2 (sub_focus_ne_zero h)
  have h9 : 9 - focus ≠ 0 := by linarith [focus_lt]
  have e : 1 + 2 * focus / (9 - focus) * height z =
      (‖z + focus * I‖ / ‖z - focus * I‖) ^ 2 := by
    rw [div_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_add_focus, height]
    field_simp
    ring
  rw [roundRadius, e, Real.sqrt_sq (by positivity), inv_div, cayley, norm_div]

theorem cayley_ne_zero {z : ℂ} (hz : 0 ≤ z.im) (h : z ≠ focus * I) : cayley z ≠ 0 :=
  div_ne_zero (sub_focus_ne_zero h) (add_focus_ne_zero hz)

theorem roundPoint_cylinderPoint {z : ℂ} (hz : 0 ≤ z.im) (h : z ≠ focus * I) :
    roundPoint (cylinderPoint z) = cayley z := by
  rw [roundPoint, cylinderPoint, halfLineCoord_mk_of_nonneg (height_nonneg hz),
    roundRadius_height h, Circle.coe_exp]
  exact norm_mul_exp_arg_mul_I _

theorem coeff_pos : 0 < 2 * focus / (9 - focus) :=
  div_pos (by linarith [focus_pos]) (by linarith [focus_lt])

theorem roundRadius_pos {t : ℝ} (ht : 0 ≤ t) : 0 < roundRadius t :=
  inv_pos.2 (Real.sqrt_pos.2 (by have := mul_nonneg coeff_pos.le ht; linarith))

theorem roundRadius_le_one {t : ℝ} (ht : 0 ≤ t) : roundRadius t ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by have := mul_nonneg coeff_pos.le ht; linarith))

theorem roundRadius_injOn : InjOn roundRadius (Ici 0) := fun s hs t ht h => by
  have h1 := (Real.sqrt_inj (by have := mul_nonneg coeff_pos.le (mem_Ici.1 hs); linarith)
    (by have := mul_nonneg coeff_pos.le (mem_Ici.1 ht); linarith)).1 (inv_injective h)
  exact mul_left_cancel₀ coeff_pos.ne' (add_left_cancel h1)

theorem norm_roundPoint (q : Cylinder) : ‖roundPoint q‖ = roundRadius (halfLineCoord q.1) := by
  rw [roundPoint, norm_mul, Circle.norm_coe, mul_one, norm_real,
    Real.norm_of_nonneg (roundRadius_pos (halfLineCoord_nonneg _)).le]

theorem roundPoint_injective : Injective roundPoint := fun p q h => by
  have h1 : halfLineCoord p.1 = halfLineCoord q.1 :=
    roundRadius_injOn (halfLineCoord_nonneg _) (halfLineCoord_nonneg _)
      (by rw [← norm_roundPoint, h, norm_roundPoint])
  refine Prod.ext (halfLine_ext h1) (Circle.ext (mul_left_cancel₀ (a :=
    (roundRadius (halfLineCoord p.1) : ℂ)) ?_ ?_))
  · exact ofReal_ne_zero.2 (roundRadius_pos (halfLineCoord_nonneg _)).ne'
  · exact h.trans (by rw [roundPoint, h1])

/-- The point of the half-plane with a given round coordinate. -/
def uncayley (w : ℂ) : ℂ := focus * I * (1 + w) / (1 - w)

theorem uncayley_cayley {z : ℂ} (hz : 0 ≤ z.im) : uncayley (cayley z) = z := by
  have h := add_focus_ne_zero hz
  have h1 : 1 - cayley z = 2 * focus * I / (z + focus * I) := by
    rw [cayley]
    field_simp
    ring
  have h2 : 1 + cayley z = 2 * z / (z + focus * I) := by
    rw [cayley]
    field_simp
    ring
  have h3 : (focus : ℂ) ≠ 0 := ofReal_ne_zero.2 focus_pos.ne'
  rw [uncayley, h1, h2]
  field_simp

theorem cayley_uncayley {w : ℂ} (hw : w ≠ 1) : cayley (uncayley w) = w := by
  have h := sub_ne_zero.2 hw.symm
  have h3 : (focus : ℂ) ≠ 0 := ofReal_ne_zero.2 focus_pos.ne'
  have h1 : uncayley w - focus * I = 2 * focus * I * w / (1 - w) := by
    rw [uncayley]
    field_simp
    ring
  have h2 : uncayley w + focus * I = 2 * focus * I / (1 - w) := by
    rw [uncayley]
    field_simp
    ring
  rw [cayley, h1, h2]
  field_simp

theorem im_uncayley (w : ℂ) : (uncayley w).im = focus * (1 - normSq w) / normSq (1 - w) := by
  rw [uncayley, div_im]
  simp [normSq_apply]
  ring

theorem im_uncayley_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 ≤ (uncayley w).im := by
  rw [im_uncayley, normSq_eq_norm_sq]
  have : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
  exact div_nonneg (mul_nonneg focus_pos.le (by linarith)) (normSq_nonneg _)

theorem norm_roundPoint_le (q : Cylinder) : ‖roundPoint q‖ ≤ 1 :=
  (norm_roundPoint q).trans_le (roundRadius_le_one (halfLineCoord_nonneg _))

theorem roundPoint_ne_zero (q : Cylinder) : roundPoint q ≠ 0 :=
  norm_pos_iff.1 ((norm_roundPoint q).symm ▸ roundRadius_pos (halfLineCoord_nonneg _))

/-- The point at infinity. -/
def infty : Cylinder := (halfLineMk 0, 1)

theorem roundPoint_eq_one_iff {q : Cylinder} : roundPoint q = 1 ↔ q = infty := by
  have h : roundPoint infty = 1 := by
    simp [roundPoint, infty, roundRadius, halfLineCoord_mk_of_nonneg (le_refl (0 : ℝ))]
  rw [← roundPoint_injective.eq_iff, h]

/-- The point of the half-plane with given cylindrical coordinates. -/
def planePoint (q : Cylinder) : ℂ := uncayley (roundPoint q)

theorem planePoint_im_nonneg (q : Cylinder) : 0 ≤ (planePoint q).im :=
  im_uncayley_nonneg (norm_roundPoint_le q)

theorem planePoint_cylinderPoint {z : ℂ} (hz : 0 ≤ z.im) (h : z ≠ focus * I) :
    planePoint (cylinderPoint z) = z := by
  rw [planePoint, roundPoint_cylinderPoint hz h, uncayley_cayley hz]

theorem planePoint_ne {q : Cylinder} (hq : q ≠ infty) : planePoint q ≠ focus * I := fun h => by
  have h1 := cayley_uncayley (mt roundPoint_eq_one_iff.1 hq)
  rw [← planePoint, h, cayley, sub_self, zero_div] at h1
  exact roundPoint_ne_zero q h1.symm

theorem cylinderPoint_planePoint {q : Cylinder} (hq : q ≠ infty) :
    cylinderPoint (planePoint q) = q := by
  refine roundPoint_injective ?_
  rw [roundPoint_cylinderPoint (planePoint_im_nonneg q) (planePoint_ne hq), planePoint,
    cayley_uncayley (mt roundPoint_eq_one_iff.1 hq)]

theorem contMDiff_roundPoint : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ roundPoint := by
  have h : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ) ∞
      fun q : Cylinder => roundRadius (halfLineCoord q.1) := fun q => by
    have hq : 0 < 1 + 2 * focus / (9 - focus) * halfLineCoord q.1 := by
      have := mul_nonneg coeff_pos.le (halfLineCoord_nonneg q.1)
      linarith
    have h1 : ContDiffAt ℝ ∞ roundRadius (halfLineCoord q.1) :=
      ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).sqrt hq.ne').inv
        (Real.sqrt_pos.2 hq).ne'
    exact ContMDiffAt.comp (g := roundRadius) (f := fun q : Cylinder => halfLineCoord q.1) q
      h1.contMDiffAt (contMDiff_halfLineCoord.comp contMDiff_fst q)
  exact contDiff_mul.contMDiff.comp ((ofRealCLM.contDiff.contMDiff.comp h).prodMk_space
    (contMDiff_circle_coe.comp contMDiff_snd))

theorem isOpen_compl_infty : IsOpen ({infty}ᶜ : Set Cylinder) := by
  have h : ({infty}ᶜ : Set Cylinder) = roundPoint ⁻¹' {1}ᶜ := by
    ext q
    exact (not_congr roundPoint_eq_one_iff).symm
  rw [h]
  exact isOpen_compl_singleton.preimage contMDiff_roundPoint.continuous

theorem contMDiffOn_planePoint :
    ContMDiffOn ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ planePoint {infty}ᶜ := fun q hq => by
  have h : ContDiffAt ℝ ∞ uncayley (roundPoint q) := by
    refine ContDiffAt.mul (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id))
      (ContDiffAt.inv (contDiffAt_const.sub contDiffAt_id) ?_)
    exact sub_ne_zero.2 (Ne.symm (mt roundPoint_eq_one_iff.1 hq))
  exact (h.contMDiffAt.comp q (contMDiff_roundPoint q)).contMDiffWithinAt

/-- The cylindrical coordinates are a chart away from the focus. -/
theorem isLocalDiffeomorphAt_cylinderPoint {x : EuclideanHalfSpace 2}
    (hx : toComplex x.1 ≠ focus * I) : IsLocalDiffeomorphAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (fun x : EuclideanHalfSpace 2 => cylinderPoint (toComplex x.1)) x := by
  let N : TopologicalSpace.Opens (EuclideanHalfSpace 2) := ⟨{x | toComplex x.1 ≠ focus * I},
    isOpen_ne.preimage (toComplex.continuous.comp continuous_subtype_val)⟩
  have hC : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun x : N => toComplex x.1.1 :=
    toComplex.contDiff.contMDiff.comp ((𝓡∂ 2).contMDiff.comp contMDiff_subtype_val)
  have hf : ContMDiff (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞
      fun x : N => cylinderPoint (toComplex x.1.1) := by
    refine ContMDiff.prodMk (contMDiff_halfLineMk_comp (fun x => ?_)
      fun x => height_nonneg x.1.2) fun x => ?_
    · have h : ContDiffAt ℝ ∞ height (toComplex x.1.1) := by
        refine ContDiffAt.div (contDiffAt_const.mul imCLM.contDiff.contDiffAt) ?_
          (normSq_pos.2 (sub_focus_ne_zero x.2)).ne'
        simp_rw [normSq_eq_norm_sq]
        exact (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
      exact h.contMDiffAt.comp x (hC x)
    · have h : ContDiffAt ℝ ∞ cayley (toComplex x.1.1) :=
        (contDiffAt_id.sub contDiffAt_const).mul ((contDiffAt_id.add contDiffAt_const).inv
          (add_focus_ne_zero x.1.2))
      exact ContMDiffAt.comp (g := fun w => Circle.exp (arg w))
        (f := fun x : N => cayley (toComplex x.1.1)) x
        (Surface.MeridianCut.contMDiffAt_expArg (cayley_ne_zero x.1.2 x.2))
        (h.contMDiffAt.comp x (hC x))
  have hr : range (fun x : N => cylinderPoint (toComplex x.1.1)) = {infty}ᶜ := by
    ext q
    refine ⟨?_, fun hq => ?_⟩
    · rintro ⟨x, rfl⟩ h
      have h1 := roundPoint_eq_one_iff.2 h
      rw [roundPoint_cylinderPoint x.1.2 x.2, cayley, div_eq_one_iff_eq (add_focus_ne_zero x.1.2),
        sub_eq_add_neg, add_right_inj, neg_eq_iff_add_eq_zero, ← two_mul] at h1
      simp [focus_pos.ne'] at h1
    · have h1 : toComplex (toComplex.symm (planePoint q)) = planePoint q :=
        toComplex.apply_symm_apply _
      refine ⟨⟨⟨toComplex.symm (planePoint q), planePoint_im_nonneg q⟩, ?_⟩, ?_⟩
      · exact h1.trans_ne (planePoint_ne hq)
      · exact (congrArg cylinderPoint h1).trans (cylinderPoint_planePoint hq)
  have h := (isLocalDiffeomorph_of_coordinates hf (hr ▸ isOpen_compl_infty)
    (g := fun q => toComplex.symm (planePoint q))
    (hr ▸ toComplex.symm.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_planePoint) fun x => by
      rw [planePoint_cylinderPoint x.1.2 x.2, toComplex.symm_apply_apply]).1 ⟨x, hx⟩
  exact isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_subtype_val N ⟨x, hx⟩) h

end FurtherNotions.CircleCapping
