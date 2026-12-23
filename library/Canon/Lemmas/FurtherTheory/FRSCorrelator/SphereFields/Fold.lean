/-
The slab over the plane, bent into the cube with both faces on the top face.
-/
import Canon.Lemmas.CGP.UnitBall.Tube
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# The fold of the slab over the plane

The points over the plane with a height between `-1` and `1` form a slab.  The bent tube of the
cube takes the part of the slab over a large disc into the cube: the slice of height `0` stands
upright, and both faces of the slab lie on the top face, near which the fold is vertical.

## Main definitions

* `FurtherTheory.FRSCorrelator.SphereFields.fold`: the fold.
* `FurtherTheory.FRSCorrelator.SphereFields.unfold`: its inverse.
-/

open scoped Manifold ContDiff Topology
open RibbonGraphB Set CGP.UnitBall

noncomputable section

namespace FurtherTheory.FRSCorrelator.SphereFields

/-- The coordinates in the bent tube of the point with a height, a place and a level. -/
def tubeCoord : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (-p.1, p.2.1 / 128, -(p.2.2 / 128))
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun c p => by ext <;> simp <;> ring
      invFun := fun p => (-p.1, p.2.1 * 128, -(p.2.2 * 128))
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp [neg_div] }

theorem tubeCoord_apply (p : ℝ × ℝ × ℝ) : tubeCoord p = (-p.1, p.2.1 / 128, -(p.2.2 / 128)) := rfl

/-- The places of the plane which are drawn. -/
def window : Set (ℝ × ℝ) :=
  Ioo (-10) 10 ×ˢ Ioo (-10) 10

/-- The part of the slab which is bent. -/
def slab : Set (ℝ × ℝ × ℝ) :=
  tubeCoord ⁻¹' tubeDomain

/-- The fold of the slab into the cube. -/
def fold (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cubeTube (tubeCoord p)

theorem fold_apply (p : ℝ × ℝ × ℝ) :
    fold p = (1 / 2 - (1 / 4 - p.2.2 / 128) * bendSide (-p.1), 1 / 2 + p.2.1 / 128,
      1 / 2 + p.1 ^ 2 / 2 - (1 / 4 - p.2.2 / 128) * bendCap (-p.1)) := by
  simp only [fold, tubeCoord_apply, cubeTube, neg_sq, sub_eq_add_neg]

theorem mem_slab {p : ℝ × ℝ × ℝ} (h : |p.1| < 1) (hp : p.2 ∈ window) : p ∈ slab := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  refine ⟨by simpa [tubeCoord_apply] using h, ?_⟩
  simp only [tubeCoord_apply]
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2), mul_pos (sub_pos.2 h3) (sub_pos.2 h4)]

theorem isOpen_slab : IsOpen slab :=
  isOpen_tubeDomain.preimage tubeCoord.continuous

theorem level_lt_of_mem_slab {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) : p.2.2 < 16 := by
  have h := (abs_lt_of_mem_tubeDomain hp).2.1
  simp only [tubeCoord_apply] at h
  linarith

theorem contDiff_fold : ContDiff ℝ ∞ fold :=
  contDiff_cubeTube.comp tubeCoord.contDiff

theorem fold_mem_openCube {p : ℝ × ℝ × ℝ} (h : p ∈ slab) : fold p ∈ openCube :=
  cubeTube_mem_openCube h

/-- The faces of the slab lie on the top face. -/
theorem fold_of_face {p : ℝ × ℝ × ℝ} (h : |p.1| = 1) : (fold p).2.2 = 1 := by
  rw [fold_apply]
  have h1 : p.1 ^ 2 = 1 := by rw [← sq_abs, h, one_pow]
  rw [bendCap_of_le_abs (by rw [abs_neg, h]; norm_num), h1]
  norm_num

/-- The fold is injective up to the faces of the slab. -/
theorem fold_inj {p q : ℝ × ℝ × ℝ} (hp : |p.1| ≤ 1) (hp' : p.2 ∈ window) (hq : |q.1| ≤ 1)
    (hq' : q.2 ∈ window) (h : fold p = fold q) : p = q := by
  rcases hp.lt_or_eq with hp | hp <;> rcases hq.lt_or_eq with hq | hq
  · exact tubeCoord.injective (injOn_cubeTube (mem_slab hp hp') (mem_slab hq hq') h)
  · exact absurd (h ▸ fold_of_face hq) (fold_mem_openCube (mem_slab hp hp')).2.2.ne
  · exact absurd (h ▸ fold_of_face hp) (fold_mem_openCube (mem_slab hq hq')).2.2.ne
  · rw [fold_apply, fold_apply] at h
    obtain ⟨h1, h2, -⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using h
    obtain ⟨-, hp3, hp4⟩ := hp'
    obtain ⟨-, hq3, hq4⟩ := hq'
    rcases (abs_eq zero_le_one).1 hp with hp | hp <;>
      rcases (abs_eq zero_le_one).1 hq with hq | hq <;> rw [hp, hq] at h1 <;>
      simp only [neg_neg, bendSide_of_ge (show (1 / 2 : ℝ) ≤ 1 by norm_num),
        bendSide_of_le (show (-1 : ℝ) ≤ -1 / 2 by norm_num)] at h1
    · exact Prod.ext (hp.trans hq.symm) (Prod.ext (by linarith) (by linarith))
    · linarith
    · linarith
    · exact Prod.ext (hp.trans hq.symm) (Prod.ext (by linarith) (by linarith))

/-- The differential of the fold. -/
theorem fderiv_fold (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ fold p v =
      ((1 / 4 - p.2.2 / 128) * deriv bendSide (-p.1) * v.1 + bendSide (-p.1) * (v.2.2 / 128),
        v.2.1 / 128,
        (p.1 + (1 / 4 - p.2.2 / 128) * deriv bendCap (-p.1)) * v.1 +
          bendCap (-p.1) * (v.2.2 / 128)) := by
  have h1 : fderiv ℝ fold p v = fderiv ℝ cubeTube (tubeCoord p) (tubeCoord v) := by
    have h := fderiv_comp p (contDiff_cubeTube.differentiable (by simp) (tubeCoord p))
      tubeCoord.differentiableAt
    rw [tubeCoord.fderiv] at h
    exact DFunLike.congr_fun h v
  have h2 : tubeCoord v = (-v.1) • ((1, 0, 0) : ℝ × ℝ × ℝ) + (v.2.1 / 128) • (0, 1, 0) +
      (-(v.2.2 / 128)) • (0, 0, 1) := by
    simp [tubeCoord_apply]
  rw [h1, h2, map_add, map_add, map_smul, map_smul, map_smul, fderiv_cubeTube_one,
    fderiv_cubeTube_two, fderiv_cubeTube_three]
  ext <;> simp [tubeCoord_apply] <;> ring

/-- The fold preserves the orientation of space. -/
theorem det3_fderiv_fold_pos {p : ℝ × ℝ × ℝ} (hp : p.2.2 < 32) :
    0 < det3 (fderiv ℝ fold p (1, 0, 0)) (fderiv ℝ fold p (0, 1, 0))
      (fderiv ℝ fold p (0, 0, 1)) := by
  have h := bend_det_pos (-p.1) (R := 1 / 4 - p.2.2 / 128) (by linarith)
  rw [fderiv_fold, fderiv_fold, fderiv_fold]
  simp only [det3]
  nlinarith

theorem injective_fderiv_fold {p : ℝ × ℝ × ℝ} (hp : p.2 ∈ window) :
    Function.Injective (fderiv ℝ fold p) :=
  injective_of_det3_pos _ (det3_fderiv_fold_pos (hp.2.2.trans (by norm_num)))

/-- The slice of height `0` stands upright. -/
theorem fderiv_fold_slice (q v : ℝ × ℝ) :
    fderiv ℝ fold (0, q) (0, v) = (0, v.1 / 128, v.2 / 128) := by
  rw [fderiv_fold, neg_zero, bendSide_zero, bendCap_zero]
  simp

/-- The place on the top face of a place of a face of the slab. -/
def facePt (above : Bool) (q : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2 + outward above * (1 / 4 - q.2 / 128), 1 / 2 + q.1 / 128)

/-- The direction on the top face of a direction of a face of the slab. -/
def faceDir (above : Bool) (v : ℝ × ℝ) : ℝ × ℝ :=
  (-(outward above * (v.2 / 128)), v.1 / 128)

/-- The place of a face of the slab at a place on the top face. -/
def facePlane (above : Bool) (q : ℝ × ℝ) : ℝ × ℝ :=
  (128 * (q.2 - 1 / 2), 128 * (1 / 4 - outward above * (q.1 - 1 / 2)))

theorem outward_mul_self (above : Bool) : outward above * outward above = 1 := by
  cases above <;> norm_num [outward]

theorem facePlane_facePt (above : Bool) (q : ℝ × ℝ) : facePlane above (facePt above q) = q := by
  refine Prod.ext ?_ ?_ <;> simp only [facePlane, facePt]
  · ring
  · linear_combination (q.2 - 32) * outward_mul_self above

theorem facePt_facePlane (above : Bool) (q : ℝ × ℝ) : facePt above (facePlane above q) = q := by
  refine Prod.ext ?_ ?_ <;> simp only [facePlane, facePt]
  · linear_combination (q.1 - 1 / 2) * outward_mul_self above
  · ring

theorem contDiff_facePlane (above : Bool) : ContDiff ℝ ∞ (facePlane above) := by
  unfold facePlane
  fun_prop

theorem fderiv_facePlane (above : Bool) (q v : ℝ × ℝ) :
    fderiv ℝ (facePlane above) q (faceDir above v) = v := by
  have h : HasFDerivAt (facePlane above) (((128 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((128 : ℝ) • -(outward above • ContinuousLinearMap.fst ℝ ℝ ℝ))) q :=
    ((hasFDerivAt_snd.sub_const _).const_mul 128).prodMk
      ((((hasFDerivAt_fst.sub_const _).const_mul _).const_sub _).const_mul 128)
  rw [h.fderiv]
  refine Prod.ext ?_ ?_
  · simp [faceDir]
    ring
  · simp [faceDir]
    linear_combination v.2 * outward_mul_self above

theorem bend_near_face {above : Bool} {h : ℝ} (hh : 1 / 2 ≤ outward above * h) :
    bendSide (-h) = -outward above ∧ bendCap (-h) = 0 := by
  cases above
  · have h1 : 1 / 2 ≤ -h := by simpa [outward] using hh
    exact ⟨by rw [bendSide_of_ge h1]; simp [outward],
      bendCap_of_le_abs (h1.trans (le_abs_self _))⟩
  · have h1 : 1 / 2 ≤ h := by simpa [outward] using hh
    exact ⟨by rw [bendSide_of_le (by linarith)]; simp [outward],
      bendCap_of_le_abs (by rw [abs_neg]; exact h1.trans (le_abs_self _))⟩

/-- Near the faces of the slab the fold is vertical. -/
theorem fold_near_face {above : Bool} {h : ℝ} (hh : 1 / 2 ≤ outward above * h) (q : ℝ × ℝ) :
    fold (h, q) = ((facePt above q).1, (facePt above q).2, 1 / 2 + h ^ 2 / 2) := by
  obtain ⟨h1, h2⟩ := bend_near_face hh
  rw [fold_apply, h1, h2]
  ext <;> simp [facePt]
  ring

theorem fderiv_fold_near_face {above : Bool} {h : ℝ} (hh : 1 / 2 ≤ outward above * h)
    (q v : ℝ × ℝ) :
    fderiv ℝ fold (h, q) (0, v) = ((faceDir above v).1, (faceDir above v).2, 0) := by
  obtain ⟨h1, h2⟩ := bend_near_face hh
  rw [fderiv_fold, h1, h2]
  ext <;> simp [faceDir]

/-! ### The inverse -/

/-- The inverse of the fold. -/
def unfold (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  tubeCoord.symm (Function.invFunOn cubeTube tubeDomain q)

theorem unfold_fold {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) : unfold (fold p) = p := by
  rw [unfold, fold, invFunOn_cubeTube hp, ContinuousLinearEquiv.symm_apply_apply]

theorem exists_fold_of_mem_tubeNhd {q : ℝ × ℝ × ℝ} (hq : q ∈ tubeNhd) :
    ∃ p ∈ slab, fold p = q := by
  obtain ⟨p, hp, rfl⟩ := hq
  refine ⟨tubeCoord.symm p, ?_, by rw [fold, ContinuousLinearEquiv.apply_symm_apply]⟩
  rwa [slab, mem_preimage, ContinuousLinearEquiv.apply_symm_apply]

theorem fold_mem_tubeNhd {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) : fold p ∈ tubeNhd :=
  mem_image_of_mem _ hp

theorem nonempty_tubeNhd : tubeNhd.Nonempty :=
  ⟨_, fold_mem_tubeNhd (p := (0, 0, 0)) (mem_slab (by simp) (by norm_num [window]))⟩

theorem contDiffAt_unfold {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) : ContDiffAt ℝ ∞ unfold (fold p) :=
  tubeCoord.symm.contDiff.contDiffAt.comp _ (contDiffAt_invFunOn_cubeTube hp)

end FurtherTheory.FRSCorrelator.SphereFields

end
