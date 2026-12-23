/-
Tangent vectors of the cotangent bundle of the sphere and contact vectors.
-/
import Canon.Lemmas.KnotContact.ConeFrame
import Canon.Lemmas.KnotContact.SphereDisc.Forms
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Lines
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ConeTangents
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Fields
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Coordinates

/-!
# Tangent vectors of the cotangent bundle of the sphere

A tangent vector of the symplectisation is given by the motion of the line through its point and by
its components in the directions of the symplectisation and of the Reeb field.  So every motion of a
line is that of exactly one contact vector.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open Complex (I)

noncomputable section

namespace KnotContact

open Compactness

/-- The cotangent bundle of the sphere: the pairs of a vector and a unit vector normal to it. -/
def cotangentSphere : Set Phase :=
  {l | ‖l.2‖ = 1 ∧ ⟪l.2, l.1⟫ = 0}

/-- The tangent spaces of the cotangent bundle of the sphere. -/
def lineTangent (l : Phase) : Submodule ℝ Phase where
  carrier := {v | ⟪l.2, v.2⟫ = 0 ∧ ⟪l.2, v.1⟫ + ⟪l.1, v.2⟫ = 0}
  zero_mem' := by simp
  add_mem' := fun {v w} h h' => by
    refine ⟨by rw [Prod.snd_add, inner_add_right, h.1, h'.1, add_zero], ?_⟩
    rw [Prod.snd_add, Prod.fst_add, inner_add_right, inner_add_right, add_add_add_comm, h.2, h'.2,
      add_zero]
  smul_mem' := fun c v h => by
    refine ⟨by rw [Prod.smul_snd, real_inner_smul_right, h.1, mul_zero], ?_⟩
    rw [Prod.smul_snd, Prod.smul_fst, real_inner_smul_right, real_inner_smul_right, ← mul_add, h.2,
      mul_zero]

variable {x y l v : Phase} {c : ℝ}

theorem orientedLine_mem_cotangentSphere (hx : x.2 ≠ 0) : orientedLine x ∈ cotangentSphere :=
  ⟨norm_orientedLine_snd hx, inner_direction_foot hx⟩

theorem orientedLine_eq_self (hl : l ∈ cotangentSphere) : orientedLine l = l := by
  rw [orientedLine, hl.1, inv_one, one_smul, real_inner_comm, hl.2, zero_smul, sub_zero]

theorem level_reebFlow {y : Phase} (hy : ‖y.2‖ = 1) (τ : ℝ) :
    level (reebFlow τ y) = level y + τ := by
  have h1 (τ : ℝ) : direction (reebFlow τ y) = y.2 := by rw [direction, reebFlow, hy]; simp
  have h2 : direction y = y.2 := by rw [direction, hy]; simp
  rw [level, h1, level, h2, reebFlow, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hy, one_pow, mul_one]

theorem lineMotion_mem_lineTangent (hl : ‖l.2‖ = 1) (hv : v ∈ contactSpace l) :
    lineMotion l v ∈ lineTangent l := by
  refine ⟨hv.2, ?_⟩
  rw [lineMotion_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hl,
    show ⟪l.2, v.1⟫ = 0 from hv.1]
  ring

theorem fderiv_orientedLine_mem (hx : x.2 ≠ 0) (v : Phase) :
    fderiv ℝ orientedLine x v ∈ lineTangent (orientedLine x) := by
  rw [fderiv_orientedLine_apply hx]
  exact lineMotion_mem_lineTangent (norm_orientedLine_snd hx) (footVector_mem hx v)

theorem contDiffOn_fderiv_orientedLine : ContDiffOn ℝ ∞ (fderiv ℝ orientedLine) {x | x.2 ≠ 0} :=
  fun _ hx => ((contDiffAt_orientedLine hx).fderiv_right (by simp)).contDiffWithinAt

theorem lineMotion_lineVector (hv : v ∈ lineTangent l) : lineMotion l (lineVector l v) = v := by
  rw [lineMotion_apply, lineVector_apply]
  refine Prod.ext ?_ rfl
  rw [sub_sub, ← add_smul, hv.2, zero_smul, sub_zero]

/-- The contact vector at a point that moves its line in a given way. -/
def contactLift (x : Phase) : Phase →L[ℝ] Phase :=
  ((ContinuousLinearMap.fst ℝ Space Space).comp (lineVector (orientedLine x)) +
    level x • ContinuousLinearMap.snd ℝ Space Space).prod
      (‖x.2‖ • ContinuousLinearMap.snd ℝ Space Space)

theorem contactLift_apply (x v : Phase) : contactLift x v =
    scaleFibre ‖x.2‖ (reebFlow (level x) (lineVector (orientedLine x) v)) :=
  rfl

theorem contDiffOn_contactLift : ContDiffOn ℝ ∞ contactLift {x | x.2 ≠ 0} := by
  have h1 : ContDiffOn ℝ ∞ orientedLine {x | x.2 ≠ 0} := fun x hx =>
    (contDiffAt_orientedLine hx).contDiffWithinAt
  refine contDiffOn_clm_apply.2 fun v => ?_
  have h2 := (contDiff_lineVector.comp_contDiffOn h1).clm_apply (contDiffOn_const (c := v))
  exact (h2.fst.add (contDiffOn_level.smul contDiffOn_const)).prodMk
    ((contDiffOn_snd.norm ℝ fun x hx => hx).smul contDiffOn_const)

theorem contactLift_scaleFibre (hc : 0 < c) (x v : Phase) :
    contactLift (scaleFibre c x) v = scaleFibre c (contactLift x v) := by
  have h1 : level (scaleFibre c x) = level x := by
    rw [level, direction, direction_scaleFibre hc]
    rfl
  have h2 : ‖(scaleFibre c x).2‖ = c * ‖x.2‖ := by
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg hc.le]
  rw [contactLift_apply, contactLift_apply, orientedLine_scaleFibre hc, h1, h2,
    scaleFibre_scaleFibre]

theorem contactLift_mem (hx : x.2 ≠ 0) (hv : v ∈ lineTangent (orientedLine x)) :
    ⟪direction x, (contactLift x v).1⟫ = 0 ∧ ⟪direction x, (contactLift x v).2⟫ = 0 := by
  have h1 : ⟪direction x, v.2⟫ = 0 := hv.1
  refine ⟨?_, (real_inner_smul_right _ _ _).trans (mul_eq_zero_of_right _ h1)⟩
  show ⟪direction x, v.1 - ⟪direction x, v.1⟫ • direction x + level x • v.2⟫ = 0
  rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h1,
    real_inner_self_eq_norm_sq, norm_direction hx]
  ring

theorem heightForm_contactLift (hx : x.2 ≠ 0) (hv : v ∈ lineTangent (orientedLine x)) :
    heightForm x (contactLift x v) = 0 := by
  obtain ⟨h1, h2⟩ := contactLift_mem hx hv
  rw [heightForm_apply, h1, ← norm_smul_direction hx, real_inner_smul_left, h2]
  simp

theorem fderiv_orientedLine_contactLift (hx : x.2 ≠ 0) (hv : v ∈ lineTangent (orientedLine x)) :
    fderiv ℝ orientedLine x (contactLift x v) = v := by
  obtain ⟨h1, h2⟩ := contactLift_mem hx hv
  have h3 : contactPart x (contactLift x v) =
      reebFlow (level x) (lineVector (orientedLine x) v) := by
    rw [contactPart, real_inner_comm, show ⟪‖x.2‖⁻¹ • x.2, (contactLift x v).1⟫ = 0 from h1,
      real_inner_comm, show ⟪‖x.2‖⁻¹ • x.2, (contactLift x v).2⟫ = 0 from h2, zero_smul, sub_zero,
      sub_zero]
    exact Prod.ext rfl (inv_smul_smul₀ (norm_ne_zero_iff.2 hx) _)
  have h4 (y : Phase) : reebFlow 0 y = y := Prod.ext (by simp [reebFlow]) rfl
  rw [fderiv_orientedLine_apply hx, footVector, h3, reebFlow_reebFlow, neg_add_cancel, h4,
    lineMotion_lineVector hv]

/-- A vector that does not move the line. -/
theorem eq_heightVector (hx : x.2 ≠ 0) (h : fderiv ℝ orientedLine x v = 0) :
    v = heightVector x (heightForm x v) := by
  have h0 := norm_ne_zero_iff.2 hx
  have h1 : footVector x v = 0 := by
    rw [fderiv_orientedLine_apply hx] at h
    rw [← lineVector_lineMotion (norm_orientedLine_snd hx) (footVector_mem hx v), h, map_zero]
  have h2 : (contactPart x v).2 = 0 := congrArg Prod.snd h1
  have h3 : (contactPart x v).1 = 0 := by
    have h4 := congrArg Prod.fst h1
    simpa [footVector, reebFlow, h2] using h4
  rw [contactPart, smul_eq_zero_iff_right (inv_ne_zero h0), sub_eq_zero] at h2
  rw [contactPart, sub_eq_zero] at h3
  refine Prod.ext (h3.trans ?_) (h2.trans ?_)
  · rw [heightVector_apply, heightForm_im, direction, real_inner_comm]
  · rw [heightVector_apply, heightForm_re, smul_smul, real_inner_smul_right, real_inner_comm]
    congr 1
    field_simp

/-- The contact part of a vector. -/
theorem contactLift_fderiv_orientedLine (hx : x.2 ≠ 0) (v : Phase) :
    contactLift x (fderiv ℝ orientedLine x v) = v - heightVector x (heightForm x v) := by
  have h1 := fderiv_orientedLine_mem hx v
  have h2 := eq_heightVector hx (v := v - contactLift x (fderiv ℝ orientedLine x v)) (by
    rw [map_sub, fderiv_orientedLine_contactLift hx h1, sub_self])
  rw [map_sub, heightForm_contactLift hx h1, sub_zero] at h2
  rw [← h2, sub_sub_cancel]

theorem fderiv_orientedLine_heightVector (hx : x.2 ≠ 0) (h : ℂ) :
    fderiv ℝ orientedLine x (heightVector x h) = 0 := by
  have h1 := contactLift_fderiv_orientedLine hx (heightVector x h)
  rw [heightForm_heightVector hx, sub_self] at h1
  rw [← fderiv_orientedLine_contactLift hx (fderiv_orientedLine_mem hx (heightVector x h)), h1,
    map_zero]

theorem fderiv_orientedLine_scaleFibre (hc : 0 < c) (hx : x.2 ≠ 0) (v : Phase) :
    fderiv ℝ orientedLine (scaleFibre c x) (scaleFibre c v) = fderiv ℝ orientedLine x v := by
  have h1 : (fibreScaling c x).2 ≠ 0 := smul_ne_zero hc.ne' hx
  have h2 := ((contDiffAt_orientedLine h1).differentiableAt (by simp)).hasFDerivAt.comp x
    (fibreScaling c).hasFDerivAt
  have h3 : orientedLine ∘ fibreScaling c = orientedLine :=
    funext fun y => orientedLine_scaleFibre hc y
  rw [h3] at h2
  exact (DFunLike.congr_fun h2.fderiv v).symm

theorem heightForm_scaleFibre (hc : 0 < c) (x v : Phase) :
    heightForm (scaleFibre c x) (scaleFibre c v) = heightForm x v := by
  refine Complex.ext ?_ ?_
  · rw [heightForm_re, heightForm_re]
    simp only [scaleFibre, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg hc.le]
    field_simp
  · rw [heightForm_im, heightForm_im, direction, direction_scaleFibre hc]
    rfl

theorem heightVector_scaleFibre (hc : 0 < c) (x : Phase) (h : ℂ) :
    heightVector (scaleFibre c x) h = scaleFibre c (heightVector x h) := by
  rw [heightVector_apply, direction, direction_scaleFibre hc]
  exact Prod.ext rfl (smul_comm _ _ _)

/-! ### The boundary -/

variable {K : SpaceKnot}

/-- The tangent vectors of the conormal cone. -/
theorem mem_range_coneFrame_iff {s : ℝ} (hx : x.2 ≠ 0) (hs : K 0 s = x.1)
    (h : ⟪x.2, deriv (K 0) s⟫ = 0) : v ∈ (coneFrame K x).range ↔ ∃ a : ℝ, v.1 = a • deriv (K 0) s ∧
      ⟪v.2, deriv (K 0) s⟫ + a * ⟪x.2, deriv (deriv (K 0)) s⟫ = 0 := by
  obtain ⟨p, hp⟩ := (ae_forall_ne (K.contDiff 0)).exists
  obtain ⟨V⟩ := nonempty_linkField hp
  have h1 : coneFrame K x = linkFrame K p x := (if_neg fun h => hp s (hs.trans h)).symm
  rw [← V.mem_range_frame_iff hx hs h, ← V.range_linkFrame (.inl ⟨hx, s, hs, h⟩), h1]
  rfl

/-- The motions of the lines in the boundary space with the frame `B x`.  For the frame of a
conormal cone it is the tangent space of the sheet of the projected lift of the knot. -/
def sheetTangent (B : Phase → (Fin 3 → ℝ) →L[ℝ] Phase) (x : Phase) : Submodule ℝ Phase :=
  ((fderiv ℝ orientedLine x).comp (B x)).range

theorem fderiv_orientedLine_mem_sheetTangent {B : Phase → (Fin 3 → ℝ) →L[ℝ] Phase}
    (hv : v ∈ (B x).range) : fderiv ℝ orientedLine x v ∈ sheetTangent B x := by
  obtain ⟨e, rfl⟩ := hv
  exact ⟨e, rfl⟩

theorem contactLift_mem_range (hx : x ∈ conormalCone K) (hv : v ∈ sheetTangent (coneFrame K) x) :
    contactLift x v ∈ (coneFrame K x).range := by
  obtain ⟨e, rfl⟩ := hv
  obtain ⟨h0, s, hs, h⟩ := hx
  have h1 : coneFrame K x e ∈ (coneFrame K x).range := ⟨e, rfl⟩
  obtain ⟨a, ha, -⟩ := (mem_range_coneFrame_iff h0 hs h).1 h1
  have h2 : (heightForm x (coneFrame K x e)).im = 0 := by
    rw [heightForm_im, ha, real_inner_smul_right, direction, real_inner_smul_left, h, mul_zero,
      mul_zero]
  show contactLift x (fderiv ℝ orientedLine x (coneFrame K x e)) ∈ _
  rw [contactLift_fderiv_orientedLine h0]
  refine Submodule.sub_mem _ h1 ((mem_range_coneFrame_iff h0 hs h).2 ⟨0, ?_, ?_⟩)
  · rw [heightVector_apply, h2, zero_smul, zero_smul]
  · rw [heightVector_apply, real_inner_smul_left, h, mul_zero, zero_mul, add_zero]

theorem sheetTangent_scaleFibre (hc : 0 < c) (hx : x ∈ conormalCone K) :
    sheetTangent (coneFrame K) (scaleFibre c x) = sheetTangent (coneFrame K) x := by
  obtain ⟨h0, s, hs, h⟩ := hx
  have h0' : (scaleFibre c x).2 ≠ 0 := smul_ne_zero hc.ne' h0
  have h' : ⟪(scaleFibre c x).2, deriv (K 0) s⟫ = 0 := by
    rw [scaleFibre, real_inner_smul_left, h, mul_zero]
  have key (v : Phase) : scaleFibre c v ∈ (coneFrame K (scaleFibre c x)).range ↔
      v ∈ (coneFrame K x).range := by
    rw [mem_range_coneFrame_iff h0' hs h', mem_range_coneFrame_iff h0 hs h]
    refine exists_congr fun a => and_congr_right fun _ => ?_
    simp only [scaleFibre, real_inner_smul_left]
    rw [← mul_left_comm, ← mul_add, mul_eq_zero_iff_left hc.ne']
  refine le_antisymm ?_ ?_
  · rintro _ ⟨e, rfl⟩
    have h1 : scaleFibre c (scaleFibre c⁻¹ (coneFrame K (scaleFibre c x) e)) =
        coneFrame K (scaleFibre c x) e := by
      rw [scaleFibre_scaleFibre, mul_inv_cancel₀ hc.ne']
      exact Prod.ext rfl (one_smul ℝ _)
    show fderiv ℝ orientedLine (scaleFibre c x) (coneFrame K (scaleFibre c x) e) ∈ _
    rw [← h1, fderiv_orientedLine_scaleFibre hc h0]
    exact fderiv_orientedLine_mem_sheetTangent ((key _).1 (by
      rw [h1]
      exact ⟨e, rfl⟩))
  · rintro _ ⟨e, rfl⟩
    show fderiv ℝ orientedLine x (coneFrame K x e) ∈ _
    rw [← fderiv_orientedLine_scaleFibre hc h0]
    exact fderiv_orientedLine_mem_sheetTangent ((key _).2 ⟨e, rfl⟩)

end KnotContact

end
