/-
The structures that are lifted from the cotangent bundle of the sphere.
-/
import Canon.Lemmas.KnotContact.SphereDisc.Basic
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LineRate

/-!
# Lifted structures

An almost complex structure of the cotangent bundle of the sphere that is compatible with the
symplectic form lifts to a cylindrical structure of the symplectisation.  Every cylindrical one that
is invariant under the Reeb flow on the contact planes is such a lift.

## Main definitions

* `KnotContact.IsSphereStructure j`: the almost complex structures of the cotangent bundle of the
  sphere that are compatible with the symplectic form.
* `KnotContact.lineLift j`: the lift.

## Main results

* `KnotContact.IsCylindrical.isLifted_and_isStandardFar_iff`: the lifted structures.
* `KnotContact.exists_isSphereStructure`: there are such structures.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open Complex (I)

noncomputable section

namespace KnotContact

open Compactness

/-- An almost complex structure of the cotangent bundle of the sphere that is compatible with the
symplectic form.  It is given on a neighbourhood, but only its values on the tangent spaces of the
cotangent bundle matter. -/
structure IsSphereStructure (j : Phase → Phase →L[ℝ] Phase) : Prop where
  /-- It is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ j {l | l.2 ≠ 0}
  /-- It acts on the tangent spaces. -/
  apply_mem : ∀ l ∈ cotangentSphere, ∀ v ∈ lineTangent l, j l v ∈ lineTangent l
  /-- Its square is minus the identity. -/
  apply_apply : ∀ l ∈ cotangentSphere, ∀ v ∈ lineTangent l, j l (j l v) = -v
  /-- It tames the symplectic form. -/
  pairing_pos : ∀ l ∈ cotangentSphere, ∀ v ∈ lineTangent l, v ≠ 0 → 0 < liouvillePairing v (j l v)
  /-- It keeps the symplectic form. -/
  pairing_map : ∀ l ∈ cotangentSphere, ∀ v ∈ lineTangent l, ∀ w ∈ lineTangent l,
    liouvillePairing (j l v) (j l w) = liouvillePairing v w

/-- The lift of an almost complex structure of the cotangent bundle of the sphere to the
symplectisation. -/
def lineLift (j : Phase → Phase →L[ℝ] Phase) (x : Phase) : Phase →L[ℝ] Phase :=
  (heightVector x).comp ((ContinuousLinearMap.mul ℝ ℂ I).comp (heightForm x)) +
    (contactLift x).comp ((j (orientedLine x)).comp (fderiv ℝ orientedLine x))

variable {j J : Phase → Phase →L[ℝ] Phase} {x v w : Phase}

theorem lineLift_apply (j : Phase → Phase →L[ℝ] Phase) (x v : Phase) : lineLift j x v =
    heightVector x (I * heightForm x v) +
      contactLift x (j (orientedLine x) (fderiv ℝ orientedLine x v)) :=
  rfl

/-- A lifted structure is the lift of that of the lines. -/
theorem IsCylindrical.lineLift_sphereStructure (hJ : IsCylindrical J) (hl : IsLifted J)
    (hx : x.2 ≠ 0) : lineLift (sphereStructure J) x = J x := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := hJ.fderiv_orientedLine_map hl hx v
  rw [lineLift_apply, ← hJ.heightForm_map hx]
  refine (congrArg (_ + contactLift x ·) h1.symm).trans ?_
  rw [contactLift_fderiv_orientedLine hx, add_sub_cancel]

theorem mem_contactSpace_iff_heightForm (hx : x.2 ≠ 0) :
    v ∈ contactSpace x ↔ heightForm x v = 0 := by
  have h0 := norm_ne_zero_iff.2 hx
  rw [Complex.ext_iff, heightForm_re, heightForm_im, direction, real_inner_smul_left,
    Complex.zero_re, Complex.zero_im, mul_eq_zero_iff_left (inv_ne_zero (pow_ne_zero 2 h0)),
    mul_eq_zero_iff_left (inv_ne_zero h0), and_comm]
  rfl

theorem contactLift_fderiv_of_mem (hx : x.2 ≠ 0) (hv : v ∈ contactSpace x) :
    contactLift x (fderiv ℝ orientedLine x v) = v := by
  rw [contactLift_fderiv_orientedLine hx, (mem_contactSpace_iff_heightForm hx).1 hv, map_zero,
    sub_zero]

theorem lineLift_of_mem (j : Phase → Phase →L[ℝ] Phase) (hx : x.2 ≠ 0) (hv : v ∈ contactSpace x) :
    lineLift j x v = contactLift x (j (orientedLine x) (fderiv ℝ orientedLine x v)) := by
  rw [lineLift_apply, (mem_contactSpace_iff_heightForm hx).1 hv, mul_zero, map_zero, zero_add]

theorem contactLift_reebFlow (hn : ‖x.2‖ = 1) (τ : ℝ) (w : Phase) :
    contactLift (reebFlow τ x) w = reebFlow τ (contactLift x w) := by
  have h1 : (reebFlow τ x).2 = x.2 := rfl
  rw [contactLift_apply, contactLift_apply, level_reebFlow hn, orientedLine_reebFlow hn, h1, hn]
  simp [scaleFibre, reebFlow, add_smul, add_assoc]

/-- The lift is invariant under the Reeb flow on the contact planes. -/
theorem isLifted_lineLift (j : Phase → Phase →L[ℝ] Phase) : IsLifted (lineLift j) := by
  intro τ x hn v hv
  have hx : x.2 ≠ 0 := norm_ne_zero_iff.1 (hn ▸ one_ne_zero)
  have hv' : reebFlow τ v ∈ contactSpace (reebFlow τ x) := reebFlow_mem_contactSpace hv τ _
  have h1 : fderiv ℝ orientedLine (reebFlow τ x) (reebFlow τ v) = fderiv ℝ orientedLine x v := by
    have h2 := fderiv_orientedLine_mem hx v
    rw [← orientedLine_reebFlow hn τ] at h2
    have h3 := fderiv_orientedLine_contactLift (x := reebFlow τ x) hx h2
    rwa [contactLift_reebFlow hn, contactLift_fderiv_of_mem hx hv] at h3
  rw [lineLift_of_mem j (x := reebFlow τ x) hx hv', lineLift_of_mem j hx hv, h1,
    orientedLine_reebFlow hn, contactLift_reebFlow hn]

theorem liouvillePairing_contactLift (hv : v ∈ lineTangent (orientedLine x))
    (hw : w ∈ lineTangent (orientedLine x)) :
    liouvillePairing (contactLift x v) (contactLift x w) = ‖x.2‖ * liouvillePairing v w := by
  have h1 : ⟪v.2, (orientedLine x).2⟫ = 0 := (real_inner_comm _ _).trans hv.1
  have h2 : ⟪w.2, (orientedLine x).2⟫ = 0 := (real_inner_comm _ _).trans hw.1
  simp [liouvillePairing, contactLift_apply, scaleFibre, reebFlow, lineVector_apply,
    inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h1, h2,
    real_inner_comm v.2]
  ring

namespace IsSphereStructure

variable (hj : IsSphereStructure j)

include hj

theorem heightForm_lineLift (hx : x.2 ≠ 0) (v : Phase) :
    heightForm x (lineLift j x v) = I * heightForm x v := by
  rw [lineLift_apply, map_add, heightForm_heightVector hx, heightForm_contactLift hx (hj.apply_mem _
    (orientedLine_mem_cotangentSphere hx) _ (fderiv_orientedLine_mem hx v)), add_zero]

theorem fderiv_orientedLine_lineLift (hx : x.2 ≠ 0) (v : Phase) :
    fderiv ℝ orientedLine x (lineLift j x v) = j (orientedLine x) (fderiv ℝ orientedLine x v) := by
  rw [lineLift_apply, map_add, fderiv_orientedLine_heightVector hx,
    fderiv_orientedLine_contactLift hx (hj.apply_mem _ (orientedLine_mem_cotangentSphere hx) _
      (fderiv_orientedLine_mem hx v)), zero_add]

/-- The lift is cylindrical. -/
theorem isCylindrical_lineLift : IsCylindrical (lineLift j) where
  contDiffOn := (contDiffOn_heightVector.clm_comp (contDiffOn_const.clm_comp
    contDiffOn_heightForm)).add (contDiffOn_contactLift.clm_comp ((hj.contDiffOn.comp
      (fun x hx => (contDiffAt_orientedLine hx).contDiffWithinAt) fun x hx =>
        norm_ne_zero_iff.1 (by simp [norm_orientedLine_snd hx])).clm_comp
          contDiffOn_fderiv_orientedLine))
  apply_apply x hx v := by
    rw [lineLift_apply, hj.heightForm_lineLift hx, hj.fderiv_orientedLine_lineLift hx,
      hj.apply_apply _ (orientedLine_mem_cotangentSphere hx) _ (fderiv_orientedLine_mem hx v),
      map_neg, contactLift_fderiv_orientedLine hx, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
      map_neg]
    abel
  apply_radial x hx := by
    have h1 : ((0 : Space), x.2) = heightVector x 1 := by simp [heightVector_apply]
    rw [h1, lineLift_apply, heightForm_heightVector hx, fderiv_orientedLine_heightVector hx]
    simp [heightVector_apply, direction]
  mapsTo_contact x hx v hv := by
    rw [mem_contactSpace_iff_heightForm hx] at hv ⊢
    rw [hj.heightForm_lineLift hx, hv, mul_zero]
  pairing_pos x hx v hv h0 := by
    have hl := orientedLine_mem_cotangentSphere hx
    have h1 := fderiv_orientedLine_mem hx v
    have h2 := contactLift_fderiv_of_mem hx hv
    have h3 := liouvillePairing_contactLift h1 (hj.apply_mem _ hl _ h1)
    rw [← lineLift_of_mem j hx hv, h2] at h3
    rw [h3]
    exact mul_pos (norm_pos_iff.2 hx) (hj.pairing_pos _ hl _ h1 fun h => h0 (by
      rw [← h2, h, map_zero]))
  pairing_map x hx v hv w hw := by
    have hl := orientedLine_mem_cotangentSphere hx
    have h1 := fderiv_orientedLine_mem hx
    rw [lineLift_of_mem j hx hv, lineLift_of_mem j hx hw, liouvillePairing_contactLift
      (hj.apply_mem _ hl _ (h1 v)) (hj.apply_mem _ hl _ (h1 w)),
      hj.pairing_map _ hl _ (h1 v) _ (h1 w), ← liouvillePairing_contactLift (h1 v) (h1 w),
      contactLift_fderiv_of_mem hx hv, contactLift_fderiv_of_mem hx hw]
  apply_scale x c hx hc v := by
    show lineLift j (scaleFibre c x) (scaleFibre c v) = scaleFibre c (lineLift j x v)
    rw [lineLift_apply, lineLift_apply, heightForm_scaleFibre hc, heightVector_scaleFibre hc,
      orientedLine_scaleFibre hc, fderiv_orientedLine_scaleFibre hc hx, contactLift_scaleFibre hc]
    exact Prod.ext rfl (smul_add _ _ _).symm

/-- The structure of which it is the lift. -/
theorem sphereStructure_lineLift {l : Phase} (hl : l ∈ cotangentSphere) (hv : v ∈ lineTangent l) :
    sphereStructure (lineLift j) l v = j l v := by
  have hx : l.2 ≠ 0 := norm_ne_zero_iff.1 (hl.1 ▸ one_ne_zero)
  have h0 := orientedLine_eq_self hl
  have h1 := fderiv_orientedLine_contactLift hx (h0.symm ▸ hv)
  have h2 := hj.isCylindrical_lineLift.fderiv_orientedLine_map (isLifted_lineLift j) hx
    (contactLift l v)
  rw [hj.fderiv_orientedLine_lineLift hx, h1, h0] at h2
  exact h2.symm

end IsSphereStructure

/-! ### The lifted structures -/

theorem lineVector_mem (hv : v ∈ lineTangent x) (hx : ‖x.2‖ = 1) :
    lineVector x v ∈ contactSpace x := by
  refine ⟨?_, hv.1⟩
  show ⟪x.2, v.1 - ⟪x.2, v.1⟫ • x.2⟫ = 0
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow, mul_one,
    sub_self]

/-- The structure from which a cylindrical one is lifted is compatible with the symplectic form. -/
theorem IsCylindrical.isSphereStructure (hJ : IsCylindrical J) :
    IsSphereStructure (sphereStructure J) where
  contDiffOn := contDiffOn_sphereStructure hJ
  apply_mem l hl v hv := lineMotion_mem_lineTangent hl.1 (hJ.mapsTo_contact l
    (norm_ne_zero_iff.1 (hl.1 ▸ one_ne_zero)) _ (lineVector_mem hv hl.1))
  apply_apply l hl v hv := by
    have hx : l.2 ≠ 0 := norm_ne_zero_iff.1 (hl.1 ▸ one_ne_zero)
    have h1 := hJ.mapsTo_contact l hx _ (lineVector_mem hv hl.1)
    show lineMotion l (J l (lineVector l (lineMotion l (J l (lineVector l v))))) = -v
    rw [lineVector_lineMotion hl.1 h1, hJ.apply_apply l hx, map_neg, lineMotion_lineVector hv]
  pairing_pos l hl v hv h0 := by
    have hx : l.2 ≠ 0 := norm_ne_zero_iff.1 (hl.1 ▸ one_ne_zero)
    have h1 := lineVector_mem hv hl.1
    have h2 := liouvillePairing_lineMotion h1 (hJ.mapsTo_contact l hx _ h1)
    rw [lineMotion_lineVector hv] at h2
    exact h2 ▸ hJ.pairing_pos l hx _ h1 fun h => h0 (by
      rw [← lineMotion_lineVector hv, h, map_zero])
  pairing_map l hl v hv w hw := by
    have hx : l.2 ≠ 0 := norm_ne_zero_iff.1 (hl.1 ▸ one_ne_zero)
    have h1 := lineVector_mem hv hl.1
    have h2 := lineVector_mem hw hl.1
    refine (liouvillePairing_lineMotion (hJ.mapsTo_contact l hx _ h1)
      (hJ.mapsTo_contact l hx _ h2)).trans ((hJ.pairing_map l hx _ h1 _ h2).trans ?_)
    rw [← liouvillePairing_lineMotion h1 h2, lineMotion_lineVector hv, lineMotion_lineVector hw]

/-! ### The structure far away -/

/-- Far away the structure is that of the round sphere: it exchanges the vectors that are horizontal
and vertical for the Levi-Civita connection. -/
def IsRoundFar (j : Phase → Phase →L[ℝ] Phase) : Prop :=
  ∃ R : ℝ, ∀ l ∈ cotangentSphere, R ≤ ‖l.1‖ → ∀ v ∈ lineTangent l,
    j l v = (v.2 + ⟪l.1, v.1⟫ • l.2, ⟪l.2, v.1⟫ • l.2 - v.1)

/-- The lift is then standard. -/
theorem IsRoundFar.isStandardFar (hj : IsRoundFar j) :
    IsStandardFar (lineLift j) {x | ⟪x.1, x.2⟫ = 0} := by
  obtain ⟨R, hR⟩ := hj
  refine ⟨R, fun x h0 hx hxR v => ?_⟩
  have hn := norm_ne_zero_iff.2 hx
  have h1 : ⟪x.1, direction x⟫ = 0 := by
    rw [direction, real_inner_smul_right, show ⟪x.1, x.2⟫ = 0 from h0, mul_zero]
  have h2 : level x = 0 := h1
  have h3 : orientedLine x = (x.1, direction x) := by
    rw [orientedLine_eq, foot, h2, zero_smul, sub_zero]
  have h4 : reebFlow (-0) (contactPart x v) = contactPart x v := Prod.ext (by simp [reebFlow]) rfl
  have h5 : ⟪direction x, direction x⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_direction hx, one_pow]
  have h6 : ⟪direction x, (contactPart x v).1⟫ = 0 := (contactPart_mem hx v).1
  have h7 : ⟪direction x, (contactPart x v).2⟫ = 0 := (contactPart_mem hx v).2
  have h8 : lineVector (orientedLine x) (j (orientedLine x) (fderiv ℝ orientedLine x v)) =
      ((contactPart x v).2, -(contactPart x v).1) := by
    rw [hR _ (orientedLine_mem_cotangentSphere hx) (by rwa [h3]) _ (fderiv_orientedLine_mem hx v),
      fderiv_orientedLine_apply hx, footVector, h2, h4, h3]
    simp only [lineVector_apply, lineMotion_apply, inner_sub_right, inner_add_right,
      real_inner_smul_right, h1, h5, h6, h7, Prod.mk.injEq]
    constructor <;> module
  have h9 : contactPart x v = (v.1 - ⟪direction x, v.1⟫ • direction x,
      ‖x.2‖⁻¹ • (v.2 - ⟪direction x, v.2⟫ • direction x)) := by
    rw [real_inner_comm, real_inner_comm v.2]
    rfl
  rw [lineLift_apply, contactLift_apply, h2, h8, h9, heightVector_apply, Complex.I_mul_im,
    Complex.I_mul_re, heightForm_re, heightForm_im, ← norm_smul_direction hx, real_inner_smul_left,
    norm_smul, norm_norm, norm_direction hx, mul_one]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, scaleFibre, reebFlow, zero_smul, add_zero]
    match_scalars <;> field_simp
    ring
  · simp only [Prod.snd_add, scaleFibre, reebFlow]
    module

/-- A structure that is standard far away on the cotangent bundle of the sphere is lifted from such
a structure. -/
theorem IsStandardFar.isRoundFar (h : IsStandardFar J {x | ⟪x.1, x.2⟫ = 0}) :
    IsRoundFar (sphereStructure J) := by
  obtain ⟨R, hR⟩ := h
  refine ⟨R, fun l hl hlR v _ => ?_⟩
  have h1 : ⟪l.1, l.2⟫ = 0 := (real_inner_comm _ _).trans hl.2
  show lineMotion l (J l (lineVector l v)) = _
  rw [hR l h1 (norm_ne_zero_iff.1 (hl.1 ▸ one_ne_zero)) hlR, hl.1, inv_one, one_smul, one_smul,
    lineVector_apply, lineMotion_apply, inner_neg_right, inner_sub_right, real_inner_smul_right, h1,
    mul_zero, sub_zero, neg_smul, sub_neg_eq_add, neg_sub]

/-- **The lifted structures** that are standard far away on the cotangent bundle of the sphere are
the lifts of the almost complex structures there that are compatible with the symplectic form, and
far away that of the round sphere. -/
theorem IsCylindrical.isLifted_and_isStandardFar_iff (hJ : IsCylindrical J) :
    IsLifted J ∧ IsStandardFar J {x | ⟪x.1, x.2⟫ = 0} ↔ ∃ j, IsSphereStructure j ∧ IsRoundFar j ∧
      ∀ x : Phase, x.2 ≠ 0 → J x = lineLift j x := by
  refine ⟨fun h => ⟨_, hJ.isSphereStructure, h.2.isRoundFar, fun x hx =>
    (hJ.lineLift_sphereStructure h.1 hx).symm⟩, ?_⟩
  rintro ⟨j, -, hr, h⟩
  refine ⟨fun τ x hn v hv => ?_, ?_⟩
  · have hx : x.2 ≠ 0 := norm_ne_zero_iff.1 (hn ▸ one_ne_zero)
    rw [h x hx, h (reebFlow τ x) hx]
    exact isLifted_lineLift j τ x hn v hv
  · obtain ⟨R, hR⟩ := hr.isStandardFar
    exact ⟨R, fun x h0 hx hxR v => h x hx ▸ hR x h0 hx hxR v⟩

/-- There are such structures. -/
theorem exists_isSphereStructure : ∃ j, IsSphereStructure j ∧ IsRoundFar j :=
  ⟨_, (isCylindrical_quadricStructure (κ := 0) contDiff_const fun _ =>
    ⟨le_rfl, zero_le_one⟩).isSphereStructure, IsStandardFar.isRoundFar ⟨0, fun _ _ hx _ v =>
      quadricStructure_apply_of_eq_zero hx rfl v⟩⟩

end KnotContact

end
