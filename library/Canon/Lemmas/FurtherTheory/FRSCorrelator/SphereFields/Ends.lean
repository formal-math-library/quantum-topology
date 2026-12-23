/-
The ends of the folded slab at the marked points of the round sphere.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.Lemmas.CGP.CylinderGraph
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereFields.Chart

/-!
# The ends of the folded slab

Near the top face of the cube the folded slab is a product with the collars of the shell, and over
the poles of the plane lie the marked points of the double.

## Main results

* `FurtherTheory.FRSCorrelator.SphereFields.isProductEnd_shellChart`: the drawing is a product
  near the ends.
-/

open CategoryTheory Set Filter RibbonGraphB BordismB CGP.UnitBall DGGPR
open DefectTQFT DefectTQFT.FRS DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open DefectTQFT.FRS.SphereSketch hiding level
open CGP (planeEuclid cylinderPoint)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace FurtherTheory.FRSCorrelator.SphereFields

variable {C : Type u}

/-- The point of the double over a point of the sphere, above or below. -/
def doublePt : Bool → S2 → S2 ⊕ S2
  | true => Sum.inl
  | false => Sum.inr ∘ flip.symm

/-- The marked point of the double above or below a pole. -/
def doubleMark (l r : Bool → C) (b : Bool) : Bool → MarkedPoint C
    ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2))
  | true => MarkedPoint.inl (poleMark false l b)
  | false => MarkedPoint.inr (poleMark false r b)

theorem mem_marks_iff (l r : Bool → C) (p : MarkedPoint C (doubleSurface l r).surface) :
    p ∈ (doubleSurface l r).marks ↔ ∃ b above, doubleMark l r b above = p := by
  constructor
  · rintro (⟨_, ⟨b, rfl⟩, rfl⟩ | ⟨_, ⟨b, rfl⟩, rfl⟩)
    · exact ⟨b, true, rfl⟩
    · exact ⟨b, false, rfl⟩
  · rintro ⟨b, above, rfl⟩
    cases above
    · exact Or.inr ⟨_, ⟨b, rfl⟩, rfl⟩
    · exact Or.inl ⟨_, ⟨b, rfl⟩, rfl⟩

/-- The collar of the shell, read in the cylinder. -/
theorem outCollar_shell (above : Bool) {u : ℝ} (hu : 0 ≤ u) (y : S2) :
    shell.outCollar (Manifold.halfLineMk u, doublePt above y) =
      cylinderPoint (ClosedOrientedManifold.sphere 2)
        ((1 + outward above * (1 - 2 * collarProfile u)) / 2) y := by
  cases above
  · refine (CGP.cylinder_inCollar_eq (ClosedOrientedManifold.sphere 2) hu
      (flip (flip.symm y))).trans ?_
    congr 1
    · simp [outward]
    · exact flip.apply_symm_apply y
  · refine (CGP.cylinder_outCollar_eq (ClosedOrientedManifold.sphere 2) hu y).trans ?_
    congr 1
    simp [outward]
    ring

/-- The point of the double over a point lies over that point. -/
theorem incl_doublePt (above : Bool) (y : S2) :
    RoundSheets.incl (doublePt above y) = (toSheet y, outward above) := by
  cases above
  · exact Prod.ext (congrArg toSheet (flip.apply_symm_apply y)) rfl
  · rfl

theorem injective_mfderiv_fst_incl (s : S2 ⊕ S2) :
    Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (RoundSheets.incl y).1) s) := by
  rcases s with p | p
  · rw [← Manifold.mfderiv_comp_inl]
    exact ((toSheet.isLocalDiffeomorph p).bijective_mfderiv (by simp)).1
  · rw [← Manifold.mfderiv_comp_inr]
    exact (((flip.trans toSheet).isLocalDiffeomorph p).bijective_mfderiv (by simp)).1

theorem contMDiff_doublePt (above : Bool) : ContMDiff (𝓡 2) (𝓡 2) ∞ (doublePt above) := by
  cases above
  · exact ContMDiff.inr.comp flip.symm.contMDiff
  · exact ContMDiff.inl

/-- The double over the top face of the cube. -/
def endMap (above : Bool) (q : ℝ × ℝ) : S2 ⊕ S2 :=
  doublePt above (toSheet.symm (worldPt (facePlane above q)))

theorem contMDiff_endMap (above : Bool) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (endMap above) :=
  (contMDiff_doublePt above).comp (toSheet.symm.contMDiff.comp
    (contMDiff_worldPt.comp (contDiff_facePlane above).contMDiff))

theorem fst_incl_endMap (above : Bool) (q : ℝ × ℝ) :
    (RoundSheets.incl (endMap above q)).1 = worldPt (facePlane above q) :=
  (congrArg Prod.fst (incl_doublePt above _)).trans (toSheet.apply_symm_apply _)

/-- The end over a pole is the marked point. -/
theorem endMap_pole (l r : Bool → C) (b above : Bool) :
    endMap above (facePt above (0, poleLevel b)) = (doubleMark l r b above).pt := by
  rw [endMap, facePlane_facePt, worldPt_pole, toSheet.symm_apply_apply]
  cases above
  · exact congrArg Sum.inr (flip.symm_apply_eq.2 (flip_polePt b).symm)
  · rfl

/-- The framing of the mark, read in the sheet. -/
theorem mfderiv_doubleMark (l r : Bool → C) (b above : Bool) :
    mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (RoundSheets.incl y).1) (doubleMark l r b above).pt
      (doubleMark l r b above).vec =
      (sheetVec b (0, side above, 0) : EuclideanSpace ℝ (Fin 2)) := by
  cases above
  · exact mfderiv_polarCap_inr b
  · exact mfderiv_polarCap_inl b

theorem mfderiv_endMap (l r : Bool → C) (b above : Bool) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (endMap above) (facePt above (0, poleLevel b))
      (faceDir above (markDir above)) : EuclideanSpace ℝ (Fin 2)) =
      (doubleMark l r b above).vec := by
  have key : ∀ s, s = (doubleMark l r b above).pt → ∀ v : TangentSpace (𝓡 2) s,
      (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (RoundSheets.incl y).1) s v : EuclideanSpace ℝ (Fin 2)) =
        (sheetVec b (0, side above, 0) : EuclideanSpace ℝ (Fin 2)) →
      (v : EuclideanSpace ℝ (Fin 2)) = (doubleMark l r b above).vec := by
    rintro _ rfl v h
    exact injective_mfderiv_fst_incl _ (h.trans (mfderiv_doubleMark l r b above).symm)
  have hplane : ∀ q, q = ((0 : ℝ), poleLevel b) →
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt q (markDir above) : EuclideanSpace ℝ (Fin 2)) =
        (sheetVec b (0, side above, 0) : EuclideanSpace ℝ (Fin 2)) := by
    rintro _ rfl
    exact mfderiv_worldPt_markDir b above
  have hfst : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun y => (RoundSheets.incl y).1)
      (endMap above (facePt above (0, poleLevel b))) :=
    (contMDiff_fst.comp contMDiff_incl).mdifferentiableAt (by simp)
  refine key _ (endMap_pole l r b above) _ ((mfderiv_comp_apply _ hfst
    ((contMDiff_endMap above).mdifferentiableAt (by simp)) _).symm.trans ?_)
  rw [show (fun y => (RoundSheets.incl y).1) ∘ endMap above = worldPt ∘ facePlane above from
    funext (fst_incl_endMap above)]
  refine (mfderiv_comp_apply _ (contMDiff_worldPt.mdifferentiableAt (by simp))
    ((contDiff_facePlane above).contMDiff.mdifferentiableAt (by simp)) _).trans ?_
  rw [mfderiv_eq_fderiv]
  exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt _)
    (fderiv_facePlane above _ _)).trans (hplane _ (facePlane_facePt above _))

theorem collarProfile_mem {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < collarProfile u ∧ collarProfile u ≤ 1 / 4 := by
  unfold collarProfile
  refine ⟨div_pos hu.1 (by linarith [hu.1]), ?_⟩
  rw [div_le_iff₀ (by linarith [hu.1])]
  linarith [hu.2]

/-- **Near the marked points the drawing is a product** with the collars of the shell. -/
theorem isProductEnd_shellChart (l r : Bool → C) (b above : Bool) :
    IsProductEnd shell.outCollar tubeNhd shellChart true
      (facePt above (0, poleLevel b), faceDir above (markDir above), if above then l b else r b,
        false) (doubleMark l r b above) := by
  refine ⟨by cases above <;> rfl, by cases above <;> rfl, endMap above,
    fun u => 1 / 2 + (1 - 2 * collarProfile u) ^ 2 / 2, facePlane above ⁻¹' window, 1 / 2,
    (isOpen_Ioo.prod isOpen_Ioo).preimage (contDiff_facePlane above).continuous, ?_, by norm_num,
    ?_, ?_, ?_, endMap_pole l r b above, mfderiv_endMap l r b above, ?_⟩
  · rw [mem_preimage, facePlane_facePt]
    cases b <;> norm_num [window, poleLevel]
  · have hc : ContinuousOn collarProfile (Ioo 0 (1 / 2)) :=
      CGP.collarHeight_bottom.1.mono (Ioo_subset_Ioo le_rfl (by norm_num))
    fun_prop
  · intro u hu
    obtain ⟨h1, h2⟩ := collarProfile_mem hu
    constructor <;> nlinarith
  · have h0 : Tendsto collarProfile (𝓝[>] 0) (𝓝 0) := by
      simpa [level] using CGP.collarHeight_bottom.2.2
    have h := ((((h0.const_mul 2).const_sub 1).pow 2).div_const 2).const_add (1 / 2)
    convert h using 2
    norm_num [level]
  · intro q hq u hu
    obtain ⟨h1, h2⟩ := collarProfile_mem hu
    set t : ℝ := outward above * (1 - 2 * collarProfile u) with ht
    have ho := outward_mul_self above
    have hsq : t ^ 2 = (1 - 2 * collarProfile u) ^ 2 := by
      rw [ht, mul_pow, pow_two (outward above), ho, one_mul]
    have hslab : ((t, facePlane above q) : ℝ × ℝ × ℝ) ∈ slab := by
      refine mem_slab (sq_lt_one_iff_abs_lt_one _ |>.1 ?_) hq
      rw [hsq]
      nlinarith
    have hfold : fold (t, facePlane above q) =
        (q.1, q.2, 1 / 2 + (1 - 2 * collarProfile u) ^ 2 / 2) := by
      rw [fold_near_face (above := above), facePt_facePlane, hsq]
      rw [ht, ← mul_assoc, ho, one_mul]
      linarith
    rw [← hfold, shellChart_fold hslab]
    exact ⟨fold_mem_tubeNhd hslab, (outCollar_shell above hu.1.le _).symm⟩

end FurtherTheory.FRSCorrelator.SphereFields

end
