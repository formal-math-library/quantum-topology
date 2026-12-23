import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLinePoints
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Rational points and global functions of the projective line

Over a field the sections of the projective line are the scalars and one point at infinity, its
global functions are the constants, and so it is not affine.

## Main results

* `AlgebraicGeometry.projectiveLine.sectionsEquivOption`
* `AlgebraicGeometry.projectiveLine.bijective_appTop`
* `AlgebraicGeometry.projectiveLine.not_isAffine`
-/

open CategoryTheory HomogeneousLocalization MvPolynomial

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace AlgebraicGeometry.projectiveLine

variable (k : Type u) [Field k]

/-- The point of a chart with coordinate `c`. -/
def chartPoint (i : Fin 2) (c : k) : Spec (CommRingCat.of k) ⟶ (projectiveLine k).left :=
  Spec.map (CommRingCat.ofHom (eval fun _ : Fin 1 => c)) ≫ chart k i

/-- A chart point is a section of the structure map. -/
@[reassoc]
theorem chartPoint_hom (i : Fin 2) (c : k) :
    chartPoint k i c ≫ (projectiveLine k).hom = 𝟙 _ := by
  rw [chartPoint, Category.assoc, chart_hom, ← Spec.map_comp]
  refine (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => ?_))).trans (Spec.map_id _)
  simp

/-- The chart point with coordinate `c` lies in the other chart exactly when `c ≠ 0`. -/
theorem chartPoint_mem_opensRange_succ (i : Fin 2) (c : k) :
    chartPoint k i c default ∈ (chart k (i + 1)).opensRange ↔ c ≠ 0 := by
  have hpre : ∀ v, chart k i v ∈ Proj.basicOpen (grading 1 k) (X (i + 1)) ↔
      X 0 ∉ v.asIdeal := fun v => by
    change (Spec.map (chartEquiv k i).symm.toCommRingCatIso.hom ≫
      Proj.awayι (grading 1 k) (X i) (coordinate_mem 1 k i) one_pos) v ∈
        Proj.basicOpen (grading 1 k) (X (i + 1)) ↔ _
    rw [Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage,
      Proj.awayι_preimage_basicOpen (grading 1 k) (coordinate_mem 1 k i) one_pos
        (coordinate_mem 1 k (i + 1)) one_pos]
    change (chartEquiv k i).symm (coordinateFraction 1 k i (i + 1)) ∉ v.asIdeal ↔ _
    have e : chartEquiv k i (X 0) = coordinateFraction 1 k i (i + 1) := eval₂Hom_X' _ _ _
    rw [← e, RingEquiv.symm_apply_apply]
  rw [opensRange_chart, chartPoint, Scheme.Hom.comp_apply]
  refine (hpre _).trans ?_
  rw [asIdeal_map_default, RingHom.mem_ker, eval_X]

/-- Points of one chart with the same image have the same coordinate. -/
theorem chartPoint_injective (i : Fin 2) : Function.Injective (chartPoint k i) := fun c d h => by
  have h' := (cancel_mono (chart k i)).1 h
  simpa using congr($(Spec.map_injective h').hom (X 0))

/-- The sections of the projective line are the scalars and one point at infinity. -/
def sectionsEquivOption :
    Option k ≃ (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ projectiveLine k) :=
  Equiv.ofBijective (fun o => Over.homMk (o.elim (chartPoint k 1 0) (chartPoint k 0))
    (by cases o <;> exact chartPoint_hom k _ _)) <| by
    have hne : ∀ c, chartPoint k 1 0 ≠ chartPoint k 0 c := fun c h => by
      have h0 : chartPoint k 1 0 default ∈ (chart k (1 + 1)).opensRange := by
        rw [h]
        exact ⟨_, rfl⟩
      exact (chartPoint_mem_opensRange_succ k 1 0).1 h0 rfl
    refine ⟨?_, fun a => ?_⟩
    · rintro (_ | c) (_ | d) h
      · rfl
      · exact absurd (congrArg CommaMorphism.left h) (hne d)
      · exact absurd (congrArg CommaMorphism.left h).symm (hne c)
      · exact congrArg some (chartPoint_injective k 0 (congrArg CommaMorphism.left h))
    · have ha : a.left ≫ (projectiveLine k).hom = 𝟙 _ := Over.w a
      by_cases h0 : (show Spec (CommRingCat.of k) ⟶ _ from a.left) default ∈ (chart k 0).opensRange
      · obtain ⟨c, hc⟩ := exists_eq_eval k a.left ha h0
        exact ⟨some c, Over.OverMorphism.ext hc.symm⟩
      · have h1 : (show Spec (CommRingCat.of k) ⟶ _ from a.left) default ∈ (chart k 1).opensRange := by
          obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
            ((iSup_opensRange_chart k).ge (Set.mem_univ ((show Spec (CommRingCat.of k) ⟶ _ from a.left) default)))
          fin_cases i
          · exact absurd hi h0
          · exact hi
        obtain ⟨c, hc⟩ := exists_eq_eval k a.left ha h1
        obtain rfl : c = 0 := by
          by_contra hne
          refine h0 ?_
          rw [hc]
          exact (chartPoint_mem_opensRange_succ k 1 c).2 hne
        exact ⟨none, Over.OverMorphism.ext hc.symm⟩

/-- The global functions of the projective line over a field are the constants. -/
theorem bijective_appTop : Function.Bijective (projectiveLine k).hom.appTop := by
  have := isSmoothProjectiveCurve_hom k
  have := ClassicalLanglands.CurveBridge.isIntegral (projectiveLine k).hom
  let := (isField_of_universallyClosed k (projectiveLine k).hom).toField
  have : Nontrivial Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  let a := chartPoint k 0 0
  have hw : (projectiveLine k).hom.appTop ≫ a.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, show a ≫ (projectiveLine k).hom = 𝟙 _ from chartPoint_hom k 0 0]
    rfl
  have hl : ∀ x, a.appTop ((projectiveLine k).hom.appTop x) = x := fun x => congr($hw x)
  exact ⟨Function.LeftInverse.injective hl, fun y =>
    ⟨a.appTop y, a.appTop.hom.injective (hl (a.appTop y))⟩⟩

/-- The projective line over a field is not affine: its ring of functions has one prime, and it
has two points. -/
theorem not_isAffine : ¬ IsAffine (projectiveLine k).left := fun _ => by
  have := isSmoothProjectiveCurve_hom k
  have := ClassicalLanglands.CurveBridge.isIntegral (projectiveLine k).hom
  let := (isField_of_universallyClosed k (projectiveLine k).hom).toField
  have : Subsingleton (Spec Γ((projectiveLine k).left, ⊤)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum Γ((projectiveLine k).left, ⊤)))
  have : Subsingleton (projectiveLine k).left :=
    (projectiveLine k).left.isoSpec.hom.homeomorph.injective.subsingleton
  have h : chartPoint k 1 0 default ∈ (chart k (1 + 1)).opensRange := by
    rw [Subsingleton.elim (chartPoint k 1 0 default)
      (chartPoint k 0 0 default)]
    exact ⟨_, rfl⟩
  exact (chartPoint_mem_opensRange_succ k 1 0).1 h rfl

end AlgebraicGeometry.projectiveLine
