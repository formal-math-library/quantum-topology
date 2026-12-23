import Canon.Lemmas.FurtherTheory.ProjectiveLine.Points
import Canon.Lemmas.LanglandsStatement.DetLine.Classes
import Canon.Lemmas.FurtherNotions.DetCohomology.GLTwoInduced
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# The determinant line of `GL₂` on the projective line

At the bundle `N ⊠ O(n) ⊕ O` the determinant line of `GL₂` on the projective line is `N²ⁿ`.  It is
not trivial: over the coordinate ring of an elliptic curve `N` can be the ideal of a point of order
three.

## Main results

* `LanglandsStatement.IsDetLine.mk_module_glTwo`
* `LanglandsStatement.not_isDetLine_trivial_glTwo`
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open HopfAlgebra.GLTwoBorelTorus Limits
open Scheme (LineClass)
open AlgebraicGeometry.DetCohomology (isInvertible_idealModule_point)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsStatement

variable {k : Type} [Field k] [CharZero k]

variable (k) in
open WeierstrassCurve in
/-- There is a class of invertible modules of order three: that of a point of an elliptic curve. -/
theorem exists_pic_pow_three :
    ∃ (R : CommAlgCat.{0} k) (c : CommRing.Pic R), c ^ 3 = 1 ∧ c ≠ 1 := by
  classical
  let W : Affine k := ⟨0, 0, 0, 0, 1⟩
  have h : W.Nonsingular 0 1 := (W.nonsingular_iff 0 1).2 ⟨(W.equation_iff 0 1).2 (by simp [W]),
    .inr (by simp [W, eq_neg_iff_add_eq_zero, one_add_one_eq_two])⟩
  let P : W.Point := .some _ _ h
  have hP : P + P = -P := (Affine.Point.add_self_of_Y_ne'
    (by simp [W, Affine.negY, eq_neg_iff_add_eq_zero, one_add_one_eq_two])).trans
      (by simp [P, W, Affine.negAddY, Affine.addX, Affine.slope])
  refine ⟨.of k W.CoordinateRing, ClassGroup.equivPic _ (Affine.Point.toClass P).toMul, ?_,
    fun hc ↦ Affine.Point.some_ne_zero h ((Affine.Point.toClass_eq_zero P).1
      ((ClassGroup.equivPic W.CoordinateRing).injective (hc.trans (map_one _).symm)))⟩
  rw [← map_pow, ← toMul_nsmul, ← map_nsmul, succ_nsmul, two_nsmul, hP, neg_add_cancel, map_zero,
    toMul_zero, map_one]

attribute [local instance] projectiveLine.isSmoothProjectiveCurve_hom

variable [IsAlgClosed k]

/-- **The determinant line of `GL₂` on the projective line.** At the bundle that a torus bundle with
root line bundle `N ⊠ O(n)` induces it is `N²ⁿ`, where `O(-1)` is the ideal of a point. -/
theorem IsDetLine.mk_module_glTwo {R : CommAlgCat.{0} k}
    {y : Spec (.of k) ⟶ (projectiveLine k).left} (hy : y ≫ (projectiveLine k).hom = 𝟙 _)
    {c : CommRing.Pic R} {n : ℤ}
    {F : SchemeTorsor (glTwo k).torusGroup (projectiveLine k ⊗ (algSpec (.of k)).obj (.op R))}
    (hF : ∃ hM, LineClass.mk (F.associatedBundle (glTwo k).radicalComodule) hM =
      LineClass.pullback (pullback.snd _ _) ((LineClass.picEquiv (R := .of R)).symm c) *
        LineClass.pullback (pullback.fst _ _)
          (LineClass.mk _ (isInvertible_idealModule_point hy)) ^ (-n))
    {E : SchemeTorsor (glTwo k).ambientGroup (projectiveLine k ⊗ (algSpec (.of k)).obj (.op R))}
    {h : F.tot ⟶ E.tot} (hp : h ≫ E.proj = F.proj)
    (ha : F.act ≫ h = lift (fst _ _ ≫ h) (snd _ _ ≫ algHomEquivSpec
      ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ))) ≫ E.act)
    {L : StackLine (bunStack (projectiveLine k) (glTwo k).ambientGroup)}
    (hL : IsDetLine (H := G k) L) :
    CommRing.Pic.mk ((bunStack (projectiveLine k) (glTwo k).ambientGroup).p.obj ⟨R, E⟩)
      (L.module ⟨R, E⟩) = c ^ (2 * n) := by
  obtain ⟨hD, e⟩ := FurtherNotions.mk_adjoint_glTwo hy hF hp ha
  exact (hL.mk_module_eq hD).trans ((congrArg LineClass.picEquiv e).trans
    ((map_zpow _ _ _).trans (congrArg (· ^ (2 * n)) (MulEquiv.apply_symm_apply _ c))))

variable (k) in
/-- The trivial line is not the determinant line of `GL₂` on the projective line. -/
theorem not_isDetLine_trivial_glTwo : ¬ IsDetLine (H := G k)
    (StackLine.trivial (bunStack (projectiveLine k) (glTwo k).ambientGroup)) := fun hL ↦ by
  obtain ⟨R, c, hc, hc'⟩ := exists_pic_pow_three k
  have hy := projectiveLine.chartPoint_hom k 0 0
  obtain ⟨F, hF⟩ := FurtherNotions.exists_rootLine (hθ := isInvertible_idealModule_point hy)
    (S := (algSpec (CommRingCat.of k)).obj (.op R)) ((LineClass.picEquiv (R := .of R)).symm c) 1
  obtain ⟨E, h, hp, ha⟩ := FurtherNotions.exists_induced_glTwo F
  have h₁ := (hL.mk_module_glTwo hy hF hp ha).symm.trans (CommRing.Pic.mk_eq_one_iff.2 ⟨.refl _ _⟩)
  rw [mul_one, zpow_ofNat] at h₁
  exact hc' (by rw [← hc, pow_succ, h₁, one_mul])

end LanglandsStatement

end
