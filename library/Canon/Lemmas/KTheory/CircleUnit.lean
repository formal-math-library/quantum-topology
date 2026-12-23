/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting.PushforwardFromOne
import Canon.Lemmas.KTheory.FHT.CirclePushforward
import Canon.Lemmas.KTheory.FHT.PushforwardOrigin
import Canon.Lemmas.KTheory.OneClassRestriction
import Canon.Lemmas.KTheory.PlaneSpinors
import Canon.Lemmas.KTheory.ThomUnitFactor
import Canon.Lemmas.FurtherNotions.RepresentationClass.AtOne

/-!
# The unit of the circle group

The push-forward of the trivial representation along the inclusion of the identity element of the
circle is a class in odd degree.  In polar coordinates it is the Thom class of the plane, so the
exterior product with it is injective.

## Main definitions

* `KTheory.ConjugationTwisting.circleOrientation`: spinors that orient the circle group.

## Main results

* `KTheory.ConjugationTwisting.isFibreClass_one`: the class of the trivial representation.
* `KTheory.ConjugationTwisting.exists_isPushforwardFromOne_circle`: its push-forward.
* `KTheory.ConjugationTwisting.eq_zero_of_isProduct_circle`: the injectivity.
* `KTheory.ConjugationTwisting.add_self_ne_zero_circle`: twice the class is not zero.
-/

noncomputable section

open Topology

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle FurtherNotions.RepresentationClass

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- The entry of a matrix of size one. -/
def circleEntry : MatrixConj CircleMatrices ≃L[ℝ] ℂ where
  toFun A := A.out 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := MatrixConj.mk fun _ _ => z
  left_inv A := Matrix.ext fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.matrix_elem (A := fun A : MatrixConj CircleMatrices => A.out)
    continuous_id 0 0
  continuous_invFun := continuous_matrix fun _ _ => continuous_id

/-- The spinors of the plane orient the circle group in degree `-1`. -/
def circleOrientation : SpinOrientation CircleMatrices 1 where
  lie := planeSpinors circlePlane smul_thomSpace_circle fun v => by
    have h : (v.1.out.out 0 0).re = 0 := re_eq_zero_of_mem_circle v.1.2
    have h₁ : MatrixConj.form v.1.out = (v.1.out.out 0 0).im * (v.1.out.out 0 0).im := by
      simp [MatrixConj.form, Complex.normSq_apply, h]
    have h₂ : ‖WithTrivialAction.out v.2‖ ^ 2 = lineEquiv v.2 * lineEquiv v.2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, sq]
      rfl
    rw [thomForm, h₁, h₂, add_comm]
    exact (Complex.normSq_apply (circlePlane v)).symm
  matrices := planeSpinors circleEntry smul_matrixConj_circle fun A => by
    simp only [MatrixConj.form, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rfl

/-- Without a twisting the class of the trivial representation is that of the section one. -/
theorem isFibreClass_one {n : Type} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G]
    (μ : MultiplicationIso (trivialTwisting G (Conjugation G) ℂ)) :
    IsFibreClass μ (1 : G →* Matrix (Fin 1) (Fin 1) ℂ)
      ⟨oneClass _ (isSection_one _), of_idempotentOfSection_mem_twistedK _ _ _ _⟩ := by
  have := subsingleton_frame_complex
  let p : (trivialTwisting G (Conjugation G) ℂ).PullbackFrames
    (Conjugation.oneMap (FixedPoint G)) := ⟨(default, (Conjugation.mk 1, Frame.one)), rfl⟩
  refine ⟨p, 1, 1, scalarCharacter _ p, fun _ => continuous_const, fun g => ?_, ?_, fun g => ?_,
    fun z hz => ?_, isRepresentationClass_scalarCharacter _ p (isSection_one _)⟩
  · exact Subtype.ext (Prod.ext rfl (Prod.ext (Conjugation.smul_one_mk g) rfl))
  · exact Prod.ext ((μ.proj_frame _ _).trans (congrArg Conjugation.mk (mul_one (1 : G))))
      (Subsingleton.elim _ _)
  · simp
  · have h₁ : (fibreTwisting (trivialTwisting G (Conjugation G) ℂ)).frameRep p z = 1 :=
      congrArg Subtype.val hz
    change Matrix.scalar (Fin 1) (scalarOf ((fibreTwisting _).frameRep p z)) = 1
    rw [h₁, map_one, map_one]

/-- Twice the class of the section one of a twisting with fibre `ℂ` is not zero. -/
theorem add_self_oneClass_ne_zero {G X P : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P]
    (τ : CompactOperatorBundle G X ℂ P) (p : P) (h : τ.IsSection 1) :
    τ.oneClass h + τ.oneClass h ≠ 0 := fun e => by
  have e' := congrArg (τ.rankAt p) e
  rw [map_add, rankAt_oneClass_eq_one, map_zero] at e'
  norm_num at e'

/-- The untwisted bundle over the circle group. -/
abbrev circleTwisting :=
  trivialTwisting CircleMatrices (Conjugation CircleMatrices) ℂ

variable {μ : MultiplicationIso circleTwisting} {S : SpinOrientation CircleMatrices 1}
  {x y : circleTwisting.TwistedKDegree 1}

/-- Each class at the identity element of the circle has a push-forward, in polar coordinates its
Thom image. -/
theorem exists_isFibrePushforward_circle
    (S : SpinorModule CircleMatrices (ThomSpace CircleMatrices 1) thomForm)
    (c : (fibreTwisting circleTwisting).twistedK) :
    ∃ x : circleTwisting.TwistedKDegree 1, IsFibrePushforward S c x ∧
      circleTwisting.IsThomImage (Conjugation.oneMap (FixedPoint CircleMatrices)) S c.1
        (isBundleMap_polar.push isOpenEmbedding_polarMap x.val) := by
  refine (exists_circleIso (ρ := Homeomorph.refl _) rfl).elim fun κ hκ =>
    exists_arctan_eq.elim fun f hf => ?_
  have hid : IsBundleMap (trivialTwisting CircleMatrices (ThomSpace CircleMatrices 1) ℂ)
      (trivialTwisting CircleMatrices (ThomSpace CircleMatrices 1) ℂ) (Homeomorph.refl _) id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨circleTwisting.tubularPushforward (EquivariantMap.fst : EquivariantMap CircleMatrices
      (Suspended CircleMatrices (Conjugation CircleMatrices) 1) (Conjugation CircleMatrices))
      (circleTube (Homeomorph.refl _)) (isOpenEmbedding_circleTube _) κ S c,
    ⟨circleTube (Homeomorph.refl _), isOpenEmbedding_circleTube _, κ,
      ⟨fun A => f (A.out.out 0 0).im, hf.1.comp (Complex.continuous_im.comp
        ((continuous_out_out (G := CircleMatrices)).matrix_elem 0 0)), fun y =>
          ⟨(hf.2 _).1, rfl, toMatrix_circleTube (fun t => (hf.2 t).2) _ y⟩⟩, hκ, rfl⟩,
    isThomImage_polar hid (hid.push_eq_self .id (fun _ => rfl) _) c
      ⟨κ, isTubularPushforward_tubularPushforward _ κ S c⟩⟩

variable (μ S) in
/-- The trivial representation of the circle has a push-forward. -/
theorem exists_isPushforwardFromOne_circle : ∃ x : circleTwisting.TwistedKDegree 1,
    IsPushforwardFromOne μ S (1 : CircleMatrices →* Matrix (Fin 1) (Fin 1) ℂ) x :=
  (exists_isFibrePushforward_circle S.lie _).imp fun _ hx =>
    isPushforwardFromOne_iff_isFibreClass.2 ⟨_, isFibreClass_one μ, hx.1⟩

/-- In polar coordinates the push-forward of the trivial representation of the circle is the Thom
image of the class one. -/
theorem isThomImage_one_circle
    (h : IsPushforwardFromOne μ S (1 : CircleMatrices →* Matrix (Fin 1) (Fin 1) ℂ) x) :
    circleTwisting.IsThomImage (Conjugation.oneMap (FixedPoint CircleMatrices)) S.lie
      (oneClass _ (isSection_one _)) (isBundleMap_polar.push isOpenEmbedding_polarMap x.val) := by
  refine (isPushforwardFromOne_iff_isFibreClass.1 h).elim fun c hc =>
    (exists_isFibrePushforward_circle S.lie c).elim fun y hy => ?_
  have e := (existsUnique_isFibreClass μ (V := (1 : CircleMatrices →* Matrix (Fin 1) (Fin 1) ℂ))
    continuous_const).unique hc.1 (isFibreClass_one μ)
  rw [hc.2.unique hy.1]
  exact (congrArg (fun u => circleTwisting.IsThomImage _ S.lie u _) (congrArg Subtype.val e)).mp
    hy.2

attribute [local instance high] Prod.mulAction Prod.continuousSMul Conjugation.instMulAction
  Conjugation.instContinuousSMulOfIsTopologicalGroup

/-- **The exterior product with the unit of the circle is injective.** -/
theorem eq_zero_of_isProduct_circle
    (h : IsPushforwardFromOne μ S (1 : CircleMatrices →* Matrix (Fin 1) (Fin 1) ℂ) x)
    (hp : (scalarPairingTo (circleTwisting.suspension 1) (circleTwisting.suspension 1)
      ⟨.id _, fun _ _ => rfl⟩).IsProduct y.1 x.1 0) : y = 0 :=
  eq_zero_of_isProduct_isThomImage_one circleTwisting (EquivariantMap.fst : EquivariantMap
    CircleMatrices (Suspended CircleMatrices (Conjugation CircleMatrices) 1)
      (Conjugation CircleMatrices)) (isThomImage_one_circle h)
        (isBundleMap_polar.isProduct_push isOpenEmbedding_polarMap hp)

/-- Twice the unit of the circle is not zero. -/
theorem add_self_ne_zero_circle
    (h : IsPushforwardFromOne μ S (1 : CircleMatrices →* Matrix (Fin 1) (Fin 1) ℂ) x) :
    x + x ≠ 0 := by
  intro hx
  let f := Conjugation.oneMap (G := CircleMatrices) (FixedPoint CircleMatrices)
  let c : (fibreTwisting circleTwisting).twistedK :=
    ⟨oneClass _ (isSection_one _), of_idempotentOfSection_mem_twistedK _ _ _ _⟩
  have hc : (circleTwisting.thomHom f S.lie c).1 =
    isBundleMap_polar.push isOpenEmbedding_polarMap x.val :=
      (circleTwisting.isThomImage_thomHom f S.lie c).unique (isThomImage_one_circle h)
  have h₀ : circleTwisting.thomHom f S.lie (c + c) = 0 := by
    refine (map_add _ c c).trans (Subtype.ext ((congrArg₂ (· + ·) hc hc).trans ?_))
    exact (map_add _ _ _).symm.trans ((congrArg _ (congrArg Subtype.val hx)).trans (map_zero _))
  exact add_self_oneClass_ne_zero _ ⟨(default, (Conjugation.mk 1, Frame.one)), rfl⟩
    (isSection_one _) (congrArg Subtype.val
      ((circleTwisting.thomHom_bijective f S.lie).1 (h₀.trans (map_zero _).symm)))

end KTheory.ConjugationTwisting
