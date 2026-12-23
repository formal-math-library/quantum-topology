/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.CircleAdjoint
import Canon.Lemmas.KTheory.FHT.TubeChart
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# The push-forward from the identity element of the circle

In polar coordinates the circle times a line is the plane without the origin.  There the
push-forward from the identity element of the circle is the Thom homomorphism of the plane, so it
depends on the orientation of the tube.

## Main definitions

* `KTheory.ConjugationTwisting.polarMap`: polar coordinates of the circle times a line.
* `KTheory.ConjugationTwisting.circleTube`: a tube around the identity element.

## Main results

* `KTheory.ConjugationTwisting.isThomImage_polar`: the push-forward in polar coordinates.
-/

noncomputable section

open Set Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

open HalfPlanes CompactOperatorBundle

/-- The unitary matrices of size one are the unit complex numbers. -/
def circleHomeomorph : Conjugation CircleMatrices ≃ₜ Metric.sphere (0 : ℂ) 1 :=
  Continuous.homeoOfEquivCompactToT2 (X := CircleMatrices)
    (f := {
      toFun := fun g => ⟨toMatrix CircleMatrices g 0 0, mem_sphere_zero_iff_norm.2 (by
        have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 g.1.2) 0) 0
        rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_apply, Matrix.one_apply_eq] at h
        have h' := congrArg norm h
        rw [norm_mul, norm_star, norm_one] at h'
        exact (mul_self_eq_one_iff.1 h').resolve_right fun e => by
          linarith [norm_nonneg (g.1.1 0 0)])⟩
      invFun := fun z => ⟨⟨algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) z.1, by
        rw [Matrix.mem_unitaryGroup_iff, ← algebraMap_star_comm, ← map_mul, Complex.star_def,
          Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 z.2]
        simp⟩, trivial⟩
      left_inv := fun g => Subtype.ext (Subtype.ext (Matrix.ext fun i j => by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp [Matrix.algebraMap_matrix_apply, toMatrix]))
      right_inv := fun z => Subtype.ext (by
        simp [Matrix.algebraMap_matrix_apply, toMatrix]) })
    (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_subtype_val).matrix_elem 0 0) _)

/-- The value. -/
theorem circleHomeomorph_apply (g : Conjugation CircleMatrices) :
    (circleHomeomorph g : ℂ) = toMatrix CircleMatrices g.out 0 0 :=
  rfl

/-- The real line as a space of vectors with one entry. -/
def lineEquiv : WithTrivialAction CircleMatrices (EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- The circle times a line in polar coordinates of the plane. -/
def polar (y : Suspended CircleMatrices (Conjugation CircleMatrices) 1) : ℂ :=
  (Real.exp (lineEquiv y.2) : ℂ) * toMatrix CircleMatrices y.1.out 0 0

/-- It is an open embedding. -/
theorem isOpenEmbedding_polar : IsOpenEmbedding polar := by
  have h : polar = fun y => (((homeomorphUnitSphereProd ℂ).symm (circleHomeomorph y.1,
      Real.expOrderIso.toHomeomorph (lineEquiv y.2)) : ({0}ᶜ : Set ℂ)) : ℂ) := funext fun y => by
    rw [homeomorphUnitSphereProd_symm_apply_coe, circleHomeomorph_apply, polar]
    exact (Complex.real_smul).symm
  rw [h]
  exact (isOpen_compl_singleton.isOpenEmbedding_subtypeVal).comp
    ((homeomorphUnitSphereProd ℂ).symm.isOpenEmbedding.comp
      ((circleHomeomorph.prodCongr (lineEquiv.toHomeomorph.trans
        Real.expOrderIso.toHomeomorph)).isOpenEmbedding))

/-- The Lie algebra of the circle times a line as a plane. -/
def circlePlane : ThomSpace CircleMatrices 1 ≃L[ℝ] ℂ where
  toFun v := ⟨lineEquiv v.2, (v.1.out.out 0 0).im⟩
  map_add' v w := Complex.ext (map_add lineEquiv v.2 w.2) rfl
  map_smul' c v := Complex.ext ((map_smul lineEquiv c v.2).trans (by simp))
    ((Complex.smul_im c (v.1.out.out 0 0)).trans (by simp))
  invFun z := (z.im • circleGenerator, lineEquiv.symm z.re)
  left_inv v := Prod.ext (circleProjection_out v.1) (lineEquiv.symm_apply_apply v.2)
  right_inv z := Complex.ext (lineEquiv.apply_symm_apply z.re) (by
    show ((z.im • circleGenerator).out.out 0 0).im = z.im
    rw [smul_circleGenerator_out]
    simp)
  continuous_toFun := by
    have h : Continuous fun X : AdjointSpace CircleMatrices => X.out.out := continuous_induced_dom
    exact continuous_complex (lineEquiv.continuous.comp continuous_snd)
      (Complex.continuous_im.comp ((h.comp continuous_fst).matrix_elem 0 0))
  continuous_invFun := by
    have : ContinuousSMul ℝ (MatrixConj CircleMatrices) :=
      inferInstanceAs (ContinuousSMul ℝ (Matrix (Fin 1) (Fin 1) ℂ))
    have : ContinuousSMul ℝ (AdjointSpace CircleMatrices) :=
      inferInstanceAs (ContinuousSMul ℝ ↥(adjointSubspace CircleMatrices))
    exact (Complex.continuous_im.smul continuous_const).prodMk
      (lineEquiv.symm.continuous.comp Complex.continuous_re)

/-- A tube around the identity element of the circle: `(i θ, t) ↦ (exp (i arctan θ), t)`. -/
def arctanTube (v : ThomSpace CircleMatrices 1) :
    Suspended CircleMatrices (Conjugation CircleMatrices) 1 :=
  (Conjugation.mk (circleRotation (Real.arctan (v.1.out.out 0 0).im)), v.2)

/-- In polar coordinates it fills a half plane. -/
theorem polar_arctanTube (v : ThomSpace CircleMatrices 1) :
    polar (arctanTube v) = unroll 1 (circlePlane v) := by
  rw [unroll_one]
  refine congrArg ((Real.exp (lineEquiv v.2) : ℂ) * ·) ?_
  show algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) _ 0 0 = _
  simp [Matrix.algebraMap_matrix_apply, circlePlane]

/-- It is an open embedding. -/
theorem isOpenEmbedding_arctanTube : IsOpenEmbedding arctanTube := by
  refine IsOpenEmbedding.of_comp _ isOpenEmbedding_polar ?_
  rw [show polar ∘ arctanTube = unroll 1 ∘ circlePlane from funext polar_arctanTube]
  exact (isOpenEmbedding_of_family isOpenEmbedding_unroll 1).comp
    circlePlane.toHomeomorph.isOpenEmbedding

/-- The circle fixes its Lie algebra times a line. -/
theorem smul_thomSpace_circle (g : CircleMatrices) (v : ThomSpace CircleMatrices 1) : g • v = v :=
  Prod.ext (smul_adjoint_circle g v.1) rfl

/-- The circle fixes itself times a line. -/
theorem smul_suspended_circle (g : CircleMatrices)
    (y : Suspended CircleMatrices (Conjugation CircleMatrices) 1) : g • y = y :=
  Prod.ext (show g * y.1.out * g⁻¹ = y.1.out by
    rw [mul_comm_circle g, mul_assoc, mul_inv_cancel, mul_one]) rfl

/-- The tube after a homeomorphism. -/
def circleTube (ρ : ThomSpace CircleMatrices 1 ≃ₜ ThomSpace CircleMatrices 1) :
    EquivariantMap CircleMatrices (FixedPoint CircleMatrices × ThomSpace CircleMatrices 1)
      (Suspended CircleMatrices (Conjugation CircleMatrices) 1) :=
  ⟨⟨fun y => arctanTube (ρ y.2), isOpenEmbedding_arctanTube.continuous.comp
    (ρ.continuous.comp continuous_snd)⟩, fun g y => by
      show arctanTube (ρ (g • y.2)) = g • arctanTube (ρ y.2)
      rw [smul_thomSpace_circle, smul_suspended_circle]⟩

/-- It is an open embedding. -/
theorem isOpenEmbedding_circleTube (ρ : ThomSpace CircleMatrices 1 ≃ₜ ThomSpace CircleMatrices 1) :
    IsOpenEmbedding (circleTube ρ).1 :=
  isOpenEmbedding_arctanTube.comp (ρ.isOpenEmbedding.comp
    (Homeomorph.uniqueProd (FixedPoint CircleMatrices) _).isOpenEmbedding)

/-- The arc tangent as a multiple. -/
theorem exists_arctan_eq : ∃ f : ℝ → ℝ, Continuous f ∧ ∀ x, 0 < f x ∧ f x * x = Real.arctan x := by
  refine ⟨dslope Real.arctan 0, ?_, fun x => ⟨?_, ?_⟩⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · exact continuousAt_dslope_same.2 (Real.differentiableAt_arctan 0)
    · exact (continuousAt_dslope_of_ne hx).2 Real.continuous_arctan.continuousAt
  · rcases eq_or_ne x 0 with rfl | hx
    · simp [dslope_same]
    · rw [dslope_of_ne _ hx]
      exact Real.arctan_strictMono.strictMonoOn univ |>.slope_pos (mem_univ _) (mem_univ _) hx.symm
  · have h := sub_smul_dslope Real.arctan 0 x
    rwa [sub_zero, smul_eq_mul, Real.arctan_zero, sub_zero, mul_comm] at h

section twisting

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
-- Products and conjugations first: the search through the ambient unitary group is slow.
attribute [local instance high] Prod.mulAction Prod.continuousSMul Conjugation.instMulAction
  Conjugation.instContinuousSMulOfIsTopologicalGroup

/-- Polar coordinates of the circle times a line: `(g, t)` is the point `exp t * g` of the plane
`t + A`, `A` in the Lie algebra. -/
def polarMap (y : Suspended CircleMatrices (Conjugation CircleMatrices) 1) :
    FixedPoint CircleMatrices × ThomSpace CircleMatrices 1 :=
  (default, circlePlane.symm (polar y))

/-- They are an open embedding. -/
theorem isOpenEmbedding_polarMap : IsOpenEmbedding polarMap :=
  (Homeomorph.uniqueProd (FixedPoint CircleMatrices) _).symm.isOpenEmbedding.comp
    (circlePlane.symm.toHomeomorph.isOpenEmbedding.comp isOpenEmbedding_polar)

/-- The twisting of the plane without a twisting of the circle. -/
abbrev planeTwisting : CompactOperatorBundle CircleMatrices
    (FixedPoint CircleMatrices × ThomSpace CircleMatrices 1) ℂ
    ((trivialTwisting CircleMatrices (Conjugation CircleMatrices) ℂ).PullbackFrames
      (compFst (V := ThomSpace CircleMatrices 1)
        (Conjugation.oneMap (FixedPoint CircleMatrices)))) :=
  (trivialTwisting CircleMatrices (Conjugation CircleMatrices) ℂ).pullback
    (compFst (V := ThomSpace CircleMatrices 1) (Conjugation.oneMap (FixedPoint CircleMatrices)))

/-- That of polar coordinates. -/
theorem isBundleMap_polar :
    IsBundleMap ((trivialTwisting CircleMatrices (Conjugation CircleMatrices) ℂ).suspension 1)
      planeTwisting polarMap fun q => ⟨(polarMap q.1.1, (Conjugation.mk 1, q.1.2.2)), rfl⟩ where
  continuous_map := by
    refine Continuous.subtype_mk ?_ _
    have := isOpenEmbedding_polarMap.continuous
    fun_prop
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g q := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext (Conjugation.smul_one_mk g).symm rfl))
    show polarMap (g • q.1.1) = g • polarMap q.1.1
    rw [smul_suspended_circle]
    exact Prod.ext rfl (smul_thomSpace_circle g _).symm

/-- **The push-forward along a tube around the identity element of the circle is the Thom image** in
polar coordinates, after the homeomorphism of the plane in the tube. -/
theorem isThomImage_polar {ρ : ThomSpace CircleMatrices 1 ≃ₜ ThomSpace CircleMatrices 1}
    {S S' : SpinorModule CircleMatrices (ThomSpace CircleMatrices 1) thomForm}
    {R : ThomSpace CircleMatrices 1 × Frame ℂ → ThomSpace CircleMatrices 1 × Frame ℂ}
    (hR : IsBundleMap (trivialTwisting CircleMatrices (ThomSpace CircleMatrices 1) ℂ)
      (trivialTwisting CircleMatrices (ThomSpace CircleMatrices 1) ℂ) ρ R)
    (hS : hR.push ρ.isOpenEmbedding S.thomClass = S'.thomClass)
    (c : (fibreTwisting (trivialTwisting CircleMatrices (Conjugation CircleMatrices) ℂ)).twistedK)
    {x : equivariantK0
      ((trivialTwisting CircleMatrices (Conjugation CircleMatrices) ℂ).suspension 1).action}
    (h : ∃ κ, (trivialTwisting CircleMatrices (Conjugation CircleMatrices) ℂ).IsTubularPushforward
      (EquivariantMap.fst : EquivariantMap CircleMatrices
        (Suspended CircleMatrices (Conjugation CircleMatrices) 1) (Conjugation CircleMatrices))
      (circleTube ρ) (isOpenEmbedding_circleTube ρ) κ S c.1 x) :
    (trivialTwisting CircleMatrices (Conjugation CircleMatrices) ℂ).IsThomImage
      (Conjugation.oneMap (FixedPoint CircleMatrices)) S' c.1
      (isBundleMap_polar.push isOpenEmbedding_polarMap x) := by
  let k : unitInterval → ThomSpace CircleMatrices 1 → ThomSpace CircleMatrices 1 := fun s v =>
    circlePlane.symm (unroll s (circlePlane (ρ v)))
  have hk : IsOpenEmbedding fun r : ThomSpace CircleMatrices 1 × unitInterval => (k r.2 r.1, r.2) :=
    (circlePlane.symm.toHomeomorph.isOpenEmbedding.prodMap IsOpenEmbedding.id).comp
      (isOpenEmbedding_unroll.comp
        ((circlePlane.toHomeomorph.isOpenEmbedding.comp ρ.isOpenEmbedding).prodMap
          IsOpenEmbedding.id))
  have h₀ : k 0 = ρ := funext fun v => by
    show circlePlane.symm (unroll 0 _) = _
    rw [unroll_zero, circlePlane.symm_apply_apply]
  have hR' : IsBundleMap (trivialTwisting CircleMatrices (ThomSpace CircleMatrices 1) ℂ)
      (trivialTwisting CircleMatrices (ThomSpace CircleMatrices 1) ℂ) (k 0) R := by rwa [h₀]
  refine isThomImage_push_of_isotopy (AddMonoidHom.mem_ker.1 c.2) h isBundleMap_polar
    isOpenEmbedding_polarMap hk (fun s g v => ?_) (fun y => ?_) hR'
    ((IsBundleMap.push_congr hR' _ hR ρ.isOpenEmbedding (fun _ => rfl) _).trans hS)
  · rw [smul_thomSpace_circle, smul_thomSpace_circle]
  · exact Prod.ext rfl (congrArg circlePlane.symm (polar_arctanTube (ρ y.2)))

/-- Without a twisting of the circle, the twisting along a tube is that at the identity element. -/
theorem exists_circleIso {ρ : ThomSpace CircleMatrices 1 ≃ₜ ThomSpace CircleMatrices 1}
    (hρ : ρ 0 = 0) :
    ∃ κ : Pairing (fibreTwisting (trivialTwisting CircleMatrices (Conjugation CircleMatrices) ℂ))
        (trivialTwisting CircleMatrices (ThomSpace CircleMatrices 1) ℂ)
        ((trivialTwisting CircleMatrices (Conjugation CircleMatrices) ℂ).pullback
          (⟨(EquivariantMap.fst : EquivariantMap CircleMatrices
            (Suspended CircleMatrices (Conjugation CircleMatrices) 1)
            (Conjugation CircleMatrices)).1.comp (circleTube ρ).1, fun g y =>
              congrArg Prod.fst ((circleTube ρ).2 g y)⟩ : EquivariantMap CircleMatrices
                (FixedPoint CircleMatrices × ThomSpace CircleMatrices 1)
                (Conjugation CircleMatrices)))
        (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap CircleMatrices
          (FixedPoint CircleMatrices × ThomSpace CircleMatrices 1)
          (FixedPoint CircleMatrices × ThomSpace CircleMatrices 1)),
      ∀ p r, r.1 = 0 → ∃ w : unitary (ℂ →L[ℂ] ℂ), (∀ v, (w : ℂ →L[ℂ] ℂ) (κ.tensor v 1) = v) ∧
        (κ.frame p r).1.2 =
          (trivialTwisting CircleMatrices (Conjugation CircleMatrices) ℂ).act p.1.2 w := by
  refine ⟨trivialIso (Conjugation.oneMap (FixedPoint CircleMatrices)) _, fun p r hr =>
    trivialIso_frame p r ?_⟩
  show (arctanTube (ρ r.1)).1 = Conjugation.mk 1
  rw [hr, hρ]
  refine congrArg Conjugation.mk (Subtype.ext (Subtype.ext ?_))
  show algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) (Complex.exp
    ((Real.arctan (0 : ℝ) : ℝ) * Complex.I)) = 1
  simp

/-- The tube is that of the exponential. -/
theorem toMatrix_circleTube {f : ℝ → ℝ} (hf : ∀ t, f t * t = Real.arctan t)
    (ρ : ThomSpace CircleMatrices 1 ≃ₜ ThomSpace CircleMatrices 1)
    (y : FixedPoint CircleMatrices × ThomSpace CircleMatrices 1) :
    toMatrix CircleMatrices ((circleTube ρ).1 y).1.out =
      NormedSpace.exp (f ((ρ y.2).1.out.out 0 0).im • (ρ y.2).1.out.out) := by
  rw [exp_smul_circle, hf]
  rfl

end twisting

end KTheory.ConjugationTwisting
