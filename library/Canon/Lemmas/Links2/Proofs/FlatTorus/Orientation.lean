/-
The torus `ℝᵈ / ℤᵈ` of the proofs, with its orientation, and the official one.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus.Diffeomorph
import Canon.Other.Proofs.Lemmas.Skein.Torus.AngleLink
import Canon.Published2.FlatTorus.Orientation

/-!
# The oriented torus

The proofs and the official library both use the torus `ℝᵈ / ℤᵈ` with local inverses of the
projection from `ℝᵈ` as charts, but the charts are chosen differently.  The identity map is an
orientation-preserving diffeomorphism between the two.  In dimension two the proofs have a second
orientation, for which the product of the two coordinate circles, the first one first, is positive;
it is the same orientation.

## Main definitions

* `Published2.Links.FlatTorus.diffeomorph d`: the identity map between the two tori.

## Main results

* `Published2.Links.FlatTorus.isOrientationPreserving_diffeomorph`: the standard orientations agree.
* `Published2.Links.FlatTorus.isOrientationPreserving_orientedTorus`: the oriented surfaces agree.
-/

open Canon Module
open scoped Manifold ContDiff Real

noncomputable section

namespace Published2.Links.FlatTorus

/-- The identity map from the torus `Canon.FlatTorus.Space d` of the proofs to the official torus
`Manifold.FlatTorus d`, a diffeomorphism in every dimension. -/
def diffeomorph (d : ℕ) : Canon.FlatTorus.Space d ≃ₘ⟮𝓡 d, 𝓡 d⟯ Manifold.FlatTorus d where
  toEquiv := Equiv.refl _
  contMDiff_toFun x := by
    obtain ⟨y, rfl⟩ := FlatTorus.isOpenQuotientMap_quot.surjective x
    exact (TorusTranslation.isLocalDiffeomorph_quot y).contMDiffAt_comp_iff_o.1
      (Manifold.FlatTorus.contMDiff_proj ∞).contMDiffAt
  contMDiff_invFun x := by
    obtain ⟨y, rfl⟩ := Manifold.FlatTorus.proj_surjective x
    exact (Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ y).contMDiffAt_comp_iff_o.1
      FlatTorus.contMDiff_quot.contMDiffAt

/-- The differential of the identity map between the two tori is the identity of `ℝᵈ`. -/
theorem differential_diffeomorph (d : ℕ) (x : Canon.FlatTorus.Space d) :
    differential (𝓡 d) (𝓡 d) (diffeomorph d) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨y, rfl⟩ := FlatTorus.isOpenQuotientMap_quot.surjective x
  have h : differential (𝓡 d) (𝓡 d) (diffeomorph d ∘ FlatTorus.quot) y =
      (differential (𝓡 d) (𝓡 d) (diffeomorph d) (FlatTorus.quot y)).comp
        (differential (𝓡 d) (𝓡 d) FlatTorus.quot y) :=
    differential_comp ((diffeomorph d).contMDiff.mdifferentiableAt (by simp))
      (FlatTorus.hasMFDerivAt_quot y).mdifferentiableAt
  rw [show differential (𝓡 d) (𝓡 d) FlatTorus.quot y = ContinuousLinearMap.id ℝ _ from
    (FlatTorus.hasMFDerivAt_quot y).mfderiv] at h
  exact h.symm.trans (Manifold.FlatTorus.mfderiv_proj y)

/-- The standard orientation of the torus in the proofs is the official standard orientation, in
every dimension: the identity map preserves orientations. -/
theorem isOrientationPreserving_diffeomorph (d : ℕ) :
    IsOrientationPreserving (Canon.FlatTorus.orientation d)
      (Manifold.Orientation.otherEquiv (Published2.FlatTorus.orientation d)) (diffeomorph d) :=
    fun x => by
  rw [differential_diffeomorph, show (Manifold.Orientation.otherEquiv
    (Published2.FlatTorus.orientation d)).orient (diffeomorph d x) =
      (Canon.FlatTorus.orientation d).orient x from congrArg (fun o => o.orient 0)
        (Manifold.Orientation.toOther_euclidean d)]
  exact preservesOrientation_id _

/-- The angles `2π a` of a point `a` of the plane. -/
def angles : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
  (2 * π) • (EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2))

theorem preservesOrientation_angles :
    PreservesOrientation angles.toLinearMap (FlatTorus.stdBasis 2).orientation
      Skein.Torus.planeOrientation := by
  have h : finrank ℝ (ℝ × ℝ) = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  refine (preservesOrientation_rayOfNeZero_iff (Basis.det_ne_zero _) (Basis.det_ne_zero _) h
    (FlatTorus.stdBasis 2)).2 ?_
  have key : ∀ i : Fin 2, (frameMap angles.toLinearMap h (FlatTorus.stdBasis 2) ∘
      finCongr (by simp)) i = angles (EuclideanSpace.single i 1) := fun i => by
    simp [frameMap, FlatTorus.stdBasis]
  rw [Basis.det_self, one_mul, Basis.det_reindex, Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, key]
  simp [angles]

/-- The orientation of the torus of dimension two in the proofs for which the product of the two
coordinate circles is positive is the standard orientation. -/
theorem orientedTorus_orientation :
    Canon.FlatTorus.orientedTorus.orientation = Canon.FlatTorus.orientation 2 := by
  refine ManifoldOrientation.ext (funext fun x => ?_)
  obtain ⟨y, rfl⟩ := FlatTorus.isOpenQuotientMap_quot.surjective x
  have hq := FlatTorus.hasMFDerivAt_quot y
  have hstd : PreservesOrientationAt (standardOrientation 2) (Canon.FlatTorus.orientation 2)
      FlatTorus.quot y := by
    unfold PreservesOrientationAt
    rw [show differential (𝓡 2) (𝓡 2) FlatTorus.quot y = ContinuousLinearMap.id ℝ _ from
      hq.mfderiv]
    exact preservesOrientation_id _
  have hang : PreservesOrientationAt (standardOrientation 2) Skein.Torus.orientation
      (FlatTorus.torusDiffeomorph ∘ FlatTorus.quot) y := by
    have e : FlatTorus.torusDiffeomorph ∘ FlatTorus.quot = Skein.Torus.angleMap 1 ∘ angles :=
      funext fun a => (FlatTorus.circleProdHomeomorph_quot a).trans
        (by simp [Skein.Torus.angleMap, angles])
    rw [e]
    refine PreservesOrientationAt.comp (Skein.Torus.isOrientationPreserving_angleMap _) ?_
      ((Skein.Torus.contMDiff_angleMap 1).mdifferentiableAt (by simp))
      angles.differentiableAt.mdifferentiableAt
    unfold PreservesOrientationAt
    rw [show differential (𝓡 2) 𝓘(ℝ, ℝ × ℝ) angles y = angles from
      mfderiv_eq_fderiv.trans angles.fderiv]
    exact preservesOrientation_angles
  have hcomap := ManifoldOrientation.isOrientationPreserving_comap Skein.Torus.orientation
    FlatTorus.torusDiffeomorph (FlatTorus.torusDiffeomorph.contMDiff.of_le (by simp))
    FlatTorus.bijective_differential_torusDiffeomorph
  exact PreservesOrientation.unique (PreservesOrientationAt.of_comp_left (hcomap _) hang
    (FlatTorus.torusDiffeomorph.contMDiff.mdifferentiableAt (by simp)) hq.mdifferentiableAt) hstd

/-- The closed oriented surface `Canon.FlatTorus.orientedTorus` of the proofs is the official
oriented torus of dimension two: the identity map is a diffeomorphism that preserves
orientations. -/
theorem isOrientationPreserving_orientedTorus :
    IsOrientationPreserving Canon.FlatTorus.orientedTorus.orientation
      (BordismB.ClosedOrientedManifold.otherEquiv
        (Published2.FlatTorus.orientedTorus 2)).orientation (diffeomorph 2) := by
  rw [orientedTorus_orientation]
  exact isOrientationPreserving_diffeomorph 2

end Published2.Links.FlatTorus
