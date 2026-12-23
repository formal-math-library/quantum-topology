/-
Balls in an oriented 3-manifold which reverse the orientation.
-/
import Canon.FiniteTypeFoundations.Cobordism.Surface
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Topology.SphereDegree

/-!
# Reversed balls

A reversed ball of an oriented 3-manifold is a smooth injective map of three-space into it which
reverses the orientation.  There is one in every open set with a point in it.

## Main definitions and results

* `FurtherTheorems.HomologySphereFiltration.exists_topMirror`: the reflection of space in the plane of
  the top face of the cube.
* `FurtherTheorems.HomologySphereFiltration.IsReversedBall oN i`: the reversed balls.
* `FurtherTheorems.HomologySphereFiltration.exists_isReversedBall`: their existence.
-/

open Set Topology TopologicalSpace Module Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.HomologySphereFiltration

open FiniteTypeFoundations

/-- The reflection in the plane of the top face of the cube. -/
theorem exists_topMirror : ∃ T : Space ≃ₜ Space, ContDiff ℝ ∞ T ∧
    (Manifold.Orientation.euclidean 3).Reverses (Manifold.Orientation.euclidean 3) T ∧
    ∀ q, T q 0 = q 0 ∧ T q 1 = q 1 ∧ T q 2 = 2 - q 2 := by
  let u : Space := EuclideanSpace.single (2 : Fin 3) 1
  have hu : u ≠ 0 := fun h => by simpa [u] using congrArg (fun v : Space => v 2) h
  let R := (ℝ ∙ u)ᗮ.reflection
  have hR : ∀ q, R q 0 = q 0 ∧ R q 1 = q 1 ∧ R q 2 = - q 2 := fun q => by
    have h : R q = q - 2 • (q 2 • u) := by
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
      simp [u, EuclideanSpace.inner_single_left]
    simp [h, u, two_smul]
  let T : Space ≃ₜ Space := R.toHomeomorph.trans (Homeomorph.addRight ((2 : ℝ) • u))
  have hT : ∀ q, T q = R q + (2 : ℝ) • u := fun q => rfl
  refine ⟨T, ?_, fun q => ?_, fun q => ?_⟩
  · exact R.toContinuousLinearEquiv.contDiff.add contDiff_const
  · have hD : HasFDerivAt T (R.toContinuousLinearEquiv : Space →L[ℝ] Space) q :=
      R.toContinuousLinearEquiv.hasFDerivAt.add_const _
    exact Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
      (by rw [mfderiv_eq_fderiv, hD.fderiv])
      (lt_of_eq_of_lt (SphereDegree.det_reflection_orthogonal_singleton hu) (by norm_num))
  · obtain ⟨h0, h1, h2⟩ := hR q
    simp [hT, h0, h1, h2, u]
    ring

variable {N : Type} [TopologicalSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N]
  {oN : Manifold.Orientation (𝓡 3) N} {i : Space → N}

/-- A ball of the oriented 3-manifold, parametrised by space with the orientation reversed. -/
structure IsReversedBall (oN : Manifold.Orientation (𝓡 3) N) (i : Space → N) : Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 3) ∞ i
  /-- It is injective. -/
  injective : Function.Injective i
  /-- It reverses the orientation. -/
  reverses : (Manifold.Orientation.euclidean 3).Reverses oN i

namespace IsReversedBall

section

variable (h : IsReversedBall oN i)

include h

/-- A ball is a local diffeomorphism. -/
theorem isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i :=
  Manifold.Orientation.Preserves.isLocalDiffeomorph h.reverses h.contMDiff

/-- A ball is an open embedding. -/
theorem isOpenEmbedding : IsOpenEmbedding i :=
  .of_continuous_injective_isOpenMap h.contMDiff.continuous h.injective
    h.isLocalDiffeomorph.isOpenMap

end

/-- A ball read after a positive change of coordinates of space. -/
theorem comp (h : IsReversedBall oN i) {f : Space → Space} (hf : ContDiff ℝ ∞ f)
    (hinj : Function.Injective f)
    (hp : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) f) :
    IsReversedBall oN (i ∘ f) where
  contMDiff := h.contMDiff.comp hf.contMDiff
  injective := h.injective.comp hinj
  reverses x := (h.reverses (f x)).comp (hp x) (h.contMDiff.mdifferentiableAt (by simp))
    (hf.contMDiff.mdifferentiableAt (by simp))

/-- A ball, scaled. -/
theorem smul (h : IsReversedBall oN i) {r : ℝ} (hr : 0 < r) :
    IsReversedBall oN fun v => i (r • v) := by
  let A : Space ≃L[ℝ] Space := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  refine h.comp A.contDiff A.injective (Manifold.Orientation.euclidean_preserves_of_det_pos A ?_)
  have hA : (A.toLinearEquiv : Space →ₗ[ℝ] Space) = r • LinearMap.id := rfl
  rw [hA, LinearMap.det_smul, LinearMap.det_id, mul_one]
  exact pow_pos hr _

end IsReversedBall

/-- **Reversed balls exist** in every open set with a point in it. -/
theorem exists_isReversedBall (oN : Manifold.Orientation (𝓡 3) N) {O : Set N} (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ i, IsReversedBall oN i ∧ range i ⊆ O := by
  obtain ⟨x, hx⟩ := hne
  let U : Opens N := ⟨O, hO⟩
  obtain ⟨j, hj, hinj, -⟩ := Manifold.exists_ballChart (E := Space) (⟨x, hx⟩ : U)
  have hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Subtype.val ∘ j) := fun v =>
    IsLocalDiffeomorphAt.comp _ _ (hj v) (Manifold.isLocalDiffeomorph_subtype_val U (j v))
  have hii : Function.Injective (Subtype.val ∘ j) := Subtype.val_injective.comp hinj
  have hr : range (Subtype.val ∘ j) ⊆ O := by
    rintro _ ⟨v, rfl⟩
    exact (j v).2
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg (Manifold.Orientation.euclidean 3) oN
    (n := ∞) (by simp) isPreconnected_univ fun v _ => hi v with h | h
  · obtain ⟨T, hT, hTr, -⟩ := exists_topMirror
    refine ⟨(Subtype.val ∘ j) ∘ T, ⟨hi.contMDiff.comp hT.contMDiff, hii.comp T.injective,
      fun v => ?_⟩, (range_comp_subset_range _ _).trans hr⟩
    exact (h (T v) (mem_univ _)).neg.comp (hTr v)
      (hi.contMDiff.mdifferentiableAt (by simp)) (hT.contMDiff.mdifferentiableAt (by simp))
  · exact ⟨_, ⟨hi.contMDiff, hii, fun v => h v (mem_univ v)⟩, hr⟩

end FurtherTheorems.HomologySphereFiltration

end
