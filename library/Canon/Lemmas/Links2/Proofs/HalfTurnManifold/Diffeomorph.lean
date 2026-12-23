/-
The half-turn manifold: the space used in the proofs and the official one.
-/
import Canon.Lemmas.Manifold.HalfTurn
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Published2.HalfTurnManifold.Metric
import Canon.Published2.HalfTurnManifold.Orientation

/-!
# The half-turn manifold

In the proofs and officially the half-turn manifold is the quotient of the torus `ℝ³ / ℤ³` by the
involution `(x, y, z) ↦ (x + 1/2, -y, -z)`, with smooth structures that are constructed in different
ways. The two are diffeomorphic, by the map induced by the identity of the torus, and this
diffeomorphism preserves the metrics and the orientations.

## Main definitions and results

* `Published2.Links.HalfTurnManifold.diffeomorph`: the diffeomorphism.
* `Published2.Links.HalfTurnManifold.inner_diffeomorph`: it is an isometry.
* `Published2.Links.HalfTurnManifold.preserves_diffeomorph`: it preserves the orientations.
-/

open Function
open _root_.Manifold (FlatTorus HalfTurn)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.HalfTurnManifold

/-- The involutions of the torus agree. -/
private theorem involution_eq (q : FlatTorus 3) :
    Published2.HalfTurnManifold.involution q = FlatTorus.halfTurn q :=
  funext fun i => by fin_cases i <;> rfl

/-- The map of the quotients induced by the identity of the torus. -/
private def toSpace : HalfTurn → Published2.HalfTurnManifold.Space :=
  Quotient.lift (fun q : FlatTorus 3 => Quotient.mk _ q) fun q _ h =>
    Published2.HalfTurnManifold.mk_eq_mk_iff.2 <| (HalfTurn.mk_eq_mk_iff.1 (Quotient.sound h)).imp
      Eq.symm fun h => (involution_eq q).trans h.symm

private theorem bijective_toSpace : Bijective toSpace := by
  refine ⟨fun x y h => ?_, fun p => ?_⟩
  · obtain ⟨q, rfl⟩ := HalfTurn.mk_surjective x
    obtain ⟨q', rfl⟩ := HalfTurn.mk_surjective y
    exact HalfTurn.mk_eq_mk_iff.2 <| (Published2.HalfTurnManifold.mk_eq_mk_iff.1 h).imp Eq.symm
      fun h => h.symm.trans (involution_eq q)
  · obtain ⟨q, rfl⟩ := Quotient.mk_surjective p
    exact ⟨HalfTurn.mk q, rfl⟩

private theorem isLocalDiffeomorph_toSpace : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ toSpace := fun x => by
  obtain ⟨z, rfl⟩ := HalfTurn.proj_surjective x
  exact _root_.Manifold.isLocalDiffeomorphAt_of_comp_right (HalfTurn.isLocalDiffeomorph_proj ∞ z)
    (Published2.HalfTurnManifold.isLocalDiffeomorph_proj ∞ z)

/-- The half-turn manifold of the proofs is diffeomorphic to the official one, by the map induced by
the identity of the torus. -/
def diffeomorph : HalfTurn ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Published2.HalfTurnManifold.Space :=
  isLocalDiffeomorph_toSpace.diffeomorphOfBijective bijective_toSpace

/-- The diffeomorphism commutes with the projections from `ℝ³`. -/
@[simp] theorem diffeomorph_proj (z : EuclideanSpace ℝ (Fin 3)) :
    diffeomorph (HalfTurn.proj z) = Published2.HalfTurnManifold.proj z := rfl

/-- The differential of the diffeomorphism on the image of a vector of `ℝ³`. -/
private theorem mfderiv_diffeomorph (z v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) diffeomorph (HalfTurn.proj z) (mfderiv (𝓡 3) (𝓡 3) HalfTurn.proj z v) =
      mfderiv (𝓡 3) (𝓡 3) Published2.HalfTurnManifold.proj z v :=
  (congrArg (· v) (mfderiv_comp z (diffeomorph.mdifferentiable (by simp) _)
    ((HalfTurn.contMDiff_proj ∞).mdifferentiableAt (by simp)))).symm

/-- **The metric.** The diffeomorphism is an isometry for the metric used in the proofs and the
official one. -/
theorem inner_diffeomorph (x : HalfTurn) (v w : TangentSpace (𝓡 3) x) :
    Published2.HalfTurnManifold.metric.inner (diffeomorph x)
      (mfderiv (𝓡 3) (𝓡 3) diffeomorph x v) (mfderiv (𝓡 3) (𝓡 3) diffeomorph x w) =
        HalfTurn.metric.inner x v w := by
  obtain ⟨z, rfl⟩ := HalfTurn.proj_surjective x
  have hL := HalfTurn.isDeckLinear_mfderiv_proj z
  have h := Published2.HalfTurnManifold.existsUnique_metric.choose_spec.1 z
    (mfderiv (𝓡 3) (𝓡 3) HalfTurn.proj z v) (mfderiv (𝓡 3) (𝓡 3) HalfTurn.proj z w)
  have key (u : EuclideanSpace ℝ (Fin 3)) : mfderiv (𝓡 3) (𝓡 3) diffeomorph (HalfTurn.proj z) u =
      mfderiv (𝓡 3) (𝓡 3) Published2.HalfTurnManifold.proj z
        (mfderiv (𝓡 3) (𝓡 3) HalfTurn.proj z u) :=
    (congrArg (mfderiv (𝓡 3) (𝓡 3) diffeomorph (HalfTurn.proj z)) (hL.apply_apply u)).symm.trans
      (mfderiv_diffeomorph z _)
  refine (congrArg₂ (fun a b => Published2.HalfTurnManifold.metric.inner _ a b) (key v)
    (key w)).trans (h.trans (hL.inner_map_map v w))

/-- **The orientation.** The diffeomorphism carries the orientation used in the proofs to the
official one. -/
theorem preserves_diffeomorph :
    HalfTurn.orientation.Preserves Published2.HalfTurnManifold.orientation diffeomorph := by
  intro x
  obtain ⟨z, rfl⟩ := HalfTurn.proj_surjective x
  refine .of_comp_right (o := _root_.Manifold.Orientation.euclidean 3) (j := HalfTurn.proj) ?_
    (Published2.HalfTurnManifold.existsUnique_orientation.choose_spec.1 z)
    (diffeomorph.mdifferentiable (by simp) _)
    ((HalfTurn.contMDiff_proj ∞).mdifferentiableAt (by simp))
  obtain h | h := HalfTurn.isDeckLinear_mfderiv_proj z
  · refine _root_.Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl h ?_
    simp
  · refine _root_.Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl h ?_
    exact HalfTurn.det_rot.symm ▸ one_pos

end Published2.Links.HalfTurnManifold
