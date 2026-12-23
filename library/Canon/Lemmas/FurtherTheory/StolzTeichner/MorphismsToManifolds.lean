import Canon.Lemmas.FurtherTheory.StolzTeichner.OrdinaryManifold
import Canon.Manifold.ModelChange
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Smooth maps to a manifold as morphisms of ringed spaces

A smooth map from a supermanifold to a manifold `X` is given by its pullback of global functions.
Such maps are the morphisms of ringed spaces to `X` with its sheaf of smooth complex functions,
whatever the model space of `X` is.

## Main results

* `FurtherTheory.CSManifold.SmoothMap.bijective_push`: the smooth maps to diffeomorphic manifolds.
* `FurtherTheory.CSManifold.SmoothMap.exists_bijective_push_toSmoothMap`: the comparison.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory.CSManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y]
  [SecondCountableTopology Y]

/-- The smooth maps to a manifold correspond to those to a diffeomorphic one. -/
theorem SmoothMap.bijective_push (S : CSManifold.{u}) (φ : Y ≃ₘ⟮J, I⟯ X) :
    Function.Bijective fun u : SmoothMap S J Y => u.push (I := I) (X := X) φ := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun v => v.push (I := J) (X := Y) φ.symm, fun u => ?_, fun v => ?_⟩
  · refine SmoothMap.ext (AlgHom.ext fun a => congrArg u.pullback (ContMDiffMap.ext fun y => ?_))
    exact congrArg a (φ.symm_apply_apply y)
  · refine SmoothMap.ext (AlgHom.ext fun a => congrArg v.pullback (ContMDiffMap.ext fun x => ?_))
    exact congrArg a (φ.apply_symm_apply x)

/-- The smooth maps to a manifold `X` with any model space are the morphisms of ringed spaces to the
supermanifold of odd dimension zero that `X`, in Euclidean charts, is with its smooth functions. -/
theorem SmoothMap.exists_bijective_push_toSmoothMap (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (X : Type u) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    [SecondCountableTopology X] :
    ∃ (X' : Type u) (_ : TopologicalSpace X')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (finrank ℝ E))) X')
      (_ : IsManifold (𝓡 (finrank ℝ E)) ∞ X') (_ : T2Space X') (_ : SecondCountableTopology X')
      (φ : X' ≃ₘ⟮𝓡 (finrank ℝ E), I⟯ X), ∀ S : CSManifold.{u},
      Function.Bijective fun f : Hom S (ofManifold (finrank ℝ E) X') =>
        f.toSmoothMap.push (I := I) (X := X) φ := by
  obtain ⟨ψ, hψ, hψ', hs⟩ : ∃ ψ : OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin (finrank ℝ E))),
      ContMDiffOn I (𝓡 (finrank ℝ E)) ∞ ψ ψ.source ∧
        ContMDiffOn (𝓡 (finrank ℝ E)) I ∞ ψ.symm ψ.target ∧ ∀ x, x ∈ ψ.source :=
    ⟨(I.toHomeomorph.trans (toEuclidean (E := E)).toHomeomorph).toOpenPartialHomeomorph,
      Manifold.contMDiffOn_of_model_eq (OpenPartialHomeomorph.continuousOn _)
        (toEuclidean (E := E)).contDiff.contDiffOn (Set.subset_univ _) fun _ _ => rfl,
      Manifold.contMDiffOn_of_model_eq (OpenPartialHomeomorph.continuousOn_symm _)
        (toEuclidean (E := E)).symm.contDiff.contDiffOn (Set.subset_univ _)
        fun x _ => I.toHomeomorph.apply_symm_apply ((toEuclidean (E := E)).symm x),
      fun _ => trivial⟩
  have := Manifold.ModelChange.isManifold I (𝓡 (finrank ℝ E)) hψ hψ' X fun _ => hs _
  let φ := (Manifold.ModelChange.diffeomorph I (𝓡 (finrank ℝ E)) hψ hψ' X fun _ => hs _).symm
  exact ⟨_, inferInstance, inferInstance, this, inferInstance, inferInstance, φ,
    fun S => (bijective_push S φ).comp Hom.bijective_toSmoothMap⟩

end FurtherTheory.CSManifold

end
