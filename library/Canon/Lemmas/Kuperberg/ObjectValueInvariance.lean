/-
Values of framed 3-manifolds for a Hopf object: diffeomorphisms and the 3-sphere.
-/
import Canon.Lemmas.Hennings.TypedValueInvariance
import Canon.Lemmas.Kuperberg.FramedSphere
import Canon.Lemmas.Kuperberg.ObjectCode
import Canon.Lemmas.Kuperberg.ObjectDiagramValue
import Canon.Lemmas.Kuperberg.ObjectFramedValue
import Canon.Lemmas.Kuperberg.PresentedSphere

/-!
# Values of framed 3-manifolds: diffeomorphisms and the 3-sphere

Two parts of Kuperberg's Theorem 4.1 which need no move of a diagram, for integrals with values in
the unit object.

## Main results

* `Kuperberg.Integrals.IsFramedValue.map_diffeomorph`: values are carried by diffeomorphisms.
* `Kuperberg.Integrals.IsFramedValue.quatFrame`: the 3-sphere with the quaternion framing has
  the value `1`.
-/

open CategoryTheory MonoidalCategory Metric
open scoped Manifold ContDiff

universe v u

namespace Kuperberg

namespace Integrals.IsFramedValue

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H : C} [HopfObj H] {P : Integrals H} {k : Type*} [Field k] [Linear k C]
  {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B'}
  {M M' : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [T2Space M'] [ChartedSpace B' M'] [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {G : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q} {z : k}

/-- An orientation preserving diffeomorphism which carries the frame field `F` to `G` carries
the values of `F` to values of `G`. -/
theorem map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) (h : P.IsFramedValue k o F z) :
    P.IsFramedValue k o' G z :=
  AdditionalLemmas.Hennings.isFramedValue_map_diffeomorph φ hφ hG h

/-- The 3-sphere with the quaternion framing has the value `1`: its diagram of genus zero has no
circles and presents this framing. -/
theorem quatFrame :
    P.IsFramedValue k (Manifold.sphereOrientation 3) Manifold.quatFrame 1 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hcode := isFramedHeegaardCode_sphere Fin.elim0 Fin.elim0 (X := Fin 0) Fin.elim0 Fin.elim0
    Fin.elim0 Fin.elim0
  exact isFramedValue_iff.2 ⟨Manifold.quatFrame, 0, _, _, Fin.elim0, Fin.elim0,
    Manifold.FramingHomotopic.refl Manifold.isFraming_quatFrame,
    isPresented_sphere Fin.elim0 Fin.elim0, isDiagramValue_iff.2 ⟨inferInstance, inferInstance, 0,
      Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, hcode, P.isCodeValue_typed_iff.2 ⟨.refl _,
        Fin.elim0, Fin.elim0, fun i => i.elim0, fun j => j.elim0,
        (one_smul k _).trans (P.contraction_nil_nil _ _).symm⟩⟩⟩

end Integrals.IsFramedValue

end Kuperberg
