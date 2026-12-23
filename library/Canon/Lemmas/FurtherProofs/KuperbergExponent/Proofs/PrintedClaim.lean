/-
The claim of Kuperberg's Theorem 4.1 with the exponent of the antipode as printed.
-/
import Canon.Hopf.FGObject
import Canon.Kuperberg.Invariant
import Canon.Lemmas.FurtherProofs.KuperbergExponent.Proofs.ForcedExponent
import Canon.Lemmas.TensorCat.VecSpherical
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.LensSpace
import Canon.TensorCat.Pivotal
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.LinearAlgebra.Trace

/-!
# The exponent printed in Kuperberg's rule gives no invariant of framed 3-manifolds

Kuperberg's rule attaches a scalar to a framed Heegaard diagram and a Hopf object. In print a
crossing carries the power `n = 2 (θ_l - θ_u) - 1/2` of the antipode, and the claim is that the
scalar is the same for all diagrams of a framed 3-manifold. With this exponent, and rotations that
are counted from just after the base points, the claim, as we read and formalise it, fails in Lean.

**The witness** is the 3-sphere with the quaternion framing, for Sweedler's algebra over the
rational numbers. A diagram without circles gives the scalar `1`. A diagram with one crossing gives
`-1`. The source shows in a figure in which order the crossings of a circle are taken. Here there is
nothing to order, so the claim, as we formalise it, fails in Lean for every order.

**What is at fault** is the sign of `1/2`. The step of the source's proof that removes a digon
(p. 31) has the powers `𝒮 ^ (2 n + 1)` and `𝒮 ^ (2 n)` at its two crossings; they need the exponent
`2 (θ_l - θ_u) + 1/2`. This is the exponent of the library's rule, and the only one with which the
claim is true, by `FurtherProofs.KuperbergExponent.existsUnique_isShiftedValue_iff`.

## Main results

* `FurtherProofs.KuperbergExponent.not_isFramedValue_invariant_as_printed`: **the printed claim, as we read and
  formalise it, fails in Lean.** The two values are `FurtherProofs.KuperbergExponent.isShiftedValue_one_and_neg_one`.
-/

open CategoryTheory MonoidalCategory Hopf Kuperberg
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergExponent

/-- **The printed claim, as we read and formalise it, fails in Lean.** It is not true that, for every Hopf object with integrals,

1. every framed closed connected oriented 3-manifold has exactly one value by the printed rule;
2. the values are kept by orientation-preserving diffeomorphisms which carry the one framing to one
   homotopic to the other;
3. over vector spaces the 3-sphere has a framing with the value `1`, real projective 3-space has one
   with the value `Tr(S)`, and for an involutory Hopf algebra whose dimension is not zero in the
   field the values are those of the invariant for involutory Hopf algebras.

The first part, as we formalise it, fails in Lean for Sweedler's algebra, whatever the order `r`, `r'` of the crossings on the
circles, and not for want of a value: the 3-sphere has the two values of
`FurtherProofs.KuperbergExponent.isShiftedValue_one_and_neg_one`. -/
theorem not_isFramedValue_invariant_as_printed (r r' : Bool) :
    ¬ ∀ {k : Type} [Field k] {C : Type 1} [Category.{0} C] [MonoidalCategory C]
      [SymmetricCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C]
      [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
      (_ : Function.Bijective fun a : k => a • 𝟙 (𝟙_ C)) (H : C) [HopfObj H] (P : Integrals H),
      (∀ {B : Type} [TopologicalSpace B] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B)
          (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
          [ChartedSpace B M] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
          [ConnectedSpace M] (o : Manifold.Orientation I M)
          (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p),
          Manifold.IsFraming o F → ∃! z : k, IsShiftedValue P k 0 r r' o F z) ∧
        (∀ {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
          (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B)
          (I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B')
          (M M' : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
          [TopologicalSpace M'] [T2Space M'] [ChartedSpace B' M'] [IsManifold I' ∞ M']
          (o : Manifold.Orientation I M) (o' : Manifold.Orientation I' M')
          (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
          (G F' : (p : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' p)
          (φ : M ≃ₘ^∞⟮I, I'⟯ M'),
          o.Preserves o' φ → (∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) →
          Manifold.FramingHomotopic o' G F' →
          ∀ z : k, IsShiftedValue P k 0 r r' o F z ↔ IsShiftedValue P k 0 r r' o' F' z) ∧
        ∀ (A : Type) [Ring A] [HopfAlgebra k A] [Module.Finite k A]
          (Q : Integrals (Hopf.fgObject k A).X),
          (∃ F : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
              EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
            Manifold.IsFraming (Manifold.sphereOrientation 3) F ∧
              IsShiftedValue Q k 0 r r' (Manifold.sphereOrientation 3) F 1) ∧
          (∀ {B : Type} [TopologicalSpace B]
              (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B) (M : Type)
              [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace B M]
              [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]
              (o : Manifold.Orientation I M), Nonempty (M ≃ₜ Manifold3.LensSpace 2 1) →
              ∃ F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p,
                Manifold.IsFraming o F ∧
                  IsShiftedValue Q k 0 r r' o F (LinearMap.trace k A (HopfAlgebra.antipode k))) ∧
          (Hopf.IsInvolutory k A → (Module.finrank k A : k) ≠ 0 →
            ∀ {B : Type} [TopologicalSpace B]
              (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B) (M : Type)
              [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace B M]
              [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]
              (o : Manifold.Orientation I M)
              (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p),
              Manifold.IsFraming o F →
              ∀ z : k, IsShiftedValue Q k 0 r r' o F z ↔ IsValue k A o z) := by
  intro h
  obtain ⟨_, -⟩ := TensorCat.fgModuleCat_exists_pivotalCategory (K := ℚ)
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have := connectedSpace_sphere
  obtain ⟨h1, h2⟩ := isShiftedValue_one_and_neg_one r r'
  exact absurd (((h Hopf.smul_id_tensorUnit_bijective _ (sweedlerIntegrals ℚ)).1 _ _ _ _
    Manifold.isFraming_quatFrame).unique h1 h2) (by norm_num)

end FurtherProofs.KuperbergExponent

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
