/-
Scalar weight systems of irreducible representations of metrised Lie superalgebras.
-/
import Canon.Lemmas.Links2.Proofs.LieSuper.CoefficientWeight
import Canon.LieSuper.ScalarWeightSystem
import Canon.Other.Proofs.FiniteType.LieWeightSystem.Jacobi

/-!
# Scalar weight systems of representations

An irreducible representation of a metrised Lie superalgebra sends the value of a closed Jacobi
diagram to a multiple of the identity, and the multiples form the scalar weight system of the
representation.  The proofs define it for every representation on a super vector space that is not
zero; the official notion is the case of an irreducible representation, written in matrices.

## Main statements

* `Published2.Links.CoefficientWeight.isScalarWeightSystem_iff`: for irreducible representations the
  two notions agree, in every homogeneous basis.
* `Published2.Links.CoefficientWeight.isClosedScalarWeightSystem_iff`: the notion of the proofs in
  terms of the official universal weight system, for every representation.
-/

noncomputable section

namespace Published2.Links.CoefficientWeight

open _root_.Jacobi Canon.FiniteType Links.Jacobi

variable {K L V : Type*} [Field K] [AddCommGroup L] [Module K L]
  {g : Canon.FiniteType.LieSuperalgebra K L} {B : LinearMap.BilinForm K L}
  [AddCommGroup V] [Module K V] {G : SuperGrading K V} (ρ : g.Representation G)
  {κ : Type*} [Fintype κ] [DecidableEq κ] {ε : κ → ZMod 2} {u : Module.Basis κ K V}

/-- The matrix of the action of an element of the universal enveloping superalgebra is its image
under the homomorphism that extends the matrix representation. -/
theorem toMatrix_envelopingAction
    (h : (SuperLie.toOfficial g).IsRepresentation ε (matrixMap ρ u))
    (x : LieSuper.UniversalEnveloping (SuperLie.toOfficial g)) :
    LinearMap.toMatrixAlgEquiv u (envelopingAction ρ x) = h.envelopingMap x := by
  refine AlgHom.congr_fun (φ₁ := (LinearMap.toMatrixAlgEquiv u).toAlgHom.comp (envelopingAction ρ))
    (LieSuper.UniversalEnveloping.hom_ext (LinearMap.ext fun x => ?_)) x
  refine Eq.trans ?_ (LieSuperalgebraB.envelopingMap_ι h x).symm
  exact congrArg (LinearMap.toMatrixAlgEquiv u) (envelopingAction_ι ρ x)

variable [FiniteDimensional K L] [CharZero K]

/-- A linear form is a scalar weight system in the proofs exactly if the values of the official
universal weight system act on the representation as its multiples of the identity. -/
theorem isClosedScalarWeightSystem_iff (w : ClosedSpace K →ₗ[K] K) :
    ρ.IsClosedScalarWeightSystem B (w ∘ₗ (closedSpaceEquiv K).toLinearMap) ↔
      g.IsMetric B ∧ Nontrivial V ∧ ∀ x, envelopingAction ρ
        ((SuperLie.toOfficial g).closedUniversalWeightSystem B x) = w x • 1 := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  refine ⟨fun ⟨hB, hV, h⟩ => ⟨hB, hV, fun x => ?_⟩, fun ⟨hB, hV, h⟩ => ⟨hB, hV, fun D hD φ => ?_⟩⟩
  · refine LinearMap.congr_fun (f := (envelopingAction ρ).toLinearMap ∘ₗ
      (SuperLie.toOfficial g).closedUniversalWeightSystem B) (g := w.smulRight 1) ?_ x
    refine ((closedSpaceEquiv K).eq_comp_toLinearMap_iff _ _).1 (JacobiModule.linearMap_ext
      fun D hD => ?_)
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_)
    rw [map_sub, sub_eq_zero]
    refine (coefficientWeight_eq ρ hB φ _).symm.trans ((coefficientWeight_mk hB ρ φ D hD).trans ?_)
    refine (h D hD φ).trans ?_
    simp
  · refine (coefficientWeight_mk hB ρ φ D hD).symm.trans ((coefficientWeight_eq ρ hB φ _).trans ?_)
    rw [h, map_smul, smul_eq_mul]
    rfl

/-- **Scalar weight systems agree**: a linear form on the official space of closed diagrams is the
scalar weight system of the matrices of a representation exactly if the representation is
irreducible and the form is its scalar weight system in the sense of the proofs. -/
theorem isScalarWeightSystem_iff (hu : ∀ i, u i ∈ G.part (ε i))
    (w : ClosedSpace K →ₗ[K] K) :
    (SuperLie.toOfficial g).IsScalarWeightSystem B ε (matrixMap ρ u) w ↔
      LieSuperalgebraB.IsIrreducible ε (matrixMap ρ u) ∧
        ρ.IsClosedScalarWeightSystem B (w ∘ₗ (closedSpaceEquiv K).toLinearMap) := by
  have hr := isRepresentation_matrixMap ρ hu
  have h₁ : ∀ x, hr.envelopingMap ((SuperLie.toOfficial g).closedUniversalWeightSystem B x) =
      w x • 1 ↔ envelopingAction ρ
        ((SuperLie.toOfficial g).closedUniversalWeightSystem B x) = w x • 1 := fun x => by
    rw [← toMatrix_envelopingAction, ← (LinearMap.toMatrixAlgEquiv u).injective.eq_iff, map_smul,
      map_one]
  rw [isClosedScalarWeightSystem_iff, SuperLie.isMetric_iff]
  simp only [← h₁]
  constructor
  · rintro ⟨hB, hi, _, h⟩
    have := hi.1
    refine ⟨hi, hB, u.repr.toEquiv.nontrivial, fun x => ?_⟩
    refine LinearMap.congr_fun (f := hr.envelopingMap.toLinearMap ∘ₗ
      (SuperLie.toOfficial g).closedUniversalWeightSystem B) (g := w.smulRight 1)
        (TangleSpace.hom_ext fun T => ?_) x
    exact h T
  · exact fun ⟨hi, hB, _, h⟩ => ⟨hB, hi, hr, fun T => h _⟩

end Published2.Links.CoefficientWeight

end
