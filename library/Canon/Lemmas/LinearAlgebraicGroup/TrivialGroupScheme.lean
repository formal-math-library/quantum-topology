import Canon.AlgebraicGeometry.Group.Linear.Torus
import Canon.AlgebraicGeometry.Group.Unipotent
import Canon.Lemmas.AlgebraicGroup.DerivedSeries
import Canon.Lemmas.AlgebraicGroup.Trivial
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.Topology.Connected.Clopen

/-!
# The trivial affine group scheme and the smoothness of `𝔾_m`

The one-point group functor `R ↦ 1` over a field (`Canon.Lemmas.AlgebraicGroup.Trivial`) is an
affine group scheme that is solvable and its own derived subgroup; it sits in every affine group
scheme as a smooth connected normal subgroup.  The multiplicative group over a field is smooth.

These facts serve counter-proofs about semisimple groups: a definition that only asks for *some*
solvable smooth connected normal subgroup to be trivial is met by every smooth group, through the
unit subgroup.
-/

universe u

open CategoryTheory TensorProduct AlgebraicGeometry.FunctorOfPoints
open AlgebraicGeometry.AffineGroupScheme

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.TrivialGroupScheme

variable (K : Type u) [Field K]

/-- The unit subgroup `1 → G` as a smooth connected normal subgroup. -/
def unitSubgroup (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable] :
    SmoothConnectedNormalSubgroup G where
  group := trivialGroup K
  ι := unitHom K G
  isClosedEmbedding := isClosedEmbedding_unitHom K G
  isSmooth := isSmooth_trivialGroup K
  isConnected := isConnected_trivialGroup K
  normal R := by
    have : ((unitHom K G).app R).hom.range = ⊥ := MonoidHom.range_one
    rw [this]
    infer_instance

/-- The unit subgroup has trivial image on every algebra. -/
theorem range_unitSubgroup_ι (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] (R : CommAlgCat.{u} K) :
    (((unitSubgroup K G).ι.app R).hom).range = ⊥ :=
  MonoidHom.range_one

/-- The trivial group is its own derived subgroup. -/
theorem isDerivedSubgroup_id_trivialGroup : IsDerivedSubgroup (𝟙 (trivialGroup K)) := by
  refine ⟨isClosedEmbedding_id _, isSmooth_trivialGroup K, ?_⟩
  have : Subsingleton ((trivialGroup K).obj (.of K (AlgebraicClosure K))) :=
    inferInstanceAs (Subsingleton PUnit)
  exact (Subgroup.eq_bot_of_subsingleton (H := _)).trans
    (Subgroup.eq_bot_of_subsingleton (H := _)).symm

/-- The trivial group over a field is solvable: it is smooth and commutative. -/
theorem isSolvable_trivialGroup : IsSolvable (trivialGroup K) :=
  isSolvable_of_comm (isSmooth_trivialGroup K) fun _ _ _ => Subsingleton.elim (α := PUnit) _ _

/-- `𝔾_m` is smooth: `K̄ ⊗_K K[ℤ] ≅ K̄[ℤ]` is reduced. -/
theorem isSmooth_multiplicativeGroup : IsSmooth (multiplicativeGroup K) := by
  let e := CommAlgCat.algEquivOfIso (multiplicativeGroupCorepresentableBy K).isoCoreprX
  refine ⟨Algebra.FiniteType.equiv
    (inferInstanceAs (Algebra.FiniteType K (MonoidAlgebra K (Multiplicative ℤ)))) e, ?_⟩
  have : Algebra.IsGeometricallyReduced K (MonoidAlgebra K (Multiplicative ℤ)) := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (MonoidAlgebra.scalarTensorEquiv K (AlgebraicClosure K))
      (MonoidAlgebra.scalarTensorEquiv K (AlgebraicClosure K)).injective
  exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective

end AlgebraicGeometry.AffineGroupScheme.TrivialGroupScheme
