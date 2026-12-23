/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantisationTheory.SurfaceCorrespondence.Dimensions
import Canon.Lemmas.FurtherProofs.PushForward.Tubes

/-!
# The normal spaces of a surface as representations

The groups act by linear maps on the normal spaces of the push-forward of a surface, which are
finite-dimensional topological vector spaces.
-/

noncomputable section

open QuantisationTheory.SurfaceCorrespondence

namespace KTheory

section general

variable {G' G X : Type*} [Group G'] [Group G] [TopologicalSpace G'] [TopologicalSpace G]
  [AddCommGroup X] [Module ℝ X]

instance WithTrivialAction.instDistribMulAction : DistribMulAction G (WithTrivialAction G X) where
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

instance WithTrivialAction.instSMulCommClass : SMulCommClass G ℝ (WithTrivialAction G X) :=
  ⟨fun _ _ _ => rfl⟩

instance WithTrivialAction.instIsTopologicalAddGroup [TopologicalSpace X]
    [IsTopologicalAddGroup X] : IsTopologicalAddGroup (WithTrivialAction G X) :=
  ‹IsTopologicalAddGroup X›

instance WithTrivialAction.instContinuousSMulReal [TopologicalSpace X] [ContinuousSMul ℝ X] :
    ContinuousSMul ℝ (WithTrivialAction G X) :=
  ‹ContinuousSMul ℝ X›

instance WithTrivialAction.instFiniteDimensional [FiniteDimensional ℝ X] :
    FiniteDimensional ℝ (WithTrivialAction G X) :=
  ‹FiniteDimensional ℝ X›

variable {φ : G' →ₜ* G}

instance Along.instDistribMulAction [DistribMulAction G X] : DistribMulAction G' (Along φ X) where
  smul_zero g := smul_zero (A := X) (φ g)
  smul_add g x y := smul_add (A := X) (φ g) x.out y.out

instance Along.instSMulCommClass [DistribMulAction G X] [SMulCommClass G ℝ X] :
    SMulCommClass G' ℝ (Along φ X) :=
  ⟨fun g c x => show φ g • c • x.out = c • φ g • x.out from smul_comm _ _ _⟩

instance Along.instIsTopologicalAddGroup [TopologicalSpace X] [IsTopologicalAddGroup X] :
    IsTopologicalAddGroup (Along φ X) :=
  ‹IsTopologicalAddGroup X›

instance Along.instContinuousSMulReal [TopologicalSpace X] [ContinuousSMul ℝ X] :
    ContinuousSMul ℝ (Along φ X) :=
  ‹ContinuousSMul ℝ X›

instance Along.instFiniteDimensional [FiniteDimensional ℝ X] : FiniteDimensional ℝ (Along φ X) :=
  ‹FiniteDimensional ℝ X›

end general

section matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}

instance : DistribMulAction G (MatrixConj G) where
  smul_zero g := show toMatrix G g * 0 * star (toMatrix G g) = 0 by rw [mul_zero, zero_mul]
  smul_add g A B := show toMatrix G g * (A.out + B.out) * star (toMatrix G g) =
    toMatrix G g * A.out * star (toMatrix G g) + toMatrix G g * B.out * star (toMatrix G g) by
      rw [mul_add, add_mul]

instance : SMulCommClass G ℝ (MatrixConj G) :=
  ⟨fun g c A => show toMatrix G g * (c • A.out) * star (toMatrix G g) =
    c • (toMatrix G g * A.out * star (toMatrix G g)) by rw [mul_smul_comm, smul_mul_assoc]⟩

instance : IsTopologicalAddGroup (MatrixConj G) :=
  inferInstanceAs (IsTopologicalAddGroup (Matrix n n ℂ))

instance : ContinuousSMul ℝ (MatrixConj G) :=
  inferInstanceAs (ContinuousSMul ℝ (Matrix n n ℂ))

instance : DistribMulAction G (AdjointSpace G) where
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g A B := Subtype.ext (smul_add g A.out B.out)

instance : SMulCommClass G ℝ (AdjointSpace G) :=
  ⟨fun g c A => Subtype.ext (smul_comm g c A.out)⟩

instance : IsTopologicalAddGroup (AdjointSpace G) :=
  inferInstanceAs (IsTopologicalAddGroup (adjointSubspace G))

instance : ContinuousSMul ℝ (AdjointSpace G) :=
  inferInstanceAs (ContinuousSMul ℝ (adjointSubspace G))

namespace ConjugationTwisting.SlotMatrices

variable {g p m : ℕ}

instance : DistribMulAction (Fin (m + 1) → G) (SlotMatrices G g p m) where
  smul_zero u := funext fun s => show toMatrix G (u 0) * 0 * star (toMatrix G (u (slotEnd s))) = 0 by
    rw [mul_zero, zero_mul]
  smul_add u A B := funext fun s =>
    show toMatrix G (u 0) * (A.out s + B.out s) * star (toMatrix G (u (slotEnd s))) =
      toMatrix G (u 0) * A.out s * star (toMatrix G (u (slotEnd s))) +
        toMatrix G (u 0) * B.out s * star (toMatrix G (u (slotEnd s))) by rw [mul_add, add_mul]

instance : SMulCommClass (Fin (m + 1) → G) ℝ (SlotMatrices G g p m) :=
  ⟨fun u c A => funext fun s =>
    show toMatrix G (u 0) * (c • A.out s) * star (toMatrix G (u (slotEnd s))) =
      c • (toMatrix G (u 0) * A.out s * star (toMatrix G (u (slotEnd s)))) by
        rw [mul_smul_comm, smul_mul_assoc]⟩

instance : IsTopologicalAddGroup (SlotMatrices G g p m) :=
  inferInstanceAs (IsTopologicalAddGroup (SurfaceSlot g p m → MatrixConj G))

instance : ContinuousSMul ℝ (SlotMatrices G g p m) :=
  inferInstanceAs (ContinuousSMul ℝ (SurfaceSlot g p m → MatrixConj G))

instance : FiniteDimensional ℝ (SlotMatrices G g p m) :=
  inferInstanceAs (FiniteDimensional ℝ (SurfaceSlot g p m → MatrixConj G))

end ConjugationTwisting.SlotMatrices

end matrix

namespace ConjugationTwisting

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {g p m d : ℕ}

-- the search for the actions passes through the instances of matrices
set_option synthInstance.maxHeartbeats 400000

instance : DistribMulAction (Fin (m + 1) → G) (IncomingTube G p m d) :=
  inferInstance

instance : SMulCommClass (Fin (m + 1) → G) ℝ (IncomingTube G p m d) :=
  ⟨fun u c v => funext fun i => smul_comm (u 0) c (v.out i)⟩

instance : DistribMulAction (Fin (m + 1) → G) (SourceNormal G g p m d) :=
  inferInstance

instance : SMulCommClass (Fin (m + 1) → G) ℝ (SourceNormal G g p m d) :=
  inferInstance

instance : DistribMulAction (Fin (m + 1) → G) (TargetNormal G g p m d) :=
  inferInstance

instance : SMulCommClass (Fin (m + 1) → G) ℝ (TargetNormal G g p m d) :=
  inferInstance

instance : SMulCommClass (Fin (m + 1) → G) ℝ
    (IncomingTube G p m d × SourceNormal G g p m d) :=
  inferInstance

end ConjugationTwisting

end KTheory
