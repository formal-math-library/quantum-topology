/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.Twisting
import Canon.Lemmas.KTheory.EquivariantTrace
import Mathlib.LinearAlgebra.Trace

/-!
# Classes in twisted equivariant `K`-groups

An idempotent section of a twisting that the group leaves fixed gives a class in the twisted
equivariant `K`-group.  When the Hilbert space has finite dimension, the trace of the value at
a frame is a trace on the algebra of sections with a unit adjoined, and gives a homomorphism
from its equivariant `K_0` to `ℂ`.  The class of the free module of rank one is not in the
twisted `K`-group.
-/

open Matrix

namespace KTheory

namespace CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- The action of the group on the sections with a unit adjoined restricts to the action on the
sections by translation. -/
theorem action_inr (g : G) (f : τ.sectionAlgebra) :
    τ.action g (f : Unitization ℂ τ.sectionAlgebra) = (τ.translate g f : τ.sectionAlgebra) := by
  simp only [action, MonoidHom.coe_mk, OneHom.coe_mk, Unitization.lift_apply,
    NonUnitalAlgHom.toAlgHom_apply, Unitization.fst_inr, map_zero, Unitization.snd_inr, zero_add,
    NonUnitalAlgHom.comp_apply, Unitization.inrNonUnitalAlgHom_toFun]

/-- The equivariant idempotent of rank one given by an idempotent section that the group
leaves fixed. -/
def idempotentOfSection (e : τ.sectionAlgebra) (he : e * e = e)
    (hinv : ∀ g, τ.translate g e = e) : EquivariantIdempotent τ.action where
  rank := 1
  rep := 1
  continuous_rep := continuous_const
  matrix := Matrix.of fun _ _ => (e : Unitization ℂ τ.sectionAlgebra)
  isIdempotentElem := Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton]
    simp only [Matrix.of_apply]
    rw [← Unitization.inr_mul, he]
  equivariant g := Matrix.ext fun i j => by
    rw [MonoidHom.one_apply, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul,
      Matrix.mul_one, Matrix.map_apply]
    simp only [Matrix.of_apply]
    rw [action_inr, hinv]

/-- The matrix of the equivariant idempotent of an invariant idempotent section `e` is the `1 × 1`
matrix with entry `e`. -/
theorem idempotentOfSection_matrix (e : τ.sectionAlgebra) (he : e * e = e)
    (hinv : ∀ g, τ.translate g e = e) :
    (τ.idempotentOfSection e he hinv).matrix =
      Matrix.of fun _ _ => (e : Unitization ℂ τ.sectionAlgebra) :=
  rfl

/-- The class of an idempotent section fixed by the group lies in the twisted `K`-group. -/
theorem of_idempotentOfSection_mem_twistedK [IsTopologicalGroup G] [CompactSpace G]
    (e : τ.sectionAlgebra) (he : e * e = e) (hinv : ∀ g, τ.translate g e = e) :
    equivariantK0.of (τ.idempotentOfSection e he hinv) ∈ τ.twistedK := by
  rw [twistedK, AddMonoidHom.mem_ker, augmentation, equivariantK0.map, equivariantK0.lift_of]
  refine equivariantK0.of_eq_zero_of_matrix_eq_zero _ (Matrix.ext fun i j => ?_)
  change Unitization.fstHom ℂ τ.sectionAlgebra (e : Unitization ℂ τ.sectionAlgebra) = 0
  rw [Unitization.fstHom_apply, Unitization.fst_inr]

/-- The class of the free module of rank one over the algebra of sections with a unit adjoined
is not in the twisted `K`-group: its rank is one. -/
theorem of_ofRep_one_notMem_twistedK [IsTopologicalGroup G] [CompactSpace G] :
    equivariantK0.of (EquivariantIdempotent.ofRep τ.action (1 : G →* Matrix (Fin 1) (Fin 1) ℂ)
      continuous_const) ∉ τ.twistedK := by
  rw [twistedK, AddMonoidHom.mem_ker, augmentation, equivariantK0.map, equivariantK0.lift_of]
  intro h
  have h2 := congrArg (equivariantK0.character (1 : G)) h
  rw [equivariantK0.character_of, map_zero] at h2
  have h3 : (1 : Matrix (Fin 1) (Fin 1) (Unitization ℂ τ.sectionAlgebra)).map
      (Unitization.fstHom ℂ τ.sectionAlgebra) = 1 :=
    Matrix.map_one _ (Unitization.fst_zero (R := ℂ) (A := τ.sectionAlgebra))
      (Unitization.fst_one (R := ℂ) (A := τ.sectionAlgebra))
  change Matrix.trace ((1 : Matrix (Fin 1) (Fin 1) ℂ) *
    (1 : Matrix (Fin 1) (Fin 1) (Unitization ℂ τ.sectionAlgebra)).map
      (Unitization.fstHom ℂ τ.sectionAlgebra)) = 0 at h2
  rw [h3, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin] at h2
  exact one_ne_zero (Nat.cast_eq_zero.1 h2)

section finiteDimensional

/-- For a Hilbert space of finite dimension, the trace of the value at a frame `p` of the
section part, as a linear functional on the algebra of sections with a unit adjoined. -/
noncomputable def traceAt (p : P) : Unitization ℂ τ.sectionAlgebra →ₗ[ℂ] ℂ where
  toFun a := LinearMap.trace ℂ H ((a.snd.1 p : H →L[ℂ] H) : H →ₗ[ℂ] H)
  map_add' a b := by
    simp only [Unitization.snd_add, NonUnitalSubalgebra.coe_add, Pi.add_apply,
      ContinuousLinearMap.toLinearMap_add, map_add]
  map_smul' c a := by
    simp only [Unitization.snd_smul, NonUnitalSubalgebra.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.toLinearMap_smul, map_smul, RingHom.id_apply]

/-- The value of `traceAt p` at `a` is the trace of the value at the frame `p` of the section part
of `a`. -/
theorem traceAt_apply (p : P) (a : Unitization ℂ τ.sectionAlgebra) :
    τ.traceAt p a = LinearMap.trace ℂ H ((a.snd.1 p : H →L[ℂ] H) : H →ₗ[ℂ] H) :=
  rfl

/-- The functional `traceAt p` is a trace. -/
theorem traceAt_mul_comm (p : P) (a b : Unitization ℂ τ.sectionAlgebra) :
    τ.traceAt p (a * b) = τ.traceAt p (b * a) := by
  simp only [traceAt_apply, Unitization.snd_mul, NonUnitalSubalgebra.coe_add,
    NonUnitalSubalgebra.coe_smul, NonUnitalSubalgebra.coe_mul, Pi.add_apply, Pi.smul_apply,
    Pi.mul_apply, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_mul, map_add, map_smul]
  rw [LinearMap.trace_mul_comm ℂ (a.snd.1 p : H →ₗ[ℂ] H), add_comm (a.fst • _)]

/-- The homomorphism from the equivariant `K_0` of the sections with a unit adjoined to `ℂ`
given by the trace at a frame takes the class of an idempotent section to the trace of its
value. -/
theorem traceHom_of_idempotentOfSection (p : P) (e : τ.sectionAlgebra) (he : e * e = e)
    (hinv : ∀ g, τ.translate g e = e) :
    equivariantK0.traceHom (τ.traceAt p) (τ.traceAt_mul_comm p)
        (equivariantK0.of (τ.idempotentOfSection e he hinv)) =
      LinearMap.trace ℂ H ((e.1 p : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
  rw [equivariantK0.traceHom_of]
  change τ.traceAt p (Matrix.trace
    (Matrix.of fun _ _ : Fin 1 => (e : Unitization ℂ τ.sectionAlgebra))) = _
  rw [Matrix.trace_fin_one, traceAt_apply]
  rfl

end finiteDimensional

end CompactOperatorBundle

end KTheory
