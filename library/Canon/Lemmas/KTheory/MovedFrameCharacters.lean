/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.TwistingClasses

/-!
# Characters of twisted classes at frames that the group moves

An element of the group that moves a frame of a twisting as a unitary operator `w` of the Hilbert
space does acts on the values of the sections there as the conjugation by `w`.  So each twisted
class has a character at this element and `w`, the trace of `w` on the image of an idempotent.

## Main definitions

* `KTheory.CompactOperatorBundle.movedCharacter`: the character.

## Main results

* `KTheory.CompactOperatorBundle.movedCharacter_of_idempotentOfSection`: its value at the class of
  an idempotent section.
-/

noncomputable section

open Matrix

namespace KTheory

section characterOf

variable {G R B : Type*} [Group G] [TopologicalSpace G] [Semiring R] [Algebra ℂ R] [Ring B]
  [Algebra ℂ B] {α : G →* (R →ₐ[ℂ] R)} {g : G}

/-- A scalar matrix commutes with a matrix that has one element on its diagonal. -/
theorem map_algebraMap_mul_diagonal {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (w : B) :
    A.map (algebraMap ℂ B) * diagonal (fun _ => w) =
      diagonal (fun _ => w) * A.map (algebraMap ℂ B) := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  exact Algebra.commutes _ w

/-- The character at `g` of a class, for a map `E` of the algebra along which `g` acts as the
conjugation by `w`, and a trace. -/
def innerCharacter (E : R →ₐ[ℂ] B) {w : B} (hE : ∀ r, E (α g r) * w = w * E r) (t : B →ₗ[ℂ] ℂ)
    (ht : ∀ a b, t (a * b) = t (b * a)) : equivariantK0 α →+ ℂ :=
  equivariantK0.lift
    (fun P => t (Matrix.trace (diagonal (fun _ => w) *
      ((P.rep g).map (algebraMap ℂ B) * P.matrix.map E))))
    (by
      rintro P Q ⟨u, v, hvu, huv, hu, -⟩
      have hα : (u.map (α g)).map E * diagonal (fun _ => w) = diagonal (fun _ => w) * u.map E := by
        ext i j
        rw [mul_diagonal, diagonal_mul]
        exact hE (u i j)
      have h : (Q.rep g).map (algebraMap ℂ B) * (u.map (α g)).map E =
          u.map E * (P.rep g).map (algebraMap ℂ B) := by
        have hsc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
            M.map (algebraMap ℂ B) = (M.map (algebraMap ℂ R)).map E :=
          Matrix.ext fun i j => (E.commutes (M i j)).symm
        rw [hsc, hsc, ← Matrix.map_mul, ← Matrix.map_mul, hu g]
      have h₁ : diagonal (fun _ => w) * ((Q.rep g).map (algebraMap ℂ B) * (u.map E * v.map E)) =
          u.map E * (diagonal (fun _ => w) * ((P.rep g).map (algebraMap ℂ B) * v.map E)) := by
        rw [← Matrix.mul_assoc, ← map_algebraMap_mul_diagonal, Matrix.mul_assoc,
          ← Matrix.mul_assoc (diagonal _), ← hα, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h,
          Matrix.mul_assoc (u.map E), map_algebraMap_mul_diagonal]
        simp only [Matrix.mul_assoc]
      rw [← hvu, ← huv, Matrix.map_mul, Matrix.map_mul, h₁, ← map_trace_mul_comm t ht (u.map E)]
      simp only [Matrix.mul_assoc])
    (fun P Q => by
      have hd : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) B),
          Matrix.trace (diagonal (fun _ => w) * M) = w * Matrix.trace M := fun M => by
        simp only [Matrix.trace, diag_apply, diagonal_mul, Finset.mul_sum]
      rw [hd, hd, hd, ← map_add, ← mul_add, ← trace_reindex_fromBlocks _ 0 0]
      refine congrArg (fun M => t (w * Matrix.trace M)) ?_
      change (reindex finSumFinEquiv finSumFinEquiv (fromBlocks (P.rep g) 0 0 (Q.rep g))).map _ *
        (reindex finSumFinEquiv finSumFinEquiv (fromBlocks P.matrix 0 0 Q.matrix)).map _ = _
      simp only [reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ (map_zero _)]
      refine (submatrix_mul_equiv _ _ _ _ _).trans ?_
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add])

/-- The character of the class of an idempotent. -/
theorem innerCharacter_of (E : R →ₐ[ℂ] B) {w : B} (hE : ∀ r, E (α g r) * w = w * E r)
    (t : B →ₗ[ℂ] ℂ) (ht : ∀ a b, t (a * b) = t (b * a)) (P : EquivariantIdempotent α) :
    innerCharacter E hE t ht (equivariantK0.of P) = t (Matrix.trace (diagonal (fun _ => w) *
      ((P.rep g).map (algebraMap ℂ B) * P.matrix.map E))) :=
  equivariantK0.lift_of _ _ _ P

end characterOf

namespace CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P} {g : G}
  {p : P} {w : unitary (H →L[ℂ] H)}

variable (τ) in
/-- The value at a frame of a section with a unit adjoined. -/
def evalAt (p : P) : Unitization ℂ τ.sectionAlgebra →ₐ[ℂ] (H →L[ℂ] H) :=
  Unitization.lift
    { toFun := fun s => s.1 p
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }

/-- The trace of the operators on a space of finite dimension.  On a space of infinite dimension it
is zero, also on the operators of finite rank (`operatorTrace_of_not_finiteDimensional`). -/
def operatorTrace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
  LinearMap.trace ℂ H ∘ₗ ContinuousLinearMap.coeLM ℂ

omit [CompleteSpace H] [Nontrivial H] in
/-- The trace is zero on a space of infinite dimension. -/
theorem operatorTrace_of_not_finiteDimensional (h : ¬ FiniteDimensional ℂ H) :
    operatorTrace H = 0 := by
  have hb : ¬ ∃ s : Finset H, Nonempty (Module.Basis s ℂ H) := fun ⟨_, ⟨b⟩⟩ =>
    h (Module.Finite.of_basis b)
  rw [operatorTrace, LinearMap.trace, dif_neg hb, LinearMap.zero_comp]

omit [CompleteSpace H] [Nontrivial H] in
/-- The trace does not depend on the order of two factors. -/
theorem operatorTrace_mul_comm (A B : H →L[ℂ] H) :
    operatorTrace H (A * B) = operatorTrace H (B * A) :=
  LinearMap.trace_mul_comm ℂ _ _

/-- An element that moves a frame as `w` does acts on the values there as the conjugation by `w`. -/
theorem evalAt_action_mul (h : g • p = τ.act p w) (r : Unitization ℂ τ.sectionAlgebra) :
    evalAt τ p (τ.action g r) * w = w * evalAt τ p r := by
  have hw : (w : H →L[ℂ] H) * star (w : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem w.2
  have hp : τ.act (g⁻¹ • p) w = p := by rw [← τ.smul_act, ← h, inv_smul_smul]
  have hf : r.snd.1 (g⁻¹ • p) * (w : H →L[ℂ] H) = w * r.snd.1 p := by
    have h' := r.snd.2.2.2.1 (g⁻¹ • p) w
    rw [hp] at h'
    rw [h', ← mul_assoc, ← mul_assoc, hw, one_mul]
  simp [evalAt, action, translate, Unitization.lift_apply, Unitization.algebraMap_eq_inl, add_mul,
    mul_add, hf, Algebra.commutes]

/-- The **character** of a twisted class at an element `g` and a unitary operator `w` that move a
frame in the same way: the trace of `w` on the image of an idempotent. -/
def movedCharacter (h : g • p = τ.act p w) : equivariantK0 τ.action →+ ℂ :=
  innerCharacter (evalAt τ p) (evalAt_action_mul h) (operatorTrace H) operatorTrace_mul_comm

/-- The character of the class of an invariant idempotent section `e` is the trace of `w e(p)`. -/
theorem movedCharacter_of_idempotentOfSection (h : g • p = τ.act p w) (e : τ.sectionAlgebra)
    (he : e * e = e) (hinv : ∀ g, τ.translate g e = e) :
    movedCharacter h (equivariantK0.of (τ.idempotentOfSection e he hinv)) =
      operatorTrace H (w * e.1 p) := by
  refine (innerCharacter_of _ _ _ _ _).trans (congrArg (operatorTrace H) ?_)
  have h₁ : ((τ.idempotentOfSection e he hinv).rep g).map (algebraMap ℂ (H →L[ℂ] H)) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have h₂ : evalAt τ p (e : Unitization ℂ τ.sectionAlgebra) = e.1 p := by
    simp [evalAt, Unitization.lift_apply]
  rw [h₁, Matrix.one_mul]
  exact (trace_fin_one _).trans ((diagonal_mul _ _ _ _).trans (congrArg (_ * ·) h₂))

end CompactOperatorBundle

end KTheory
