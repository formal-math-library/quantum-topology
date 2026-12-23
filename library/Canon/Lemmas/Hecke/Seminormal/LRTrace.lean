/-
Littlewood–Richardson numbers as block traces of idempotents of the Hecke algebra.
-/
import Canon.Lemmas.Hecke.Seminormal.UniversalRing
import Canon.Lemmas.Young.Reading

/-!
# Littlewood–Richardson numbers from the Hecke algebra

Let `t` be an admissible unit of a commutative ring `R`. For standard tableaux `S` with `k`
cells and `S'` with `l` cells, the diagonal matrix units `E S S` of the Hecke algebra on the
first `k` strands and `E S' S'` of the Hecke algebra on the last `l` strands commute in the
Hecke algebra on `k + l` strands, and their product
`HeckeAlgebraB.ContentRep.lrIdem ht S S'` is an idempotent. Its trace on the block of a shape
`ν` of the seminormal matrices is the number of times that the exterior tensor product of the
seminormal modules of the shapes of `S` and `S'` occurs in the restriction of the seminormal
module of shape `ν` to the product of the two smaller Hecke algebras.

The main result `HeckeAlgebraB.ContentRep.blockTrace_lrIdem` says that this trace is the image
in `R` of a natural number `HeckeAlgebraB.ContentRep.lrNumber λ μ ν` that depends only on the
shapes `λ` of `S`, `μ` of `S'` and on `ν`: not on the tableaux, and not on the ring `R` or the
admissible parameter `t`. The idempotent is compatible with the specialization of the universal
admissible parameter, so the statement follows from the case of the universal ring, a domain of
characteristic zero, where the block traces of an idempotent are natural numbers.
-/

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram

variable {R : Type*} [CommRing R] {t : Rˣ}

/-- The block traces of the seminormal matrices take the same value on `x * y` and on
`y * x`. -/
theorem blockTrace_seminormalRep_mul_comm [DecidableEq YoungDiagram] (ht : Admissible t) {m : ℕ}
    (x y : HeckeAlgebraB R ((t : R) - 1) t m) (lam : YoungDiagram) :
    Matrix.blockTrace (seminormalRep ht m (x * y)) Std.shape lam =
      Matrix.blockTrace (seminormalRep ht m (y * x)) Std.shape lam := by
  rw [map_mul, map_mul]
  exact Matrix.blockTrace_mul_comm _ (fun U V h => seminormalRep_apply_of_shape_ne ht x U V h) lam

/-- The diagonal matrix units are idempotents. -/
theorem isIdempotentElem_matUnit_self (ht : Admissible t) {m : ℕ} (U : Std m) :
    IsIdempotentElem (matUnit ht U U) := by
  have h := matUnit_mul_matUnit ht (U := U) (V := U) (V' := U) (W := U) rfl rfl
  rwa [if_pos rfl] at h

/-- The idempotent of the Hecke algebra on `k + l` strands attached to standard tableaux `S`
with `k` cells and `S'` with `l` cells: the product of the diagonal matrix unit of `S` in the
Hecke algebra on the first `k` strands and the diagonal matrix unit of `S'` in the Hecke algebra
on the last `l` strands. -/
noncomputable def lrIdem (ht : Admissible t) {k l : ℕ} (S : Std k) (S' : Std l) :
    HeckeAlgebraB R ((t : R) - 1) t (k + l) :=
  incl _ _ (Nat.le_add_right k l) (matUnit ht S S) * shift _ _ k (matUnit ht S' S')

/-- The product of the diagonal matrix units of two tableaux on the first and on the last
strands is an idempotent. -/
theorem isIdempotentElem_lrIdem (ht : Admissible t) {k l : ℕ} (S : Std k) (S' : Std l) :
    IsIdempotentElem (lrIdem ht S S') :=
  isIdempotentElem_incl_mul_shift _ _ (isIdempotentElem_matUnit_self ht S)
    (isIdempotentElem_matUnit_self ht S')

/-- Specialization of the universal parameter sends the idempotent of two tableaux to the
idempotent of the same tableaux. -/
theorem UAdm.specialize_lrIdem (ht : Admissible t) {k l : ℕ} (S : Std k) (S' : Std l) :
    UAdm.specialize ht (k + l) (lrIdem UAdm.admissible_tau S S') = lrIdem ht S S' := by
  rw [lrIdem, map_mul, UAdm.specialize_incl, UAdm.specialize_shift, UAdm.specialize_matUnit,
    UAdm.specialize_matUnit, lrIdem]

/-- The block traces of the idempotent of two tableaux depend only on the shapes of the
tableaux. -/
theorem blockTrace_lrIdem_congr [DecidableEq YoungDiagram] (ht : Admissible t) {k l : ℕ}
    {S₁ S₂ : Std k} {S₁' S₂' : Std l} (h : S₁.shape = S₂.shape) (h' : S₁'.shape = S₂'.shape)
    (nu : YoungDiagram) :
    Matrix.blockTrace (seminormalRep ht (k + l) (lrIdem ht S₁ S₁')) Std.shape nu =
      Matrix.blockTrace (seminormalRep ht (k + l) (lrIdem ht S₂ S₂')) Std.shape nu := by
  have e1 : matUnit ht S₁ S₂ * matUnit ht S₂ S₁ = matUnit ht S₁ S₁ := by
    rw [matUnit_mul_matUnit ht h h.symm, if_pos rfl]
  have e2 : matUnit ht S₂ S₁ * matUnit ht S₁ S₂ = matUnit ht S₂ S₂ := by
    rw [matUnit_mul_matUnit ht h.symm h, if_pos rfl]
  have e1' : matUnit ht S₁' S₂' * matUnit ht S₂' S₁' = matUnit ht S₁' S₁' := by
    rw [matUnit_mul_matUnit ht h' h'.symm, if_pos rfl]
  have e2' : matUnit ht S₂' S₁' * matUnit ht S₁' S₂' = matUnit ht S₂' S₂' := by
    rw [matUnit_mul_matUnit ht h'.symm h', if_pos rfl]
  -- first replace `S₁` by `S₂`, then `S₁'` by `S₂'`
  have s1 : lrIdem ht S₁ S₁' = incl _ _ (Nat.le_add_right k l) (matUnit ht S₁ S₂) *
      (incl _ _ (Nat.le_add_right k l) (matUnit ht S₂ S₁) * shift _ _ k (matUnit ht S₁' S₁')) := by
    rw [lrIdem, ← e1, map_mul, mul_assoc]
  have s2 : incl _ _ (Nat.le_add_right k l) (matUnit ht S₂ S₁) *
        shift _ _ k (matUnit ht S₁' S₁') * incl _ _ (Nat.le_add_right k l) (matUnit ht S₁ S₂) =
      incl _ _ (Nat.le_add_right k l) (matUnit ht S₂ S₂) *
        (shift _ _ k (matUnit ht S₁' S₂') * shift _ _ k (matUnit ht S₂' S₁')) := by
    rw [mul_assoc, ← (commute_incl_shift _ _ (matUnit ht S₁ S₂) (matUnit ht S₁' S₁')).eq,
      ← mul_assoc, ← map_mul, e2, ← map_mul, e1']
  have s3 : shift _ _ k (matUnit ht S₂' S₁') *
        (incl _ _ (Nat.le_add_right k l) (matUnit ht S₂ S₂) * shift _ _ k (matUnit ht S₁' S₂')) =
      lrIdem ht S₂ S₂' := by
    rw [← mul_assoc, ← (commute_incl_shift _ _ (matUnit ht S₂ S₂) (matUnit ht S₂' S₁')).eq,
      mul_assoc, ← map_mul, e2', lrIdem]
  rw [s1, blockTrace_seminormalRep_mul_comm ht, s2, ← mul_assoc,
    blockTrace_seminormalRep_mul_comm ht, s3]

/-- Over the universal ring with an admissible unit, the block ranks of the idempotent of two
tableaux depend only on the shapes of the tableaux. -/
theorem exists_lrNumber (lam mu nu : YoungDiagram) :
    ∃ N : ℕ, ∀ {k l : ℕ} (S : Std k) (S' : Std l), S.shape = lam → S'.shape = mu →
      UAdm.blockRank (k + l) (lrIdem UAdm.admissible_tau S S') nu = N := by
  classical
  by_cases hex : ∃ (k l : ℕ) (S : Std k) (S' : Std l), S.shape = lam ∧ S'.shape = mu
  · obtain ⟨k₀, l₀, S₀, S₀', h₀, h₀'⟩ := hex
    refine ⟨UAdm.blockRank (k₀ + l₀) (lrIdem UAdm.admissible_tau S₀ S₀') nu,
      fun {k l} S S' hS hS' => ?_⟩
    obtain rfl : k = k₀ := by rw [← S.card_shape, ← S₀.card_shape, hS, h₀]
    obtain rfl : l = l₀ := by rw [← S'.card_shape, ← S₀'.card_shape, hS', h₀']
    apply Nat.cast_injective (R := UAdm)
    rw [← UAdm.blockTrace_eq_blockRank (isIdempotentElem_lrIdem UAdm.admissible_tau S S') nu,
      ← UAdm.blockTrace_eq_blockRank (isIdempotentElem_lrIdem UAdm.admissible_tau S₀ S₀') nu]
    exact blockTrace_lrIdem_congr UAdm.admissible_tau (hS.trans h₀.symm) (hS'.trans h₀'.symm) nu
  · exact ⟨0, fun S S' hS hS' => absurd ⟨_, _, S, S', hS, hS'⟩ hex⟩

/-- The Littlewood–Richardson number of three Young diagrams `λ`, `μ`, `ν`, from the Hecke
algebra: the trace, on the block of shape `ν` of the seminormal matrices, of the product of the
diagonal matrix units of a tableau of shape `λ` on the first strands and of a tableau of shape
`μ` on the last strands. -/
noncomputable def lrNumber (lam mu nu : YoungDiagram) : ℕ :=
  (exists_lrNumber lam mu nu).choose

/-- Over the universal ring, the block rank of the idempotent of two tableaux is the
Littlewood–Richardson number of their shapes. -/
theorem UAdm.blockRank_lrIdem {k l : ℕ} (S : Std k) (S' : Std l) (nu : YoungDiagram) :
    UAdm.blockRank (k + l) (lrIdem UAdm.admissible_tau S S') nu =
      lrNumber S.shape S'.shape nu :=
  (exists_lrNumber S.shape S'.shape nu).choose_spec S S' rfl rfl

/-- **The Littlewood–Richardson numbers do not depend on the parameter.** For every commutative
ring `R` with an admissible unit `t` and all standard tableaux `S`, `S'`, the trace on the block
of shape `ν` of the seminormal matrix of the idempotent `E S S ⊗ E S' S'` of the Hecke algebra
at `t` is the Littlewood–Richardson number of the shapes of `S`, `S'` and of `ν`. -/
theorem blockTrace_lrIdem [DecidableEq YoungDiagram] (ht : Admissible t) {k l : ℕ} (S : Std k)
    (S' : Std l) (nu : YoungDiagram) :
    Matrix.blockTrace (seminormalRep ht (k + l) (lrIdem ht S S')) Std.shape nu =
      (lrNumber S.shape S'.shape nu : R) := by
  rw [← UAdm.specialize_lrIdem ht,
    UAdm.blockTrace_specialize (isIdempotentElem_lrIdem UAdm.admissible_tau S S') ht nu,
    UAdm.blockRank_lrIdem]

end ContentRep

end HeckeAlgebraB
