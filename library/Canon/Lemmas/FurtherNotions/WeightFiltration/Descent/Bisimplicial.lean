/-
Objects that are semi-simplicial in two directions, and the boundary of their chains.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Levels
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.Filling
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.Models

/-!
# Semi-simplicial objects in two directions

Objects of a category with faces in two directions, the first of them augmented, give natural chains
with the boundary operator of the total complex.

## Main definitions

* `FurtherNotions.WeightFiltration.BiObject`: the objects with faces in two directions.
* `FurtherNotions.WeightFiltration.BiObject.boundary`: the boundary operator, as chains of the models.

## Main result

* `FurtherNotions.WeightFiltration.BiObject.isBoundary`: it is a natural boundary operator.
-/

open CategoryTheory Finsupp

namespace FurtherNotions.WeightFiltration

universe u v w

/-- A family of objects that is **semi-simplicial in two directions**: an augmented one, with
`p + 1` faces from `p + 1` to `p`, and an ordinary one. -/
structure BiObject (C : Type u) [Category.{v} C] where
  /-- The objects. -/
  obj : ℕ → ℕ → C
  /-- The faces in the first direction. -/
  hface : ∀ p q, Fin (p + 1) → (obj (p + 1) q ⟶ obj p q)
  /-- The faces in the second direction. -/
  vface : ∀ p q, Fin (q + 2) → (obj p (q + 1) ⟶ obj p q)
  hface_hface : ∀ p q (i j : Fin (p + 1)), i ≤ j →
    hface (p + 1) q j.succ ≫ hface p q i = hface (p + 1) q i.castSucc ≫ hface p q j
  vface_vface : ∀ p q (i j : Fin (q + 2)), i ≤ j →
    vface p (q + 1) j.succ ≫ vface p q i = vface p (q + 1) i.castSucc ≫ vface p q j
  hface_vface : ∀ p q i j, hface p (q + 1) i ≫ vface p q j = vface (p + 1) q j ≫ hface p q i

namespace BiObject

open Models

variable {C : Type u} [Category.{v} C] (D : BiObject C)

/-- The object with given indices. -/
abbrev model (s : ℕ × ℕ) : C := D.obj s.1 s.2

/-- The total degree. -/
abbrev deg (s : ℕ × ℕ) : ℕ := s.1 + s.2

/-- The boundary in the first direction. -/
noncomputable def hboundary : ∀ s, Chain D.model (D.model s)
  | (0, _) => 0
  | (p + 1, q) => ∑ i : Fin (p + 1), single ⟨(p, q), D.hface p q i⟩ ((-1) ^ (i : ℕ))

/-- The boundary in the second direction, with its sign. -/
noncomputable def vboundary : ∀ s, Chain D.model (D.model s)
  | (_, 0) => 0
  | (p, q + 1) => ∑ j : Fin (q + 2), single ⟨(p, q), D.vface p q j⟩ ((-1) ^ p * (-1) ^ (j : ℕ))

/-- The boundary of the total complex. -/
noncomputable def boundary (s : ℕ × ℕ) : Chain D.model (D.model s) := D.hboundary s + D.vboundary s

variable {D} {X : C}

/-- A map to an object of the lowest level has no faces in the first direction. -/
theorem operator_hboundary_zero (q : ℕ) (b : X ⟶ D.obj 0 q) (a : ℤ) :
    operator D.hboundary X (single ⟨(0, q), b⟩ a) = 0 := by
  rw [operator_single, hboundary, map_zero, smul_zero]

/-- The boundary of a map in the first direction. -/
theorem operator_hboundary_succ (p q : ℕ) (b : X ⟶ D.obj (p + 1) q) (a : ℤ) :
    operator D.hboundary X (single ⟨(p + 1, q), b⟩ a) =
      ∑ i : Fin (p + 1), single ⟨(p, q), b ≫ D.hface p q i⟩ (a * (-1) ^ (i : ℕ)) := by
  simp only [operator_single, hboundary, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [pull_single, smul_single, smul_eq_mul]

/-- A map to an object `(p, 0)` has no faces in the second direction. -/
theorem operator_vboundary_zero (p : ℕ) (b : X ⟶ D.obj p 0) (a : ℤ) :
    operator D.vboundary X (single ⟨(p, 0), b⟩ a) = 0 := by
  rw [operator_single, vboundary, map_zero, smul_zero]

/-- The boundary of a map in the second direction. -/
theorem operator_vboundary_succ (p q : ℕ) (b : X ⟶ D.obj p (q + 1)) (a : ℤ) :
    operator D.vboundary X (single ⟨(p, q + 1), b⟩ a) =
      ∑ j : Fin (q + 2), single ⟨(p, q), b ≫ D.vface p q j⟩ (a * ((-1) ^ p * (-1) ^ (j : ℕ))) := by
  simp only [operator_single, vboundary, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [pull_single, smul_single, smul_eq_mul]

/-- The boundary of a chain is the sum of those in the two directions. -/
theorem operator_boundary (a : Chain D.model X) :
    operator D.boundary X a = operator D.hboundary X a + operator D.vboundary X a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_add_add_comm]
  | single x a =>
    obtain ⟨s, g⟩ := x
    rw [operator_single, operator_single, operator_single, boundary, map_add, smul_add]

/-- The boundary in the first direction has square zero. -/
theorem operator_hboundary_hboundary (a : Chain D.model X) :
    operator D.hboundary X (operator D.hboundary X a) = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single x a =>
    obtain ⟨⟨_ | _ | p, q⟩, b⟩ := x
    · rw [operator_hboundary_zero, map_zero]
    · rw [operator_hboundary_succ, map_sum]
      exact Finset.sum_eq_zero fun i _ => operator_hboundary_zero _ _ _
    · simp only [operator_hboundary_succ, map_sum]
      refine sum_sum_eq_zero _ fun i j hij => ?_
      simp only [Category.assoc]
      rw [D.hface_hface p q i j hij, ← single_add, single_eq_zero, Fin.val_succ, Fin.val_castSucc]
      ring

/-- The boundary in the second direction has square zero. -/
theorem operator_vboundary_vboundary (a : Chain D.model X) :
    operator D.vboundary X (operator D.vboundary X a) = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single x a =>
    obtain ⟨⟨p, _ | _ | q⟩, b⟩ := x
    · rw [operator_vboundary_zero, map_zero]
    · rw [operator_vboundary_succ, map_sum]
      exact Finset.sum_eq_zero fun i _ => operator_vboundary_zero _ _ _
    · simp only [operator_vboundary_succ, map_sum]
      refine sum_sum_eq_zero _ fun i j hij => ?_
      simp only [Category.assoc]
      rw [D.vface_vface p q i j hij, ← single_add, single_eq_zero, Fin.val_succ, Fin.val_castSucc]
      ring

/-- The boundaries in the two directions anticommute. -/
theorem operator_hboundary_vboundary (a : Chain D.model X) :
    operator D.hboundary X (operator D.vboundary X a) =
      -operator D.vboundary X (operator D.hboundary X a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb, neg_add]
  | single x a =>
    obtain ⟨⟨_ | p, _ | q⟩, b⟩ := x
    · rw [operator_vboundary_zero, operator_hboundary_zero, map_zero, map_zero, neg_zero]
    · rw [operator_vboundary_succ, operator_hboundary_zero, map_zero, neg_zero, map_sum]
      exact Finset.sum_eq_zero fun i _ => operator_hboundary_zero _ _ _
    · rw [operator_vboundary_zero, operator_hboundary_succ, map_zero, map_sum, eq_comm,
        neg_eq_zero]
      exact Finset.sum_eq_zero fun i _ => operator_vboundary_zero _ _ _
    · simp only [operator_vboundary_succ, operator_hboundary_succ, map_sum]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Category.assoc, Category.assoc, D.hface_vface, ← single_neg]
      congr 1
      ring

/-- The boundary of the total complex has square zero. -/
theorem boundary_boundary (a : Chain D.model X) :
    operator D.boundary X (operator D.boundary X a) = 0 := by
  simp only [operator_boundary, map_add, operator_hboundary_hboundary, operator_vboundary_vboundary,
    operator_hboundary_vboundary]
  abel

variable (D) in
/-- The boundary is a natural boundary operator. -/
theorem isBoundary : IsBoundary deg D.boundary where
  zero s hs := by
    obtain ⟨p, q⟩ := s
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := Nat.add_eq_zero_iff.1 hs
    exact add_zero _
  succ n s hs := by
    obtain ⟨p, q⟩ := s
    refine Submodule.add_mem _ ?_ ?_
    · cases p with
      | zero => exact Submodule.zero_mem _
      | succ p =>
        refine Submodule.sum_mem _ fun i _ => single_mem_degree ?_ _ _
        simp only [deg] at hs ⊢
        omega
    · cases q with
      | zero => exact Submodule.zero_mem _
      | succ q =>
        refine Submodule.sum_mem _ fun i _ => single_mem_degree ?_ _ _
        simp only [deg] at hs ⊢
        omega
  square s := by
    rw [← operator_unit D.boundary s]
    exact boundary_boundary _

end BiObject

end FurtherNotions.WeightFiltration
