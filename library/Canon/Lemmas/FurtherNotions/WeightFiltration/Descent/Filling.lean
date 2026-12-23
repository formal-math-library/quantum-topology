/-
The chains of a semi-simplicial set in which matching simplices are the faces of a simplex.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel

/-!
# Semi-simplicial sets with fillings are exact

An augmented semi-simplicial set is given by sets `Q p`, the simplices with `p` vertices, and
`p + 1` face maps from `Q (p + 1)` to `Q p`.  If for `p < N` the simplices that fit together like
the faces of a simplex are the faces of one, then cones over a base vertex show that the chains of
`Q` are exact in the degrees below `N`.

## Main definitions

* `FurtherNotions.WeightFiltration.Filling.boundary`: the alternating sum of the faces.
* `FurtherNotions.WeightFiltration.Filling.IsMatching`: the simplices fit together like faces.

## Main result

* `FurtherNotions.WeightFiltration.Filling.exists_boundary_eq`
-/

open Finsupp

namespace FurtherNotions.WeightFiltration.Filling

universe u

variable {Q : ℕ → Type u} (d : ∀ p, Fin (p + 1) → Q (p + 1) → Q p)

/-- The boundary of a chain: the alternating sum of the faces. -/
noncomputable def boundary (p : ℕ) : (Q (p + 1) →₀ ℤ) →ₗ[ℤ] (Q p →₀ ℤ) :=
  linearCombination ℤ fun x => ∑ i : Fin (p + 1), single (d p i x) ((-1) ^ (i : ℕ))

/-- The simplices `y 0, …, y p` fit together like the faces of a simplex. -/
def IsMatching : ∀ p, (Fin (p + 1) → Q p) → Prop
  | 0, _ => True
  | p + 1, y => ∀ i j : Fin (p + 1), i ≤ j → d p i (y j.succ) = d p j (y i.castSucc)

/-- A chain with zero boundary; in degree `0` every chain. -/
def IsCycle : ∀ p, (Q p →₀ ℤ) → Prop
  | 0, _ => True
  | p + 1, c => boundary d p c = 0

/-- The faces of `C x` other than the first depend only on the faces of `x`. -/
def IsNatural : ∀ p, (Q p → Q (p + 1)) → Prop
  | 0, _ => True
  | p + 1, C => ∀ (x x' : Q (p + 1)) (i i' : Fin (p + 1)), d p i x = d p i' x' →
      d (p + 1) i.succ (C x) = d (p + 1) i'.succ (C x')

variable {d}

/-- The boundary of a single simplex. -/
theorem boundary_single (p : ℕ) (x : Q (p + 1)) :
    boundary d p (single x 1) = ∑ i : Fin (p + 1), single (d p i x) ((-1) ^ (i : ℕ)) := by
  simp [boundary]

/-- Cones: a simplex `C x` with the face `x` opposite to the vertex `0` whose other faces depend
only on the faces of `x`. -/
theorem exists_cone
    (hd : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
      d p i (d (p + 1) j.succ x) = d p j (d (p + 1) i.castSucc x))
    {N : ℕ} (hfill : ∀ p < N, ∀ y, IsMatching d p y → ∃ t, ∀ i, d p i t = y i) :
    ∀ n < N, ∃ C : Q n → Q (n + 1), (∀ x, d n 0 (C x) = x) ∧ IsNatural d n C := by
  intro n
  induction n with
  | zero =>
    intro h0
    choose C hC using fun x => hfill 0 h0 (fun _ => x) trivial
    exact ⟨C, fun x => hC x 0, trivial⟩
  | succ n ih =>
    intro hn
    obtain ⟨K, hK, hK'⟩ := ih (by omega)
    have h : ∀ x : Q (n + 1), ∃ t, ∀ i, d (n + 1) i t =
        (Fin.cons x fun j => K (d n j x) : Fin (n + 2) → Q (n + 1)) i := by
      intro x
      refine hfill (n + 1) hn _ fun i j hij => ?_
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · simp [hK]
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1 (i.succ_pos.trans_le hij))
        cases n with
        | zero => exact i.elim0
        | succ n =>
          rw [Fin.cons_succ, Fin.castSucc_succ, Fin.cons_succ]
          exact hK' _ _ _ _ (hd n i j (Fin.succ_le_succ_iff.1 hij) x)
    choose C hC using h
    refine ⟨C, fun x => hC x 0, fun x x' i i' hx => ?_⟩
    rw [hC, hC, Fin.cons_succ, Fin.cons_succ, hx]

/-- **The chains are exact where simplices can be filled.** -/
theorem exists_boundary_eq
    (hd : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
      d p i (d (p + 1) j.succ x) = d p j (d (p + 1) i.castSucc x))
    {N : ℕ} (hfill : ∀ p < N, ∀ y, IsMatching d p y → ∃ t, ∀ i, d p i t = y i) {n : ℕ} (hn : n < N)
    {c : Q n →₀ ℤ} (hc : IsCycle d n c) : ∃ w, boundary d n w = c := by
  classical
  obtain ⟨C, hC, hC'⟩ := exists_cone hd hfill n hn
  refine ⟨mapDomain C c, ?_⟩
  cases n with
  | zero =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [mapDomain_add, map_add, ha trivial, hb trivial]
    | single x a =>
      rw [mapDomain_single, ← smul_single_one, map_smul, boundary_single, ← smul_single_one x]
      simp [hC]
  | succ n =>
    let K : (Q n →₀ ℤ) →ₗ[ℤ] (Q (n + 1) →₀ ℤ) := linearCombination ℤ fun y =>
      if h : ∃ (x : Q (n + 1)) (i : Fin (n + 1)), d n i x = y then
        single (d (n + 1) h.choose_spec.choose.succ (C h.choose)) 1 else 0
    have hK : ∀ (x : Q (n + 1)) (i : Fin (n + 1)) (a : ℤ),
        K (single (d n i x) a) = single (d (n + 1) i.succ (C x)) a := by
      intro x i a
      have h : ∃ (x' : Q (n + 1)) (i' : Fin (n + 1)), d n i' x' = d n i x := ⟨x, i, rfl⟩
      simp only [K, linearCombination_single, dif_pos h]
      rw [hC' _ _ _ _ h.choose_spec.choose_spec, smul_single_one]
    have key : ∀ c : Q (n + 1) →₀ ℤ,
        boundary d (n + 1) (mapDomain C c) = c - K (boundary d n c) := by
      intro c
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [mapDomain_add, map_add, ha, hb, map_add, map_add]; abel
      | single x a =>
        rw [mapDomain_single, ← smul_single_one, map_smul, boundary_single, ← smul_single_one x,
          map_smul, boundary_single, map_smul, ← smul_sub, map_sum, Fin.sum_univ_succ, hC]
        congr 1
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hK, Fin.val_succ, pow_succ, mul_neg_one, single_neg]
    rw [key, show boundary d n c = 0 from hc, map_zero, sub_zero]

end FurtherNotions.WeightFiltration.Filling
