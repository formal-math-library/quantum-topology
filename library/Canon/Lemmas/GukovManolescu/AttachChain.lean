/-
Linear algebra of a chain attached to a plumbing graph.
-/
import Canon.GukovManolescu.Plumbing
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A chain attached at a vertex

The rows of the linking matrix of `Γ.attachChain v k` on the chain are those of the tridiagonal
matrix of `k`.  Elimination from the free end gives the continued fraction of the chain as a
quotient of coprime integers, a linear relation between the first value on the chain and the value
at `v`, and the sign of the surgery coefficient.

* `Plumbing.Graph.linkingMatrix_attachChain_mulVec_castAdd`, `…_natAdd`: the rows of the matrix.
* `Plumbing.Graph.degree_attachChain_castAdd`, `…_natAdd`: the degrees.
* `Plumbing.exists_chain_elimination`: the elimination on a chain.
-/

open Matrix

namespace Plumbing

variable {s n : ℕ}

/-- The row `j` of the tridiagonal matrix of the chain `k` at the values `y`, with the value `x`
before the first vertex. -/
def chainRow {R : Type*} [Ring R] (k : Fin (n + 1) → ℤ) (x : R) (y : Fin (n + 1) → R)
    (j : Fin (n + 1)) : R :=
  (k j : R) * y j + (Fin.cons x y : Fin (n + 2) → R) j.castSucc +
    (Fin.snoc y 0 : Fin (n + 2) → R) j.succ

/-- The first row of a chain of at least two vertices. -/
theorem chainRow_zero_succ {R : Type*} [Ring R] (k : Fin (n + 2) → ℤ) (x : R)
    (y : Fin (n + 2) → R) :
    chainRow k x y 0 = (k 0 : R) * y 0 + x + y 1 := by
  rw [chainRow, Fin.castSucc_zero, Fin.cons_zero,
    show (0 : Fin (n + 2)).succ = (1 : Fin (n + 2)).castSucc from rfl, Fin.snoc_castSucc]

/-- A later row of a chain is a row of its tail. -/
theorem chainRow_succ {R : Type*} [Ring R] (k : Fin (n + 2) → ℤ) (x : R) (y : Fin (n + 2) → R)
    (j : Fin (n + 1)) :
    chainRow k x y j.succ = chainRow (Fin.tail k) (y 0) (Fin.tail y) j := by
  simp only [chainRow, Fin.tail_def]
  congr 1
  · congr 1
    cases j using Fin.cases with
    | zero => rfl
    | succ i => rfl
  · cases j using Fin.lastCases with
    | last => simp [Fin.succ_last]
    | cast i => simp [← Fin.castSucc_succ]

/-- The rows of a chain are odd in the values. -/
theorem chainRow_neg {R : Type*} [Ring R] (k : Fin (n + 1) → ℤ) (x : R) (y : Fin (n + 1) → R)
    (j : Fin (n + 1)) : chainRow k (-x) (-y) j = -chainRow k x y j := by
  have h1 : (Fin.cons (-x) (-y) : Fin (n + 2) → R) = -Fin.cons x y := by
    funext i; cases i using Fin.cases <;> simp
  have h2 : (Fin.snoc (-y) 0 : Fin (n + 2) → R) = -Fin.snoc y 0 := by
    funext i; cases i using Fin.lastCases <;> simp
  simp only [chainRow, h1, h2, Pi.neg_apply]
  noncomm_ring

/-- Values on a chain are integers when the value before it, its first value and all rows are. -/
theorem exists_int_of_chainRow (k : Fin (n + 1) → ℤ) (y : Fin (n + 1) → ℚ) (x y₀ : ℤ)
    (h₀ : y 0 = y₀) (d : Fin (n + 1) → ℤ) (hd : ∀ j, chainRow k (x : ℚ) y j = d j)
    (j : Fin (n + 1)) : ∃ z : ℤ, y j = z := by
  induction n generalizing x y₀ with
  | zero => exact ⟨y₀, by rw [Fin.fin_one_eq_zero j, h₀]⟩
  | succ n ih =>
    have h1 : y 1 = ((d 0 - k 0 * y₀ - x : ℤ) : ℚ) := by
      have h := hd 0
      rw [chainRow_zero_succ, h₀] at h
      push_cast
      linear_combination h
    cases j using Fin.cases with
    | zero => exact ⟨y₀, h₀⟩
    | succ i =>
      refine ih (Fin.tail k) (Fin.tail y) y₀ _ h1 (Fin.tail d) (fun i => ?_) i
      rw [← h₀, ← chainRow_succ, hd i.succ, Fin.tail_def]

/-- The star with centre `0` of weight `-1` and two legs: the tree `twoLegGraph h` without
its distinguished vertex. -/
def twoLegStar {l₁ l₂ : ℕ} (k₁ : Fin (l₁ + 1) → ℤ) (k₂ : Fin (l₂ + 1) → ℤ) :
    Graph (1 + (l₁ + 1) + (l₂ + 1)) :=
  ((⟨⊥, fun _ => -1⟩ : Graph 1).attachChain 0 k₁).attachChain
    (Fin.castAdd (l₁ + 1) (0 : Fin 1)) k₂

/-- The tree of a torus knot is its star with the distinguished vertex joined to the centre. -/
theorem twoLegGraph_eq {s t l₁ l₂ : ℕ} {k₁ : Fin (l₁ + 1) → ℤ} {k₂ : Fin (l₂ + 1) → ℤ}
    (h : IsTorusKnotLegs s t k₁ k₂) : twoLegGraph h = (twoLegStar k₁ k₂).attachChain
      (Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1))) ![-((s : ℤ) * t)] :=
  rfl

/-- A continued fraction steps by `x - 1 / ·` over a tail with a non-zero value. -/
theorem chainFraction_cons (x : ℤ) {l : List ℤ} (h : chainFraction l ≠ 0) :
    chainFraction (x :: l) = x - (chainFraction l)⁻¹ := by
  simp only [chainFraction, chainPair] at h ⊢
  obtain ⟨h1, -⟩ := div_ne_zero_iff.1 h
  rw [inv_div, Int.cast_sub, Int.cast_mul, sub_div, mul_div_assoc, div_self h1, mul_one]

/-- **Elimination on a negative definite chain.**  There are coprime integers `P`, `R` of opposite
signs, with `P / R` the continued fraction, and integers `A j`, a unit at the free end, with
`P y₀ + R x = ∑ A j · row j` for all values `y` and `x`. -/
theorem exists_chain_elimination (k : Fin (n + 1) → ℤ)
    (hneg : ∀ z : Fin (n + 1) → ℚ, z ≠ 0 → ∑ j, z j * chainRow k (0 : ℚ) z j < 0) :
    ∃ (P R : ℤ) (A : Fin (n + 1) → ℤ), IsCoprime P R ∧ P * R < 0 ∧ IsUnit (A (Fin.last n)) ∧
      chainFraction (List.ofFn k) = (P : ℚ) / R ∧
      (∀ (x : ℚ) (y : Fin (n + 1) → ℚ),
        (P : ℚ) * y 0 + R * x = ∑ j, (A j : ℚ) * chainRow k x y j) ∧
      ∃ z : Fin (n + 1) → ℚ, z 0 = R ∧ chainRow k (0 : ℚ) z 0 = P ∧
        ∀ j, j ≠ 0 → chainRow k (0 : ℚ) z j = 0 := by
  induction n with
  | zero =>
    have hrow : ∀ (x : ℚ) (y : Fin 1 → ℚ), chainRow k x y 0 = k 0 * y 0 + x := by
      intro x y
      rw [chainRow, show (0 : Fin (0 + 1)).succ = Fin.last (0 + 1) from rfl, Fin.snoc_last,
        Fin.castSucc_zero, Fin.cons_zero, add_zero]
    refine ⟨k 0, 1, fun _ => 1, isCoprime_one_right, ?_, isUnit_one, ?_, fun x y => ?_,
      fun _ => 1, by simp, by simp [hrow], fun j hj => absurd (Fin.fin_one_eq_zero j) hj⟩
    · have h := hneg (fun _ => 1) (fun h => by simpa using congrFun h 0)
      simp [hrow] at h
      rw [mul_one]; exact_mod_cast h
    · simp [List.ofFn_succ, chainFraction, chainPair]
    · simp [hrow]
  | succ n ih =>
    have htail : ∀ z : Fin (n + 1) → ℚ, z ≠ 0 →
        ∑ j, z j * chainRow (Fin.tail k) (0 : ℚ) z j < 0 := by
      intro z hz
      have h := hneg (Fin.cons 0 z) (fun h => hz (funext fun j => by
        simpa using congrFun h j.succ))
      rw [Fin.sum_univ_succ] at h
      simpa [chainRow_succ] using h
    obtain ⟨P, R, A, hPR, hsign, hA, hcf, hrel, z, hz0, hzP, hz⟩ := ih (Fin.tail k) htail
    have hrel' : ∀ (x : ℚ) (y : Fin (n + 2) → ℚ), ((k 0 * P - R : ℤ) : ℚ) * y 0 + P * x =
        ∑ j, ((Fin.cons P (-A) : Fin (n + 2) → ℤ) j : ℚ) * chainRow k x y j := by
      intro x y
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Pi.neg_apply, Int.cast_neg, neg_mul,
        Finset.sum_neg_distrib, chainRow_succ, chainRow_zero_succ]
      rw [← hrel (y 0) (Fin.tail y), Fin.tail_def]
      push_cast
      simp only [Fin.succ_zero_eq_one]
      ring
    set w : Fin (n + 2) → ℚ := Fin.cons (P : ℚ) (-z) with hw
    have hw0 : chainRow k (0 : ℚ) w 0 = ((k 0 * P - R : ℤ) : ℚ) := by
      rw [chainRow_zero_succ, show w 1 = -z 0 from rfl, show w 0 = (P : ℚ) from rfl, hz0]
      push_cast
      ring
    have hws : ∀ i : Fin (n + 1), chainRow k (0 : ℚ) w i.succ = 0 := by
      intro i
      have hx : ∀ (x : ℚ) (y : Fin (n + 1) → ℚ) (i : Fin (n + 1)),
          chainRow (Fin.tail k) x y i =
            chainRow (Fin.tail k) 0 y i + if i = 0 then x else 0 := by
        intro x y i
        cases i using Fin.cases with
        | zero => simp only [chainRow, Fin.castSucc_zero, Fin.cons_zero, if_pos]; ring
        | succ i =>
          simp [chainRow, Fin.succ_ne_zero]
      rw [chainRow_succ, show Fin.tail w = -z from Fin.tail_cons _ _, show w 0 = (P : ℚ) from rfl,
        ← neg_neg (P : ℚ), chainRow_neg, hx]
      by_cases hi : i = 0
      · rw [hi, hzP, if_pos rfl]; ring
      · rw [hz i hi, if_neg hi]; ring
    have hP : P ≠ 0 := fun h => by rw [h, zero_mul] at hsign; exact lt_irrefl _ hsign
    have hwne : w ≠ 0 := fun h => hP (by simpa [hw] using congrFun h 0)
    have hq := hneg w hwne
    rw [Fin.sum_univ_succ] at hq
    simp only [hw0, hws, mul_zero, Finset.sum_const_zero, add_zero] at hq
    refine ⟨k 0 * P - R, P, Fin.cons P (-A), ?_, ?_, ?_, ?_, hrel', w, rfl, hw0, fun j hj => ?_⟩
    · have h := (IsCoprime.neg_left hPR.symm).add_mul_right_left (k 0)
      rwa [neg_add_eq_sub] at h
    · rw [mul_comm, ← Int.cast_lt (R := ℚ), Int.cast_mul, Int.cast_zero]
      exact hq
    · rw [← Fin.succ_last, Fin.cons_succ]
      simpa using hA
    · rw [List.ofFn_succ]
      have hR : R ≠ 0 := fun h => by rw [h, mul_zero] at hsign; exact lt_irrefl _ hsign
      have hPq : (P : ℚ) ≠ 0 := Int.cast_ne_zero.2 hP
      rw [show (fun i : Fin (n + 1) => k i.succ) = Fin.tail k from rfl,
        chainFraction_cons _ (hcf ▸ div_ne_zero hPq (Int.cast_ne_zero.2 hR)), hcf, inv_div]
      push_cast
      field_simp
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
      exact hws i

namespace Graph

variable (Γ : Graph s) (v : Fin s) (k : Fin (n + 1) → ℤ)

/-- An old vertex is not a vertex of the attached chain. -/
theorem castAdd_ne_natAdd (i : Fin s) (j : Fin (n + 1)) :
    Fin.castAdd (n + 1) i ≠ Fin.natAdd s j := fun h => by
  have h' := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
  omega

/-- An old vertex keeps its weight. -/
theorem weight_attachChain_castAdd (i : Fin s) :
    (Γ.attachChain v k).weight (Fin.castAdd (n + 1) i) = Γ.weight i :=
  Fin.append_left _ _ i

/-- The chain vertices have the weights of the chain. -/
theorem weight_attachChain_natAdd (j : Fin (n + 1)) :
    (Γ.attachChain v k).weight (Fin.natAdd s j) = k j :=
  Fin.append_right _ _ j

/-- Old vertices keep their edges. -/
theorem adj_attachChain_castAdd_castAdd (i j : Fin s) :
    (Γ.attachChain v k).graph.Adj (Fin.castAdd (n + 1) i) (Fin.castAdd (n + 1) j) ↔
      Γ.graph.Adj i j := by
  simp only [attachChain, SimpleGraph.sup_adj, SimpleGraph.map_adj, SimpleGraph.edge_adj]
  constructor
  · rintro ((⟨a, b, hab, ha, hb⟩ | ⟨a, b, -, ha, -⟩) | ⟨⟨-, h⟩ | ⟨h, -⟩, -⟩)
    · rwa [← Fin.castAdd_injective _ _ ha, ← Fin.castAdd_injective _ _ hb]
    · exact absurd ha.symm (castAdd_ne_natAdd i a)
    · exact absurd h (castAdd_ne_natAdd j 0)
    · exact absurd h (castAdd_ne_natAdd i 0)
  · exact fun h => Or.inl (Or.inl ⟨i, j, h, rfl, rfl⟩)

/-- The only edge from an old vertex to the chain joins the vertex of attachment to the first one.
-/
theorem adj_attachChain_castAdd_natAdd (i : Fin s) (j : Fin (n + 1)) :
    (Γ.attachChain v k).graph.Adj (Fin.castAdd (n + 1) i) (Fin.natAdd s j) ↔ i = v ∧ j = 0 := by
  simp only [attachChain, SimpleGraph.sup_adj, SimpleGraph.map_adj, SimpleGraph.edge_adj]
  constructor
  · rintro ((⟨a, b, -, -, hb⟩ | ⟨a, b, -, ha, -⟩) | ⟨⟨h, h'⟩ | ⟨h, -⟩, -⟩)
    · exact absurd hb (castAdd_ne_natAdd b j)
    · exact absurd ha.symm (castAdd_ne_natAdd i a)
    · exact ⟨Fin.castAdd_injective _ _ h, Fin.natAdd_injective _ _ h'⟩
    · exact absurd h (castAdd_ne_natAdd i 0)
  · rintro ⟨rfl, rfl⟩
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, castAdd_ne_natAdd _ _⟩

/-- The edges inside the chain join consecutive vertices. -/
theorem adj_attachChain_natAdd_natAdd (i j : Fin (n + 1)) :
    (Γ.attachChain v k).graph.Adj (Fin.natAdd s i) (Fin.natAdd s j) ↔
      (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i := by
  simp only [attachChain, SimpleGraph.sup_adj, SimpleGraph.map_adj, SimpleGraph.edge_adj]
  constructor
  · rintro ((⟨a, b, -, ha, -⟩ | ⟨a, b, hab, ha, hb⟩) | ⟨⟨h, -⟩ | ⟨-, h⟩, -⟩)
    · exact absurd ha (castAdd_ne_natAdd a i)
    · rw [← Fin.natAdd_injective _ _ ha, ← Fin.natAdd_injective _ _ hb]
      exact SimpleGraph.pathGraph_adj.1 hab
    · exact absurd h.symm (castAdd_ne_natAdd v i)
    · exact absurd h.symm (castAdd_ne_natAdd v j)
  · exact fun h => Or.inl (Or.inr ⟨i, j, SimpleGraph.pathGraph_adj.2 h, rfl, rfl⟩)

/-- The linking matrix of a plumbing graph is symmetric. -/
theorem linkingMatrix_isSymm : Γ.linkingMatrix.IsSymm := by
  classical
  ext i j
  by_cases h : i = j
  · subst h; rfl
  · simp only [transpose_apply, linkingMatrix, of_apply, if_neg h, if_neg (Ne.symm h)]
    exact if_congr ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩ rfl rfl

/-- The rows of the linking matrix on the old vertices. -/
theorem linkingMatrix_attachChain_mulVec_castAdd {R : Type*} [Ring R] (x : Fin s → R)
    (y : Fin (n + 1) → R) (i : Fin s) :
    ((Γ.attachChain v k).linkingMatrix.map (Int.cast : ℤ → R)).mulVec (Fin.append x y)
        (Fin.castAdd (n + 1) i) =
      (Γ.linkingMatrix.map (Int.cast : ℤ → R)).mulVec x i + if i = v then y 0 else 0 := by
  classical
  rw [mulVec, dotProduct, Fin.sum_univ_add, mulVec, dotProduct]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [linkingMatrix, adj_attachChain_castAdd_castAdd, Fin.castAdd_inj,
      weight_attachChain_castAdd, Fin.append_left]
  · rw [Finset.sum_eq_single 0]
    · have h := castAdd_ne_natAdd i (0 : Fin (n + 1))
      by_cases hi : i = v
      · subst hi
        simp [linkingMatrix, adj_attachChain_castAdd_natAdd, h]
      · simp [linkingMatrix, adj_attachChain_castAdd_natAdd, h, hi]
    · intro j _ hj
      have h := castAdd_ne_natAdd i j
      simp [linkingMatrix, adj_attachChain_castAdd_natAdd, h, hj]
    · simp

/-- The rows of the linking matrix on the chain. -/
theorem linkingMatrix_attachChain_mulVec_natAdd {R : Type*} [Ring R] (x : Fin s → R)
    (y : Fin (n + 1) → R) (j : Fin (n + 1)) :
    ((Γ.attachChain v k).linkingMatrix.map (Int.cast : ℤ → R)).mulVec (Fin.append x y)
        (Fin.natAdd s j) = chainRow k (x v) y j := by
  classical
  have hne : ∀ i : Fin s, Fin.natAdd s j ≠ Fin.castAdd (n + 1) i := fun i =>
    (castAdd_ne_natAdd i j).symm
  rw [mulVec, dotProduct, Fin.sum_univ_add, Finset.sum_eq_single v _ (by simp)]
  rotate_left
  · intro i _ hi
    simp [linkingMatrix, (adj_attachChain_castAdd_natAdd Γ v k i j), SimpleGraph.adj_comm _
      (Fin.natAdd s j), hne i, hi]
  have hsum : ∑ i, ((Γ.attachChain v k).linkingMatrix.map (Int.cast : ℤ → R)) (Fin.natAdd s j)
      (Fin.natAdd s i) * Fin.append x y (Fin.natAdd s i) = (k j : R) * y j +
      ((if h : 0 < (j : ℕ) then y ⟨j - 1, by omega⟩ else 0) +
        (if h : (j : ℕ) + 1 < n + 1 then y ⟨j + 1, h⟩ else 0)) := by
    have hsplit : ∀ i : Fin (n + 1), ((Γ.attachChain v k).linkingMatrix.map (Int.cast : ℤ → R))
        (Fin.natAdd s j) (Fin.natAdd s i) * Fin.append x y (Fin.natAdd s i) =
        (if i = j then (k j : R) * y j else 0) + ((if (i : ℕ) + 1 = j then y i else 0) +
          (if (j : ℕ) + 1 = i then y i else 0)) := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp [linkingMatrix, weight_attachChain_natAdd, Fin.append_right]
      · have hne' : Fin.natAdd s j ≠ Fin.natAdd s i := fun h =>
          hij (Fin.natAdd_injective _ _ h).symm
        rcases eq_or_ne ((i : ℕ) + 1) j with h | h <;>
          rcases eq_or_ne ((j : ℕ) + 1) i with h' | h' <;>
          first
            | omega
            | simp [linkingMatrix, adj_attachChain_natAdd_natAdd, hne', hij, h, h']
    rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]
    congr 2
    · split_ifs with h
      · rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, by omega⟩ _ (by simp)]
        · rw [if_pos (by simp; omega)]
        · intro i _ hi
          rw [if_neg]
          exact fun hh => hi (Fin.ext (by simp; omega))
      · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
    · split_ifs with h
      · rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, h⟩ _ (by simp)]
        · simp
        · intro i _ hi
          rw [if_neg]
          exact fun hh => hi (Fin.ext hh.symm)
      · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
  rw [hsum]
  have hv : ((Γ.attachChain v k).linkingMatrix.map (Int.cast : ℤ → R)) (Fin.natAdd s j)
      (Fin.castAdd (n + 1) v) * Fin.append x y (Fin.castAdd (n + 1) v) =
        if (j : ℕ) = 0 then x v else 0 := by
    by_cases hj : (j : ℕ) = 0
    · have hj' : j = 0 := Fin.ext hj
      subst hj'
      simp [linkingMatrix, hne v, SimpleGraph.adj_comm _ (Fin.natAdd s (0 : Fin (n + 1))),
        adj_attachChain_castAdd_natAdd]
    · have hj' : j ≠ 0 := fun h => hj (by simp [h])
      simp [linkingMatrix, hne v, SimpleGraph.adj_comm _ (Fin.natAdd s j),
        adj_attachChain_castAdd_natAdd, hj, hj']
  rw [hv, chainRow]
  obtain ⟨j, hjn⟩ := j
  rcases j with _ | j
  · by_cases h1 : 1 < n + 1
    · simp [h1, Fin.snoc]
      abel
    · have : n = 0 := by omega
      subst this
      simp [Fin.snoc]
      abel
  · by_cases h1 : j + 2 < n + 1
    · simp [h1, Fin.snoc, Fin.cons, Fin.cases, Fin.induction,
        Fin.induction.go]
      abel
    · simp [h1, Fin.snoc, Fin.cons, Fin.cases, Fin.induction,
        Fin.induction.go]

/-- An old vertex gets one more edge exactly if the chain is attached at it. -/
theorem degree_attachChain_castAdd (i : Fin s) :
    (Γ.attachChain v k).degree (Fin.castAdd (n + 1) i) =
      Γ.degree i + if i = v then 1 else 0 := by
  classical
  have hset : (Γ.attachChain v k).graph.neighborSet (Fin.castAdd (n + 1) i) =
      Fin.castAdd (n + 1) '' Γ.graph.neighborSet i ∪
        Fin.natAdd s '' {j | i = v ∧ j = 0} := by
    ext j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · simp only [SimpleGraph.mem_neighborSet, adj_attachChain_castAdd_castAdd, Set.mem_union,
        Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun h => Or.inl ⟨a, h, rfl⟩, fun h => h.elim
        (fun ⟨b, hb, hab⟩ => Fin.castAdd_injective _ _ hab ▸ hb)
        (fun ⟨b, _, hab⟩ => absurd hab.symm (castAdd_ne_natAdd a b))⟩
    · simp only [SimpleGraph.mem_neighborSet, adj_attachChain_castAdd_natAdd, Set.mem_union,
        Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun h => Or.inr ⟨a, h, rfl⟩, fun h => h.elim
        (fun ⟨b, _, hab⟩ => absurd hab (castAdd_ne_natAdd b a))
        (fun ⟨b, hb, hab⟩ => Fin.natAdd_injective _ _ hab ▸ hb)⟩
  rw [degree, hset, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Fin.castAdd_injective _ _),
    Set.ncard_image_of_injective _ (Fin.natAdd_injective _ _), degree]
  · congr 1
    by_cases hi : i = v <;> simp [hi]
  · rw [Set.disjoint_left]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, hb⟩
    exact castAdd_ne_natAdd a b hb.symm

/-- On the chain the free end has one edge and the other vertices two. -/
theorem degree_attachChain_natAdd (j : Fin (n + 1)) :
    (Γ.attachChain v k).degree (Fin.natAdd s j) = if j = Fin.last n then 1 else 2 := by
  classical
  let prev : Fin (s + (n + 1)) :=
    if h : (j : ℕ) = 0 then Fin.castAdd (n + 1) v else Fin.natAdd s ⟨j - 1, by omega⟩
  have hadj : ∀ x, (Γ.attachChain v k).graph.Adj (Fin.natAdd s j) x ↔
      x = prev ∨ ∃ h : (j : ℕ) + 1 < n + 1, x = Fin.natAdd s ⟨j + 1, h⟩ := by
    intro x
    refine Fin.addCases (fun a => ?_) (fun a => ?_) x
    · rw [SimpleGraph.adj_comm, adj_attachChain_castAdd_natAdd]
      simp only [prev, castAdd_ne_natAdd, exists_false, or_false]
      split_ifs with h
      · exact ⟨fun h' => by rw [h'.1], fun h' => ⟨Fin.castAdd_injective _ _ h', Fin.ext h⟩⟩
      · simp only [castAdd_ne_natAdd, iff_false, not_and]
        exact fun _ hj => h (by rw [hj]; rfl)
    · rw [adj_attachChain_natAdd_natAdd]
      simp only [prev]
      split_ifs with h
      · simp only [(castAdd_ne_natAdd v a).symm, false_or, Fin.ext_iff, Fin.val_natAdd,
          add_right_inj]
        exact ⟨fun h' => ⟨by omega, by omega⟩, fun ⟨_, h'⟩ => by omega⟩
      · simp only [Fin.ext_iff, Fin.val_natAdd, add_right_inj]
        exact ⟨fun h' => by
          rcases h' with h' | h'
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inl (by omega),
          fun h' => by rcases h' with h' | ⟨_, h'⟩ <;> omega⟩
  by_cases hj : j = Fin.last n
  · rw [if_pos hj, degree, show (Γ.attachChain v k).graph.neighborSet (Fin.natAdd s j) = {prev}
      from ?_, Set.ncard_singleton]
    ext x
    simp only [SimpleGraph.mem_neighborSet, hadj, Set.mem_singleton_iff]
    exact ⟨fun h => h.resolve_right fun ⟨h, _⟩ => by simp [hj] at h, Or.inl⟩
  · have hlt : (j : ℕ) + 1 < n + 1 := by
      have := Fin.val_lt_last hj
      omega
    rw [if_neg hj, degree, show (Γ.attachChain v k).graph.neighborSet (Fin.natAdd s j) =
      {prev, Fin.natAdd s ⟨j + 1, hlt⟩} from ?_, Set.ncard_pair]
    · simp only [prev]
      split_ifs with h
      · exact castAdd_ne_natAdd v _
      · exact fun h' => by
          have := congrArg Fin.val h'
          simp only [Fin.val_natAdd] at this
          omega
    · ext x
      simp [hadj, hlt]

end Graph

end Plumbing
