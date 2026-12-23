/-
Counts of empty rectangles by their multiplicities at one cell in every column and at one more
cell, over the field with two elements.
-/
import Canon.Lemmas.Grid.Torsion.Collapse
import Canon.Lemmas.Grid.StabilizationKinds

/-!
# Counting empty rectangles by their marks

Let `H` be a grid diagram, `σ` a permutation, `z` a cell and `p` a column.  The operator
`Grid.Diagram.markedOp H σ z p (v, o)` counts, modulo two, the empty rectangles whose
multiplicities at the cells `(i, σ i)` are `v` and whose multiplicity at `z` is `o`; the variable
of the column `p` is not recorded.  For `σ` the `X`s of `H` and `z` the `O` of `p` these are the
parts of the counting operators of `H` without and with the variable of `p`.

## Main results

* `Grid.Diagram.countOp_eq_markedOp_add`: the counting operators by these parts.
* `Grid.Diagram.markedOp_comp_single`, `Grid.Diagram.markedOp_comp_pair`,
  `Grid.Diagram.markedOp_comp_double`: the sums of the composites of two such operators with a
  total of one mark, of two marks, and of twice one mark.
-/

open Finset MonomialGenerators

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The multiplicities of a 2-chain at the cells `(i, σ i)` and at the cell `z`. -/
def markKind (σ : Equiv.Perm (Fin n)) (z : Fin n × Fin n) (ch : Fin n × Fin n → ℤ) :
    (Fin n → ℤ) × ℤ :=
  (fun i => ch (i, σ i), ch z)

/-- The count of the empty rectangles with multiplicities `α.1` at the cells `(i, σ i)` and `α.2`
at the cell `z`, the variable of the column `p` not being recorded. -/
noncomputable def markedOp (H : Diagram n) (σ : Equiv.Perm (Fin n)) (z : Fin n × Fin n)
    (p : Fin n) (α : (Fin n → ℤ) × ℤ) : Gens n →ₗ[ZMod 2] Gens n :=
  H.weightedChainOp (ZMod 2) ∅ (fun _ => 1) (fun r => markKind σ z r.chain = α)
    (fun r => Function.update r.chain (p, H.O p) 0)

/-- The count of the empty rectangles with multiplicities `v` at the cells `(i, σ i)`, the variable
of the column `p` not being recorded. -/
noncomputable def markSum (H : Diagram n) (σ : Equiv.Perm (Fin n)) (p : Fin n) (v : Fin n → ℤ) :
    Gens n →ₗ[ZMod 2] Gens n :=
  H.weightedChainOp (ZMod 2) ∅ (fun _ => 1) (fun r => (fun i => r.chain (i, σ i)) = v)
    (fun r => Function.update r.chain (p, H.O p) 0)

/-- The variable of the column `l`, with that of the column `p` replaced by one. -/
noncomputable def dropVar (p l : Fin n) : Gens n →ₗ[ZMod 2] Gens n :=
  if l = p then LinearMap.id else mulVar (ZMod 2) (Equiv.Perm (Fin n)) l

/-- The variable of a column other than `p` is kept. -/
theorem dropVar_of_ne {p l : Fin n} (h : l ≠ p) :
    dropVar p l = mulVar (ZMod 2) (Equiv.Perm (Fin n)) l :=
  if_neg h

/-- The variable of the column `p` is dropped. -/
theorem dropVar_self (p : Fin n) : dropVar p p = LinearMap.id :=
  if_pos rfl

/-- A chain over the field with two elements is its own negative. -/
theorem gens_add_self (u : Gens n) : u + u = 0 := by
  rw [← two_smul (ZMod 2) u, show (2 : ZMod 2) = 0 from rfl, zero_smul]

variable (H : Diagram n) (σ : Equiv.Perm (Fin n)) (z : Fin n × Fin n) (p : Fin n)

/-- The multiplicities at the marked cells are additive. -/
theorem markKind_add (ch₁ ch₂ : Fin n × Fin n → ℤ) :
    markKind σ z (ch₁ + ch₂) = markKind σ z ch₁ + markKind σ z ch₂ :=
  rfl

/-- The operators `markedOp` commute with multiplication by the variables. -/
theorem mulVar_comp_markedOp (α : (Fin n → ℤ) × ℤ) (l : Fin n) :
    mulVar (ZMod 2) (Equiv.Perm (Fin n)) l ∘ₗ H.markedOp σ z p α =
      H.markedOp σ z p α ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) l :=
  H.mulVar_comp_weightedChainOp ∅ _ _ _ l

/-- The composite of two operators `markedOp` on a generator, as a sum over the pairs of empty
rectangles that can be juxtaposed. -/
theorem markedOp_markedOp_single (α β : (Fin n → ℤ) × ℤ) (x : Equiv.Perm (Fin n))
    (m : Fin n → ℕ) :
    H.markedOp σ z p β (H.markedOp σ z p α (Finsupp.single (x, m) 1)) =
      ∑ r₁ ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
          if markKind σ z r₁.rect.chain = α ∧ markKind σ z r₂.rect.chain = β then
            Finsupp.single (r₂.tgt, m + H.chainExponent
              (Function.update (juxt r₁ r₂) (p, H.O p) 0)) (1 : ZMod 2)
          else 0 := by
  have hnn : ∀ r : RectB n, ∀ c, 0 ≤ Function.update r.chain (p, H.O p) 0 c := fun r c => by
    by_cases h : c = (p, H.O p)
    · rw [h, Function.update_self]
    · rw [Function.update_of_ne h]
      rcases r.chain_eq_zero_or_eq_one c with h0 | h1
      · rw [h0]
      · rw [h1]
        exact zero_le_one
  rw [markedOp, markedOp, H.weightedChainOp_weightedChainOp_single ∅ _ _ _ _ _ _
    (fun r _ => hnn r) (fun r _ => hnn r)]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  split_ifs
  · rw [chainTermOn, if_pos fun c hc => absurd hc (Finset.notMem_empty c), update_add_zero,
      one_mul, one_smul]
    rfl
  · rfl

/-- The marks of a row. -/
theorem markKind_hAnnulus (hn : 2 ≤ n) (i : Fin n) :
    markKind σ z (hAnnulus i (finRotate n i)) =
      (Pi.single (σ.symm i) 1, if z.2 = i then 1 else 0) := by
  refine Prod.ext (funext fun l => ?_) ?_
  · simp only [markKind, hAnnulus_finRotate_apply hn, Pi.single_apply, Equiv.eq_symm_apply]
  · simp only [markKind, hAnnulus_finRotate_apply hn]

/-- The marks of a column. -/
theorem markKind_vAnnulus (hn : 2 ≤ n) (i : Fin n) :
    markKind σ z (vAnnulus i (finRotate n i)) =
      (Pi.single i 1, if z.1 = i then 1 else 0) := by
  refine Prod.ext (funext fun l => ?_) ?_
  · simp only [markKind, vAnnulus_finRotate_apply hn, Pi.single_apply]
  · simp only [markKind, vAnnulus_finRotate_apply hn]

/-- The sum of the composites of two operators `markedOp` with a total of marks `T`, over a set
`L` that contains all the first summands of such a total, is the sum of the rows and of the
columns with the marks `T`. -/
theorem markedOp_comp_sum (hn : 2 ≤ n) (T : (Fin n → ℤ) × ℤ) (L : Finset ((Fin n → ℤ) × ℤ))
    (hL : ∀ r₁ r₂ : RectB n, markKind σ z r₁.chain + markKind σ z r₂.chain = T →
      markKind σ z r₁.chain ∈ L) :
    ∑ β ∈ L, H.markedOp σ z p (T - β) ∘ₗ H.markedOp σ z p β =
      (∑ i, if (Pi.single (σ.symm i) (1 : ℤ), if z.2 = i then (1 : ℤ) else 0) = T then
          dropVar p (H.O.symm i) else 0) +
        ∑ i, if (Pi.single i (1 : ℤ), if z.1 = i then (1 : ℤ) else 0) = T then
          dropVar p i else 0 := by
  refine lhom_ext_single_one fun x m => ?_
  have key := sum_juxt_of_add_self (fun u : Gens n => gens_add_self u)
    (fun ch y => if markKind σ z ch = T then
      Finsupp.single (y, m + H.chainExponent (Function.update ch (p, H.O p) 0)) (1 : ZMod 2)
      else 0) x
  have hd : ∀ l, dropVar p l (Finsupp.single (x, m) 1) =
      Finsupp.single (x, m + if l = p then 0 else Pi.single l 1) 1 := fun l => by
    unfold dropVar
    split_ifs
    · simp
    · rw [mulVar_single]
  rw [LinearMap.sum_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply,
    ← Finset.sum_add_distrib]
  simp only [LinearMap.comp_apply, markedOp_markedOp_single]
  refine Eq.trans ?_ (key.trans (Finset.sum_congr rfl fun i _ => ?_))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    have hj : markKind σ z (juxt r₁ r₂) =
        markKind σ z r₁.rect.chain + markKind σ z r₂.rect.chain := markKind_add σ z _ _
    by_cases h : markKind σ z (juxt r₁ r₂) = T
    · rw [Finset.sum_eq_single_of_mem _ (hL r₁.rect r₂.rect (hj.symm.trans h))
          fun b _ hb => if_neg fun h' => hb h'.1.symm,
        if_pos h, if_pos ⟨rfl, by rw [← h, hj, add_sub_cancel_left]⟩]
    · rw [if_neg h, Finset.sum_eq_zero fun b _ => if_neg fun h' => h ?_]
      rw [hj, h'.1, h'.2, add_sub_cancel]
  · rw [markKind_hAnnulus σ z hn, markKind_vAnnulus σ z hn, H.chainExponent_update_hAnnulus hn,
      H.chainExponent_update_vAnnulus hn, apply_ite (DFunLike.coe), ite_apply, hd,
      apply_ite (DFunLike.coe), ite_apply, hd]
    simp only [Equiv.symm_apply_eq, LinearMap.zero_apply]

/-- A multiplicity at the cell `z` that is a summand of `o`. -/
theorem markKind_snd_mem (r₁ r₂ : RectB n) {v : Fin n → ℤ} {o : ℤ}
    (h : markKind σ z r₁.chain + markKind σ z r₂.chain = (v, o)) {S : Finset ℤ}
    (hS : ∀ a ∈ ({0, 1} : Finset ℤ), o - a ∈ ({0, 1} : Finset ℤ) → a ∈ S) :
    (markKind σ z r₁.chain).2 ∈ S := by
  have h2 : r₁.chain z + r₂.chain z = o := congrArg Prod.snd h
  refine hS _ ?_ ?_
  · have := r₁.chain_eq_zero_or_eq_one z
    simpa [markKind] using this
  · have := r₂.chain_eq_zero_or_eq_one z
    simp only [markKind, ← h2, add_sub_cancel_left, mem_insert, mem_singleton]
    exact this

/-- The multiplicities at the cells `(i, σ i)` of two rectangles whose sum is `T`. -/
theorem markKind_fst_apply (r₁ r₂ : RectB n) {v : Fin n → ℤ} {o : ℤ}
    (h : markKind σ z r₁.chain + markKind σ z r₂.chain = (v, o)) (i : Fin n) :
    ((markKind σ z r₁.chain).1 i = 0 ∨ (markKind σ z r₁.chain).1 i = 1) ∧
      0 ≤ v i - (markKind σ z r₁.chain).1 i ∧ v i - (markKind σ z r₁.chain).1 i ≤ 1 := by
  have h1 : r₁.chain (i, σ i) + r₂.chain (i, σ i) = v i := congrFun (congrArg Prod.fst h) i
  have h01 := r₁.chain_eq_zero_or_eq_one (i, σ i)
  have := r₂.chain_eq_zero_or_eq_one (i, σ i)
  refine ⟨h01, ?_, ?_⟩ <;> simp only [markKind] <;> omega

/-- The sum over the marks `v` and the multiplicities `o` at `z`. -/
theorem markedOp_comp_sum_prod (hn : 2 ≤ n) (v : Fin n → ℤ) (o : ℤ) (A : Finset (Fin n → ℤ))
    (S : Finset ℤ)
    (hA : ∀ r₁ r₂ : RectB n, markKind σ z r₁.chain + markKind σ z r₂.chain = (v, o) →
      (markKind σ z r₁.chain).1 ∈ A)
    (hS : ∀ a ∈ ({0, 1} : Finset ℤ), o - a ∈ ({0, 1} : Finset ℤ) → a ∈ S) :
    ∑ u ∈ A, ∑ a ∈ S, H.markedOp σ z p (v - u, o - a) ∘ₗ H.markedOp σ z p (u, a) =
      (∑ i, if (Pi.single (σ.symm i) (1 : ℤ), if z.2 = i then (1 : ℤ) else 0) = (v, o) then
          dropVar p (H.O.symm i) else 0) +
        ∑ i, if (Pi.single i (1 : ℤ), if z.1 = i then (1 : ℤ) else 0) = (v, o) then
          dropVar p i else 0 := by
  rw [← H.markedOp_comp_sum σ z p hn (v, o) (A ×ˢ S) fun r₁ r₂ h =>
    Finset.mem_product.2 ⟨hA r₁ r₂ h, markKind_snd_mem σ z r₁ r₂ h hS⟩, Finset.sum_product]
  rfl

/-- The composites with no marks and a total of one at `z` cancel. -/
theorem markedOp_comp_zero (hn : 2 ≤ n) :
    H.markedOp σ z p (0, 1) ∘ₗ H.markedOp σ z p (0, 0) +
      H.markedOp σ z p (0, 0) ∘ₗ H.markedOp σ z p (0, 1) = 0 := by
  have h := H.markedOp_comp_sum_prod σ z p hn 0 1 {0} {0, 1}
    (fun r₁ r₂ h => Finset.mem_singleton.2 (funext fun i => by
      have := markKind_fst_apply σ z r₁ r₂ h i
      simp only [Pi.zero_apply] at this ⊢
      omega))
    (fun a ha _ => ha)
  have hne : ∀ (k : Fin n) (b : ℤ), ((Pi.single k (1 : ℤ) : Fin n → ℤ), b) ≠ (0, 1) :=
    fun k b h => by simpa using congrFun (congrArg Prod.fst h) k
  simp only [Finset.sum_singleton, Finset.sum_pair (show (0 : ℤ) ≠ 1 from zero_ne_one),
    sub_zero, sub_self, hne, if_false, Finset.sum_const_zero, add_zero] at h
  exact h

/-- The constant operator of a single mark. -/
theorem sum_ite_mark (k : Fin n) (o : ℤ) :
    ((∑ i, if ((Pi.single (σ.symm i) (1 : ℤ) : Fin n → ℤ), if z.2 = i then (1 : ℤ) else 0) =
        ((Pi.single k (1 : ℤ) : Fin n → ℤ), o) then dropVar p (H.O.symm i) else 0) +
      ∑ i, if ((Pi.single i (1 : ℤ) : Fin n → ℤ), if z.1 = i then (1 : ℤ) else 0) =
        ((Pi.single k (1 : ℤ) : Fin n → ℤ), o) then dropVar p i else 0) =
      (if (if z.2 = σ k then (1 : ℤ) else 0) = o then dropVar p (H.O.symm (σ k)) else 0) +
        if (if z.1 = k then (1 : ℤ) else 0) = o then dropVar p k else 0 := by
  have hk : ∀ {i j : Fin n}, (Pi.single i (1 : ℤ) : Fin n → ℤ) = Pi.single j 1 → i = j := by
    intro i j h
    by_contra hij
    simpa [Pi.single_apply, hij] using congrFun h i
  rw [Finset.sum_eq_single (σ k) (fun i _ hi => if_neg fun h => hi ?_)
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single k (fun i _ hi => if_neg fun h => hi (hk (congrArg Prod.fst h)))
      (fun h => absurd (Finset.mem_univ _) h), Equiv.symm_apply_apply]
  · simp only [Prod.mk.injEq, true_and]
  · rw [← hk (congrArg Prod.fst h), Equiv.apply_symm_apply]

/-- The first summand of a single mark. -/
theorem markKind_fst_mem_single (k : Fin n) (o : ℤ) (r₁ r₂ : RectB n)
    (h : markKind σ z r₁.chain + markKind σ z r₂.chain = (Pi.single k 1, o)) :
    (markKind σ z r₁.chain).1 ∈ ({0, Pi.single k 1} : Finset (Fin n → ℤ)) := by
  have h' := fun i => markKind_fst_apply σ z r₁ r₂ h i
  rcases (h' k).1 with hk | hk
  · refine Finset.mem_insert.2 (Or.inl (funext fun i => ?_))
    have := h' i
    rcases eq_or_ne i k with rfl | hi
    · simpa using hk
    · rw [Pi.single_eq_of_ne hi] at this
      simp only [Pi.zero_apply]
      omega
  · refine Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (funext fun i => ?_)))
    have := h' i
    rcases eq_or_ne i k with rfl | hi
    · simpa using hk
    · rw [Pi.single_eq_of_ne hi] at this ⊢
      omega

/-- **The composites with a total of one mark.**  With no, one or two at `z` they give the
variables of the row and of the column of the mark that have this total at `z`. -/
theorem markedOp_comp_single (hn : 2 ≤ n) (k : Fin n) :
    H.markedOp σ z p (Pi.single k 1, 0) ∘ₗ H.markedOp σ z p (0, 0) +
        H.markedOp σ z p (0, 0) ∘ₗ H.markedOp σ z p (Pi.single k 1, 0) =
      (if z.2 = σ k then 0 else dropVar p (H.O.symm (σ k))) +
        (if z.1 = k then 0 else dropVar p k) ∧
    (H.markedOp σ z p (Pi.single k 1, 1) ∘ₗ H.markedOp σ z p (0, 0) +
          H.markedOp σ z p (Pi.single k 1, 0) ∘ₗ H.markedOp σ z p (0, 1)) +
        (H.markedOp σ z p (0, 1) ∘ₗ H.markedOp σ z p (Pi.single k 1, 0) +
          H.markedOp σ z p (0, 0) ∘ₗ H.markedOp σ z p (Pi.single k 1, 1)) =
      (if z.2 = σ k then dropVar p (H.O.symm (σ k)) else 0) +
        (if z.1 = k then dropVar p k else 0) ∧
    H.markedOp σ z p (Pi.single k 1, 1) ∘ₗ H.markedOp σ z p (0, 1) +
        H.markedOp σ z p (0, 1) ∘ₗ H.markedOp σ z p (Pi.single k 1, 1) = 0 := by
  have h0 : (0 : Fin n → ℤ) ≠ Pi.single k 1 := fun h => by simpa using congrFun h k
  have h := fun o S hS =>
    (H.markedOp_comp_sum_prod σ z p hn (Pi.single k 1) o {0, Pi.single k 1} S
      (markKind_fst_mem_single σ z k o) hS).trans (H.sum_ite_mark σ z p k o)
  refine ⟨?_, ?_, ?_⟩
  · have h' := h 0 {0} (fun a ha hb => by simp at ha hb ⊢; omega)
    simp only [Finset.sum_pair h0, Finset.sum_singleton, sub_zero, sub_self] at h'
    rw [h']
    congr 1 <;> split_ifs <;> first | rfl | simp_all
  · have h' := h 1 {0, 1} (fun a ha _ => ha)
    simp only [Finset.sum_pair h0, Finset.sum_pair (show (0 : ℤ) ≠ 1 from zero_ne_one),
      sub_zero, sub_self] at h'
    rw [h']
    congr 1 <;> split_ifs <;> first | rfl | simp_all
  · have h' := h 2 {1} (fun a ha hb => by simp at ha hb ⊢; omega)
    simp only [Finset.sum_pair h0, Finset.sum_singleton, sub_zero, sub_self,
      show (2 : ℤ) - 1 = 1 from rfl] at h'
    rw [h']
    split_ifs <;> simp_all

/-- A total of two marks has no row and no column. -/
theorem sum_ite_mark_two (k l : Fin n) (o : ℤ) :
    ((∑ i, if ((Pi.single (σ.symm i) (1 : ℤ) : Fin n → ℤ), if z.2 = i then (1 : ℤ) else 0) =
        ((Pi.single k (1 : ℤ) : Fin n → ℤ) + Pi.single l 1, o) then dropVar p (H.O.symm i) else 0) +
      ∑ i, if ((Pi.single i (1 : ℤ) : Fin n → ℤ), if z.1 = i then (1 : ℤ) else 0) =
        ((Pi.single k (1 : ℤ) : Fin n → ℤ) + Pi.single l 1, o) then dropVar p i else 0) = 0 := by
  have hne : ∀ (a : Fin n) (b : ℤ), ((Pi.single a (1 : ℤ) : Fin n → ℤ), b) ≠
      ((Pi.single k (1 : ℤ) : Fin n → ℤ) + Pi.single l 1, o) := fun a b h => by
    have := congrArg (fun f : Fin n → ℤ => ∑ i, f i) (congrArg Prod.fst h)
    simp [Finset.sum_add_distrib] at this
  simp only [hne, if_false, Finset.sum_const_zero, add_zero]

/-- The first summand of two marks in different columns. -/
theorem markKind_fst_mem_pair {k l : Fin n} (hkl : k ≠ l) (o : ℤ) (r₁ r₂ : RectB n)
    (h : markKind σ z r₁.chain + markKind σ z r₂.chain = (Pi.single k 1 + Pi.single l 1, o)) :
    (markKind σ z r₁.chain).1 ∈ ({0, Pi.single k 1, Pi.single l 1,
      Pi.single k 1 + Pi.single l 1} : Finset (Fin n → ℤ)) := by
  have h' := fun i => markKind_fst_apply σ z r₁ r₂ h i
  have hi : ∀ i, i ≠ k → i ≠ l → (markKind σ z r₁.chain).1 i = 0 := fun i hk hl => by
    have := h' i
    rw [Pi.add_apply, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hl] at this
    omega
  have key : (markKind σ z r₁.chain).1 = Pi.single k ((markKind σ z r₁.chain).1 k) +
      Pi.single l ((markKind σ z r₁.chain).1 l) := by
    funext i
    rcases eq_or_ne i k with rfl | hk
    · simp [Pi.single_eq_of_ne hkl]
    rcases eq_or_ne i l with rfl | hl
    · simp [Pi.single_eq_of_ne hkl.symm]
    simp [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hl, hi i hk hl]
  rcases (h' k).1 with hk | hk <;> rcases (h' l).1 with hl | hl <;>
    · rw [key, hk, hl]
      simp

/-- **The composites with a total of two marks in different columns cancel.** -/
theorem markedOp_comp_pair (hn : 2 ≤ n) {k l : Fin n} (hkl : k ≠ l) (o : ℤ) (S : Finset ℤ)
    (hS : ∀ a ∈ ({0, 1} : Finset ℤ), o - a ∈ ({0, 1} : Finset ℤ) → a ∈ S) :
    (∑ a ∈ S, H.markedOp σ z p (Pi.single k 1 + Pi.single l 1, o - a) ∘ₗ
        H.markedOp σ z p (0, a)) +
      ((∑ a ∈ S, H.markedOp σ z p (Pi.single l 1, o - a) ∘ₗ
          H.markedOp σ z p (Pi.single k 1, a)) +
        ((∑ a ∈ S, H.markedOp σ z p (Pi.single k 1, o - a) ∘ₗ
            H.markedOp σ z p (Pi.single l 1, a)) +
          ∑ a ∈ S, H.markedOp σ z p (0, o - a) ∘ₗ
            H.markedOp σ z p (Pi.single k 1 + Pi.single l 1, a))) = 0 := by
  have h01 : (0 : Fin n → ℤ) ∉ ({Pi.single k 1, Pi.single l 1,
      Pi.single k 1 + Pi.single l 1} : Finset (Fin n → ℤ)) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simpa using congrFun h k
    · simpa using congrFun h l
    · simpa [Pi.single_eq_of_ne hkl] using congrFun h k
  have h12 : Pi.single k 1 ∉ ({Pi.single l 1, Pi.single k 1 + Pi.single l 1} :
      Finset (Fin n → ℤ)) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simpa [Pi.single_eq_of_ne hkl] using congrFun h k
    · simpa [Pi.single_eq_of_ne hkl.symm] using congrFun h l
  have h23 : Pi.single l 1 ≠ (Pi.single k 1 + Pi.single l 1 : Fin n → ℤ) := fun h => by
    simpa [Pi.single_eq_of_ne hkl] using congrFun h k
  have h := H.markedOp_comp_sum_prod σ z p hn (Pi.single k 1 + Pi.single l 1) o _ S
    (markKind_fst_mem_pair σ z hkl o) hS
  rw [H.sum_ite_mark_two σ z p k l o, Finset.sum_insert h01, Finset.sum_insert h12,
    Finset.sum_pair h23] at h
  simp only [sub_zero, sub_self, add_sub_cancel_left, add_sub_cancel_right] at h
  exact h

/-- **The composites with a total of twice one mark cancel.** -/
theorem markedOp_comp_double (hn : 2 ≤ n) (k : Fin n) (o : ℤ) (S : Finset ℤ)
    (hS : ∀ a ∈ ({0, 1} : Finset ℤ), o - a ∈ ({0, 1} : Finset ℤ) → a ∈ S) :
    ∑ a ∈ S, H.markedOp σ z p (Pi.single k 1, o - a) ∘ₗ H.markedOp σ z p (Pi.single k 1, a) =
      0 := by
  have h := H.markedOp_comp_sum_prod σ z p hn (Pi.single k 1 + Pi.single k 1) o
    {Pi.single k 1} S (fun r₁ r₂ h => Finset.mem_singleton.2 (funext fun i => by
      have := markKind_fst_apply σ z r₁ r₂ h i
      rcases eq_or_ne i k with rfl | hi
      · rw [Pi.add_apply, Pi.single_eq_same] at this
        rw [Pi.single_eq_same]
        omega
      · rw [Pi.add_apply, Pi.single_eq_of_ne hi] at this
        rw [Pi.single_eq_of_ne hi]
        omega)) hS
  rw [H.sum_ite_mark_two σ z p k k o, Finset.sum_singleton] at h
  simpa only [add_sub_cancel_left] using h

/-- The two multiplicities at `z` together give all the rectangles with given marks. -/
theorem markedOp_add_markedOp (v : Fin n → ℤ) :
    H.markedOp σ z p (v, 0) + H.markedOp σ z p (v, 1) = H.markSum σ p v := by
  refine lhom_ext_single_one fun x m => ?_
  rw [LinearMap.add_apply, markedOp, markedOp, markSum, weightedChainOp_single,
    weightedChainOp_single, weightedChainOp_single, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hv : (fun i => r.rect.chain (i, σ i)) = v
  · rw [if_pos hv]
    rcases r.rect.chain_eq_zero_or_eq_one z with h | h
    · rw [if_pos (show markKind σ z r.rect.chain = (v, 0) from Prod.ext hv h),
        if_neg (fun h' => zero_ne_one (h.symm.trans (congrArg Prod.snd h'))), add_zero]
    · rw [if_neg (fun h' => one_ne_zero (h.symm.trans (congrArg Prod.snd h'))),
        if_pos (show markKind σ z r.rect.chain = (v, 1) from Prod.ext hv h), zero_add]
  · rw [if_neg (fun h => hv (congrArg Prod.fst h)), if_neg (fun h => hv (congrArg Prod.fst h)),
      if_neg hv, add_zero]

/-- **The counting operators by their parts without and with the variable of `p`.** -/
theorem countOp_eq_markedOp_add (v : Fin n → ℤ) :
    H.countOp (ZMod 2) ∅ v = H.markedOp H.X (p, H.O p) p (v, 0) +
      mulVar (ZMod 2) (Equiv.Perm (Fin n)) p ∘ₗ H.markedOp H.X (p, H.O p) p (v, 1) := by
  refine lhom_ext_single_one fun x m => ?_
  rw [LinearMap.add_apply, LinearMap.comp_apply, markedOp, markedOp, countOp_single, one_smul,
    weightedChainOp_single, weightedChainOp_single, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hE : ∀ c : Fin n, c ∈ (∅ : Finset (Fin n)) →
      Function.update r.rect.chain (p, H.O p) 0 (c, H.X c) = 0 :=
    fun c hc => absurd hc (Finset.notMem_empty c)
  simp only [one_smul, chainTermOn, if_pos hE]
  by_cases hv : (fun i => r.rect.chain (i, H.X i)) = v
  · rw [if_pos (show H.ChainCond ∅ v r.rect.chain from
      ⟨hv, fun i hi => absurd hi (Finset.notMem_empty i)⟩)]
    rcases r.rect.chain_eq_zero_or_eq_one (p, H.O p) with h | h
    · rw [if_pos (show markKind H.X (p, H.O p) r.rect.chain = (v, 0) from Prod.ext hv h),
        if_neg (fun h' => zero_ne_one (h.symm.trans (congrArg Prod.snd h'))), map_zero, add_zero,
        Function.update_eq_self_iff.2 h.symm]
    · rw [if_neg (fun h' => one_ne_zero (h.symm.trans (congrArg Prod.snd h'))),
        if_pos (show markKind H.X (p, H.O p) r.rect.chain = (v, 1) from Prod.ext hv h), zero_add,
        mulVar_single, add_assoc]
      congr 3
      funext i
      simp only [chainExponent, Pi.add_apply]
      rcases eq_or_ne i p with rfl | hi
      · simp [h]
      · rw [Function.update_of_ne (fun e => hi (congrArg Prod.fst e)), Pi.single_eq_of_ne hi,
          add_zero]
  · rw [if_neg (fun h => hv h.1), if_neg (fun h => hv (congrArg Prod.fst h)),
      if_neg (fun h => hv (congrArg Prod.fst h)), map_zero, add_zero]

end Diagram

end Grid
