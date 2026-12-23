/-
Lemmas only: signed counts of permutations with prescribed numbers of points in crossing boxes, as
bordered determinants.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bordered determinants for permutations with prescribed points in boxes

Let `u t ×ˢ v t` be boxes in a square, and `N` a strict order in which two boxes through one cell
are comparable, `N a b` meaning that `a` crosses `b` with fewer columns and more rows.  Suppose
that, summed with signs, the permutations with one given vector of numbers of points in the boxes,
two or more in some box, cancel.  Then the signed number of permutations with one point in each
box of `P` and none in the others of `S` is, up to the sign `(-1) ^ #P`, the determinant of the
all-ones matrix bordered by the indicators of the columns and rows of the boxes, the lower right
corner being `1` at the boxes of `S` outside `P` plus the incidence of `N`.

## Main definitions

* `Grid.TileDet.count`: the number of points of a permutation in a box.
* `Grid.TileDet.bordered`: the bordered matrix.

## Main results

* `Grid.TileDet.sum_sign_eq_det`: the signed count is the determinant.
-/

namespace Grid.TileDet

open Finset Matrix

variable {α τ : Type*} [Fintype α] [DecidableEq α] [Fintype τ] [DecidableEq τ]
  (u v : τ → Finset α)

/-- The number of points of the permutation `x` in the box `t`. -/
def count (x : Equiv.Perm α) (t : τ) : ℕ := ((u t).filter fun i => x i ∈ v t).card

variable (N : τ → τ → Prop) [DecidableRel N]

/-- The lower right block: the identity on the boxes outside `S`; on those of `S` the incidence
of `N`, with `1` on the diagonal at the boxes outside `P`. -/
def cornerBlock (S P : Finset τ) : Matrix τ τ ℤ :=
  Matrix.of fun t s =>
    if t ∈ S then (if t = s ∧ t ∉ P then 1 else 0) + (if N t s then 1 else 0)
    else if t = s then 1 else 0

/-- The all-ones matrix bordered by the columns and the rows of the boxes. -/
def bordered (S P : Finset τ) : Matrix (α ⊕ τ) (α ⊕ τ) ℤ :=
  fromBlocks (Matrix.of fun _ _ => 1) (Matrix.of fun i t => if i ∈ u t then 1 else 0)
    (Matrix.of fun t j => if t ∈ S ∧ j ∈ v t then 1 else 0) (cornerBlock N S P)

variable {u v N}

omit [DecidableEq τ] in
/-- A vector of counts in which some box has two points carries no signed permutations, so
neither does any condition on the counts that implies it. -/
theorem sum_sign_eq_zero_of_crowded
    (hcancel : ∀ ν : τ → ℕ, (∃ t, 2 ≤ ν t) →
      ∑ x ∈ univ.filter (fun x => count u v x = ν), (Equiv.Perm.sign x : ℤ) = 0)
    (f : (τ → ℕ) → Prop) [DecidablePred f] (hf : ∀ ν, f ν → ∃ t, 2 ≤ ν t) :
    ∑ x ∈ univ.filter (fun x => f (count u v x)), (Equiv.Perm.sign x : ℤ) = 0 := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun x => f (count u v x))
    (t := (univ.filter fun x => f (count u v x)).image (count u v)) (g := count u v)
    fun x hx => mem_image_of_mem _ hx]
  refine sum_eq_zero fun ν hν => ?_
  obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hν
  have hf₀ := (mem_filter.1 hx₀).2
  rw [filter_filter, show (univ.filter fun x => f (count u v x) ∧ count u v x = count u v x₀) =
    univ.filter fun x => count u v x = count u v x₀ from
      filter_congr fun x _ => ⟨And.right, fun e => ⟨e ▸ hf₀, e⟩⟩]
  exact hcancel _ (hf _ hf₀)

variable [Std.Irrefl N] [IsTrans τ N]

omit [DecidableEq τ] in
/-- The number of boxes before a box grows along the order. -/
theorem card_before_lt {a b : τ} (h : N a b) :
    (univ.filter fun s => N s a).card < (univ.filter fun s => N s b).card := by
  refine card_lt_card ?_
  rw [ssubset_iff_of_subset fun s hs => mem_filter.2 ⟨mem_univ s,
    _root_.trans (mem_filter.1 hs).2 h⟩]
  exact ⟨a, mem_filter.2 ⟨mem_univ a, h⟩, fun ha => irrefl a (mem_filter.1 ha).2⟩

/-- Without positive boxes the lower right block is unitriangular. -/
theorem det_cornerBlock_empty (S : Finset τ) : (cornerBlock N S ∅).det = 1 := by
  classical
  let c : τ → ℕ := fun t => (univ.filter fun s => N s t).card
  have htri : (cornerBlock N S ∅).BlockTriangular c := by
    intro t s hts
    have hne : t ≠ s := fun e => (ne_of_lt hts) (congrArg c e.symm)
    have hN : ¬ N t s := fun h => absurd (card_before_lt h) (not_lt.2 hts.le)
    simp [cornerBlock, hne, hN]
  rw [htri.det]
  refine prod_eq_one fun a _ => ?_
  have hblock : (cornerBlock N S ∅).toSquareBlock c a = 1 := by
    ext ⟨t, ht⟩ ⟨s, hs⟩
    have hN : ¬ N t s := fun h => (card_before_lt h).ne (ht.trans hs.symm)
    by_cases hts : t = s
    · subst hts
      simp [toSquareBlock_def, cornerBlock, irrefl]
    · simp [toSquareBlock_def, cornerBlock, hts, hN]
  rw [hblock, det_one]

/-- Without positive boxes the determinant is the signed number of permutations with no point in
the boxes of `S`. -/
theorem det_bordered_empty
    (hu : ∀ t, (u t).Nonempty) (hN : ∀ a b, N a b → u a ⊆ u b ∧ v b ⊆ v a)
    (hcomp : ∀ a b, ∀ i ∈ u a, ∀ j ∈ v a, i ∈ u b → j ∈ v b → a ≠ b → N a b ∨ N b a)
    (S : Finset τ) :
    (bordered u v N S ∅).det =
      ∑ x ∈ univ.filter (fun x => ∀ t ∈ S, count u v x t = 0), (Equiv.Perm.sign x : ℤ) := by
  classical
  -- the last box through a cell
  let Last : τ → α → Prop := fun t j => j ∈ v t ∧ ∀ s ∈ S, N t s → j ∉ v s
  have hex : ∀ t ∈ S, ∀ i ∈ u t, ∀ j ∈ v t, ∃! m, m ∈ S ∧ i ∈ u m ∧ Last m j := by
    intro t ht i hi j hj
    obtain ⟨m, hm, hmax⟩ := (S.filter fun s => i ∈ u s ∧ j ∈ v s).exists_max_image
      (fun s => (univ.filter fun r => N r s).card) ⟨t, mem_filter.2 ⟨ht, hi, hj⟩⟩
    obtain ⟨hmS, hmi, hmj⟩ := mem_filter.1 hm
    refine ⟨m, ⟨hmS, hmi, hmj, fun s hs hms hsj => ?_⟩, fun m' hm' => ?_⟩
    · exact absurd (card_before_lt hms)
        (not_lt.2 (hmax s (mem_filter.2 ⟨hs, (hN m s hms).1 hmi, hsj⟩)))
    · obtain ⟨hm'S, hm'i, hm'j, hm'last⟩ := hm'
      by_contra hne
      rcases hcomp m' m i hm'i j hm'j hmi hmj hne with h | h
      · exact hm'last m hmS h hmj
      · exact absurd (card_before_lt h)
          (not_lt.2 (hmax m' (mem_filter.2 ⟨hm'S, hm'i, hm'j⟩)))
  let W : Matrix τ α ℤ := Matrix.of fun t j => if t ∈ S ∧ Last t j then 1 else 0
  have hA : cornerBlock N S ∅ * W =
      Matrix.of fun t j => if t ∈ S ∧ j ∈ v t then 1 else 0 := by
    ext t j
    rw [mul_apply, Matrix.of_apply]
    by_cases ht : t ∈ S
    swap
    · rw [Fintype.sum_eq_single t fun s hs => by simp [cornerBlock, ht, Ne.symm hs]]
      simp [cornerBlock, W, ht]
    have hsum : ∀ s, cornerBlock N S ∅ t s * W s j =
        if s ∈ S ∧ Last s j ∧ (t = s ∨ N t s) then 1 else 0 := by
      intro s
      have : ¬ (t = s ∧ N t s) := fun h => irrefl t (by rw [← h.1] at h; exact h.2)
      by_cases h1 : t = s <;> by_cases h2 : N t s <;> by_cases h3 : s ∈ S ∧ Last s j <;>
        simp_all [cornerBlock, W]
    simp only [hsum]
    by_cases hj : j ∈ v t
    · obtain ⟨i, hi⟩ := hu t
      obtain ⟨m, hm, huniq⟩ := hex t ht i hi j hj
      obtain ⟨hmS, hmi, hmlast⟩ := hm
      rw [Fintype.sum_eq_single m, if_pos, if_pos ⟨ht, hj⟩]
      · refine ⟨hmS, hmlast, ?_⟩
        by_cases h : t = m
        · exact Or.inl h
        · rcases hcomp t m i hi j hj hmi hmlast.1 h with h' | h'
          · exact Or.inr h'
          · exact absurd hj (hmlast.2 t ht h')
      · intro s hs
        rw [if_neg]
        rintro ⟨hsS, hslast, hts⟩
        refine hs (huniq s ⟨hsS, ?_, hslast⟩)
        rcases hts with rfl | h
        · exact hi
        · exact (hN t s h).1 hi
    · rw [if_neg fun h => hj h.2, sum_eq_zero]
      intro s _
      rw [if_neg]
      rintro ⟨-, hslast, rfl | h⟩
      · exact hj hslast.1
      · exact hj ((hN t s h).2 hslast.1)
  let U : Matrix α τ ℤ := Matrix.of fun i t => if i ∈ u t then 1 else 0
  let Z : Matrix α α ℤ := Matrix.of fun i j => if ∀ t ∈ S, i ∈ u t → j ∉ v t then 1 else 0
  have hB : (Matrix.of fun _ _ => (1 : ℤ)) - U * W = Z := by
    ext i j
    rw [Matrix.sub_apply, mul_apply]
    simp only [U, W, Z, Matrix.of_apply, ite_mul, one_mul, zero_mul, ← ite_and]
    by_cases h : ∀ t ∈ S, i ∈ u t → j ∉ v t
    · rw [if_pos h, sum_eq_zero, sub_zero]
      intro t _
      rw [if_neg]
      rintro ⟨hi, ht, hlast⟩
      exact h t ht hi hlast.1
    · push Not at h
      obtain ⟨t, ht, hi, hj⟩ := h
      rw [if_neg fun h' => h' t ht hi hj]
      obtain ⟨m, hm, huniq⟩ := hex t ht i hi j hj
      rw [Fintype.sum_eq_single m, if_pos ⟨hm.2.1, hm.1, hm.2.2⟩, sub_self]
      intro s hs
      rw [if_neg]
      rintro ⟨hi', hs', hlast⟩
      exact hs (huniq s ⟨hs', hi', hlast⟩)
  have hdet : (bordered u v N S ∅).det = Z.det := by
    have hR : (fromBlocks (1 : Matrix α α ℤ) 0 (-W) (1 : Matrix τ τ ℤ)).det = 1 := by
      rw [det_fromBlocks_zero₁₂, det_one, det_one, one_mul]
    have hmul : bordered u v N S ∅ * fromBlocks (1 : Matrix α α ℤ) 0 (-W) (1 : Matrix τ τ ℤ) =
        fromBlocks Z U 0 (cornerBlock N S ∅) := by
      rw [bordered, fromBlocks_multiply]
      congr 1
      · rw [Matrix.mul_one, Matrix.mul_neg, ← sub_eq_add_neg]
        exact hB
      · simp [U]
      · rw [Matrix.mul_one, Matrix.mul_neg, hA, add_neg_cancel]
      · simp
    have := congrArg Matrix.det hmul
    rwa [det_mul, hR, mul_one, det_fromBlocks_zero₂₁, det_cornerBlock_empty, mul_one] at this
  rw [hdet, ← det_transpose, det_apply', sum_filter]
  refine sum_congr rfl fun x _ => ?_
  simp only [Z, transpose_apply, Matrix.of_apply, prod_boole, mem_univ, true_implies]
  have hiff : (∀ i, ∀ t ∈ S, i ∈ u t → x i ∉ v t) ↔ ∀ t ∈ S, count u v x t = 0 := by
    simp only [count, card_eq_zero, filter_eq_empty_iff]
    exact ⟨fun h t ht i hi => h i t ht hi, fun h i t ht hi => h t ht hi⟩
  by_cases h : ∀ t ∈ S, count u v x t = 0
  · rw [if_pos (hiff.2 h), if_pos h]
    simp
  · rw [if_neg (fun e => h (hiff.1 e)), if_neg h]
    simp

/-- **Bordered determinant.**  The signed number of permutations with one point in each box of
`P` and none in the other boxes of `S` is `(-1) ^ #P` times the bordered determinant. -/
theorem sum_sign_eq_det
    (hu : ∀ t, (u t).Nonempty) (hN : ∀ a b, N a b → u a ⊆ u b ∧ v b ⊆ v a)
    (hcomp : ∀ a b, ∀ i ∈ u a, ∀ j ∈ v a, i ∈ u b → j ∈ v b → a ≠ b → N a b ∨ N b a)
    (hcancel : ∀ ν : τ → ℕ, (∃ t, 2 ≤ ν t) →
      ∑ x ∈ univ.filter (fun x => count u v x = ν), (Equiv.Perm.sign x : ℤ) = 0)
    (P S : Finset τ) (hPS : P ⊆ S) :
    ∑ x ∈ univ.filter (fun x => ∀ t ∈ S, count u v x t = if t ∈ P then 1 else 0),
        (Equiv.Perm.sign x : ℤ) = (-1) ^ P.card * (bordered u v N S P).det := by
  classical
  induction P using Finset.induction_on generalizing S with
  | empty =>
    rw [det_bordered_empty hu hN hcomp]
    simp
  | insert t P ht ih =>
    have htS : t ∈ S := hPS (mem_insert_self t P)
    have hP : P ⊆ S := fun s hs => hPS (mem_insert_of_mem hs)
    have hP' : P ⊆ S.erase t := fun s hs => mem_erase.2 ⟨fun e => ht (e ▸ hs), hP hs⟩
    -- the counts
    let C : Finset τ → Finset τ → (τ → ℕ) → Prop := fun S P ν =>
      ∀ s ∈ S, ν s = if s ∈ P then 1 else 0
    have hsplit : ∀ ν : τ → ℕ, (if C (S.erase t) P ν then (1 : ℤ) else 0) =
        (if C S (insert t P) ν then 1 else 0) + (if C S P ν then 1 else 0)
          + (if C (S.erase t) P ν ∧ 2 ≤ ν t then 1 else 0) := by
      intro ν
      have h1 : C S (insert t P) ν ↔ C (S.erase t) P ν ∧ ν t = 1 := by
        simp only [C]
        constructor
        · refine fun h => ⟨fun s hs => ?_, by simpa using h t htS⟩
          obtain ⟨hne, hs'⟩ := mem_erase.1 hs
          simpa [hne] using h s hs'
        · rintro ⟨h, h'⟩ s hs
          by_cases e : s = t
          · subst e; simpa using h'
          · simpa [e] using h s (mem_erase.2 ⟨e, hs⟩)
      have h0 : C S P ν ↔ C (S.erase t) P ν ∧ ν t = 0 := by
        simp only [C]
        constructor
        · exact fun h => ⟨fun s hs => h s (mem_of_mem_erase hs), by simpa [ht] using h t htS⟩
        · rintro ⟨h, h'⟩ s hs
          by_cases e : s = t
          · subst e; simpa [ht] using h'
          · exact h s (mem_erase.2 ⟨e, hs⟩)
      simp only [h1, h0]
      by_cases h : C (S.erase t) P ν
      · rcases lt_trichotomy (ν t) 1 with e | e | e
        · simp [h, show ν t = 0 by omega]
        · simp [h, e]
        · simp [h, show ν t ≠ 1 by omega, show ν t ≠ 0 by omega, show 2 ≤ ν t by omega]
      · simp [h]
    have hsum : ∑ x ∈ univ.filter (fun x => C (S.erase t) P (count u v x)),
          (Equiv.Perm.sign x : ℤ) =
        (∑ x ∈ univ.filter (fun x => C S (insert t P) (count u v x)), (Equiv.Perm.sign x : ℤ))
          + ∑ x ∈ univ.filter (fun x => C S P (count u v x)), (Equiv.Perm.sign x : ℤ) := by
      have hz := sum_sign_eq_zero_of_crowded hcancel
        (fun ν => C (S.erase t) P ν ∧ 2 ≤ ν t) fun ν h => ⟨t, h.2⟩
      have hz' := hz
      rw [sum_filter] at hz'
      simp only [sum_filter]
      refine Eq.trans ?_ (add_zero _)
      refine Eq.trans ?_ (congrArg _ hz')
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      have e := congrArg (· * (Equiv.Perm.sign x : ℤ)) (hsplit (count u v x))
      simpa only [add_mul, ite_mul, one_mul, zero_mul] using e
    -- the determinants
    have hdet : (bordered u v N S P).det =
        (bordered u v N S (insert t P)).det + (bordered u v N (S.erase t) P).det := by
      let M := bordered u v N S P
      have hrow : ∀ (S' P' : Finset τ), (∀ s, s ≠ t → ((s ∈ S' ↔ s ∈ S) ∧ (s ∈ P' ↔ s ∈ P))) →
          bordered u v N S' P' = M.updateRow (Sum.inr t) (bordered u v N S' P' (Sum.inr t)) := by
        intro S' P' h
        ext a b
        by_cases hat : a = Sum.inr t
        · subst hat; rw [updateRow_self]
        · rw [updateRow_ne hat]
          rcases a with i | s
          · rcases b with j | r <;> rfl
          · have hs : s ≠ t := fun e => hat (congrArg Sum.inr e)
            rcases b with j | r <;> simp [M, bordered, cornerBlock, (h s hs).1, (h s hs).2]
      rw [hrow S (insert t P) fun s hs => ⟨Iff.rfl, by simp [hs]⟩,
        hrow (S.erase t) P fun s hs => ⟨by simp [hs], Iff.rfl⟩, ← det_updateRow_add]
      congr 1
      ext a b
      by_cases hat : a = Sum.inr t
      · subst hat
        rw [updateRow_self, Pi.add_apply]
        rcases b with j | r
        · simp [bordered, htS]
        · by_cases e : t = r
          · subst e; simp [bordered, cornerBlock, htS, ht, irrefl]
          · simp [bordered, cornerBlock, htS, ht, e]
      · rw [updateRow_ne hat]
    have i1 := ih S hP
    have i2 := ih (S.erase t) hP'
    change ∑ x ∈ univ.filter (fun x => C (S.erase t) P (count u v x)), _ = _ at i2
    change ∑ x ∈ univ.filter (fun x => C S P (count u v x)), _ = _ at i1
    change ∑ x ∈ univ.filter (fun x => C S (insert t P) (count u v x)), _ = _
    rw [card_insert_of_notMem ht, pow_succ]
    rw [i1, i2, hdet] at hsum
    linear_combination -hsum

end Grid.TileDet
