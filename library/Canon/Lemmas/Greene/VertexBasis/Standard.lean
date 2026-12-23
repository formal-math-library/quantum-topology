/-
Standard vectors as combinations of segments.
-/
import Canon.Lemmas.Greene.Gappy.Bridge
import Canon.Lemmas.Greene.JustRightBridge
import Canon.Lemmas.Greene.VertexBasis.Basis

/-!
# Standard vectors in segments

The standard vector of index `j` of a changemaker, with `j` a natural number, written through its
support, and runs of vectors of norm two with the differences of unit vectors they span.

## Main definitions

* `Greene.stdVec σ j`, `Greene.stepVec i`, `Greene.stepRun a c`.

## Main statements

* `Greene.stdVec_eq_of_supports`, `Greene.stdVec_eq_of_supports_insert`,
  `Greene.stdVec_eq_of_isTightAt`: the shapes of standard vectors.
* `Greene.unit_sub_unit_mem`: telescoping.
* `Greene.HasBergeBasis.of_chain`: how a family is shown to have a Berge basis.
-/

namespace Greene

open Finset Matrix

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- The standard vector of the natural number `j`. -/
def stdVec (σ : Fin (n + 1) → ℤ) (j : ℕ) : Fin (n + 1) → ℤ :=
  if hj : j < n + 1 then standardVector σ ⟨j, hj⟩ else 0

/-- The difference of the unit vectors of `i - 1` and `i`. -/
def stepVec (i : ℕ) : Fin (n + 1) → ℤ := unit (i - 1) - unit i

/-- The rules that reduce the pairing of two combinations of segments and unit vectors of indices
at most `n` to linear arithmetic. -/
theorem segment_rules :
    (∀ i : ℕ, (stepVec i : Fin (n + 1) → ℤ) = unit (i - 1) - unit i) ∧
    (∀ x y z : Fin (n + 1) → ℤ, (x - y) ⬝ᵥ z = x ⬝ᵥ z - y ⬝ᵥ z ∧ (x + y) ⬝ᵥ z = x ⬝ᵥ z + y ⬝ᵥ z ∧
      x ⬝ᵥ (y - z) = x ⬝ᵥ y - x ⬝ᵥ z ∧ x ⬝ᵥ (y + z) = x ⬝ᵥ y + x ⬝ᵥ z) ∧
    (∀ x y : Fin (n + 1) → ℤ, (-x) ⬝ᵥ y = -(x ⬝ᵥ y) ∧ x ⬝ᵥ (-y) = -(x ⬝ᵥ y)) ∧
    (∀ (c : ℤ) (x y : Fin (n + 1) → ℤ), (c • x) ⬝ᵥ y = c * (x ⬝ᵥ y) ∧
      x ⬝ᵥ (c • y) = c * (x ⬝ᵥ y)) ∧
    (∀ c d : ℕ, d ≤ n →
      (unit c : Fin (n + 1) → ℤ) ⬝ᵥ unit d = if d = c then 1 else 0) ∧
    (∀ a b c : ℕ, c ≤ n →
      (seg a b : Fin (n + 1) → ℤ) ⬝ᵥ unit c = if a ≤ c ∧ c < b then 1 else 0) ∧
    (∀ a b c : ℕ, c ≤ n →
      (unit c : Fin (n + 1) → ℤ) ⬝ᵥ seg a b = if a ≤ c ∧ c < b then 1 else 0) ∧
    ∀ a b c d : ℕ, b ≤ n + 1 →
      (seg a b : Fin (n + 1) → ℤ) ⬝ᵥ seg c d = ((min b d - max a c : ℕ) : ℤ) :=
  ⟨fun _ => rfl,
    fun x y z => ⟨sub_dotProduct x y z, add_dotProduct x y z, dotProduct_sub x y z,
      dotProduct_add x y z⟩,
    fun x y => ⟨neg_dotProduct x y, dotProduct_neg x y⟩,
    fun c x y => ⟨smul_dotProduct c x y, dotProduct_smul c x y⟩,
    fun c _ hd => unit_dotProduct_unit c hd, fun a b _ hc => seg_dotProduct_unit a b hc,
    fun a b _ hc => unit_dotProduct_seg hc a b, fun _ _ _ _ hb => seg_dotProduct_seg hb⟩

/-- The vectors `stepVec` of the indices `a, …, a + c - 1`. -/
def stepRun (a c : ℕ) : List (Fin (n + 1) → ℤ) := (List.range' a c).map stepVec

/-- Membership in a run. -/
theorem mem_stepRun {a c : ℕ} {x : Fin (n + 1) → ℤ} :
    x ∈ stepRun a c ↔ ∃ i, (a ≤ i ∧ i < a + c) ∧ x = stepVec i := by
  simp [stepRun, List.mem_range'_1, eq_comm]

/-- A statement about all vectors of a run. -/
theorem forall_mem_stepRun {a c : ℕ} {p : (Fin (n + 1) → ℤ) → Prop} :
    (∀ x ∈ stepRun a c, p x) ↔ ∀ i, a ≤ i → i < a + c → p (stepVec i) :=
  ⟨fun h i h1 h2 => h _ (mem_stepRun.2 ⟨i, ⟨h1, h2⟩, rfl⟩), fun h x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_stepRun.1 hx
    exact h i hi.1 hi.2⟩

/-- The first vector of a run. -/
theorem head?_stepRun (a : ℕ) {c : ℕ} (hc : 0 < c) :
    (stepRun a c : List (Fin (n + 1) → ℤ)).head? = some (stepVec a) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hc
  simp [stepRun, List.range'_succ]

/-- The last vector of a run. -/
theorem getLast?_stepRun (a : ℕ) {c : ℕ} (hc : 0 < c) :
    (stepRun a c : List (Fin (n + 1) → ℤ)).getLast? = some (stepVec (a + c - 1)) := by
  simp [stepRun, List.getLast?_map, List.getLast?_range', hc.ne']

/-- An empty run. -/
@[simp] theorem stepRun_zero (a : ℕ) : (stepRun a 0 : List (Fin (n + 1) → ℤ)) = [] := rfl

/-- A run by its first vector. -/
theorem stepRun_succ (a c : ℕ) :
    (stepRun a (c + 1) : List (Fin (n + 1) → ℤ)) = stepVec a :: stepRun (a + 1) c := by
  simp [stepRun, List.range'_succ]

/-- A run is a chain. -/
theorem isChainList_stepRun : ∀ (c a : ℕ), 1 ≤ a → a + c ≤ n + 1 →
    IsChainList (stepRun a c : List (Fin (n + 1) → ℤ))
  | 0, _, _, _ => trivial
  | c + 1, a, ha, hac => by
    rw [stepRun_succ]
    refine (isChainList_stepRun c (a + 1) (by omega) (by omega)).cons (fun y hy => ?_)
      fun y hy => ?_
    · rcases Nat.eq_zero_or_pos c with rfl | hc
      · simp at hy
      · rw [head?_stepRun _ hc] at hy
        obtain rfl : stepVec (a + 1) = y := by simpa using hy
        simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction
    · cases c with
      | zero => simp at hy
      | succ c =>
        rw [stepRun_succ, List.tail_cons] at hy
        obtain ⟨i, hi, rfl⟩ := mem_stepRun.1 hy
        simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction

/-- The norms of a run. -/
theorem norms_stepRun {a c : ℕ} (ha : 1 ≤ a) (hac : a + c ≤ n + 1) :
    norms (stepRun a c : List (Fin (n + 1) → ℤ)) = List.replicate c 2 := by
  refine List.eq_replicate_iff.2 ⟨by simp [norms, stepRun], fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨i, hi, rfl⟩ := mem_stepRun.1 hx
  simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
    (try split_ifs) <;> first | omega | contradiction

/-- A statement about the first vector of a run followed by a list. -/
theorem forall_mem_head?_stepRun_append {a c : ℕ} {m : List (Fin (n + 1) → ℤ)}
    {p : (Fin (n + 1) → ℤ) → Prop} :
    (∀ y ∈ (stepRun a c ++ m).head?, p y) ↔
      (0 < c → p (stepVec a)) ∧ (c = 0 → ∀ y ∈ m.head?, p y) := by
  cases c <;> simp [stepRun_succ]

/-- A statement about all but the first vector of a run followed by a list. -/
theorem forall_mem_tail_stepRun_append {a c : ℕ} {m : List (Fin (n + 1) → ℤ)}
    {p : (Fin (n + 1) → ℤ) → Prop} :
    (∀ y ∈ (stepRun a c ++ m).tail, p y) ↔
      (∀ i, a < i → i < a + c → p (stepVec i)) ∧ (0 < c → ∀ y ∈ m, p y) ∧
        (c = 0 → ∀ y ∈ m.tail, p y) := by
  cases c with
  | zero => simp; intros; omega
  | succ c =>
    simp only [stepRun_succ, List.cons_append, List.tail_cons, List.forall_mem_append,
      forall_mem_stepRun, Nat.succ_pos, true_imp_iff, Nat.succ_ne_zero, IsEmpty.forall_iff,
      and_true]
    exact and_congr_left fun _ =>
      ⟨fun h i h1 h2 => h i h1 (by omega), fun h i h1 h2 => h i h1 (by omega)⟩

/-- The reversed run by its first vector. -/
theorem reverse_stepRun_succ (a c : ℕ) :
    ((stepRun a (c + 1)).reverse : List (Fin (n + 1) → ℤ)) =
      stepVec (a + c) :: (stepRun a c).reverse := by
  simp [stepRun, List.range'_concat]

/-- A statement about the first vector of a reversed run followed by a list. -/
theorem forall_mem_head?_reverse_stepRun_append {a c : ℕ} {m : List (Fin (n + 1) → ℤ)}
    {p : (Fin (n + 1) → ℤ) → Prop} :
    (∀ y ∈ ((stepRun a c).reverse ++ m).head?, p y) ↔
      (0 < c → p (stepVec (a + c - 1))) ∧ (c = 0 → ∀ y ∈ m.head?, p y) := by
  cases c <;> simp [reverse_stepRun_succ]

/-- A statement about all but the first vector of a reversed run followed by a list. -/
theorem forall_mem_tail_reverse_stepRun_append {a c : ℕ} {m : List (Fin (n + 1) → ℤ)}
    {p : (Fin (n + 1) → ℤ) → Prop} :
    (∀ y ∈ ((stepRun a c).reverse ++ m).tail, p y) ↔
      (∀ i, a ≤ i → i + 1 < a + c → p (stepVec i)) ∧ (0 < c → ∀ y ∈ m, p y) ∧
        (c = 0 → ∀ y ∈ m.tail, p y) := by
  cases c with
  | zero => simp; intros; omega
  | succ c =>
    simp only [reverse_stepRun_succ, List.cons_append, List.tail_cons, List.forall_mem_append,
      List.mem_reverse, forall_mem_stepRun, Nat.succ_pos, true_imp_iff, Nat.succ_ne_zero,
      IsEmpty.forall_iff, and_true]
    exact and_congr_left fun _ =>
      ⟨fun h i h1 h2 => h i h1 (by omega), fun h i h1 h2 => h i h1 (by omega)⟩

/-- A run followed by a chain. -/
theorem isChainList_stepRun_append {a c : ℕ} {m : List (Fin (n + 1) → ℤ)} (ha : 1 ≤ a)
    (hac : a + c ≤ n + 1) (hm : IsChainList m)
    (h1 : ∀ y ∈ m.head?, 0 < c → stepVec (a + c - 1) ⬝ᵥ y = -1)
    (h2 : ∀ y ∈ m, ∀ i, a ≤ i → i + 1 < a + c → stepVec i ⬝ᵥ y = 0)
    (h3 : ∀ y ∈ m.tail, ∀ i, a ≤ i → i < a + c → stepVec i ⬝ᵥ y = 0) :
    IsChainList (stepRun a c ++ m) := by
  refine (isChainList_stepRun c a ha hac).append hm (fun x hx y hy => ?_) (fun x hx y hy => ?_)
    fun x hx y hy => ?_
  · cases c with
    | zero => simp at hx
    | succ c =>
      rw [getLast?_stepRun a (Nat.succ_pos c)] at hx
      obtain rfl : stepVec (a + (c + 1) - 1) = x := by simpa using hx
      exact h1 y hy (Nat.succ_pos c)
  · cases c with
    | zero => simp at hx
    | succ c =>
      have hx' : x ∈ (stepRun a c : List (Fin (n + 1) → ℤ)) := by
        simpa [stepRun, List.range'_concat, List.map_append] using hx
      obtain ⟨i, hi, rfl⟩ := mem_stepRun.1 hx'
      exact h2 y hy i hi.1 (by omega)
  · obtain ⟨i, hi, rfl⟩ := mem_stepRun.1 hx
    exact h3 y hy i hi.1 hi.2

/-- A reversed run followed by a chain. -/
theorem isChainList_reverse_stepRun_append {a c : ℕ} {m : List (Fin (n + 1) → ℤ)} (ha : 1 ≤ a)
    (hac : a + c ≤ n + 1) (hm : IsChainList m)
    (h1 : ∀ y ∈ m.head?, 0 < c → stepVec a ⬝ᵥ y = -1)
    (h2 : ∀ y ∈ m, ∀ i, a < i → i < a + c → stepVec i ⬝ᵥ y = 0)
    (h3 : ∀ y ∈ m.tail, ∀ i, a ≤ i → i < a + c → stepVec i ⬝ᵥ y = 0) :
    IsChainList ((stepRun a c).reverse ++ m) := by
  refine (isChainList_stepRun c a ha hac).reverse.append hm (fun x hx y hy => ?_)
    (fun x hx y hy => ?_) fun x hx y hy => ?_
  · cases c with
    | zero => simp at hx
    | succ c =>
      obtain rfl : stepVec a = x := by simpa [stepRun_succ] using hx
      exact h1 y hy (Nat.succ_pos c)
  · cases c with
    | zero => simp at hx
    | succ c =>
      have hx' : x ∈ (stepRun (a + 1) c : List (Fin (n + 1) → ℤ)) := by
        simpa [stepRun_succ, List.dropLast_reverse] using hx
      obtain ⟨i, hi, rfl⟩ := mem_stepRun.1 hx'
      exact h2 y hy i (by omega) (by omega)
  · obtain ⟨i, hi, rfl⟩ := mem_stepRun.1 (List.mem_reverse.1 hx)
    exact h3 y hy i hi.1 hi.2

/-- The decoration of a run away from the index `1`. -/
theorem decoration_stepRun {a c : ℕ} (ha : 2 ≤ a) (hac : a + c ≤ n + 1) :
    decoration (stepRun a c : List (Fin (n + 1) → ℤ)) = List.replicate c (2, 0) := by
  refine List.eq_replicate_iff.2 ⟨by simp [decoration, stepRun], fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨i, hi, rfl⟩ := mem_stepRun.1 hx
  rw [Prod.mk.injEq]
  constructor <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction)

/-- The decoration of a reversed list. -/
theorem decoration_reverse (l : List (Fin (n + 1) → ℤ)) :
    decoration l.reverse = (decoration l).reverse :=
  List.map_reverse ..

/-- A vector at the index `m` and the run after it, `c` vectors in all. -/
def tailList (x : Fin (n + 1) → ℤ) (m : ℕ) : ℕ → List (Fin (n + 1) → ℤ)
  | 0 => []
  | c + 1 => x :: stepRun (m + 1) c

/-- A statement about all vectors of a tail. -/
theorem forall_mem_tailList {x : Fin (n + 1) → ℤ} {m c : ℕ} {p : (Fin (n + 1) → ℤ) → Prop} :
    (∀ y ∈ tailList x m c, p y) ↔
      (0 < c → p x) ∧ ∀ i, m < i → i < m + c → p (stepVec i) := by
  cases c with
  | zero => simp [tailList]; intros; omega
  | succ c =>
    simp only [tailList, List.forall_mem_cons, forall_mem_stepRun, Nat.succ_pos, true_imp_iff]
    exact and_congr_right fun _ =>
      ⟨fun h i h1 h2 => h i h1 (by omega), fun h i h1 h2 => h i h1 (by omega)⟩

/-- A statement about the first vector of a tail. -/
theorem forall_mem_head?_tailList {x : Fin (n + 1) → ℤ} {m c : ℕ}
    {p : (Fin (n + 1) → ℤ) → Prop} :
    (∀ y ∈ (tailList x m c).head?, p y) ↔ (0 < c → p x) := by
  cases c <;> simp [tailList]

/-- A statement about all but the first vector of a tail. -/
theorem forall_mem_tail_tailList {x : Fin (n + 1) → ℤ} {m c : ℕ}
    {p : (Fin (n + 1) → ℤ) → Prop} :
    (∀ y ∈ (tailList x m c).tail, p y) ↔ ∀ i, m < i → i < m + c → p (stepVec i) := by
  cases c with
  | zero => simp [tailList]; intros; omega
  | succ c =>
    simp only [tailList, List.tail_cons, forall_mem_stepRun]
    exact ⟨fun h i h1 h2 => h i h1 (by omega), fun h i h1 h2 => h i h1 (by omega)⟩

/-- A tail is a chain. -/
theorem isChainList_tailList {x : Fin (n + 1) → ℤ} {m c : ℕ} (hmc : m + c ≤ n + 1)
    (hx : ∀ i, m < i → i < m + c → x ⬝ᵥ stepVec i = if i = m + 1 then -1 else 0) :
    IsChainList (tailList x m c) := by
  cases c with
  | zero => exact isChainList_nil
  | succ c =>
    refine (isChainList_stepRun c (m + 1) (Nat.succ_pos m) (by omega)).cons (fun y hy => ?_)
      fun y hy => ?_
    · cases c with
      | zero => simp at hy
      | succ c =>
        obtain rfl : stepVec (m + 1) = y := by simpa [stepRun_succ] using hy
        rw [hx _ (Nat.lt_succ_self m) (by omega), if_pos rfl]
    · cases c with
      | zero => simp at hy
      | succ c =>
        rw [stepRun_succ, List.tail_cons] at hy
        obtain ⟨i, hi, rfl⟩ := mem_stepRun.1 hy
        rw [hx i (by omega) (by omega), if_neg (by omega)]

/-- The decoration of a tail away from the index `0`. -/
theorem decoration_tailList {x : Fin (n + 1) → ℤ} {m c : ℕ} {z : ℤ} (hm : 1 ≤ m)
    (hmc : m + c ≤ n + 1) (hz : 0 < c → x ⬝ᵥ x = z) (h0 : 0 < c → x ⬝ᵥ unit 0 = 0) :
    decoration (tailList x m c) = (tailTwos z c).map fun y => (y, (0 : ℤ)) := by
  cases c with
  | zero => rfl
  | succ c =>
    simp [tailList, tailTwos, decoration_stepRun (show 2 ≤ m + 1 by omega)
      (show m + 1 + c ≤ n + 1 by omega), hz (Nat.succ_pos c), h0 (Nat.succ_pos c)]

/-- Telescoping: differences of unit vectors along a run. -/
theorem unit_sub_unit_mem {S : Submodule ℤ (Fin (n + 1) → ℤ)} {a : ℕ} :
    ∀ {b : ℕ}, a ≤ b → (∀ i, a < i → i ≤ b → stepVec i ∈ S) →
      (unit a - unit b : Fin (n + 1) → ℤ) ∈ S := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    intro hmem
    have h1 := S.add_mem (ih fun i h1 h2 => hmem i h1 (by omega))
      (hmem (b + 1) (by omega) le_rfl)
    simpa [stepVec] using h1

/-- The values of a standard vector that is not tight. -/
theorem stdVec_apply {j : ℕ} (hjn : j ≤ n) (ht : ¬ IsTightAt σ ⟨j, Nat.lt_succ_of_le hjn⟩)
    (i : Fin (n + 1)) :
    stdVec σ j i =
      (if (i : ℕ) ∈ Gappy.supports σ j then 1 else 0) - if (i : ℕ) = j then 1 else 0 := by
  have hmem : (i : ℕ) ∈ Gappy.supports σ j ↔ i ∈ maxSet σ ⟨j, Nat.lt_succ_of_le hjn⟩ :=
    Gappy.mem_supports (j := ⟨j, Nat.lt_succ_of_le hjn⟩)
  rw [stdVec, dif_pos (Nat.lt_succ_of_le hjn), standardVector]
  by_cases hij : (i : ℕ) = j
  · rw [if_pos (Fin.ext hij), if_pos hij, if_neg]
    · rfl
    · rw [hmem]
      intro hm
      have := Fin.lt_def.1 (lt_of_mem_maxSet hm)
      simp only at this
      omega
  · rw [if_neg fun e => hij (congrArg Fin.val e), if_neg ht, if_neg hij, sub_zero]
    exact if_congr hmem.symm rfl rfl

/-- A support that is an interval. -/
theorem stdVec_eq_of_supports {j a : ℕ} (hjn : j ≤ n)
    (ht : ¬ IsTightAt σ ⟨j, Nat.lt_succ_of_le hjn⟩) (hs : Gappy.supports σ j = Ico a j) :
    stdVec σ j = seg a j - unit j := by
  funext i
  rw [stdVec_apply hjn ht i, hs, Pi.sub_apply, seg_apply, unit_apply]
  simp only [mem_Ico]

/-- A support that is one index and a later interval. -/
theorem stdVec_eq_of_supports_insert {j c a b : ℕ} (hjn : j ≤ n) (hca : c < a ∨ b ≤ c)
    (ht : ¬ IsTightAt σ ⟨j, Nat.lt_succ_of_le hjn⟩)
    (hs : Gappy.supports σ j = insert c (Ico a b)) :
    stdVec σ j = unit c + seg a b - unit j := by
  funext i
  rw [stdVec_apply hjn ht i, hs, Pi.sub_apply, Pi.add_apply, seg_apply, unit_apply, unit_apply]
  simp only [mem_insert, mem_Ico]
  split_ifs <;> omega

/-- A tight vector. -/
theorem stdVec_eq_of_isTightAt {t : ℕ} (h1 : 1 ≤ t) (htn : t ≤ n)
    (ht : IsTightAt σ ⟨t, Nat.lt_succ_of_le htn⟩) :
    stdVec σ t = unit 0 + seg 0 t - unit t := by
  funext i
  rw [stdVec, dif_pos (Nat.lt_succ_of_le htn), standardVector, Pi.sub_apply, Pi.add_apply,
    seg_apply, unit_apply, unit_apply]
  rw [if_congr (Iff.intro (congrArg Fin.val) fun e => Fin.ext e) rfl rfl, if_pos ht]
  simp only [Fin.ext_iff, Fin.val_zero, Fin.lt_def]
  split_ifs <;> omega

/-- The vectors of a just right segment. -/
theorem IsJustRightUpTo.stdVec_eq {low : ℕ → ℕ} {m : ℕ} (hR : IsJustRightUpTo σ low m) {j : ℕ}
    (hj : 1 ≤ j) (hjm : j ≤ m) : stdVec σ j = seg (low j) j - unit j := by
  have hjn : j ≤ n := hjm.trans hR.1
  have hj0 : (⟨j, Nat.lt_succ_of_le hjn⟩ : Fin (n + 1)) ≠ 0 := fun e => by
    have := congrArg Fin.val e
    simp at this
    omega
  obtain ⟨ht, hl, hm⟩ := hR.2 _ hj0 hjm
  simp only at hl hm
  refine stdVec_eq_of_supports hjn ht ?_
  ext i
  rw [mem_Ico]
  constructor
  · intro hi
    rw [Gappy.supports, dif_pos (Nat.lt_succ_of_le hjn)] at hi
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hi
    exact (hm x).1 hx
  · intro hi
    exact (Gappy.mem_supports (σ := σ) (i := ⟨i, by omega⟩)
      (j := ⟨j, Nat.lt_succ_of_le hjn⟩)).2 ((hm ⟨i, by omega⟩).2 hi)

/-- A just right vector of norm two. -/
theorem IsJustRightUpTo.stdVec_eq_stepVec {low : ℕ → ℕ} {m : ℕ} (hR : IsJustRightUpTo σ low m)
    {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) (hs : low j + 1 = j) : stdVec σ j = stepVec j := by
  rw [hR.stdVec_eq hj hjm, stepVec]
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [show low (i + 1) = i by omega, seg_self_succ]
  rfl

/-- **A Berge basis from a chain.** Vectors spanned by the standard ones that form a chain, span
the standard ones and have the parameters on the list give a Berge basis. -/
theorem HasBergeBasis.of_chain (h : IsChangemaker σ) {xs : List (Fin (n + 1) → ℤ)}
    (hc : IsChainList xs) (h2 : ∀ a ∈ norms xs, 2 ≤ a)
    (hmem : ∀ x ∈ xs, x ∈ Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j})
    (hspan : ∀ j, 1 ≤ j → j ≤ n → stdVec σ j ∈ Submodule.span ℤ {x | x ∈ xs})
    (hk : IsBergeParameter (num (norms xs)) (weightSum [] (decoration xs)) ∨
      IsBergeParameter (num (norms xs)) (-weightSum [] (decoration xs))) :
    HasBergeBasis σ := by
  refine ⟨xs, ⟨hc, fun x hx => ?_, h2, fun j hj => ?_⟩, hk⟩
  · have hle : Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} ≤ perp σ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj1, hjn, rfl⟩
      rw [stdVec, dif_pos (Nat.lt_succ_of_le hjn)]
      exact h.standardVector_dotProduct fun e => by
        have := congrArg Fin.val e
        simp at this
        omega
    exact hle (hmem x hx)
  · have hpos : (j : ℕ) ≠ 0 := fun e => hj (Fin.ext e)
    have := hspan j (by omega) (by have := j.isLt; omega)
    rwa [stdVec, dif_pos j.isLt] at this

/-- A statement about all negatives of a run. -/
theorem forall_mem_neg_stepRun {a c : ℕ} {p : (Fin (n + 1) → ℤ) → Prop} :
    (∀ x ∈ (stepRun a c).map (-·), p x) ↔ ∀ i, a ≤ i → i < a + c → p (-stepVec i) := by
  rw [List.forall_mem_map]
  exact forall_mem_stepRun (p := fun x => p (-x))

/-- A statement about all negatives of a reversed run. -/
theorem forall_mem_neg_reverse_stepRun {a c : ℕ} {p : (Fin (n + 1) → ℤ) → Prop} :
    (∀ x ∈ (stepRun a c).reverse.map (-·), p x) ↔
      ∀ i, a ≤ i → i < a + c → p (-stepVec i) := by
  rw [List.forall_mem_map]
  exact ⟨fun h i h1 h2 => h _ (List.mem_reverse.2 (mem_stepRun.2 ⟨i, ⟨h1, h2⟩, rfl⟩)),
    fun h x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_stepRun.1 (List.mem_reverse.1 hx)
      exact h i hi.1 hi.2⟩

/-- A statement about the first vector of a negated reversed run followed by a list. -/
theorem forall_mem_head?_neg_reverse_stepRun_append {a c : ℕ} {m : List (Fin (n + 1) → ℤ)}
    {p : (Fin (n + 1) → ℤ) → Prop} :
    (∀ y ∈ ((stepRun a c).reverse.map (-·) ++ m).head?, p y) ↔
      (0 < c → p (-stepVec (a + c - 1))) ∧ (c = 0 → ∀ y ∈ m.head?, p y) := by
  cases c <;> simp [reverse_stepRun_succ]

/-- A statement about all but the first vector of a negated reversed run followed by a list. -/
theorem forall_mem_tail_neg_reverse_stepRun_append {a c : ℕ} {m : List (Fin (n + 1) → ℤ)}
    {p : (Fin (n + 1) → ℤ) → Prop} :
    (∀ y ∈ ((stepRun a c).reverse.map (-·) ++ m).tail, p y) ↔
      (∀ i, a ≤ i → i + 1 < a + c → p (-stepVec i)) ∧ (0 < c → ∀ y ∈ m, p y) ∧
        (c = 0 → ∀ y ∈ m.tail, p y) := by
  cases c with
  | zero => simp; intros; omega
  | succ c =>
    simp only [reverse_stepRun_succ, List.map_cons, List.cons_append, List.tail_cons,
      List.forall_mem_append, forall_mem_neg_reverse_stepRun, Nat.succ_pos, true_imp_iff,
      Nat.succ_ne_zero, IsEmpty.forall_iff, and_true]
    exact and_congr_left fun _ =>
      ⟨fun h i h1 h2 => h i h1 (by omega), fun h i h1 h2 => h i h1 (by omega)⟩

/-- A negated run followed by a chain. -/
theorem isChainList_neg_stepRun_append {a c : ℕ} {m : List (Fin (n + 1) → ℤ)} (ha : 1 ≤ a)
    (hac : a + c ≤ n + 1) (hm : IsChainList m)
    (h1 : ∀ y ∈ m.head?, 0 < c → -stepVec (a + c - 1) ⬝ᵥ y = -1)
    (h2 : ∀ y ∈ m, ∀ i, a ≤ i → i + 1 < a + c → -stepVec i ⬝ᵥ y = 0)
    (h3 : ∀ y ∈ m.tail, ∀ i, a ≤ i → i < a + c → -stepVec i ⬝ᵥ y = 0) :
    IsChainList ((stepRun a c).map (-·) ++ m) := by
  refine (isChainList_stepRun c a ha hac).map_neg.append hm (fun x hx y hy => ?_)
    (fun x hx y hy => ?_) fun x hx y hy => ?_
  · cases c with
    | zero => simp at hx
    | succ c =>
      rw [List.getLast?_map, getLast?_stepRun a (Nat.succ_pos c)] at hx
      obtain rfl : -stepVec (a + (c + 1) - 1) = x := by simpa using hx
      exact h1 y hy (Nat.succ_pos c)
  · cases c with
    | zero => simp at hx
    | succ c =>
      have hx' : x ∈ (stepRun a c : List (Fin (n + 1) → ℤ)).map (-·) := by
        simpa [stepRun, List.range'_concat, List.map_append] using hx
      obtain ⟨x', hx'', rfl⟩ := List.mem_map.1 hx'
      obtain ⟨i, hi, rfl⟩ := mem_stepRun.1 hx''
      exact h2 y hy i hi.1 (by omega)
  · obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, rfl⟩ := mem_stepRun.1 hx'
    exact h3 y hy i hi.1 hi.2

/-- A negated reversed run followed by a chain. -/
theorem isChainList_neg_reverse_stepRun_append {a c : ℕ} {m : List (Fin (n + 1) → ℤ)}
    (ha : 1 ≤ a) (hac : a + c ≤ n + 1) (hm : IsChainList m)
    (h1 : ∀ y ∈ m.head?, 0 < c → -stepVec a ⬝ᵥ y = -1)
    (h2 : ∀ y ∈ m, ∀ i, a < i → i < a + c → -stepVec i ⬝ᵥ y = 0)
    (h3 : ∀ y ∈ m.tail, ∀ i, a ≤ i → i < a + c → -stepVec i ⬝ᵥ y = 0) :
    IsChainList ((stepRun a c).reverse.map (-·) ++ m) := by
  refine (isChainList_stepRun c a ha hac).reverse.map_neg.append hm (fun x hx y hy => ?_)
    (fun x hx y hy => ?_) fun x hx y hy => ?_
  · cases c with
    | zero => simp at hx
    | succ c =>
      obtain rfl : -stepVec a = x := by simpa [stepRun_succ] using hx
      exact h1 y hy (Nat.succ_pos c)
  · cases c with
    | zero => simp at hx
    | succ c =>
      have hx' : -x ∈ (stepRun (a + 1) c : List (Fin (n + 1) → ℤ)) := by
        simpa [stepRun_succ, List.map_append] using hx
      obtain ⟨i, hi, hxi⟩ := mem_stepRun.1 hx'
      rw [← neg_neg x, hxi]
      exact h2 y hy i (by omega) (by omega)
  · obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, rfl⟩ := mem_stepRun.1 (List.mem_reverse.1 hx')
    exact h3 y hy i hi.1 hi.2

/-- The decoration of a negated run away from the index `1`. -/
theorem decoration_neg_stepRun {a c : ℕ} (ha : 2 ≤ a) (hac : a + c ≤ n + 1) :
    decoration ((stepRun a c).map (-·) : List (Fin (n + 1) → ℤ)) = List.replicate c (2, 0) := by
  refine List.eq_replicate_iff.2 ⟨by simp [decoration, stepRun], fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, hi, rfl⟩ := mem_stepRun.1 hx'
  rw [Prod.mk.injEq]
  constructor <;> simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
    (try split_ifs) <;> first | omega | contradiction

/-- The decoration of a negated reversed run away from the index `1`. -/
theorem decoration_neg_reverse_stepRun {a c : ℕ} (ha : 2 ≤ a) (hac : a + c ≤ n + 1) :
    decoration ((stepRun a c).reverse.map (-·) : List (Fin (n + 1) → ℤ)) =
      List.replicate c (2, 0) := by
  rw [List.map_reverse, decoration_reverse, decoration_neg_stepRun ha hac,
    List.reverse_replicate]

/-- **A Berge basis from a chain with known decoration.** -/
theorem HasBergeBasis.of_decoration (h : IsChangemaker σ) {xs : List (Fin (n + 1) → ℤ)}
    {d : List (ℤ × ℤ)} (hc : IsChainList xs) (hd : decoration xs = d) (h2 : ∀ y ∈ d, 2 ≤ y.1)
    (hmem : ∀ x ∈ xs, x ∈ Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j})
    (hspan : ∀ j, 1 ≤ j → j ≤ n → stdVec σ j ∈ Submodule.span ℤ {x | x ∈ xs})
    (hk : IsBergeParameter (num (d.map Prod.fst)) (weightSum [] d) ∨
      IsBergeParameter (num (d.map Prod.fst)) (-weightSum [] d)) :
    HasBergeBasis σ := by
  subst hd
  rw [map_fst_decoration] at hk
  refine HasBergeBasis.of_chain h hc (fun a ha => ?_) hmem hspan hk
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  exact h2 _ (List.mem_map.2 ⟨x, hx, rfl⟩)

end Greene
