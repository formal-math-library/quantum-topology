import Canon.Lemmas.Links2.BorderedKnot.Monomials
import Canon.Lemmas.Links2.BorderedKnot.TensorDGA
import Canon.Published2.BorderedKnot.IdempotentState

/-!
# The structure relation of the canonical type DD bimodule

The terms of the element `A` that defines the bimodule are indexed by the positions `i` of the
slice and a Boolean: the moves `L_i ⊗ R_i + R_i ⊗ L_i` and the central terms.
-/

namespace Published2.BorderedKnot.Terms

open _root_.BorderedKnot SliceState SliceAlgebra PureElement CrossingLocal
open scoped TensorProduct

variable {m k : ℕ} {S : Finset ℕ} {x y z : IdemState m k} {i j : ℕ}

attribute [local instance] fieldAlgebra

/-- The state `x` with the intervals `i - 1` and `i` exchanged. -/
def moved (i : ℕ) (x : IdemState m k) : IdemState m k :=
  if h : x.1.map (Equiv.swap (i - 1) i).toEmbedding ∈ (Finset.range (m + 1)).powersetCard k then
    ⟨_, h⟩ else x

theorem mem_moved (hi : i ∈ Finset.Icc 1 m) (a : ℕ) :
    a ∈ (moved i x).1 ↔ Equiv.swap (i - 1) i a ∈ x.1 := by
  rw [Finset.mem_Icc] at hi
  have h : x.1.map (Equiv.swap (i - 1) i).toEmbedding ∈ (Finset.range (m + 1)).powersetCard k := by
    refine Finset.mem_powersetCard.2 ⟨fun b hb => ?_, by rw [Finset.card_map, x.card]⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hb
    have := x.le c hc
    simp only [Equiv.toEmbedding_apply, Equiv.swap_apply_def, Finset.mem_range]
    split_ifs <;> omega
  rw [moved, dif_pos h]
  simp [Finset.mem_map_equiv]

theorem complement_moved (hi : i ∈ Finset.Icc 1 m) :
    complement (moved i x) = moved i (complement x) := by
  ext a
  have := Finset.mem_Icc.1 hi
  rw [mem_moved hi]
  simp only [complement, Finset.mem_sdiff, Finset.mem_range, mem_moved hi, Equiv.swap_apply_def]
  grind

/-- Exactly one of the intervals `i - 1` and `i` is occupied. -/
def CanMove (i : ℕ) (x : IdemState m k) : Prop :=
  ¬ (i - 1 ∈ x.1 ↔ i ∈ x.1)

theorem canMove_complement (hi : i ∈ Finset.Icc 1 m) : CanMove i (complement x) ↔ CanMove i x := by
  have := Finset.mem_Icc.1 hi
  simp only [CanMove, complement, Finset.mem_sdiff, Finset.mem_range]
  grind

theorem countFrom_moved (hi : i ∈ Finset.Icc 1 m) (t : ℕ) :
    countFrom (moved i x).1 t = countFrom x.1 t +
      if t = i then ind x.1 (i - 1) - ind x.1 i else 0 := by
  have h1 := Finset.mem_Icc.1 hi
  have e : (moved i x).1 = x.1.map (Equiv.swap (i - 1) i).toEmbedding := by
    ext a
    rw [mem_moved hi, Finset.mem_map_equiv, Equiv.symm_swap]
  have key : ∀ u, u ≠ i → countFrom (moved i x).1 u = countFrom x.1 u := fun u hu => by
    rw [e, countFrom, countFrom, Finset.filter_map, Finset.card_map]
    congr 2
    refine Finset.filter_congr fun a _ => ?_
    simp only [Function.comp_apply, Equiv.toEmbedding_apply, Equiv.swap_apply_def]
    split_ifs <;> omega
  by_cases ht : t = i
  · subst ht
    rw [countFrom_eq_succ_add_ind, countFrom_eq_succ_add_ind x.1, key _ (Nat.succ_ne_self t),
      if_pos rfl]
    simp only [ind, mem_moved hi, Equiv.swap_apply_right]
    ring
  · rw [key t ht, if_neg ht, add_zero]

theorem possible_moved (hi : i ∈ Finset.Icc 1 m) (h : CanMove i x) :
    Possible m x.1 (moved i x).1 (Pi.single i 1) := by
  have := Finset.mem_Icc.1 hi
  refine ⟨fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · rw [countFrom_moved hi]
    by_cases ht : t = i
    · subst ht
      simp only [CanMove, ind] at *
      simp
      grind
    · simp [ht]
  · rw [countFrom_moved hi]
    by_cases ht : t = i
    · subst ht
      simp only [CanMove, ind] at *
      simp
      grind
    · simp [ht]
  · rw [Pi.single_eq_of_ne (by omega)]

/-- The state to which a term leads. -/
def termTo (t : Bool × ℕ) (x : IdemState m k) : IdemState m k :=
  if t.1 then moved t.2 x else x

/-- The doubled weight of a factor of a term. -/
def termWeight (S : Finset ℕ) (t : Bool × ℕ) : ℕ → ℕ :=
  if t.1 then Pi.single t.2 1 else if t.2 ∈ S then 0 else Pi.single t.2 2

/-- The exterior generators of a factor of a term. -/
def termGens (S : Finset ℕ) (t : Bool × ℕ) : Finset ℕ :=
  if t.1 then ∅ else if t.2 ∈ S then {t.2} else ∅

/-- A factor of a term at the state `x`. -/
noncomputable def factor (S : Finset ℕ) (x : IdemState m k) (t : Bool × ℕ) : SliceAlgebra m k S :=
  mono S x (termTo t x) (termWeight S t) (termGens S t)

/-- The term applies at the state `x`. -/
def Applies (x : IdemState m k) (t : Bool × ℕ) : Prop :=
  t.1 → CanMove t.2 x

theorem possible_term (hi : i ∈ Finset.Icc 1 m) {c : Bool} (h : Applies x (c, i)) :
    Possible m x.1 (termTo (c, i) x).1 (termWeight S (c, i)) := by
  cases c
  · simp only [termTo, termWeight, Bool.false_eq_true, if_false]
    split_ifs
    · exact possible_zero x
    · exact possible_square x hi
  · exact possible_moved hi (h rfl)

theorem termGens_subset (hi : i ∈ Finset.Icc 1 m) (c : Bool) :
    termGens S (c, i) ⊆ S ∩ Finset.Icc 1 m := by
  unfold termGens
  split_ifs with h1 h2
  · exact Finset.empty_subset _
  · exact Finset.singleton_subset_iff.2 (Finset.mem_inter.2 ⟨h2, hi⟩)
  · exact Finset.empty_subset _

theorem factor_mul (hi : i ∈ Finset.Icc 1 m) (hj : j ∈ Finset.Icc 1 m) {c d : Bool}
    (h : Applies x (c, i)) (h' : Applies (termTo (c, i) x) (d, j)) :
    factor S x (c, i) * factor S (termTo (c, i) x) (d, j) =
      if Disjoint (termGens S (c, i)) (termGens S (d, j)) then
        mono S x (termTo (d, j) (termTo (c, i) x))
          (fun t => termWeight S (c, i) t + termWeight S (d, j) t)
          (termGens S (c, i) ∪ termGens S (d, j)) else 0 :=
  mono_mul (possible_term hi h) (possible_term hj h') (termGens_subset hi c) (termGens_subset hj d)

theorem ind_moved (hi : i ∈ Finset.Icc 1 m) (a : ℕ) :
    ind (moved i x).1 a = ind x.1 (Equiv.swap (i - 1) i a) := by
  simp only [ind, mem_moved hi]

theorem ind_complement {a : ℕ} (ha : a ≤ m) : ind (complement x).1 a = 1 - ind x.1 a := by
  have : a < m + 1 := by omega
  by_cases h : a ∈ x.1 <;> simp [ind, complement, h, this]

/-- Two neighbouring moves carry an interval by two steps, in `x` or in its complement. -/
theorem not_close (hi : i ∈ Finset.Icc 1 m) (hj : j ∈ Finset.Icc 1 m) (hij : j = i + 1 ∨ i = j + 1)
    (h : CanMove i x) (h' : CanMove j (moved i x)) :
    ¬ Close x.1 (moved j (moved i x)).1 ∨
      ¬ Close (complement x).1 (complement (moved j (moved i x))).1 := by
  have h1 := Finset.mem_Icc.1 hi
  have h2 := Finset.mem_Icc.1 hj
  by_contra hc
  push Not at hc
  obtain ⟨c1, c2⟩ := hc
  rw [complement_moved hj, complement_moved hi] at c2
  simp only [Close, countFrom_moved hj, countFrom_moved hi, ind_moved hi] at c1 c2
  have e1 := fun a => countFrom_eq_succ_add_ind x.1 a
  have e2 := fun a => countFrom_eq_succ_add_ind (complement x).1 a
  simp only [CanMove, mem_moved hi] at h h'
  have v : ∀ a, (a ∈ x.1 ∧ ind x.1 a = 1) ∨ (a ∉ x.1 ∧ ind x.1 a = 0) := fun a => by
    by_cases ha : a ∈ x.1 <;> simp [ind, ha]
  rcases hij with rfl | rfl
  · have s1 : Equiv.swap (i - 1) i (i + 1) = i + 1 :=
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    have a1 := c1 i
    have a2 := c2 i
    have b1 := e1 i
    have b2 := e2 i
    have i1 := ind_complement (x := x) (a := i) (by omega)
    have i2 := ind_complement (x := x) (a := i + 1) (by omega)
    have i3 := ind_complement (x := x) (a := i - 1) (by omega)
    simp only [Nat.add_sub_cancel, s1, Equiv.swap_apply_right, if_true, Nat.succ_ne_self, if_false,
      Nat.ne_add_one] at h' a1 a2
    rcases v (i - 1) with ⟨m1, v1⟩ | ⟨m1, v1⟩ <;> rcases v i with ⟨m2, v2⟩ | ⟨m2, v2⟩ <;>
      rcases v (i + 1) with ⟨m3, v3⟩ | ⟨m3, v3⟩ <;> simp only [m1, m2, m3] at h h' <;> first
      | omega
      | simp at h h'
  · have s1 : Equiv.swap j (j + 1) (j - 1) = j - 1 :=
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    have a1 := c1 j
    have a2 := c2 j
    have b1 := e1 j
    have b2 := e2 j
    have i1 := ind_complement (x := x) (a := j) (by omega)
    have i2 := ind_complement (x := x) (a := j + 1) (by omega)
    have i3 := ind_complement (x := x) (a := j - 1) (by omega)
    simp only [Nat.add_sub_cancel, s1, Equiv.swap_apply_left, if_true, Nat.succ_ne_self, if_false,
      Nat.ne_add_one] at h h' a1 a2
    rcases v (j - 1) with ⟨m1, v1⟩ | ⟨m1, v1⟩ <;> rcases v j with ⟨m2, v2⟩ | ⟨m2, v2⟩ <;>
      rcases v (j + 1) with ⟨m3, v3⟩ | ⟨m3, v3⟩ <;> simp only [m1, m2, m3] at h h' <;> first
      | omega
      | simp at h h'

theorem termTo_complement {t : Bool × ℕ} (ht : t.2 ∈ Finset.Icc 1 m) :
    complement (termTo t x) = termTo t (complement x) := by
  unfold termTo
  split_ifs
  · exact complement_moved ht
  · rfl

theorem applies_complement {t : Bool × ℕ} (ht : t.2 ∈ Finset.Icc 1 m) :
    Applies (complement x) t ↔ Applies x t :=
  imp_congr_right fun _ => canMove_complement ht

/-- Two terms that do not move neighbouring intervals. -/
def Apart (s t : Bool × ℕ) : Prop :=
  s.1 → t.1 → s.2 ≠ t.2 ∧ t.2 ≠ s.2 + 1 ∧ s.2 ≠ t.2 + 1

theorem Apart.symm {s t : Bool × ℕ} (h : Apart s t) : Apart t s := fun a b =>
  ⟨(h b a).1.symm, (h b a).2.2, (h b a).2.1⟩

theorem Apart.termTo_comm {s t : Bool × ℕ} (h : Apart s t) (hs : s.2 ∈ Finset.Icc 1 m)
    (ht : t.2 ∈ Finset.Icc 1 m) : termTo t (termTo s x) = termTo s (termTo t x) := by
  obtain ⟨c, i⟩ := s
  obtain ⟨d, j⟩ := t
  have h1 := Finset.mem_Icc.1 hs
  have h2 := Finset.mem_Icc.1 ht
  cases c <;> cases d <;> simp only [termTo, Bool.false_eq_true, if_false, if_true]
  ext a
  obtain ⟨a1, a2, a3⟩ := h rfl rfl
  rw [mem_moved hs, mem_moved ht, mem_moved hs, mem_moved ht]
  simp only at a1 a2 a3 h1 h2
  have : Equiv.swap (i - 1) i (Equiv.swap (j - 1) j a) =
      Equiv.swap (j - 1) j (Equiv.swap (i - 1) i a) := by
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega
  simp only [this]

theorem Apart.applies {s t : Bool × ℕ} (h : Apart s t) (hs : s.2 ∈ Finset.Icc 1 m)
    (ht : t.2 ∈ Finset.Icc 1 m) : Applies (termTo s x) t ↔ Applies x t := by
  obtain ⟨c, i⟩ := s
  obtain ⟨d, j⟩ := t
  have h1 := Finset.mem_Icc.1 hs
  have h2 := Finset.mem_Icc.1 ht
  refine imp_congr_right fun hd => ?_
  cases c
  · rfl
  · obtain ⟨a1, a2, a3⟩ := h rfl hd
    simp only at a1 a2 a3 h1 h2
    simp only [termTo, if_true, CanMove, mem_moved hs]
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

theorem factor_comm {s t : Bool × ℕ} (h : Apart s t) (hs : s.2 ∈ Finset.Icc 1 m)
    (ht : t.2 ∈ Finset.Icc 1 m) (h1 : Applies x s) (h2 : Applies x t) :
    factor S x s * factor S (termTo s x) t = factor S x t * factor S (termTo t x) s := by
  rw [factor_mul hs ht h1 ((h.applies hs ht).2 h2),
    factor_mul ht hs h2 ((h.symm.applies ht hs).2 h1), h.termTo_comm hs ht]
  simp only [disjoint_comm, add_comm, Finset.union_comm]

/-- A term of `A` at the state `x`. -/
noncomputable def term (S : Finset ℕ) (x : IdemState m k) (t : Bool × ℕ) :
    SliceAlgebra m k S ⊗[SliceField] SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S) :=
  factor S x t ⊗ₜ factor (Finset.Icc 1 m \ S) (complement x) t

open Classical in
/-- The composite of two terms from `x` to `y`. -/
noncomputable def composite (S : Finset ℕ) (x y : IdemState m k) (s t : Bool × ℕ) :
    SliceAlgebra m k S ⊗[SliceField] SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S) :=
  if Applies x s ∧ Applies (termTo s x) t ∧ termTo t (termTo s x) = y then
    term S x s * term S (termTo s x) t else 0

theorem term_mul {s t : Bool × ℕ} (hs : s.2 ∈ Finset.Icc 1 m) :
    term S x s * term S (termTo s x) t =
      (factor S x s * factor S (termTo s x) t) ⊗ₜ (factor (Finset.Icc 1 m \ S) (complement x) s *
        factor (Finset.Icc 1 m \ S) (termTo s (complement x)) t) := by
  rw [← termTo_complement hs]
  exact Algebra.TensorProduct.tmul_mul_tmul ..

theorem composite_comm {s t : Bool × ℕ} (hs : s.2 ∈ Finset.Icc 1 m) (ht : t.2 ∈ Finset.Icc 1 m)
    (hst : s ≠ t) : composite S x y s t = composite S x y t s := by
  have zero : ∀ s t : Bool × ℕ, s.2 ∈ Finset.Icc 1 m → t.2 ∈ Finset.Icc 1 m → s ≠ t →
      ¬ Apart s t → composite S x y s t = 0 := by
    rintro ⟨c, i⟩ ⟨d, j⟩ hs ht hst ha
    unfold Apart at ha
    push Not at ha
    obtain ⟨rfl, rfl, ha⟩ := ha
    unfold composite
    split_ifs with h
    swap
    · rfl
    have hij : i ≠ j := fun e => hst (by rw [e])
    have hn : ¬ Close x.1 (termTo (true, j) (termTo (true, i) x)).1 ∨
        ¬ Close (complement x).1 (complement (termTo (true, j) (termTo (true, i) x))).1 :=
      not_close hs ht (by have := ha hij; simp only at this; omega) (h.1 rfl) (h.2.1 rfl)
    rw [term_mul hs, factor_mul hs ht h.1 h.2.1,
      factor_mul hs ht ((applies_complement hs).2 h.1)
        (by rw [← termTo_complement hs]; exact (applies_complement ht).2 h.2.1)]
    rcases hn with hn | hn
    · rw [mono_eq_zero (Or.inl hn), ite_self, TensorProduct.zero_tmul]
    · rw [← termTo_complement hs, ← termTo_complement ht, mono_eq_zero (Or.inl hn), ite_self,
        TensorProduct.tmul_zero]
  by_cases ha : Apart s t
  · unfold composite
    have e1 := ha.applies (x := x) hs ht
    have e2 := ha.symm.applies (x := x) ht hs
    rw [e1, e2, ha.termTo_comm hs ht]
    by_cases h : Applies x s ∧ Applies x t ∧ termTo s (termTo t x) = y
    · rw [if_pos h, if_pos ⟨h.2.1, h.1, h.2.2⟩, term_mul hs, term_mul ht,
        factor_comm ha hs ht h.1 h.2.1, factor_comm ha hs ht ((applies_complement hs).2 h.1)
          ((applies_complement ht).2 h.2.1)]
    · rw [if_neg h, if_neg fun a => h ⟨a.2.1, a.1, a.2.2⟩]
  · rw [zero s t hs ht hst ha, zero t s ht hs hst.symm fun a => ha a.symm]

/-- The element `U_i ⊗ U_i` at the state `x`. -/
noncomputable def square (S : Finset ℕ) (x : IdemState m k) (i : ℕ) :
    SliceAlgebra m k S ⊗[SliceField] SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S) :=
  mono S x x (Pi.single i 2) ∅ ⊗ₜ
    mono (Finset.Icc 1 m \ S) (complement x) (complement x) (Pi.single i 2) ∅

theorem square_eq_zero (hi : i ∈ Finset.Icc 1 m) (h : ¬ CanMove i x) : square S x i = 0 := by
  simp only [CanMove, not_not] at h
  unfold square
  by_cases hx : i ∈ x.1
  · rw [mono_of_free (x := complement x) hi (by simp [complement, h, hx])
      (by simp [complement, hx]), TensorProduct.tmul_zero]
  · rw [mono_of_free hi (by simp [h, hx]) hx, TensorProduct.zero_tmul]

theorem moved_moved (hi : i ∈ Finset.Icc 1 m) : moved i (moved i x) = x := by
  ext a
  rw [mem_moved hi, mem_moved hi, Equiv.swap_apply_self]

theorem composite_central (hi : i ∈ Finset.Icc 1 m) :
    composite S x y (false, i) (false, i) = 0 := by
  unfold composite
  split_ifs with h
  · have hs : (false, i).2 ∈ Finset.Icc 1 m := hi
    rw [term_mul hs, factor_mul hi hi h.1 h.2.1,
      factor_mul hi hi ((applies_complement hs).2 h.1)
        (by rw [← termTo_complement hs]; exact (applies_complement hs).2 h.2.1)]
    by_cases hS : i ∈ S
    · rw [if_neg (by simp [termGens, hS]), TensorProduct.zero_tmul]
    · rw [if_neg (c := Disjoint (termGens (Finset.Icc 1 m \ S) _) _)
        (by simp [termGens, hS, Finset.mem_Icc.1 hi]), TensorProduct.tmul_zero]
  · rfl

open Classical in
theorem composite_move (hi : i ∈ Finset.Icc 1 m) :
    composite S x y (true, i) (true, i) = if CanMove i x ∧ x = y then square S x i else 0 := by
  have hc : ∀ {n : ℕ} {z : IdemState m n}, CanMove i (moved i z) ↔ CanMove i z := by
    intro n z
    simp only [CanMove, mem_moved hi, Equiv.swap_apply_left, Equiv.swap_apply_right]
    tauto
  have hs : (true, i).2 ∈ Finset.Icc 1 m := hi
  have w : ∀ T : Finset ℕ, (fun t => termWeight T (true, i) t + termWeight T (true, i) t) =
      Pi.single i 2 := fun T => by
    funext t
    by_cases ht : t = i <;> simp [termWeight, ht]
  have f : ∀ {n : ℕ} {T : Finset ℕ} {z : IdemState m n}, CanMove i z →
      factor T z (true, i) * factor T (termTo (true, i) z) (true, i) =
        mono T z z (Pi.single i 2) ∅ := fun {n T z} h => by
    rw [factor_mul (c := true) (d := true) hi hi (fun _ => h) (fun _ => hc.2 h),
      if_pos (by simp [termGens]), w]
    simp [termGens, termTo, moved_moved hi]
  have e : (Applies x (true, i) ∧ Applies (termTo (true, i) x) (true, i) ∧
      termTo (true, i) (termTo (true, i) x) = y) ↔ CanMove i x ∧ x = y := by
    simp only [Applies, termTo, if_true, forall_const, hc, moved_moved hi, and_self_left]
  unfold composite
  simp only [e]
  split_ifs with h
  · rw [term_mul hs, f h.1, f ((canMove_complement hi).2 h.1), square]
  · rfl

/-- The differential of the tensor product of two algebras of slices. -/
noncomputable abbrev tensorDifferential {m₁ k₁ m₂ k₂ : ℕ} {S₁ S₂ : Finset ℕ} :
    SliceAlgebra m₁ k₁ S₁ ⊗[SliceField] SliceAlgebra m₂ k₂ S₂ →ₗ[SliceField]
      SliceAlgebra m₁ k₁ S₁ ⊗[SliceField] SliceAlgebra m₂ k₂ S₂ :=
  differential.rTensor (SliceAlgebra m₂ k₂ S₂) + differential.lTensor (SliceAlgebra m₁ k₁ S₁)

theorem differential_term (hi : i ∈ Finset.Icc 1 m) {c : Bool} (h : Applies x (c, i)) :
    tensorDifferential (term S x (c, i)) = if c then 0 else square S x i := by
  have hr : SlicePure.raise i 0 = Pi.single i 2 := by
    funext t
    by_cases ht : t = i <;> simp [SlicePure.raise, ht]
  have d : ∀ {n : ℕ} {T : Finset ℕ} {z : IdemState m n}, Applies z (c, i) →
      differential (factor T z (c, i)) = if c = false ∧ i ∈ T then
        mono T z z (Pi.single i 2) ∅ else 0 := fun {n T z} h => by
    rw [factor, differential_mono (possible_term hi h) (termGens_subset hi c)]
    cases c
    · by_cases hT : i ∈ T <;> simp [termGens, termTo, termWeight, hT, hr]
    · simp [termGens]
  have e : tensorDifferential (term S x (c, i)) =
      differential (factor S x (c, i)) ⊗ₜ factor (Finset.Icc 1 m \ S) (complement x) (c, i) +
        factor S x (c, i) ⊗ₜ
          differential (factor (Finset.Icc 1 m \ S) (complement x) (c, i)) := rfl
  rw [e, d h, d ((applies_complement (t := (c, i)) hi).2 h)]
  cases c
  · by_cases hS : i ∈ S <;>
      simp [hS, Finset.mem_Icc.1 hi, square, factor, termTo, termWeight, termGens]
  · simp

open Classical in
/-- The coefficient from `x` to `y` in the canonical type DD bimodule. -/
noncomputable def entry (S : Finset ℕ) (x y : IdemState m k) :
    SliceAlgebra m k S ⊗[SliceField] SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S) :=
  ∑ t ∈ Finset.univ ×ˢ Finset.Icc 1 m, if Applies x t ∧ termTo t x = y then term S x t else 0

/-- The diagonal coefficients are sums of the central terms. -/
theorem entry_self (x : IdemState m k) :
    entry S x x = ∑ i ∈ Finset.Icc 1 m, term S x (false, i) := by
  rw [entry, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Fintype.sum_bool, if_neg, if_pos ⟨(fun a => by cases a), rfl⟩, zero_add]
  rintro ⟨h1, h2⟩
  have h3 := mem_moved (x := x) hi i
  rw [show moved i x = x from h2, Equiv.swap_apply_right] at h3
  exact h1 rfl h3.symm

theorem relation (x y : IdemState m k) :
    tensorDifferential (entry S x y) + ∑ z, entry S x z * entry S z y = 0 := by
  classical
  have char : ∀ a : SliceAlgebra m k S ⊗[SliceField]
      SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S), a + a = 0 := ZModModule.add_self
  have h1 : ∑ z, entry S x z * entry S z y =
      ∑ p ∈ (Finset.univ ×ˢ Finset.Icc 1 m) ×ˢ (Finset.univ ×ˢ Finset.Icc 1 m),
        composite S x y p.1 p.2 := by
    have e : ∀ z, entry S x z * entry S z y =
        ∑ p ∈ (Finset.univ ×ˢ Finset.Icc 1 m) ×ˢ (Finset.univ ×ˢ Finset.Icc 1 m),
          (if Applies x p.1 ∧ termTo p.1 x = z then term S x p.1 else 0) *
            (if Applies z p.2 ∧ termTo p.2 z = y then term S z p.2 else 0) := fun z => by
      rw [entry, entry, Finset.sum_mul_sum, ← Finset.sum_product']
    rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (termTo p.1 x) (fun z _ h => by
      rw [if_neg fun a => h a.2.symm, zero_mul]) (by simp), composite]
    by_cases h : Applies x p.1
    · by_cases h' : Applies (termTo p.1 x) p.2 ∧ termTo p.2 (termTo p.1 x) = y
      · rw [if_pos ⟨h, rfl⟩, if_pos h', if_pos ⟨h, h'⟩]
      · rw [if_neg h', mul_zero, if_neg fun a => h' a.2]
    · simp [h]
  have h2 : ∑ p ∈ (Finset.univ ×ˢ Finset.Icc 1 m).offDiag, composite S x y p.1 p.2 = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) (fun p hp => ?_) (fun p hp _ h => ?_)
      (fun p hp => ?_) fun p _ => p.swap_swap
    · obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hp
      rw [composite_comm (Finset.mem_product.1 h1).2 (Finset.mem_product.1 h2).2 h3]
      exact char _
    · exact (Finset.mem_offDiag.1 hp).2.2 (congrArg Prod.snd h)
    · obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hp
      exact Finset.mem_offDiag.2 ⟨h2, h1, h3.symm⟩
  rw [h1, ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _), h2,
    add_zero, Finset.sum_diag, entry, map_sum, ← Finset.sum_add_distrib, Finset.sum_product_right]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Fintype.sum_bool, composite_move hi, composite_central hi, add_zero]
  have e : ∀ c, tensorDifferential (if Applies x (c, i) ∧ termTo (c, i) x = y then term S x (c, i)
      else 0) = if c = false ∧ x = y then square S x i else 0 := fun c => by
    by_cases h : Applies x (c, i)
    · simp only [h, true_and, apply_ite tensorDifferential, map_zero]
      rw [differential_term hi h]
      cases c <;> simp [termTo]
    · cases c
      · exact absurd (fun a => by cases a) h
      · simp [h]
  rw [e, e]
  by_cases hx : x = y
  · subst hx
    by_cases hm : CanMove i x
    · simp [hm, char]
    · simp [square_eq_zero hi hm]
  · simp [hx]

theorem right_iff (hi : i ∈ Finset.Icc 1 m) :
    (1 ≤ i ∧ i - 1 ∈ x.1 ∧ i ∉ x.1 ∧ y.1 = insert i (x.1.erase (i - 1))) ↔
      i - 1 ∈ x.1 ∧ i ∉ x.1 ∧ moved i x = y := by
  have h1 := Finset.mem_Icc.1 hi
  refine ⟨fun h => ⟨h.2.1, h.2.2.1, Subtype.ext ?_⟩, fun h => ⟨h1.1, h.1, h.2.1, ?_⟩⟩
  · ext a
    rw [h.2.2.2, mem_moved hi, Equiv.swap_apply_def]
    grind
  · rw [← h.2.2]
    ext a
    rw [mem_moved hi, Equiv.swap_apply_def]
    grind

theorem left_iff (hi : i ∈ Finset.Icc 1 m) :
    (1 ≤ i ∧ i - 1 ∈ y.1 ∧ i ∉ y.1 ∧ x.1 = insert i (y.1.erase (i - 1))) ↔
      i ∈ x.1 ∧ i - 1 ∉ x.1 ∧ moved i x = y := by
  rw [right_iff hi]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp only [mem_moved hi, Equiv.swap_apply_right, Equiv.swap_apply_left, moved_moved hi]
    exact ⟨a, b, trivial⟩
  · rintro ⟨a, b, rfl⟩
    simp only [mem_moved hi, Equiv.swap_apply_right, Equiv.swap_apply_left, moved_moved hi]
    exact ⟨a, b, trivial⟩

theorem complement_injective : Function.Injective (complement (m := m) (k := k)) := fun x y h => by
  have h' := congrArg Subtype.val h
  ext a
  have := x.le a
  have := y.le a
  have := Finset.ext_iff.1 h' a
  simp only [complement, Finset.mem_sdiff, Finset.mem_range] at this
  grind

open Classical in
theorem sandwich_shifts (hi : i ∈ Finset.Icc 1 m) :
    (idempotent x * (leftShift i : SliceAlgebra m k S) * idempotent y) ⊗ₜ[SliceField]
        (idempotent (complement x) * (rightShift i : SliceAlgebra _ _ (Finset.Icc 1 m \ S)) *
          idempotent (complement y)) +
      (idempotent x * (rightShift i : SliceAlgebra m k S) * idempotent y) ⊗ₜ[SliceField]
        (idempotent (complement x) * (leftShift i : SliceAlgebra _ _ (Finset.Icc 1 m \ S)) *
          idempotent (complement y)) =
      if Applies x (true, i) ∧ termTo (true, i) x = y then term S x (true, i) else 0 := by
  have h1 := Finset.mem_Icc.1 hi
  have hl : ∀ {n : ℕ} {T : Finset ℕ} (u v : IdemState m n),
      idempotent u * (leftShift i : SliceAlgebra m n T) * idempotent v =
        if i ∈ u.1 ∧ i - 1 ∉ u.1 ∧ moved i u = v then mono T u v (Pi.single i 1) ∅ else 0 :=
    fun u v => (sandwich_leftShift u v).trans (if_congr (left_iff hi) rfl rfl)
  have hr : ∀ {n : ℕ} {T : Finset ℕ} (u v : IdemState m n),
      idempotent u * (rightShift i : SliceAlgebra m n T) * idempotent v =
        if i - 1 ∈ u.1 ∧ i ∉ u.1 ∧ moved i u = v then mono T u v (Pi.single i 1) ∅ else 0 :=
    fun u v => (sandwich_rightShift u v).trans (if_congr (right_iff hi) rfl rfl)
  have hc : ∀ a, a ≤ m → (a ∈ (complement x).1 ↔ a ∉ x.1) := fun a ha => by
    simp [complement, ha]
  have hm : moved i (complement x) = complement y ↔ moved i x = y := by
    rw [← complement_moved hi, complement_injective.eq_iff]
  rw [hl, hr, hl, hr]
  simp only [hc i h1.2, hc (i - 1) (by omega), hm, Applies, forall_const, CanMove, termTo, if_true]
  by_cases hy : moved i x = y
  · subst hy
    by_cases a : i ∈ x.1 <;> by_cases b : i - 1 ∈ x.1 <;>
      simp [a, b, term, factor, termTo, termWeight, termGens, ← complement_moved hi]
  · simp [hy]

open Classical in
theorem sandwich_central (hi : i ∈ Finset.Icc 1 m) :
    (if i ∈ S then
      (idempotent x * (genC i : SliceAlgebra m k S) * idempotent y) ⊗ₜ[SliceField]
        (idempotent (complement x) * (varU i : SliceAlgebra _ _ (Finset.Icc 1 m \ S)) *
          idempotent (complement y))
      else (idempotent x * (varU i : SliceAlgebra m k S) * idempotent y) ⊗ₜ[SliceField]
        (idempotent (complement x) * (genC i : SliceAlgebra _ _ (Finset.Icc 1 m \ S)) *
          idempotent (complement y))) =
      if Applies x (false, i) ∧ termTo (false, i) x = y then term S x (false, i) else 0 := by
  rw [sandwich_genC, sandwich_varU, sandwich_genC, sandwich_varU]
  simp only [complement_injective.eq_iff]
  by_cases hy : x = y
  · subst hy
    by_cases hS : i ∈ S <;>
      simp [hS, Finset.mem_Icc.1 hi, Applies, term, factor, termTo, termWeight, termGens]
  · simp [hy, termTo]

theorem entry_eq (x y : IdemState m k) :
    idempotent x ⊗ₜ idempotent (complement x) * (∑ i ∈ Finset.Icc 1 m,
      (leftShift i ⊗ₜ rightShift i + rightShift i ⊗ₜ leftShift i +
        if i ∈ S then genC i ⊗ₜ varU i else varU i ⊗ₜ genC i)) *
      idempotent y ⊗ₜ idempotent (complement y) = entry S x y := by
  rw [entry, Finset.sum_product_right, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Fintype.sum_bool, ← sandwich_shifts hi, ← sandwich_central hi]
  simp only [mul_add, add_mul, mul_ite, ite_mul, Algebra.TensorProduct.tmul_mul_tmul]

theorem not_vanishes_moved (hi : i ∈ Finset.Icc 1 m) :
    ¬ Vanishes m x.1 (moved i x).1 (Pi.single i 1) := by
  rintro (h | ⟨a, b, hab, -, -, -, h⟩)
  · refine h fun a => ?_
    rw [countFrom_moved hi, countFrom_moved hi, countFrom_eq_succ_add_ind x.1 a]
    have v : ∀ a, ind x.1 a = 1 ∨ ind x.1 a = 0 := fun a => by
      by_cases ha : a ∈ x.1 <;> simp [ind, ha]
    have h1 := Finset.mem_Icc.1 hi
    by_cases h1 : a = i
    · subst h1
      have := v a
      have := v (a - 1)
      simp
      omega
    · by_cases h2 : a + 1 = i
      · subst h2
        have := v a
        have := v (a + 1)
        simp
        omega
      · have := v a
        simp [h1, h2]
        omega
  · have := (h b hab le_rfl).2
    by_cases hb : b = i <;> simp [hb] at this

theorem not_vanishes_square (h : CanMove i x) : ¬ Vanishes m x.1 x.1 (Pi.single i 2) := by
  rintro (h' | ⟨a, b, hab, -, ha, hb, h'⟩)
  · exact h' (Close.refl _)
  · have key : ∀ t, a < t → t ≤ b → t = i := fun t h1 h2 => by
      have := (h' t h1 h2).2
      by_contra ht
      rw [Pi.single_eq_of_ne ht] at this
      omega
    have h1 := key b hab le_rfl
    have h2 := key (a + 1) (by omega) hab
    rw [Finset.inter_self] at ha hb
    rw [show a = i - 1 by omega] at ha
    rw [h1] at hb
    exact h (by simp [ha, hb])

theorem ind_ne (h : CanMove i x) : ind x.1 (i - 1) - ind x.1 i ≠ 0 := by
  unfold CanMove at h
  by_cases h1 : i - 1 ∈ x.1 <;> by_cases h2 : i ∈ x.1 <;> simp_all [ind]

/-- The coefficient between neighbouring states. -/
theorem entry_moved (hi : i ∈ Finset.Icc 1 m) (h : CanMove i x) :
    entry S x (moved i x) = term S x (true, i) := by
  rw [entry, Finset.sum_eq_single_of_mem (true, i) (by simpa using hi), if_pos ⟨fun _ => h, rfl⟩]
  rintro ⟨c, j⟩ hj hne
  rw [if_neg]
  rintro ⟨h1, h2⟩
  cases c
  · have h3 := countFrom_moved (x := x) hi i
    rw [← show x = moved i x from h2, if_pos rfl] at h3
    exact ind_ne h (by omega)
  · have hj' := (Finset.mem_product.1 hj).2
    have hij : j ≠ i := fun e => hne (by rw [e])
    have h3 := countFrom_moved (x := x) hj' j
    rw [show moved j x = moved i x from h2, countFrom_moved hi, if_neg hij, if_pos rfl] at h3
    exact ind_ne (h1 rfl) (by omega)

end Published2.BorderedKnot.Terms
