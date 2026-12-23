/-
The periodic conjugacy classes of the automorphism `a ↦ a a b`, `b ↦ a b` of the free group.
-/
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Periodic conjugacy classes of the cat map automorphism of the free group of rank two

Let `a`, `b` be the generators of the free group `F` of rank two and let `σ` be the automorphism
`a ↦ a a b`, `b ↦ a b`.  It fixes the conjugacy class of the commutator `a b a⁻¹ b⁻¹`.  The main
result is that these are, with their powers, all its periodic classes: if `w` is conjugate to
`σⁿ w` for some `n > 0`, then `w` is conjugate to a power of the commutator
(`FreeGroup.CatMap.exists_isConj_zpow_commutator`).

The proof.  Up to conjugation every element is a product `P₁ Q₁⁻¹ ⋯ P_k Q_k⁻¹` with positive
words `P_i`, `Q_i`, cyclically reduced.  In the image under `σ` each positive word is trimmed by
`a` in front and by `a b` at the back (`FreeGroup.CatMap.trim`), after which the product is again
cyclically reduced with the same number of factors, unless some word is a single letter, and then
the number of factors drops.  When it never drops, the length does not decrease, hence is
constant because it only depends on the conjugacy class, and the only words which keep their
length are `a b` and `b a`.
-/

namespace FreeGroup

section CyclicLength

variable {α : Type*} [DecidableEq α]

/-- The norm of a power of the element of a cyclically reduced word is the multiple of the
length of the word. -/
theorem norm_mk_pow {u : List (α × Bool)} (hu : IsCyclicallyReduced u) (j : ℕ) :
    norm (mk u ^ j) = j * u.length := by
  have h1 : mk u ^ j = mk (List.replicate j u).flatten := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', ih, mul_mk, List.replicate_succ, List.flatten_cons]
  rw [h1, norm, toWord_mk, (hu.flatten_replicate j).isReduced.reduce_eq, List.length_flatten,
    List.map_replicate, List.sum_replicate, smul_eq_mul]

/-- Cyclically reduced words of conjugate elements have the same length. -/
theorem length_eq_of_isConj {u v : List (α × Bool)} (hu : IsCyclicallyReduced u)
    (hv : IsCyclicallyReduced v) (h : IsConj (mk u) (mk v)) : u.length = v.length := by
  have key : ∀ {u v : List (α × Bool)}, IsCyclicallyReduced u → IsCyclicallyReduced v →
      IsConj (mk u) (mk v) → v.length ≤ u.length := by
    intro u v hu hv h
    obtain ⟨g, hg⟩ := isConj_iff.1 h
    set j := 2 * norm g + 1 with hj
    have h1 : norm (mk v ^ j) ≤ norm g + norm (mk u ^ j) + norm g := by
      rw [← hg, conj_pow]
      exact (norm_mul_le _ _).trans
        (Nat.add_le_add (norm_mul_le _ _) (le_of_eq norm_inv_eq))
    rw [norm_mk_pow hv, norm_mk_pow hu] at h1
    by_contra hlt
    have h2 : j * (u.length + 1) ≤ j * v.length := Nat.mul_le_mul_left _ (not_le.1 hlt)
    rw [Nat.mul_succ] at h2
    omega
  exact le_antisymm (key hv hu h.symm) (key hu hv h)

end CyclicLength

namespace CatMap

/-- The endomorphism `a ↦ a a b`, `b ↦ a b` of the free group of rank two. -/
def endo : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  lift ![of 0 * of 0 * of 1, of 0 * of 1]

/-- The inverse `a ↦ a b⁻¹`, `b ↦ b a⁻¹ b` of `endo`. -/
def endoInv : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  lift ![of 0 * (of 1)⁻¹, of 1 * (of 0)⁻¹ * of 1]

/-- The first generator goes to `a a b`. -/
@[simp] theorem endo_of_zero : endo (of 0) = of 0 * of 0 * of 1 := by simp [endo]

/-- The second generator goes to `a b`. -/
@[simp] theorem endo_of_one : endo (of 1) = of 0 * of 1 := by simp [endo]

/-- `endoInv` is a left inverse of `endo`. -/
theorem endoInv_endo (w : FreeGroup (Fin 2)) : endoInv (endo w) = w := by
  have h : endoInv.comp endo = MonoidHom.id _ := ext_hom _ _ fun i => by
    fin_cases i <;> simp [endo, endoInv, mul_assoc]
  exact DFunLike.congr_fun h w

/-- The commutator `a b a⁻¹ b⁻¹` of the two generators. -/
def commutator : FreeGroup (Fin 2) := of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹

/-- The commutator is carried to a conjugate of itself. -/
theorem endo_commutator : endo commutator = of 0 * commutator * (of 0)⁻¹ := by
  simp only [commutator, _root_.map_mul, _root_.map_inv, endo_of_zero, endo_of_one]
  group

/-! ### Positive words and their trimmed images -/

/-- The element of a positive word. -/
def val (P : List (Fin 2)) : FreeGroup (Fin 2) := mk (P.map (·, true))

/-- The element of the empty word is `1`. -/
@[simp] theorem val_nil : val [] = 1 := rfl

/-- The element of a one-letter word is the generator. -/
@[simp] theorem val_singleton (x : Fin 2) : val [x] = of x := rfl

/-- The element of a concatenation is the product. -/
theorem val_append (P Q : List (Fin 2)) : val (P ++ Q) = val P * val Q := by
  simp [val, mul_mk]

/-- The element of a word with a first letter. -/
theorem val_cons (x : Fin 2) (P : List (Fin 2)) : val (x :: P) = of x * val P :=
  val_append [x] P

/-- The positive word of the image of a letter. -/
def subst : Fin 2 → List (Fin 2) := ![[0, 0, 1], [0, 1]]

/-- The positive word of the image of a positive word. -/
def image (P : List (Fin 2)) : List (Fin 2) := P.flatMap subst

/-- The endomorphism on positive words is the substitution. -/
theorem endo_val (P : List (Fin 2)) : endo (val P) = val (image P) := by
  induction P with
  | nil => simp [image]
  | cons x P ih =>
    rw [val_cons, _root_.map_mul, ih, image, image, List.flatMap_cons, val_append]
    congr 1
    fin_cases x <;> simp [subst, val_cons, mul_assoc]

/-- The length of the image: twice the length, plus the number of letters `a`. -/
theorem length_image (P : List (Fin 2)) : (image P).length = 2 * P.length + P.count 0 := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [image, List.flatMap_cons, List.length_append, List.count_cons, List.length_cons]
    rw [image] at ih
    rw [ih]
    fin_cases x <;> simp [subst] <;> omega

/-- The image of a non-empty word begins with `a`. -/
theorem exists_image_eq_zero_cons {P : List (Fin 2)} (hP : P ≠ []) :
    ∃ X, image P = 0 :: X := by
  obtain ⟨x, P, rfl⟩ := List.exists_cons_of_ne_nil hP
  fin_cases x <;> exact ⟨_, rfl⟩

/-- The image of a positive word without its first letter and its last two letters. -/
def trim (P : List (Fin 2)) : List (Fin 2) := (image P).tail.dropLast.dropLast

/-- A word with at least two letters has for image `a`, then the trimmed word, then `a b`, and
the trimmed word has the same first and the same last letter. -/
theorem image_eq_trim {P : List (Fin 2)} (hP : 2 ≤ P.length) :
    image P = [0] ++ trim P ++ [0, 1] ∧ (trim P).head? = P.head? ∧
      (trim P).getLast? = P.getLast? := by
  obtain ⟨x, R, rfl⟩ := List.exists_cons_of_ne_nil (l := P) (by rintro rfl; simp at hP)
  obtain ⟨M, y, rfl⟩ : ∃ M y, R = M ++ [y] :=
    (List.eq_nil_or_concat' R).resolve_left (by rintro rfl; simp at hP)
  obtain ⟨f, hf, hf'⟩ : ∃ f, subst x = 0 :: f ∧ f.head? = some x := by
    fin_cases x <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨g, hg, hg'⟩ : ∃ g, subst y = g ++ [0, 1] ∧
      (f ++ M.flatMap subst ++ g).getLast? = some y := by
    fin_cases y
    · exact ⟨[0], rfl, by simp⟩
    · refine ⟨[], rfl, ?_⟩
      rw [List.append_nil]
      rcases List.eq_nil_or_concat' M with rfl | ⟨M', z, rfl⟩
      · revert hf; fin_cases x <;> intro hf <;> simp [subst] at hf <;> subst hf <;> rfl
      · rw [List.flatMap_append, ← List.append_assoc]
        fin_cases z <;> simp [subst, List.getLast?_append]
  have himage : image (x :: (M ++ [y])) = [0] ++ (f ++ M.flatMap subst ++ g) ++ [0, 1] := by
    simp [image, hf, hg]
  have htrim : trim (x :: (M ++ [y])) = f ++ M.flatMap subst ++ g := by
    rw [trim, himage]
    simp
  rw [htrim]
  refine ⟨himage, ?_, ?_⟩
  · rw [List.append_assoc, List.head?_append, hf']
    simp
  · rw [hg']
    simp [List.getLast?_cons]

/-- The length of the trimmed word. -/
theorem length_trim {P : List (Fin 2)} (hP : 2 ≤ P.length) :
    (trim P).length + 3 = 2 * P.length + P.count 0 := by
  have h := congrArg List.length (image_eq_trim hP).1
  rw [length_image] at h
  simp at h
  omega

/-- The element of the image in terms of the trimmed word. -/
theorem endo_val_eq_trim {P : List (Fin 2)} (hP : 2 ≤ P.length) :
    endo (val P) = of 0 * val (trim P) * (of 0 * of 1) := by
  rw [endo_val, (image_eq_trim hP).1, val_append, val_append]
  rfl

/-! ### Products of positive and negative words -/

/-- A pair `(P, Q)` of positive words, standing for `P Q⁻¹`. -/
abbrev Seg := List (Fin 2) × List (Fin 2)

/-- The element `P Q⁻¹` of a pair of positive words. -/
def segVal (p : Seg) : FreeGroup (Fin 2) := val p.1 * (val p.2)⁻¹

/-- The product of a list of pairs. -/
def listVal (l : List Seg) : FreeGroup (Fin 2) := (l.map segVal).prod

/-- The product of a concatenation. -/
theorem listVal_append (l l' : List Seg) : listVal (l ++ l') = listVal l * listVal l' := by
  simp [listVal]

/-- The product of a list with a first pair. -/
theorem listVal_cons (p : Seg) (l : List Seg) : listVal (p :: l) = segVal p * listVal l := by
  simp [listVal]

/-- A rotation conjugates the product. -/
theorem isConj_listVal_rotate (l l' : List Seg) :
    IsConj (listVal (l' ++ l)) (listVal (l ++ l')) :=
  isConj_iff.2 ⟨listVal l, by rw [listVal_append, listVal_append]; group⟩

/-- The total length of a list of pairs. -/
def size (l : List Seg) : ℕ := (l.map fun p => p.1.length + p.2.length).sum

/-- Every element is the product of some list of pairs. -/
theorem exists_listVal_eq (w : FreeGroup (Fin 2)) : ∃ l, listVal l = w := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨[], rfl⟩
  | of x => exact ⟨[([x], [])], by simp [listVal, segVal]⟩
  | inv_of x _ => exact ⟨[([], [x])], by simp [listVal, segVal]⟩
  | mul x y hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨l', rfl⟩ := hy
    exact ⟨l ++ l', listVal_append l l'⟩

/-- The word of a pair. -/
def segWord (p : Seg) : List (Fin 2 × Bool) :=
  p.1.map (·, true) ++ invRev (p.2.map (·, true))

/-- The word of a list of pairs represents its product. -/
theorem mk_flatMap_segWord (l : List Seg) : mk (l.flatMap segWord) = listVal l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons, ← mul_mk, ih, listVal_cons, segWord, segVal, ← mul_mk, val, val, inv_mk]

/-- The length of the word of a list of pairs. -/
theorem length_flatMap_segWord (l : List Seg) : (l.flatMap segWord).length = size l := by
  simp [List.length_flatMap, size, segWord, invRev, Function.comp_def]

/-- A pair is reduced: both words are non-empty and end differently. -/
def IsGood (p : Seg) : Prop := p.1 ≠ [] ∧ p.2 ≠ [] ∧ p.1.getLast? ≠ p.2.getLast?

/-- Two pairs may follow each other in a reduced product. -/
def IsAdj (p q : Seg) : Prop := p.2.head? ≠ q.1.head?

/-- A cyclically reduced list of pairs. -/
def IsRed (l : List Seg) : Prop :=
  (∀ p ∈ l, IsGood p) ∧ l.IsChain IsAdj ∧ ∀ p ∈ l.getLast?, ∀ q ∈ l.head?, IsAdj p q

/-- A positive word is reduced. -/
theorem isReduced_map_true (P : List (Fin 2)) : IsReduced (P.map (·, true)) := by
  rw [IsReduced, List.isChain_map]
  exact List.Pairwise.isChain (List.pairwise_of_forall fun _ _ _ => rfl)

/-- A positive word is cyclically reduced. -/
theorem isCyclicallyReduced_map_true (P : List (Fin 2)) :
    IsCyclicallyReduced (P.map (·, true)) := by
  refine ⟨isReduced_map_true P, fun a ha b hb _ => ?_⟩
  simp only [List.getLast?_map, List.head?_map, Option.mem_def, Option.map_eq_some_iff] at ha hb
  obtain ⟨_, -, rfl⟩ := ha
  obtain ⟨_, -, rfl⟩ := hb
  rfl

/-- The word of a cyclically reduced list of pairs is cyclically reduced. -/
theorem isCyclicallyReduced_flatMap_segWord {l : List Seg} (hl : IsRed l) :
    IsCyclicallyReduced (l.flatMap segWord) := by
  obtain ⟨hgood, hchain, hwrap⟩ := hl
  have hhead : ∀ p ∈ l, (segWord p).head? = p.1.head?.map (·, true) := by
    intro p hp
    obtain ⟨x, P, h⟩ := List.exists_cons_of_ne_nil (hgood p hp).1
    simp [segWord, h]
  have hlast : ∀ p ∈ l, (segWord p).getLast? = p.2.head?.map (·, false) := by
    intro p hp
    obtain ⟨x, Q, h⟩ := List.exists_cons_of_ne_nil (hgood p hp).2.1
    simp [segWord, h, invRev, List.getLast?_append]
  have hne : ∀ p ∈ l, segWord p ≠ [] := by
    intro p hp h
    simp [segWord, (hgood p hp).1] at h
  have hrel : ∀ p ∈ l, ∀ q ∈ l, IsAdj p q → ∀ x ∈ (segWord p).getLast?,
      ∀ y ∈ (segWord q).head?, x.1 = y.1 → x.2 = y.2 := by
    intro p hp q hq hpq x hx y hy hxy
    rw [hlast p hp] at hx
    rw [hhead q hq] at hy
    simp only [Option.mem_def, Option.map_eq_some_iff] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact absurd (hx'.trans ((congrArg some hxy).trans hy'.symm)) hpq
  have hblock : ∀ p ∈ l, IsReduced (segWord p) := by
    intro p hp
    rw [segWord, IsReduced, List.isChain_append]
    refine ⟨isReduced_map_true _, ?_, ?_⟩
    · show IsReduced _
      have h := isReduced_map_true p.2
      rw [isReduced_iff_reduce_eq] at h ⊢
      rw [reduce_invRev, h]
    · intro x hx y hy hxy
      simp only [invRev, List.head?_reverse, List.getLast?_map, Option.mem_def,
        Option.map_eq_some_iff] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨-, ⟨y', hy', rfl⟩, rfl⟩ := hy
      exact absurd (hx'.trans ((congrArg some hxy).trans hy'.symm)) (hgood p hp).2.2
  refine ⟨?_, ?_⟩
  · rw [List.flatMap_def, IsReduced, List.isChain_flatten (by
      simpa using hne), List.isChain_map]
    refine ⟨fun w hw => ?_, hchain.imp_of_mem_imp fun p q hp hq hpq => hrel p hp q hq hpq⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
    exact hblock p hp
  · rcases List.eq_nil_or_concat' l with rfl | ⟨l₁, p, hp⟩
    · simp
    · obtain ⟨q, l₂, hq⟩ := List.exists_cons_of_ne_nil (l := l) (by simp [hp])
      have hp' : p ∈ l := by simp [hp]
      have hq' : q ∈ l := by simp [hq]
      intro x hx y hy
      have hx' : x ∈ (segWord p).getLast? := by
        rw [hp, List.flatMap_append, List.flatMap_singleton, List.getLast?_append_of_ne_nil _
          (hne p hp')] at hx
        exact hx
      have hy' : y ∈ (segWord q).head? := by
        rw [hq, List.flatMap_cons, List.head?_append_of_ne_nil _ (hne q hq')] at hy
        exact hy
      exact hrel p hp' q hq' (hwrap p (by simp [hp]) q (by simp [hq])) x hx' y hy'

/-! ### Periodic classes -/

/-- The class of `w` is fixed by a positive power of `endo`. -/
def IsPeriodic (n : ℕ) (w : FreeGroup (Fin 2)) : Prop := IsConj w (endo^[n] w)

/-- The conclusion: conjugate to a power of the commutator. -/
def IsCommPower (w : FreeGroup (Fin 2)) : Prop := ∃ m : ℤ, IsConj (commutator ^ m) w

/-- The iterates of `endo` respect conjugacy. -/
theorem isConj_iterate {x y : FreeGroup (Fin 2)} (h : IsConj x y) (n : ℕ) :
    IsConj (endo^[n] x) (endo^[n] y) := by
  induction n with
  | zero => exact h
  | succ n ih => simpa [Function.iterate_succ_apply'] using endo.map_isConj ih

/-- Periodicity only depends on the conjugacy class. -/
theorem IsPeriodic.of_isConj {n : ℕ} {x y : FreeGroup (Fin 2)} (hx : IsPeriodic n x)
    (h : IsConj x y) : IsPeriodic n y :=
  h.symm.trans (hx.trans (isConj_iterate h n))

/-- The inverse of a periodic element is periodic. -/
theorem IsPeriodic.inv {n : ℕ} {x : FreeGroup (Fin 2)} (hx : IsPeriodic n x) :
    IsPeriodic n x⁻¹ := by
  obtain ⟨g, hg⟩ := isConj_iff.1 hx
  refine isConj_iff.2 ⟨g, ?_⟩
  rw [iterate_map_inv, ← hg, conj_inv]

/-- The image of a periodic element is periodic. -/
theorem IsPeriodic.map {n : ℕ} {x : FreeGroup (Fin 2)} (hx : IsPeriodic n x) :
    IsPeriodic n (endo x) := by
  unfold IsPeriodic
  rw [(Function.Commute.self_iterate (⇑endo) n).symm x]
  exact endo.map_isConj hx

/-- Being conjugate to a power of the commutator only depends on the conjugacy class. -/
theorem IsCommPower.of_isConj {x y : FreeGroup (Fin 2)} (hx : IsCommPower x) (h : IsConj x y) :
    IsCommPower y :=
  hx.imp fun _ hm => hm.trans h

/-- The inverse of a conjugate of a power of the commutator is one. -/
theorem IsCommPower.inv {x : FreeGroup (Fin 2)} (hx : IsCommPower x) : IsCommPower x⁻¹ := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨g, hg⟩ := isConj_iff.1 hm
  exact ⟨-m, isConj_iff.2 ⟨g, by rw [← hg, conj_inv, zpow_neg]⟩⟩

/-- An element is conjugate to a power of the commutator if its image is. -/
theorem IsCommPower.of_endo {x : FreeGroup (Fin 2)} (hx : IsCommPower (endo x)) :
    IsCommPower x := by
  obtain ⟨m, hm⟩ := hx
  have h1 : IsConj (endo (commutator ^ m)) (commutator ^ m) := by
    rw [_root_.map_zpow, endo_commutator, conj_zpow]
    exact (isConj_iff.2 ⟨of 0, rfl⟩).symm
  have h2 := endoInv.map_isConj (h1.trans hm)
  rw [endoInv_endo, endoInv_endo] at h2
  exact ⟨m, h2⟩

/-- No non-empty positive word is periodic. -/
theorem eq_nil_of_isPeriodic_val {n : ℕ} (hn : 0 < n) {P : List (Fin 2)}
    (h : IsPeriodic n (val P)) : P = [] := by
  have h1 : ∀ j, endo^[j] (val P) = val (image^[j] P) ∧
      2 ^ j * P.length ≤ (image^[j] P).length := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, endo_val, pow_succ,
        length_image]
      exact ⟨rfl, by nlinarith [ih.2]⟩
  obtain ⟨h2, h3⟩ := h1 n
  unfold IsPeriodic at h
  rw [h2] at h
  have h4 := length_eq_of_isConj (isCyclicallyReduced_map_true _) (isCyclicallyReduced_map_true _) h
  simp only [List.length_map] at h4
  rw [← h4] at h3
  have h5 : 2 ≤ 2 ^ n := Nat.le_self_pow hn.ne' 2
  exact List.eq_nil_of_length_eq_zero (by nlinarith)

/-- A periodic element conjugate to a positive word is conjugate to a power of the
commutator. -/
theorem isCommPower_of_pos {n : ℕ} (hn : 0 < n) {w : FreeGroup (Fin 2)} (hw : IsPeriodic n w)
    {P : List (Fin 2)} (h : IsConj w (val P)) : IsCommPower w := by
  have hP := eq_nil_of_isPeriodic_val hn (hw.of_isConj h)
  exact ⟨0, by rw [zpow_zero]; exact (hP ▸ h).symm⟩

/-- A periodic element conjugate to a negative word is conjugate to a power of the
commutator. -/
theorem isCommPower_of_neg {n : ℕ} (hn : 0 < n) {w : FreeGroup (Fin 2)} (hw : IsPeriodic n w)
    {P : List (Fin 2)} (h : IsConj w (val P)⁻¹) : IsCommPower w := by
  obtain ⟨g, hg⟩ := isConj_iff.1 h
  have h' : IsConj w⁻¹ (val P) :=
    isConj_iff.2 ⟨g, by rw [← conj_inv, hg, inv_inv]⟩
  simpa using (isCommPower_of_pos hn hw.inv h').inv

/-- The statement for products of at most `k` pairs. -/
def Settled (n k : ℕ) : Prop :=
  ∀ l : List Seg, l.length ≤ k → IsPeriodic n (listVal l) → IsCommPower (listVal l)

/-- A periodic element conjugate to a product of at most `k` settled pairs is settled. -/
theorem Settled.apply {n k : ℕ} (hk : Settled n k) {w : FreeGroup (Fin 2)}
    (hw : IsPeriodic n w) {l : List Seg} (hl : l.length ≤ k) (h : IsConj w (listVal l)) :
    IsCommPower w :=
  (hk l hl (hw.of_isConj h)).of_isConj h.symm

/-- A reduced product in which the first word of some pair is a single letter has an image which
is a product of fewer pairs, or a positive or a negative word. -/
theorem isCommPower_of_single_fst {n k : ℕ} (hn : 0 < n) (hk : Settled n k) {l : List Seg}
    (hl : l.length ≤ k + 1) (hgood : ∀ p ∈ l, IsGood p) {p : Seg} (hp : p ∈ l) {x : Fin 2}
    (hp1 : p.1 = [x]) (hper : IsPeriodic n (listVal l)) : IsCommPower (listVal l) := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hp
  have hrot : IsConj (listVal (u ++ p :: v)) (listVal ((v ++ u) ++ [p])) := by
    simpa using isConj_listVal_rotate (v) (u ++ [p])
  have hlen : (v ++ u).length ≤ k := by simp at hl ⊢; omega
  refine IsCommPower.of_endo ?_
  have hper' : IsPeriodic n (endo (listVal (u ++ p :: v))) := hper.map
  obtain ⟨-, hp2, hp3⟩ := hgood p hp
  obtain ⟨Q, y, hQ⟩ : ∃ Q y, p.2 = Q ++ [y] := (List.eq_nil_or_concat' p.2).resolve_left hp2
  have hxy : x ≠ y := fun h => hp3 (by simp [hp1, hQ, h])
  have hlast : endo (listVal ((v ++ u) ++ [p])) =
      endo (listVal (v ++ u)) * (endo (of x) * (endo (of y))⁻¹ * (val (image Q))⁻¹) := by
    rw [listVal_append, _root_.map_mul]
    simp [listVal, segVal, hp1, hQ, val_append, endo_val, mul_assoc]
  have hrot' := endo.map_isConj hrot
  rw [hlast] at hrot'
  generalize endo (listVal (u ++ p :: v)) = w at hrot' hper' ⊢
  rcases List.eq_nil_or_concat' (v ++ u) with hnil | ⟨r, p₀, hr⟩
  · -- a single pair
    rw [hnil] at hrot'
    simp only [listVal, List.map_nil, List.prod_nil, _root_.map_one, one_mul] at hrot'
    fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | skip
    · rcases eq_or_ne Q [] with rfl | hQne
      · refine isCommPower_of_pos hn hper' (P := [0]) ?_
        simpa [image, mul_assoc] using hrot'
      · obtain ⟨X, hX⟩ := exists_image_eq_zero_cons hQne
        refine isCommPower_of_neg hn hper' (P := X) (hrot'.trans (isConj_iff.2 ⟨(of 0)⁻¹, ?_⟩))
        simp only [Fin.zero_eta, Fin.mk_one, endo_of_zero, endo_of_one, hX, val_cons]
        group
    · refine isCommPower_of_neg hn hper' (P := image Q ++ [0]) (hrot'.trans ?_)
      simp only [Fin.zero_eta, Fin.mk_one, endo_of_zero, endo_of_one, val_append, val_singleton]
      refine isConj_iff.2 ⟨1, ?_⟩
      group
  · -- at least two pairs: merge with the one before
    have hp₀v : endo (segVal p₀) = val (image p₀.1) * (val (image p₀.2))⁻¹ := by
      simp [segVal, endo_val]
    rw [hr, listVal_append, _root_.map_mul, show listVal [p₀] = segVal p₀ by simp [listVal],
      hp₀v] at hrot'
    obtain ⟨r', hr'⟩ : ∃ r' : List Seg, r'.length = r.length ∧ endo (listVal r) = listVal r' := by
      refine ⟨r.map fun q => (image q.1, image q.2), List.length_map _, ?_⟩
      rw [listVal, listVal, List.map_map, _root_.map_list_prod, List.map_map]
      congr 1
      exact List.map_congr_left fun q _ => by simp [segVal, endo_val]
    rw [hr'.2] at hrot'
    have hp₀ : IsGood p₀ := hgood p₀ (by
      have : p₀ ∈ v ++ u := by simp [hr]
      simp only [List.mem_append, List.mem_cons] at this ⊢
      tauto)
    have hlen' : r'.length + 1 ≤ k := by rw [hr] at hlen; simp at hlen; omega
    fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | skip
    · obtain ⟨X, hX⟩ := exists_image_eq_zero_cons hp₀.2.1
      refine hk.apply hper' (l := r' ++ [(image p₀.1, image Q ++ X)]) (by simpa using hlen') ?_
      refine hrot'.trans (isConj_iff.2 ⟨1, ?_⟩)
      simp only [Fin.zero_eta, Fin.mk_one, endo_of_zero, endo_of_one, hX, val_cons,
        listVal_append, listVal_cons, segVal, val_append]
      simp only [listVal, List.map_nil, List.prod_nil]
      group
    · refine hk.apply hper' (l := r' ++ [(image p₀.1, image Q ++ [0] ++ image p₀.2)])
        (by simpa using hlen') ?_
      refine hrot'.trans (isConj_iff.2 ⟨1, ?_⟩)
      simp only [Fin.zero_eta, Fin.mk_one, endo_of_zero, endo_of_one, listVal_append,
        listVal_cons, segVal, val_append, val_singleton]
      simp only [listVal, List.map_nil, List.prod_nil]
      group

/-- The pairs of the inverse of a product. -/
theorem listVal_reverse_swap (l : List Seg) :
    listVal (l.reverse.map Prod.swap) = (listVal l)⁻¹ := by
  induction l with
  | nil => simp [listVal]
  | cons p l ih =>
    rw [List.reverse_cons, List.map_append, listVal_append, ih, listVal_cons]
    simp [listVal, segVal]

/-- A reduced product with a word of a single letter is conjugate to a power of the commutator
when it is periodic, provided shorter products are settled. -/
theorem isCommPower_of_short {n k : ℕ} (hn : 0 < n) (hk : Settled n k) {l : List Seg}
    (hl : l.length ≤ k + 1) (hgood : ∀ p ∈ l, IsGood p) {p : Seg} (hp : p ∈ l)
    (hshort : p.1.length < 2 ∨ p.2.length < 2) (hper : IsPeriodic n (listVal l)) :
    IsCommPower (listVal l) := by
  obtain ⟨hp1, hp2, hp3⟩ := hgood p hp
  rcases hshort with h | h
  · obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 (by
      have := List.length_pos_of_ne_nil hp1; omega : p.1.length = 1)
    exact isCommPower_of_single_fst hn hk hl hgood hp hx hper
  · obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 (by
      have := List.length_pos_of_ne_nil hp2; omega : p.2.length = 1)
    have h1 := isCommPower_of_single_fst hn hk (l := l.reverse.map Prod.swap)
      (by simpa using hl) (fun q hq => ?_) (p := p.swap)
      (List.mem_map_of_mem (List.mem_reverse.2 hp)) hx
      (by rw [listVal_reverse_swap]; exact hper.inv)
    · rw [listVal_reverse_swap] at h1
      simpa using h1.inv
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      obtain ⟨a, b, c⟩ := hgood q' (List.mem_reverse.1 hq')
      exact ⟨b, a, c.symm⟩

/-- The trimmed list of a reduced list of pairs of long words is reduced, and its product is
conjugate to the image of the product. -/
theorem isRed_trim {l : List Seg} (hl : IsRed l)
    (hlong : ∀ p ∈ l, 2 ≤ p.1.length ∧ 2 ≤ p.2.length) :
    IsRed (l.map fun p => (trim p.1, trim p.2)) ∧
      IsConj (endo (listVal l)) (listVal (l.map fun p => (trim p.1, trim p.2))) := by
  obtain ⟨hgood, hchain, hwrap⟩ := hl
  have hkeep : ∀ P : List (Fin 2), 2 ≤ P.length → trim P ≠ [] := by
    intro P hP h
    have h1 := (image_eq_trim hP).2.1
    rw [h, List.head?_nil, eq_comm, List.head?_eq_none_iff] at h1
    simp [h1] at hP
  have hadj : ∀ p ∈ l, ∀ q ∈ l, IsAdj p q → IsAdj (trim p.1, trim p.2) (trim q.1, trim q.2) := by
    intro p hp q hq hpq
    show (trim p.2).head? ≠ (trim q.1).head?
    rw [(image_eq_trim (hlong p hp).2).2.1, (image_eq_trim (hlong q hq).1).2.1]
    exact hpq
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    refine ⟨hkeep _ (hlong p hp).1, hkeep _ (hlong p hp).2, ?_⟩
    rw [(image_eq_trim (hlong p hp).1).2.2, (image_eq_trim (hlong p hp).2).2.2]
    exact (hgood p hp).2.2
  · rw [List.isChain_map]
    exact hchain.imp_of_mem_imp fun p q hp hq => hadj p hp q hq
  · intro x hx y hy
    simp only [List.getLast?_map, List.head?_map, Option.mem_def, Option.map_eq_some_iff] at hx hy
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := hy
    exact hadj p (List.mem_of_getLast? hp) q (List.mem_of_head? hq) (hwrap p hp q hq)
  · refine isConj_iff.2 ⟨(of 0)⁻¹, ?_⟩
    clear hgood hchain hwrap hadj
    induction l with
    | nil => simp [listVal]
    | cons p l ih =>
      obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hlong
      rw [listVal_cons, _root_.map_mul, List.map_cons, listVal_cons, ← ih h2, segVal, segVal,
        _root_.map_mul,
        _root_.map_inv, endo_val_eq_trim h1.1, endo_val_eq_trim h1.2]
      group

/-- A reduced product that is periodic is conjugate to a power of the commutator, provided
shorter products are settled. -/
theorem isCommPower_of_isRed {n k : ℕ} (hn : 0 < n) (hk : Settled n k) {l : List Seg}
    (hl : l.length ≤ k + 1) (hred : IsRed l) (hper : IsPeriodic n (listVal l)) :
    IsCommPower (listVal l) := by
  by_contra hnot
  let T : List Seg → List Seg := List.map fun p => (trim p.1, trim p.2)
  have key : ∀ m, IsRed (T^[m] l) ∧ IsConj (endo^[m] (listVal l)) (listVal (T^[m] l)) ∧
      IsPeriodic n (listVal (T^[m] l)) ∧ ¬ IsCommPower (listVal (T^[m] l)) ∧
      (T^[m] l).length = l.length ∧ ∀ p ∈ T^[m] l, 2 ≤ p.1.length ∧ 2 ≤ p.2.length := by
    intro m
    induction m with
    | zero =>
      refine ⟨hred, IsConj.refl _, hper, hnot, rfl, fun p hp => ?_⟩
      by_contra h
      exact hnot (isCommPower_of_short hn hk hl hred.1 hp (by omega) hper)
    | succ m ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
      obtain ⟨g1, g2⟩ := isRed_trim h1 h6
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have g3 : IsPeriodic n (listVal (T (T^[m] l))) := h3.map.of_isConj g2
      have g4 : ¬ IsCommPower (listVal (T (T^[m] l))) := fun h =>
        h4 (h.of_isConj g2.symm).of_endo
      have g5 : (T (T^[m] l)).length = l.length := by rw [List.length_map, h5]
      refine ⟨g1, (endo.map_isConj h2).trans g2, g3, g4, g5, fun p hp => ?_⟩
      by_contra h
      exact g4 (isCommPower_of_short hn hk (g5.le.trans hl) g1.1 hp (by omega) g3)
  have hlong : ∀ m, ∀ p ∈ T^[m] l, ∀ P ∈ [p.1, p.2], 2 ≤ P.length ∧ 2 ≤ (trim P).length := by
    intro m p hp P hP
    have h := (key (m + 1)).2.2.2.2.2 (trim p.1, trim p.2) (by
      rw [Function.iterate_succ_apply']
      exact List.mem_map.2 ⟨p, hp, rfl⟩)
    have h' := (key m).2.2.2.2.2 p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact ⟨h'.1, h.1⟩
    · exact ⟨h'.2, h.2⟩
  have hle : ∀ P : List (Fin 2), 2 ≤ P.length → 2 ≤ (trim P).length →
      P.length ≤ (trim P).length := by
    intro P h1 h2
    have := length_trim h1
    omega
  have hsize : ∀ m, size (T^[m] l) ≤ size (T^[m + 1] l) := by
    intro m
    rw [Function.iterate_succ_apply', size, size, List.map_map]
    refine List.sum_le_sum fun p hp => ?_
    exact Nat.add_le_add (hle _ (hlong m p hp _ (by simp)).1 (hlong m p hp _ (by simp)).2)
      (hle _ (hlong m p hp p.2 (by simp)).1 (hlong m p hp p.2 (by simp)).2)
  have hmono : Monotone fun m => size (T^[m] l) := monotone_nat_of_le_succ hsize
  have hperiod : size (T^[n] l) = size l := by
    have h1 : IsConj (listVal l) (listVal (T^[n] l)) := hper.trans (key n).2.1
    rw [← mk_flatMap_segWord, ← mk_flatMap_segWord] at h1
    rw [← length_flatMap_segWord, ← length_flatMap_segWord]
    exact (length_eq_of_isConj (isCyclicallyReduced_flatMap_segWord hred)
      (isCyclicallyReduced_flatMap_segWord (key n).1) h1).symm
  have heq : ∀ p ∈ l, (trim p.1).length = p.1.length ∧ (trim p.2).length = p.2.length ∧
      (trim (trim p.1)).length = (trim p.1).length ∧
      (trim (trim p.2)).length = (trim p.2).length := by
    have hn2 : ∀ j, size (T^[j] l) = size l := by
      intro j
      have h1 : ∀ q, size (T^[q * n] l) = size l := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          have hq := key (q * n)
          have h2 : IsConj (listVal (T^[q * n] l)) (listVal (T^[(q + 1) * n] l)) := by
            refine (hq.2.2.1).trans (IsConj.trans ?_ (key ((q + 1) * n)).2.1)
            rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply]
            exact isConj_iterate hq.2.1.symm n
          rw [← mk_flatMap_segWord, ← mk_flatMap_segWord] at h2
          rw [← ih, ← length_flatMap_segWord, ← length_flatMap_segWord]
          exact (length_eq_of_isConj (isCyclicallyReduced_flatMap_segWord hq.1)
            (isCyclicallyReduced_flatMap_segWord (key ((q + 1) * n)).1) h2).symm
      refine le_antisymm ((hmono (Nat.le_mul_of_pos_right j hn)).trans (h1 j).le) ?_
      exact hmono (Nat.zero_le j)
    have hpt : ∀ m, ∀ p ∈ T^[m] l,
        (trim p.1).length = p.1.length ∧ (trim p.2).length = p.2.length := by
      intro m p hp
      have h1 : size (T^[m] l) = size (T (T^[m] l)) := by
        rw [← Function.iterate_succ_apply' T, hn2, hn2]
      have h2 : ∀ q ∈ T^[m] l, q.1.length + q.2.length ≤
          (trim q.1).length + (trim q.2).length := fun q hq =>
        Nat.add_le_add (hle _ (hlong m q hq q.1 (by simp)).1 (hlong m q hq q.1 (by simp)).2)
          (hle _ (hlong m q hq q.2 (by simp)).1 (hlong m q hq q.2 (by simp)).2)
      rw [size, size, List.map_map] at h1
      have h3 : ¬ (p.1.length + p.2.length < (trim p.1).length + (trim p.2).length) := fun hlt =>
        (List.sum_lt_sum _ _ h2 ⟨p, hp, hlt⟩).ne h1
      have h4 := hle _ (hlong m p hp p.1 (by simp)).1 (hlong m p hp p.1 (by simp)).2
      have h5 := hle _ (hlong m p hp p.2 (by simp)).1 (hlong m p hp p.2 (by simp)).2
      omega
    intro p hp
    have h1 := hpt 0 p hp
    have h2 := hpt 1 (trim p.1, trim p.2) (List.mem_map.2 ⟨p, hp, rfl⟩)
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hform : ∀ P : List (Fin 2), 2 ≤ P.length → (trim P).length = P.length →
      (trim (trim P)).length = (trim P).length → P = [0, 1] ∨ P = [1, 0] := by
    intro P h1 h2 h3
    have h4 := length_trim h1
    have h5 : P.length ≤ 3 := by omega
    match P, h1, h5 with
    | [x, y], _, _ => clear h1 h4 h5; revert h2; fin_cases x <;> fin_cases y <;> decide
    | [x, y, z], _, _ =>
      clear h1 h4 h5
      revert h2 h3
      fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  have hpair : ∀ p ∈ l, p = ([0, 1], [1, 0]) ∨ p = ([1, 0], [0, 1]) := by
    intro p hp
    obtain ⟨e1, e2, e3, e4⟩ := heq p hp
    have hlast := (hred.1 p hp).2.2
    rcases hform p.1 (hlong 0 p hp _ (by simp)).1 e1 e3 with a | a <;>
      rcases hform p.2 (hlong 0 p hp p.2 (by simp)).1 e2 e4 with b | b
    · exact absurd (by rw [a, b]) hlast
    · exact Or.inl (Prod.ext a b)
    · exact Or.inr (Prod.ext a b)
    · exact absurd (by rw [a, b]) hlast
  rcases hl0 : l with _ | ⟨p, l'⟩
  · exact hnot ⟨0, by simp [hl0, listVal]⟩
  · have hall : ∀ q ∈ l, q = p := by
      have h1 : l.IsChain fun a b => a = b := by
        refine hred.2.1.imp_of_mem_imp fun a b ha hb hab => ?_
        rcases hpair a ha with rfl | rfl <;> rcases hpair b hb with rfl | rfl <;>
          first | rfl | exact absurd rfl hab
      intro q hq
      rw [hl0] at h1 hq
      rcases List.mem_cons.1 hq with rfl | hq
      · rfl
      · exact (List.rel_of_pairwise_cons (List.isChain_iff_pairwise.1 h1) hq).symm
    have hrep : l = List.replicate l.length p := List.eq_replicate_iff.2 ⟨rfl, hall⟩
    refine hnot ?_
    rw [hrep, listVal, List.map_replicate, List.prod_replicate]
    rcases hpair p (by simp [hl0]) with rfl | rfl
    · refine ⟨l.length, isConj_iff.2 ⟨1, ?_⟩⟩
      simp [segVal, commutator, val_cons, mul_assoc]
    · refine ⟨-(l.length : ℤ), isConj_iff.2 ⟨1, ?_⟩⟩
      simp [segVal, commutator, val_cons, mul_assoc, ← inv_pow]

/-- Every periodic product is conjugate to a power of the commutator. -/
theorem settled {n : ℕ} (hn : 0 < n) (k : ℕ) : Settled n k := by
  induction k with
  | zero =>
    intro l hl _
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)]
    exact ⟨0, by simp [listVal]⟩
  | succ k hk =>
    suffices ∀ s, ∀ l : List Seg, size l = s → l.length ≤ k + 1 → IsPeriodic n (listVal l) →
        IsCommPower (listVal l) from fun l => this _ l rfl
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
    intro l hs hl hper
    subst hs
    have hmerge : ∀ {l' : List Seg}, l'.length ≤ k → IsConj (listVal l) (listVal l') →
        IsCommPower (listVal l) := fun h1 h2 => hk.apply hper h1 h2
    have hsmaller : ∀ {l' : List Seg}, size l' < size l → l'.length ≤ k + 1 →
        IsConj (listVal l) (listVal l') → IsCommPower (listVal l) := fun h1 h2 h3 =>
      (ih _ h1 _ rfl h2 (hper.of_isConj h3)).of_isConj h3.symm
    have hrot : ∀ {u v : List Seg}, l = u ++ v → IsConj (listVal l) (listVal (v ++ u)) := by
      intro u v h
      rw [h]
      exact isConj_listVal_rotate v u
    have hsize : ∀ {u v : List Seg}, l = u ++ v → size (v ++ u) = size l := by
      intro u v h
      simp [h, size, Nat.add_comm]
    by_cases hgood : ∀ p ∈ l, IsGood p
    · by_cases hred : IsRed l
      · exact isCommPower_of_isRed hn hk hl hred hper
      · -- a bad adjacency
        obtain ⟨u, v, p, q, r, huv, hpq, hbad⟩ :
            ∃ u v p q r, l = u ++ v ∧ ((v ++ u = p :: q :: r) ∨ (v ++ u = [p] ∧ q = p)) ∧
              ¬ IsAdj p q := by
          rcases not_and_or.1 fun h => hred ⟨hgood, h⟩ with h | h
          · rw [List.isChain_iff_forall_rel_of_append_cons_cons] at h
            push Not at h
            obtain ⟨p, q, l₁, l₂, e, h⟩ := h
            exact ⟨l₁, p :: q :: l₂, p, q, l₂ ++ l₁, e, Or.inl (by simp), h⟩
          · push Not at h
            obtain ⟨p, hp, q, hq, h⟩ := h
            obtain ⟨l₁, hl₁⟩ := List.getLast?_eq_some_iff.1 hp
            rcases l₁ with _ | ⟨q', l₂⟩
            · simp [hl₁] at hq
              exact ⟨[], l, p, p, [], by simp, Or.inr ⟨by simp [hl₁], rfl⟩, by subst hq; exact h⟩
            · simp [hl₁] at hq
              subst hq
              exact ⟨q' :: l₂, [p], p, q', l₂, by simp [hl₁], Or.inl (by simp), h⟩
        have hhead : p.2.head? = q.1.head? := not_not.1 hbad
        rcases hpq with e | ⟨e, rfl⟩
        · have hmem : ∀ x, x ∈ p :: q :: r → x ∈ l := fun x hx => by
            rw [← e] at hx; rw [huv]; simp only [List.mem_append] at hx ⊢; tauto
          obtain ⟨x, Q, hQ⟩ := List.exists_cons_of_ne_nil (hgood p (hmem p (by simp))).2.1
          obtain ⟨P, hP⟩ : ∃ P, q.1 = x :: P := by
            rw [hQ, List.head?_cons, eq_comm, List.head?_eq_some_iff] at hhead
            exact hhead
          refine hsmaller (l' := (p.1, Q) :: (P, q.2) :: r) ?_ ?_ ((hrot huv).trans ?_)
          · rw [← hsize huv, e]
            simp [size, hQ, hP]
            omega
          · rw [huv] at hl
            have := congrArg List.length e
            simp at this hl ⊢
            omega
          · rw [e]
            refine isConj_iff.2 ⟨1, ?_⟩
            simp only [listVal_cons, segVal, hQ, hP, val_cons]
            group
        · have hmem : q ∈ l := by
            have : q ∈ v ++ u := by simp [e]
            rw [huv]; simp only [List.mem_append] at this ⊢; tauto
          obtain ⟨x, Q, hQ⟩ := List.exists_cons_of_ne_nil (hgood q hmem).2.1
          obtain ⟨P, hP⟩ : ∃ P, q.1 = x :: P := by
            rw [hQ, List.head?_cons, eq_comm, List.head?_eq_some_iff] at hhead
            exact hhead
          refine hsmaller (l' := [(P, Q)]) ?_ (by simp) ((hrot huv).trans ?_)
          · rw [← hsize huv, e]
            simp [size, hQ, hP]
            omega
          · rw [e]
            refine isConj_iff.2 ⟨(of x)⁻¹, ?_⟩
            simp only [listVal_cons, segVal, hQ, hP, val_cons]
            simp only [listVal, List.map_nil, List.prod_nil]
            group
    · push Not at hgood
      obtain ⟨p, hp, hbad⟩ := hgood
      obtain ⟨u, v, huv⟩ := List.append_of_mem hp
      have hconj : IsConj (listVal l) (listVal (p :: (v ++ u))) := hrot (v := p :: v) huv
      have hlen : (v ++ u).length ≤ k := by rw [huv] at hl; simp at hl ⊢; omega
      by_cases hP : p.1 = []
      · rcases List.eq_nil_or_concat' (v ++ u) with e | ⟨r, p₀, e⟩
        · have h : listVal (p :: (v ++ u)) = (val p.2)⁻¹ := by simp [e, listVal, segVal, hP]
          exact isCommPower_of_neg hn hper (P := p.2) (h ▸ hconj)
        · refine hmerge (l' := r ++ [(p₀.1, p.2 ++ p₀.2)]) ?_ (hconj.trans ?_)
          · rw [e] at hlen; simpa using hlen
          · rw [e]
            refine isConj_iff.2 ⟨val p.2, ?_⟩
            simp only [listVal_cons, listVal_append, segVal, hP, val_nil, val_append]
            simp only [listVal, List.map_nil, List.prod_nil]
            group
      by_cases hQ : p.2 = []
      · rcases e : v ++ u with _ | ⟨q, r⟩
        · have h : listVal (p :: (v ++ u)) = val p.1 := by simp [e, listVal, segVal, hQ]
          exact isCommPower_of_pos hn hper (P := p.1) (h ▸ hconj)
        · refine hmerge (l' := (p.1 ++ q.1, q.2) :: r) ?_ (hconj.trans ?_)
          · rw [e] at hlen; simpa using hlen
          · rw [e]
            refine isConj_iff.2 ⟨1, ?_⟩
            simp only [listVal_cons, segVal, hQ, val_nil, val_append]
            group
      have hlast : p.1.getLast? = p.2.getLast? := by
        by_contra h
        exact hbad ⟨hP, hQ, h⟩
      obtain ⟨P, x, hP'⟩ := (List.eq_nil_or_concat' p.1).resolve_left hP
      obtain ⟨Q, y, hQ'⟩ := (List.eq_nil_or_concat' p.2).resolve_left hQ
      simp [hP', hQ'] at hlast
      subst hlast
      refine hsmaller (l' := (P, Q) :: (v ++ u)) ?_ ?_ (hconj.trans ?_)
      · rw [← hsize (v := p :: v) huv]
        simp [size, hP', hQ']
        omega
      · simp at hlen ⊢; omega
      · refine isConj_iff.2 ⟨1, ?_⟩
        simp only [listVal_cons, segVal, hP', hQ', val_append]
        group

/-- **The periodic conjugacy classes of `a ↦ a a b`, `b ↦ a b`.**  An element conjugate to its
image under a positive power of the automorphism is conjugate to a power of the commutator of
the two generators. -/
theorem exists_isConj_zpow_commutator {n : ℕ} (hn : 0 < n) {w : FreeGroup (Fin 2)}
    (h : IsConj w (endo^[n] w)) : ∃ m : ℤ, IsConj (commutator ^ m) w := by
  obtain ⟨l, rfl⟩ := exists_listVal_eq w
  exact settled hn l.length l le_rfl h

end CatMap

end FreeGroup
