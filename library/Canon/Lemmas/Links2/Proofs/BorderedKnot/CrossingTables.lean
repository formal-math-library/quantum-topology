import Canon.Lemmas.BorderedKnot.Duality.DD.FastEq
import Canon.Lemmas.BorderedKnot.Duality.DD.WordModel
import Canon.Lemmas.Links2.BorderedKnot.Partner
import Canon.Lemmas.Links2.Proofs.BorderedKnot.PushMatrix
import Canon.Published2.BorderedKnot.BoxDD

/-!
# Tables of crossings and type `DD` bimodules

The invariance proofs list the generators of a word of crossings and the terms of its type `DD`
bimodule in tables, with which the kernel can compute. For a window that contains the whole line the
tables list the terms of the official bimodules: the canonical type `DD` bimodule, and its box
tensor products with the crossings, one after the other.

## Main definitions

* `Published2.Links.BorderedKnot.wordDD`: the type `DD` bimodule of a word of crossings.

## Main results

* `Published2.Links.BorderedKnot.wordDD_eq`: it is the type `DA` bimodule of the word, tensored with
  the canonical type `DD` bimodule.
* `Published2.Links.BorderedKnot.canonicalDD_eq_letterTab`: the table of the letters.
* `Published2.Links.BorderedKnot.wordDD_eq_crossTab`: the table of a word of crossings.
-/

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot SliceAlgebra Duality DD DDWindow Published2.BorderedKnot
open scoped TensorProduct

variable {m k m₃ k₃ : ℕ} {S S₂ S₃ : Finset ℕ}

/-- An element of the tensor product is known from its coefficients. -/
theorem ext_coefficient {m₁ k₁ : ℕ} {S₁ : Finset ℕ}
    {t t' : SliceAlgebra m₁ k₁ S₁ ⊗[ZMod 2] SliceAlgebra m k S}
    (h : ∀ b, DDBimodule.coefficient b t = DDBimodule.coefficient b t') : t = t' := by
  classical
  obtain ⟨P, h1, h2⟩ := exists_sum_coefficient t
  obtain ⟨P', h1', h2'⟩ := exists_sum_coefficient t'
  refine h2.symm.trans ((Finset.sum_subset Finset.subset_union_left fun b _ hb => ?_).trans
    ((Finset.sum_congr rfl fun b _ => by rw [h]).trans
      ((Finset.sum_subset Finset.subset_union_right fun b _ hb => ?_).symm.trans h2')))
  · rw [h1 b hb, TensorProduct.tmul_zero]
  · rw [h1' b hb, TensorProduct.tmul_zero]

open Classical in
/-- The coefficient from `x` to `y` in the canonical type `DD` bimodule is the sum of the letters
from `x` to `y` with their partners. -/
theorem canonicalDD_coefficient (x y : IdemState m k) : (canonicalDD m k S).coefficient x y =
    ∑ a ∈ PureElement.letters.filter (fun a => a.left = x ∧ a.right = y),
      (basisElem a ⊗ₜ[ZMod 2] letterMap a : Coef m k S S) := by
  refine (Terms.entry_eq x y).trans (ext_coefficient fun b => ?_)
  rw [map_sum]
  simp only [coefficient_basisElem_tmul]
  rw [Finset.sum_ite_eq']
  by_cases hb : b.left = x ∧ b.right = y
  · obtain ⟨rfl, rfl⟩ := hb
    refine (Terms.coefficient_entry b).trans ?_
    split_ifs with h
    · rfl
    · exact letterMap_of_not_isLetter fun h' =>
        h (Finset.mem_filter.2 ⟨PureElement.mem_letters.2 h', rfl, rfl⟩)
  · have h0 : b ∉ PureElement.letters.filter fun a => a.left = x ∧ a.right = y :=
      fun h => hb (Finset.mem_filter.1 h).2
    rw [if_neg h0, Terms.entry, map_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with h
    · rw [Terms.term, Terms.factor, Terms.coefficient_mono]
      exact if_neg fun h' => hb ⟨h'.1, h'.2.1.trans h.2⟩
    · exact map_zero _

/-- The data of a type `DD` bimodule with the generators of a type `DA` bimodule `Y`, whose incoming
states are replaced by their complements. -/
noncomputable def complementary (Y : DAOperations m k S₂ m k S)
    (M : Matrix Y.Gen Y.Gen (Coef m k S₂ S)) :
    DDOperations m k S₂ m (m + 1 - k) (Finset.Icc 1 m \ S) where
  Gen := Y.Gen
  fintype := Y.fintype
  left := Y.left
  right g := complement (Y.right g)
  coefficient := M

/-- The canonical type `DD` bimodule belongs to the straight bimodule. -/
theorem canonicalDD_eq {N : ℕ} (hN : 1 ≤ N) :
    canonicalDD m k S = complementary (straight m k S) (wordMatrix (straight m k S) N) := by
  have h : (canonicalDD m k S).coefficient = wordMatrix (straight m k S) N := by
    funext x y
    exact (canonicalDD_coefficient x y).trans (wordMatrix_straight hN x y).symm
  exact congrArg (fun M => complementary (straight m k S) M) h

/-- An idempotent is its own square. -/
theorem idempotent_mul_self (x : IdemState m k) :
    (idempotent x * idempotent x : SliceAlgebra m k S) = idempotent x :=
  (Terms.idempotent_mul_idempotent x x).trans (if_pos rfl)

/-- The elements which a word puts out in the second algebra begin at the complementary state. -/
theorem idempotent_mul_wordMatrix (Y : DAOperations m k S₂ m k S) (N : ℕ) (p q : Y.Gen) :
    (1 ⊗ₜ idempotent (complement (Y.right p))) * wordMatrix Y N p q = wordMatrix Y N p q := by
  have h (w : List (PureElement m k S)) :
      idempotent (complement (Y.right p)) * partnersAt (Y.right p) w = partnersAt (Y.right p) w :=
    (mul_assoc _ _ _).symm.trans (congrArg (· * wordMap w) (idempotent_mul_self _))
  simp only [wordMatrix, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, h]

/-- A box product with a crossing belongs to the box product of type `DA` bimodules. -/
theorem boxDD_complementary (X : DAOperations m k S₃ m k S₂) (Y : DAOperations m k S₂ m k S)
    (hX : ∀ g as g', 2 < as.length → X.op g as g' = 0) (hY : Y.IsDABimodule) {n N : ℕ}
    (hYn : ∀ g as g', n < as.length → Y.op g as g' = 0) (hN : 2 * n ≤ N) :
    boxDD X (complementary Y (wordMatrix Y n)) =
      complementary (X.box Y) (wordMatrix (X.box Y) N) := by
  classical
  refine congrArg (fun M => complementary (X.box Y) M) (Matrix.ext fun p q => ?_)
  refine (boxMatrix_eq_mul_pushMatrix X hX Y.left (fun g => complement (Y.right g))
    (wordMatrix Y n) p q).trans (Eq.trans ?_ (idempotent_mul_wordMatrix (X.box Y) N p q))
  rw [wordMatrix_box hX hY.incoming hYn hN p q, pushMatrix_idle X
    (fun z => basisElem (PureElement.idem (Y.right z).compl)), mul_add]
  refine (add_zero _).symm.trans (congrArg _ ?_)
  split_ifs
  · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_sub, mul_one]
    exact ((congrArg _ (sub_eq_zero.2 (idempotent_mul_self _))).trans
      (TensorProduct.tmul_zero _ _)).symm
  · rw [mul_zero]

/-- The type `DD` bimodule of a word of crossings: the crossings act one after the other on the
canonical type `DD` bimodule, the last one first. -/
noncomputable def wordDD (m k : ℕ) (S : Finset ℕ) :
    (st : List (Bool × ℕ)) → DDOperations m k (upwardBelow st S) m (m + 1 - k) (Finset.Icc 1 m \ S)
  | [] => canonicalDD m k S
  | x :: st => boxDD (crossingOf x.1 m k (upwardBelow st S) x.2) (wordDD m k S st)

/-- The type `DD` bimodule of a word of crossings belongs to its type `DA` bimodule. -/
theorem wordDD_eq : ∀ (st : List (Bool × ℕ)), (∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ m) →
    ∀ {N : ℕ}, 2 ^ st.length ≤ N →
      wordDD m k S st = complementary (crossingWord m k S st) (wordMatrix (crossingWord m k S st) N)
  | [], _, N, hN => canonicalDD_eq hN
  | x :: st, hst, N, hN => by
    have hst' : ∀ y ∈ st, 1 ≤ y.2 ∧ y.2 + 1 ≤ m := fun y hy => hst y (List.mem_cons_of_mem _ hy)
    rw [wordDD, wordDD_eq st hst' le_rfl]
    refine boxDD_complementary _ _ (fun g as g' h => crossingOf_length x.1 g as g' h)
      (crossingWord_isDABimodule hst') (fun g as g' h => crossingWord_length st g as g' h) ?_
    rw [List.length_cons, pow_succ] at hN
    omega

/-- No letter lies outside a window that contains the whole line. -/
theorem farPart_eq_zero {G : List DDWindow.Gen} {Z : Type*} (P : Frame m k 0 m G Z) :
    (P.farPart : Matrix Z Z (Coef m k S₂ S)) = 0 := by
  ext x y
  rw [Frame.farPart_apply, Finset.filter_false_of_mem fun t ht => ?_]
  · rfl
  · have := Finset.mem_Icc.1 ht
    omega

/-- **The table of the letters.** The terms of the canonical type `DD` bimodule are those listed in
the table of the proofs: the generators are numbered by their occupied intervals, and an entry in
the row of `x` with the number of `y` gives the weights and the exterior generators of a term from
`x` to `y`. -/
theorem canonicalDD_eq_letterTab : canonicalDD m k S = complementary (straight m k S)
    ((straightFrame (zero_add m).le).real (straightFrame (zero_add m).le)
      (Kernel.letterTab m (upAt 0 m S))) := by
  rw [canonicalDD_eq le_rfl, wordMatrix_straight_window (zero_add m).le le_rfl, farPart_eq_zero,
    zero_add, Kernel.letterTab_eq]

/-- **The table of a word of crossings.** The terms of the type `DD` bimodule of a word of crossings
are those listed in the table of the proofs: the generators are numbered by their corners and by
their occupied intervals above and below the word. -/
theorem wordDD_eq_crossTab {st : List (Bool × ℕ)} (hst : ∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ m) :
    ∃ P : Frame m k 0 m (gensOf m st) (crossingWord m k S st).Gen,
      P.bot = (crossingWord m k S st).left ∧ P.top = (crossingWord m k S st).right ∧
        P.corners = wordCorners st ∧ wordDD m k S st =
          complementary (crossingWord m k S st) (P.real P (Kernel.crossTab m (upAt 0 m S) st)) := by
  have h0 : shiftWord 0 st = st := by simp [shiftWord]
  have key : ∃ P : Frame m k 0 m (gensOf m st) (crossingWord m k S (shiftWord 0 st)).Gen,
      P.bot = (crossingWord m k S (shiftWord 0 st)).left ∧
        P.top = (crossingWord m k S (shiftWord 0 st)).right ∧
          P.corners = wordCorners (shiftWord 0 st) ∧ wordDD m k S (shiftWord 0 st) =
            complementary (crossingWord m k S (shiftWord 0 st))
              (P.real P (Kernel.crossTab m (upAt 0 m S) st)) := by
    obtain ⟨h1, h2, h3⟩ := wordFrame_spec (k := k) (S := S) (zero_add m).le st hst
    refine ⟨wordFrame (zero_add m).le st hst, h1, h2, h3, ?_⟩
    rw [wordDD_eq _ (by rwa [h0]) (N := 2 ^ st.length) (by rw [h0]),
      wordMatrix_crossingWord (zero_add m).le st hst le_rfl, farPart_eq_zero, zero_add,
      Kernel.crossTab_eq]
  rw [h0] at key
  exact key

end Published2.Links.BorderedKnot
