/-
The image of a braid word in the completed chord algebra: coproduct and term of degree one.
-/
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.StrandChord.BraidRepSymbol
import Canon.Lemmas.StrandChord.ClosuresDegreeOne
import Canon.Lemmas.StrandChord.CoilIdentity
import Canon.Lemmas.StrandChord.GroupLikeSeries
import Canon.Lemmas.StrandChord.PullComp
import Canon.Lemmas.StrandChord.TwistInduction
import Canon.Lemmas.StrandChord.ZigzagUnit

/-!
# The series of a braid word: group-likeness and the framing

For an associator with coproduct equal to its square and without term of degree one, the image
of a braid word and the zigzag have coproduct equal to their squares, the zigzag has no term of
degree one, and in the term of degree one of the image of the word the chord with both feet on a
circle of the closure has a quarter of the signed number of crossings, counted in both orders, of
the strands of the circle as coefficient.

## Main results

* `StrandChord.BraidRep.isComulSquare_left_braidRep`, `StrandChord.isComulSquare_zigzag`,
  `StrandChord.isComulSquare_inverse_zigzag`.
* `StrandChord.component_one_zigzag`, `StrandChord.component_one_inverse_zigzag`.
* `StrandChord.BraidRep.onlyOn_closures_component_one_left_braidRep`.
-/

namespace StrandChord

open CompletedChordAlgebra GradedCompletion ReshetikhinTuraev Braid
open Braid.BraidGroup (mk adjSwap)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

omit [Algebra ℚ R] in
/-- The zigzag of an associator with coproduct equal to its square has coproduct equal to its
square. -/
theorem isComulSquare_zigzag (hΦ : IsComulSquare R Φ) : IsComulSquare R (zigzag R Φ) :=
  hΦ.glue _ _

/-- The inverse of the zigzag of an associator with coproduct equal to its square has coproduct
equal to its square. -/
theorem isComulSquare_inverse_zigzag (h : IsAssociator R Φ) (hΦ : IsComulSquare R Φ) :
    IsComulSquare R (Ring.inverse (zigzag R Φ)) :=
  (isComulSquare_zigzag hΦ).of_mul_eq_one (Ring.mul_inverse_cancel _ (isUnit_zigzag h))
    (Ring.inverse_mul_cancel _ (isUnit_zigzag h))

omit [Algebra ℚ R] in
/-- The zigzag of an associator without term of degree one has none. -/
theorem component_one_zigzag
    (h1 : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) :
    component (ChordAlgebra.degreePart R (Fin 1)) 1 (zigzag R Φ) = 0 := by
  rw [zigzag, component_glue, h1, map_zero]

/-- The inverse of the zigzag of an associator without term of degree one has none. -/
theorem component_one_inverse_zigzag (h : IsAssociator R Φ)
    (h1 : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) :
    component (ChordAlgebra.degreePart R (Fin 1)) 1 (Ring.inverse (zigzag R Φ)) = 0 := by
  rw [component_one_ringInverse (component_zero_zigzag h), component_one_zigzag h1, neg_zero]

namespace BraidRep

variable {n : ℕ}

/-- The factor of a letter has coproduct equal to its square. -/
theorem isComulSquare_letter (hΦ : IsComulSquare R Φ) (i : Fin (n - 1)) (b : Bool) :
    IsComulSquare R (letter R Φ n i b) := by
  refine (((hΦ.pull _).pull _).mul ?_).mul ((hΦ.pull _).pull _)
  split_ifs
  · exact isComulSquare_rMatrix _ _
  · exact isComulSquare_rMatrix_inv _ _

/-- The term of degree one of the factor of a letter is half the chord between the two strands
of the letter, with the sign of the letter. -/
theorem component_one_letter (h : IsAssociator R Φ)
    (h1 : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) (i : Fin (n - 1)) (b : Bool) :
    component (ChordAlgebra.degreePart R (Fin n)) 1 (letter R Φ n i b) =
      algebraMap ℚ R (if b then 2⁻¹ else -2⁻¹) • ChordAlgebra.of R (Fin n)
        (Diagram.chord (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩) := by
  have h0 := component_zero_eq_one_of_pull_eq_one R _ h.delete_zero
  have e1 : component (ChordAlgebra.degreePart R (Fin n)) 0
      (pull R (cab n i.val) (permute R (Equiv.swap 0 2) Φ)) = 1 :=
    component_zero_pull_eq_one R _ (component_zero_pull_eq_one R _ h0)
  have e3 : component (ChordAlgebra.degreePart R (Fin n)) 0
      (permute R (adjSwap n i) (pull R (cab n i.val) Φ)) = 1 :=
    component_zero_pull_eq_one R _ (component_zero_pull_eq_one R _ h0)
  have f1 : component (ChordAlgebra.degreePart R (Fin n)) 1
      (pull R (cab n i.val) (permute R (Equiv.swap 0 2) Φ)) = 0 := by
    rw [component_pull, permute, component_pull, h1, map_zero, map_zero]
  have f3 : component (ChordAlgebra.degreePart R (Fin n)) 1
      (permute R (adjSwap n i) (pull R (cab n i.val) Φ)) = 0 := by
    rw [permute, component_pull, component_pull, h1, map_zero, map_zero]
  cases b
  · have e2 := component_zero_exp
      (𝒜 := ChordAlgebra.degreePart R (Fin n))
      (-halfChord R (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩)
    rw [letter, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
    show component _ 1 (_ * GradedCompletion.exp (-halfChord R _ _) * _) = _
    rw [component_one_mul_eq_add (by rw [component_zero_mul, e1, e2, one_mul]) e3,
      component_one_mul_eq_add e1 e2, f1, f3, zero_add, add_zero, component_one_exp, map_neg,
      component_halfChord, if_pos rfl, map_neg, neg_smul]
  · have e2 := component_zero_rMatrix R (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩
    rw [letter, if_pos rfl, if_pos rfl]
    rw [component_one_mul_eq_add (by rw [component_zero_mul, e1, e2, one_mul]) e3,
      component_one_mul_eq_add e1 e2, f1, f3, zero_add, add_zero, component_one_rMatrix]

/-- **The image of a braid word has coproduct equal to its square.** -/
theorem isComulSquare_left_braidRep (h : IsAssociator R Φ) (hΦ : IsComulSquare R Φ)
    (w : List (Fin (n - 1) × Bool)) :
    IsComulSquare R ((braidRep h n (mk n (FreeGroup.mk w))).left).val := by
  induction w with
  | nil =>
    rw [← FreeGroup.one_eq_mk, map_one, map_one]
    exact isComulSquare_one R _
  | cons l u ih =>
    obtain ⟨i, b⟩ := l
    rw [val_left_braidRep_mk_cons n h i b u]
    exact (isComulSquare_letter hΦ i b).mul (ih.pull _)

/-- The self-chord coefficient of the image of a braid word in degree one, with the strands
renamed by `p`: a quarter of the signed numbers of crossings of the ordered pairs of strands on
the circle. -/
theorem onlyOn_closures_pull_component_one_left_braidRep (h : IsAssociator R Φ)
    (h1 : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) {k : ℕ} {comp : Fin n → Fin k}
    {o : Fin k → List (Fin n)} (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup)
    (c : Fin k) (w : List (Fin (n - 1) × Bool)) (p : Equiv.Perm (Fin n)) :
    ChordDiagram.onlyOn R c (fun _ => (1 : R)) (ChordAlgebra.closures R comp o
      (ChordAlgebra.pull R (fun a => some (p.symm a))
        (component (ChordAlgebra.degreePart R (Fin n)) 1
          ((braidRep h n (mk n (FreeGroup.mk w))).left).val))) =
      algebraMap ℚ R (((∑ a, ∑ b,
        if comp a = c ∧ comp b = c then crossingAux w p a b else 0 : ℤ) : ℚ) / 4) := by
  induction w generalizing p with
  | nil =>
    rw [← FreeGroup.one_eq_mk, map_one, map_one,
      show ((1 : (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)]
        Equiv.Perm (Fin n)).left).val = 1 from rfl, component_one, if_neg one_ne_zero]
    simp [crossingAux]
  | cons l u ih =>
    obtain ⟨i, b⟩ := l
    have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by simp [Fin.ext_iff]
    have hpne : p ⟨i.val, by omega⟩ ≠ p ⟨i.val + 1, by omega⟩ := p.injective.ne hne
    have hfil : ∀ x : Fin n,
        Finset.univ.filter (fun a => some (p.symm a) = some x) = {p x} := by
      intro x
      ext a
      simp [Equiv.symm_apply_eq]
    rw [val_left_braidRep_mk_cons n h i b u, permute,
      component_one_mul_eq_add (component_zero_letter n h i b)
        (component_zero_pull_eq_one R _ (component_zero_val_left_braidRep h n _)),
      map_add, map_add, map_add, component_one_letter h h1, component_pull,
      ChordAlgebra.pull_pull]
    have hperm : (fun a => (some (p.symm a) : Option (Fin n)).bind
          fun a => some ((adjSwap n i).symm a)) =
        fun a => some ((p * adjSwap n i).symm a) := rfl
    rw [hperm, ih (p * adjSwap n i), map_smul, map_smul, map_smul,
      ChordAlgebra.pull_of_chord R _ hne, hfil, hfil, Finset.sum_singleton, Finset.sum_singleton,
      ChordAlgebra.onlyOn_closures_of_chord R ho hnd hpne]
    have hsum : (∑ a, ∑ a', if comp a = c ∧ comp a' = c then
          crossingAux ((i, b) :: u) p a a' else 0) =
        (2 * (if b then 1 else -1) *
          if comp (p ⟨i.val, by omega⟩) = c ∧ comp (p ⟨i.val + 1, by omega⟩) = c then 1 else 0) +
        ∑ a, ∑ a', if comp a = c ∧ comp a' = c then
          crossingAux u (p * adjSwap n i) a a' else 0 := by
      obtain ⟨x, hx⟩ : ∃ x, x = p ⟨i.val, by omega⟩ := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, y = p ⟨i.val + 1, by omega⟩ := ⟨_, rfl⟩
      have hxy : x ≠ y := by rw [hx, hy]; exact hpne
      obtain ⟨e, he⟩ : ∃ e : ℤ, e = if b then 1 else -1 := ⟨_, rfl⟩
      simp only [crossingAux, ← hx, ← hy, ← he]
      have hsplit : ∀ a a' : Fin n, (if comp a = c ∧ comp a' = c then
            (if (a = x ∧ a' = y) ∨ (a = y ∧ a' = x) then e else 0) +
              crossingAux u (p * adjSwap n i) a a' else 0) =
          ((if a = x then if a' = y then if comp x = c ∧ comp y = c then e else 0 else 0 else 0) +
            (if a = y then if a' = x then if comp x = c ∧ comp y = c then e else 0 else 0 else 0)) +
          if comp a = c ∧ comp a' = c then crossingAux u (p * adjSwap n i) a a' else 0 := by
        intro a a'
        by_cases h₁ : a = x ∧ a' = y
        · obtain ⟨rfl, rfl⟩ := h₁
          simp [hxy]
          split_ifs <;> simp
        · by_cases h₂ : a = y ∧ a' = x
          · obtain ⟨rfl, rfl⟩ := h₂
            simp [hxy.symm, and_comm]
            split_ifs <;> simp
          · rw [if_neg (show ¬((a = x ∧ a' = y) ∨ (a = y ∧ a' = x)) from
              fun h => h.elim h₁ h₂), zero_add]
            by_cases ha : a = x <;> by_cases ha' : a = y <;> simp_all
      simp only [hsplit, Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq']
      split_ifs <;> ring
    rw [hsum, Int.cast_add, add_div, map_add]
    congr 1
    rw [smul_eq_mul]
    by_cases hc : comp (p ⟨i.val, by omega⟩) = c ∧ comp (p ⟨i.val + 1, by omega⟩) = c
    · rw [if_pos hc, if_pos hc, mul_one, mul_one]
      cases b <;> simp <;> norm_num
    · rw [if_neg hc, if_neg hc]
      simp

/-- **The framing in degree one.** For a circle of the closure, the coefficient of the chord
with both feet on it in the term of degree one of the image of a braid word is a quarter of the
signed number of crossings between the strands of the circle, counted in both orders. -/
theorem onlyOn_closures_component_one_left_braidRep (h : IsAssociator R Φ)
    (h1 : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) {k : ℕ} {comp : Fin n → Fin k}
    {o : Fin k → List (Fin n)} (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup)
    (c : Fin k) (w : List (Fin (n - 1) × Bool)) :
    ChordDiagram.onlyOn R c (fun _ => (1 : R)) (ChordAlgebra.closures R comp o
        (component (ChordAlgebra.degreePart R (Fin n)) 1
          ((braidRep h n (mk n (FreeGroup.mk w))).left).val)) =
      algebraMap ℚ R
        (((∑ a, ∑ b, if comp a = c ∧ comp b = c then crossing w a b else 0 : ℤ) : ℚ) / 4) := by
  have e := onlyOn_closures_pull_component_one_left_braidRep h h1 ho hnd c w 1
  rw [show (fun a : Fin n => some ((1 : Equiv.Perm (Fin n)).symm a)) = some from rfl,
    ChordAlgebra.pull_some] at e
  exact e

end BraidRep

end StrandChord
