import Canon.Lemmas.KhovanovRozansky.Moves.CubeModelLevel
import Canon.Lemmas.Soergel.RouquierModel

/-!
# The cube of quotients of a braid word models its Rouquier complex

The model `Soergel.BimoduleComplex.modelOn w R` of the Rouquier complex of a braid word `w`
applies one of the functors `Fp`, `Fm` for every letter, the first letter last.  For a marking
of the levels `0, …, w.length` between the letters and of the positions by distinct variables,
the cube of the word is built in the same way: the cube of the first letter (a crossing of its
two strands and arcs at the other positions, between the levels `0` and `1`) on top of the cube
of the rest of the word.  Its vertices are the resolutions of the letters, `true` for a wide
edge, and the model of the word is modelled by it, freely over the variables of the marking.

## Main definitions

* `KhovanovRozansky.wordCube n w μ`: the cube of quotients of the word `w` for the marking `μ`.
* `KhovanovRozansky.letterIdeal μ a i wide`: the ideal of a letter in a resolution.

## Main results

* `KhovanovRozansky.wordCube_I`, `KhovanovRozansky.wordCube_deg`,
  `KhovanovRozansky.wordCube_shift`, `KhovanovRozansky.wordCube_coef`: the ideals, the degrees,
  the shifts and the coefficients of the cube of a word in closed form.
* `KhovanovRozansky.exists_isFree_wordCube`: the model of the word is modelled by the cube of the
  word, freely over the variables of the marking.
-/

open MvPolynomial MatrixFactorization Soergel Soergel.BimoduleComplex

namespace KhovanovRozansky

variable {m : ℕ} {ι : Type}

/-- The vertices of the cube of a word with one more letter in front: the resolution of the new
letter, a wide edge being `true`, is read off the vertex of the cube of the crossing, where the
wide edge sits at `true` for the inverse of a generator and at `false` for a generator. -/
def consVertexEquiv (L : ℕ) (e : Bool) : (Fin L → Bool) × Bool ≃ (Fin (L + 1) → Bool) where
  toFun t := Fin.cons (xor t.2 e) t.1
  invFun ε := (Fin.tail ε, xor (ε 0) e)
  left_inv t := by
    obtain ⟨t, b⟩ := t
    simp
  right_inv ε := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp [Fin.tail]

/-- The cube of quotients of a braid word, for a marking `μ` of the levels `0, …, w.length` and
the positions by variables: by recursion on the word, the cube of the first letter (a crossing
of the two strands of the letter and arcs at the other positions, between the levels `0` and
`1`) on top of the cube of the rest of the word. A vertex gives the resolution of every
letter, `true` for a wide edge. -/
noncomputable def wordCube (n : ℕ) :
    ∀ (w : List (Fin (m - 1) × Bool)) (_ : ℕ → Fin m → ι), QuotientCube ι (Fin w.length → Bool)
  | [], _ => (QuotientCube.unit ι).congr (Equiv.ofUnique Unit (Fin 0 → Bool))
  | (i, e) :: w, μ =>
    ((wordCube n w fun a => μ (a + 1)).level n (!e) (lo m i) (hi m i) (μ 1) (μ 0)).congr
      (consVertexEquiv w.length e)

/-- The ideal of a letter of a braid word in a resolution: the ideal of the resolution of the
crossing of the two strands of the letter (wide edge or oriented), in the variables of the
levels `a` above and `a + 1` below the letter, and the ideal of the arcs at the other
positions. -/
noncomputable def letterIdeal (μ : ℕ → Fin m → ι) (a : ℕ) (i : Fin (m - 1)) (wide : Bool) :
    Ideal (MvPolynomial ι ℚ) :=
  QuotientCube.resolutionIdeal wide (μ a (lo m i)) (μ a (hi m i)) (μ (a + 1) (hi m i))
      (μ (a + 1) (lo m i)) ⊔
    Ideal.span ((fun p => (X (μ a p) - X (μ (a + 1) p) : MvPolynomial ι ℚ)) ''
      {p | p ≠ lo m i ∧ p ≠ hi m i})

/-- A supremum over `Fin (L + 1)` splits off its first term. -/
private theorem iSup_fin_succ' {α : Type*} [CompleteLattice α] {L : ℕ} (f : Fin (L + 1) → α) :
    ⨆ j, f j = f 0 ⊔ ⨆ j : Fin L, f j.succ := by
  refine le_antisymm (iSup_le fun j => ?_) (sup_le (le_iSup f 0) (iSup_le fun j => le_iSup f _))
  refine Fin.cases le_sup_left (fun j => ?_) j
  exact le_sup_of_le_right (le_iSup (fun j : Fin L => f j.succ) j)

section Cons

variable (n : ℕ) (i : Fin (m - 1)) (e : Bool) (w : List (Fin (m - 1) × Bool))
  (μ : ℕ → Fin m → ι)

/-- The ideals of the cube of a word with one more letter in front. -/
theorem wordCube_cons_I (ε : Fin (w.length + 1) → Bool) :
    (wordCube n ((i, e) :: w) μ).I ε =
      letterIdeal μ 0 i (ε 0) ⊔ (wordCube n w fun a => μ (a + 1)).I (Fin.tail ε) := by
  change ((wordCube n w fun a => μ (a + 1)).I (Fin.tail ε) ⊔
      QuotientCube.resolutionIdeal (xor (ε 0) e == !e) _ _ _ _) ⊔ _ = _
  have hb : (xor (ε 0) e == !e) = ε 0 := by cases e <;> cases ε 0 <;> rfl
  rw [hb, sup_assoc, sup_comm]
  rfl

/-- The degrees of the cube of a word with one more letter in front. -/
theorem wordCube_cons_deg (ε : Fin (w.length + 1) → Bool) :
    (wordCube n ((i, e) :: w) μ).deg ε =
      (if ε 0 then (if e then -1 else 1) else 0) +
        (wordCube n w fun a => μ (a + 1)).deg (Fin.tail ε) := by
  change (wordCube n w fun a => μ (a + 1)).deg (Fin.tail ε) +
      ((if xor (ε 0) e then (1 : ℤ) else 0) - if (!e) = true then 0 else 1) = _
  rw [add_comm]
  congr 1
  cases e <;> cases ε 0 <;> rfl

/-- The shifts of the cube of a word with one more letter in front. -/
theorem wordCube_cons_shift (ε : Fin (w.length + 1) → Bool) :
    (wordCube n ((i, e) :: w) μ).shift ε =
      (if e then (n : ℤ) - 1 else if ε 0 then -1 - n else 1 - n) +
        (wordCube n w fun a => μ (a + 1)).shift (Fin.tail ε) := by
  change (wordCube n w fun a => μ (a + 1)).shift (Fin.tail ε) +
      (if (!e) = true then (if xor (ε 0) e then (-1 : ℤ) - n else 1 - n) else n - 1) = _
  rw [add_comm]
  congr 1
  cases e <;> cases ε 0 <;> rfl

/-- The coefficients of the cube of a word with one more letter in front. -/
theorem wordCube_cons_coef (ε ε' : Fin (w.length + 1) → Bool) :
    (wordCube n ((i, e) :: w) μ).coef ε ε' =
      (if ε 0 = e ∧ ε' 0 = (!e) ∧ Fin.tail ε = Fin.tail ε' then
        ((((wordCube n w fun a => μ (a + 1)).deg (Fin.tail ε)).negOnePow : ℤˣ) : ℤ) •
          (if e then (1 : MvPolynomial ι ℚ) else X (μ 1 (lo m i)) - X (μ 0 (hi m i)))
      else 0) +
      if ε 0 = ε' 0 then (wordCube n w fun a => μ (a + 1)).coef (Fin.tail ε) (Fin.tail ε')
      else 0 := by
  change (if xor (ε 0) e = xor (ε' 0) e then
        (wordCube n w fun a => μ (a + 1)).coef (Fin.tail ε) (Fin.tail ε') else 0) +
      (if Fin.tail ε = Fin.tail ε' then
        ((((wordCube n w fun a => μ (a + 1)).deg (Fin.tail ε)).negOnePow : ℤˣ) : ℤ) •
          (if xor (ε 0) e = false ∧ xor (ε' 0) e = true then
            (if (!e) = true then X (μ 1 (lo m i)) - X (μ 0 (hi m i)) else (1 : MvPolynomial ι ℚ))
          else 0)
      else 0) = _
  rw [add_comm]
  generalize ε 0 = x
  generalize ε' 0 = y
  by_cases ht : Fin.tail ε = Fin.tail ε'
  · cases e <;> cases x <;> cases y <;> simp [ht]
  · cases e <;> cases x <;> cases y <;> simp [ht]

end Cons

/-- The ideal of a vertex of the cube of a word: the sum of the ideals of the letters. -/
theorem wordCube_I (n : ℕ) (w : List (Fin (m - 1) × Bool)) (μ : ℕ → Fin m → ι)
    (ε : Fin w.length → Bool) :
    (wordCube n w μ).I ε = ⨆ j : Fin w.length, letterIdeal μ j (w.get j).1 (ε j) := by
  induction w generalizing μ with
  | nil =>
    have h : ⨆ j : Fin 0, letterIdeal μ j ((([] : List (Fin (m - 1) × Bool)).get j).1) (ε j)
        = ⊥ := iSup_of_empty _
    exact h.symm
  | cons l w ih =>
    obtain ⟨i, e⟩ := l
    rw [wordCube_cons_I, ih]
    exact (iSup_fin_succ' (L := w.length)
      fun j => letterIdeal μ j (((i, e) :: w).get j).1 (ε j)).symm

/-- The degree of a vertex of the cube of a word: a wide edge counts `-1` at a generator and
`1` at the inverse of a generator. -/
theorem wordCube_deg (n : ℕ) (w : List (Fin (m - 1) × Bool)) (μ : ℕ → Fin m → ι)
    (ε : Fin w.length → Bool) :
    (wordCube n w μ).deg ε =
      ∑ j : Fin w.length, if ε j then (if (w.get j).2 then -1 else 1) else 0 := by
  induction w generalizing μ with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i, e⟩ := l
    rw [wordCube_cons_deg, ih]
    exact (Fin.sum_univ_succ (n := w.length)
      fun j => if ε j then (if (((i, e) :: w).get j).2 then (-1 : ℤ) else 1) else 0).symm

/-- The shift of a vertex of the cube of a word. -/
theorem wordCube_shift (n : ℕ) (w : List (Fin (m - 1) × Bool)) (μ : ℕ → Fin m → ι)
    (ε : Fin w.length → Bool) :
    (wordCube n w μ).shift ε =
      ∑ j : Fin w.length, if (w.get j).2 then (n : ℤ) - 1 else if ε j then -1 - n else 1 - n := by
  induction w generalizing μ with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i, e⟩ := l
    rw [wordCube_cons_shift, ih]
    exact (Fin.sum_univ_succ (n := w.length)
      fun j => if (((i, e) :: w).get j).2 then (n : ℤ) - 1 else if ε j then -1 - n else 1 - n).symm

/-- A vertex is another one changed at the first coordinate. -/
theorem eq_update_zero_iff {L : ℕ} (ε ε' : Fin (L + 1) → Bool) (v : Bool) :
    ε' = Function.update ε 0 v ↔ ε' 0 = v ∧ Fin.tail ε = Fin.tail ε' := by
  constructor
  · rintro rfl
    refine ⟨Function.update_self _ _ _, funext fun j => ?_⟩
    exact (Function.update_of_ne (Fin.succ_ne_zero j) _ _).symm
  · rintro ⟨h0, ht⟩
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [h0, Function.update_self]
    · rw [Function.update_of_ne (Fin.succ_ne_zero j)]
      exact (congrFun ht j).symm

/-- A vertex is another one changed at a coordinate other than the first. -/
theorem eq_update_succ_iff {L : ℕ} (ε ε' : Fin (L + 1) → Bool) (j : Fin L) (v : Bool) :
    ε' = Function.update ε j.succ v ↔
      ε 0 = ε' 0 ∧ Fin.tail ε' = Function.update (Fin.tail ε) j v := by
  constructor
  · rintro rfl
    refine ⟨(Function.update_of_ne (Fin.succ_ne_zero j).symm _ _).symm, funext fun l => ?_⟩
    by_cases hl : l = j
    · subst hl
      rw [Function.update_self]
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hl]
      exact Function.update_of_ne (fun h => hl (Fin.succ_injective _ h)) _ _
  · rintro ⟨h0, ht⟩
    funext l
    refine Fin.cases ?_ (fun l => ?_) l
    · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, h0]
    · have h := congrFun ht l
      by_cases hl : l = j
      · subst hl
        rw [Function.update_self] at h
        rw [Function.update_self]
        exact h
      · rw [Function.update_of_ne hl] at h
        rw [Function.update_of_ne (fun h => hl (Fin.succ_injective _ h))]
        exact h

/-- The coefficients of the cube of a word: from a vertex to the vertex with the letter `j`
changed from its first resolution (the wide edge for a generator, the oriented one for the
inverse of a generator) to the other, the coefficient of the letter (`1` for a generator, the
difference of the variables below on the left and above on the right for an inverse) with the
sign of the degree of the letters after `j`. -/
theorem wordCube_coef (n : ℕ) (w : List (Fin (m - 1) × Bool)) (μ : ℕ → Fin m → ι)
    (ε ε' : Fin w.length → Bool) :
    (wordCube n w μ).coef ε ε' = ∑ j : Fin w.length,
      if ε j = (w.get j).2 ∧ ε' = Function.update ε j (!(w.get j).2) then
        (((∑ l : Fin w.length, if j < l then
            (if ε l then (if (w.get l).2 then (-1 : ℤ) else 1) else 0)
          else 0).negOnePow : ℤˣ) : ℤ) •
          (if (w.get j).2 then (1 : MvPolynomial ι ℚ)
            else X (μ (j + 1) (lo m (w.get j).1)) - X (μ j (hi m (w.get j).1)))
      else 0 := by
  induction w generalizing μ with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i, e⟩ := l
    rw [wordCube_cons_coef, ih]
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := w.length) _).symm
    congr 1
    · -- the first letter
      have hdeg : (wordCube n w fun a => μ (a + 1)).deg (Fin.tail ε) =
          ∑ l : Fin (w.length + 1), if (0 : Fin (w.length + 1)) < l then
            (if ε l then (if (((i, e) :: w).get l).2 then (-1 : ℤ) else 1) else 0) else 0 := by
        rw [wordCube_deg, Fin.sum_univ_succ, if_neg (lt_irrefl _), zero_add]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [if_pos (Fin.succ_pos l)]
        rfl
      rw [hdeg]
      refine if_congr ?_ rfl rfl
      rw [eq_update_zero_iff]
      rfl
    · -- the other letters
      by_cases h0 : ε 0 = ε' 0
      · rw [if_pos h0]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hs : (∑ l : Fin w.length, if j < l then
            (if Fin.tail ε l then (if (w.get l).2 then (-1 : ℤ) else 1) else 0) else 0) =
            ∑ l : Fin (w.length + 1), if j.succ < l then
              (if ε l then (if (((i, e) :: w).get l).2 then (-1 : ℤ) else 1) else 0) else 0 := by
          rw [Fin.sum_univ_succ, if_neg (Fin.not_lt_zero _), zero_add]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [Fin.succ_lt_succ_iff]
          rfl
        rw [hs]
        refine if_congr ?_ rfl rfl
        rw [eq_update_succ_iff]
        exact ⟨fun h => ⟨h.1, h0, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
      · rw [if_neg h0]
        refine (Finset.sum_eq_zero fun j _ => if_neg ?_).symm
        rw [eq_update_succ_iff]
        exact fun h => h0 h.2.1

/-- The model of a braid word by its cube of quotients: the functors of the letters applied to
the polynomial ring are modelled by the cube of the word, for any marking of the levels and
positions by distinct variables; the left multiplications are the multiplications by the
variables of the level `0`, the right ones those of the last level, and the model is free over
the variables of the marking. -/
theorem exists_isFree_wordCube (n : ℕ) (w : List (Fin (m - 1) × Bool)) (μ : ℕ → Fin m → ι)
    (hμ : ∀ a b s t, a ≤ w.length → b ≤ w.length → μ a s = μ b t → a = b ∧ s = t) :
    ∃ M : CubeModel (modelOn w (regular ℚ m)) (wordCube n w μ) (μ 0) (μ w.length)
        (w.map fun l => if l.2 then (n : ℤ) else -n).sum
        (w.map fun l => if l.2 then (-1 : ℤ) else 1).sum,
      M.IsFree {x | ∃ a ≤ w.length, ∃ s, μ a s = x} := by
  induction w generalizing μ with
  | nil =>
    have h0 : ∃ M : CubeModel (regular ℚ m) (QuotientCube.unit ι) (μ 0) (μ 0) 0 0,
        M.IsFree (Set.range (μ 0)) :=
      ⟨CubeModel.regular _,
        CubeModel.isFree_regular _ fun s t h => (hμ 0 0 s t le_rfl le_rfl h).2⟩
    have h1 := CubeModel.exists_isFree_congr h0 (Equiv.ofUnique Unit (Fin 0 → Bool))
    have hlive : Set.range (μ 0) =
        {x | ∃ a ≤ ([] : List (Fin (m - 1) × Bool)).length, ∃ s, μ a s = x} := by
      ext x
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨0, le_rfl, s, rfl⟩
      · rintro ⟨a, ha, s, rfl⟩
        obtain rfl : a = 0 := Nat.le_zero.1 ha
        exact ⟨s, rfl⟩
    rw [hlive] at h1
    exact h1
  | cons l w ih =>
    obtain ⟨i, e⟩ := l
    have hμ' : ∀ a b s t, a ≤ w.length → b ≤ w.length → μ (a + 1) s = μ (b + 1) t →
        a = b ∧ s = t := fun a b s t ha hb h => by
      obtain ⟨h1, h2⟩ := hμ (a + 1) (b + 1) s t (Nat.succ_le_succ ha) (Nat.succ_le_succ hb) h
      exact ⟨Nat.succ_injective h1, h2⟩
    have hnew : ∀ p, μ 0 p ∉ {x | ∃ a ≤ w.length, ∃ s, μ (a + 1) s = x} := by
      rintro p ⟨a, ha, s, h⟩
      exact Nat.succ_ne_zero a (hμ (a + 1) 0 s p (Nat.succ_le_succ ha) (Nat.zero_le _) h).1
    have hinj : Function.Injective (μ 0) := fun s t h =>
      (hμ 0 0 s t (Nat.zero_le _) (Nat.zero_le _) h).2
    have C := CubeModel.exists_isFree_congr
      (CubeModel.exists_isFree_level (ih (fun a => μ (a + 1)) hμ') n (!e) (lo m i) (hi m i)
        (lo_ne_hi m i) (μ 0) hnew hinj) (consVertexEquiv w.length e)
    rw [← modelOn_cons] at C
    have ha : (w.map fun l => if l.2 then (n : ℤ) else -n).sum +
        (if (!e) = true then -(n : ℤ) else n) =
        (((i, e) :: w).map fun l => if l.2 then (n : ℤ) else -n).sum := by
      rw [List.map_cons, List.sum_cons, add_comm]
      cases e <;> rfl
    have hb : (w.map fun l => if l.2 then (-1 : ℤ) else 1).sum +
        (if (!e) = true then 1 else -1) =
        (((i, e) :: w).map fun l => if l.2 then (-1 : ℤ) else 1).sum := by
      rw [List.map_cons, List.sum_cons, add_comm]
      cases e <;> rfl
    have hlive : {x | ∃ a ≤ w.length, ∃ s, μ (a + 1) s = x} ∪ Set.range (μ 0) =
        {x | ∃ a ≤ ((i, e) :: w).length, ∃ s, μ a s = x} := by
      ext x
      constructor
      · rintro (⟨a, ha, s, rfl⟩ | ⟨s, rfl⟩)
        · exact ⟨a + 1, Nat.succ_le_succ ha, s, rfl⟩
        · exact ⟨0, Nat.zero_le _, s, rfl⟩
      · rintro ⟨a, ha, s, rfl⟩
        cases a with
        | zero => exact Or.inr ⟨s, rfl⟩
        | succ a => exact Or.inl ⟨a, Nat.le_of_succ_le_succ ha, s, rfl⟩
    rw [ha, hb, hlive] at C
    exact C

end KhovanovRozansky
