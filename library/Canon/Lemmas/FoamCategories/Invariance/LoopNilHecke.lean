/-
The homotopy of a string of divided powers with one cup in each differential.
-/
import Canon.Lemmas.KLR.NilHeckeCut

/-!
# Loops of a string of divided powers

Consider, for each `q`, a block of `l + q` strands on the left and a block of `r + q` strands on
the right, each with the relations of the nilHecke ring up to the idempotent of their word
(`FoamCat.StringData`, `FoamCat.IsStringData`). A cup adds one strand to each block at the place
where the two blocks meet and a cap removes them. Between the idempotents of the divided powers
the cup is the differential `FoamCat.StringData.rise`; the cap between the longest words and the
staircases is `FoamCat.StringData.fall`.

If a cup, the crossings of its two legs with their neighbours and a cap compose to the cap
followed by the cup minus a sum of dots and bubbles of the degree of the EF relation, then
`rise ; fall = fall ; rise - (-1) ^ (l + q) κ` on the divided powers
(`FoamCat.IsStringData.rise_mul_fall_succ`), where `κ` is the value of the bubble of degree zero:
in the nilHecke rings of the blocks only the top number of dots survives. At the first term the
loop is a curl (`FoamCat.IsStringData.rise_mul_fall_zero`).

## Main results

* `FoamCat.IsStringData.rise_mul_fall_succ`, `FoamCat.IsStringData.rise_mul_fall_zero`,
  `FoamCat.IsStringData.rise_mul_fall_zero_left`,
  `FoamCat.IsStringData.rise_mul_fall_of_eq`.
-/

open KLRAlgebra

namespace FoamCat

section Words

variable {A : Type*} [Ring A] {g : A} {T T' X X' : ℕ → A}

/-- An element moving each crossing moves the word that drags a strand to the front. -/
theorem semiconjBy_nilCyc {j : ℕ} (h : ∀ a, a < j → SemiconjBy g (T a) (T' a)) :
    SemiconjBy g (nilCyc T j) (nilCyc T' j) := by
  induction j with
  | zero => exact SemiconjBy.one_right g
  | succ j ih =>
    rw [nilCyc_succ, nilCyc_succ]
    exact (h j (by omega)).mul_right (ih fun a ha => h a (by omega))

/-- An element moving each crossing moves the word that drags the first strand away. -/
theorem semiconjBy_nilCycUp {j : ℕ} (h : ∀ a, a < j → SemiconjBy g (T a) (T' a)) :
    SemiconjBy g (nilCycUp T j) (nilCycUp T' j) := by
  induction j with
  | zero => exact SemiconjBy.one_right g
  | succ j ih => exact (ih fun a ha => h a (by omega)).mul_right (h j (by omega))

/-- An element moving each crossing moves the longest word. -/
theorem semiconjBy_nilLong {m : ℕ} (h : ∀ a, a + 1 < m → SemiconjBy g (T a) (T' a)) :
    SemiconjBy g (nilLong T m) (nilLong T' m) := by
  induction m with
  | zero => exact SemiconjBy.one_right g
  | succ m ih =>
    rw [nilLong_succ, nilLong_succ]
    exact (ih fun a ha => h a (by omega)).mul_right
      (semiconjBy_nilCyc fun a ha => h a (by omega))

/-- An element moving each dot moves the staircase. -/
theorem semiconjBy_nilStair {m : ℕ} (h : ∀ a, a + 1 < m → SemiconjBy g (X a) (X' a)) :
    SemiconjBy g (nilStair X m) (nilStair X' m) := by
  have hd : ∀ j, j + 1 ≤ m → SemiconjBy g (nilDots X j) (nilDots X' j) := by
    intro j hj
    induction j with
    | zero => exact SemiconjBy.one_right g
    | succ j ih => exact (ih (by omega)).mul_right (h j (by omega))
  induction m with
  | zero => exact SemiconjBy.one_right g
  | succ m ih =>
    rw [nilStair_succ, nilStair_succ]
    exact (hd m le_rfl).mul_right
      (ih (fun a ha => h a (by omega)) fun j hj => hd j (by omega))

variable {e : A} {n : ℕ}

/-- Up to `e`, the longest word is the longest word of the strands after the first, followed by
the word that drags the first strand to the last place. -/
theorem nilLong_succ_eq_shift_mul (h : IsNilHeckeAt e X T n) {m : ℕ} (hm : m + 1 ≤ n) :
    e * nilLong T (m + 1) = e * (nilLong (fun a => T (1 + a)) m * nilCycUp T m) := by
  have h' := h.isNilHecke
  refine (h.isCut_nilLong (by omega)).eq
    ((IsCut.nilLong fun a ha => h.isCut_cross (a := 1 + a) (by omega)).mul
      (h.isCut_nilCycUp (by omega))) ?_
  rw [h'.nilLong_succ_eq_nilCycUp_mul hm]
  exact semiconjBy_nilLong fun a ha => by
    rw [SemiconjBy, h'.nilCycUp_mul_cross ha (by omega), add_comm a 1]

/-- Up to `e`, the longest word is the word that drags a strand to the front followed by the
longest word of the strands after the first. -/
theorem nilLong_succ_eq_nilCyc_mul_shift (h : IsNilHeckeAt e X T n) {m : ℕ} (hm : m + 1 ≤ n) :
    e * nilLong T (m + 1) = e * (nilCyc T m * nilLong (fun a => T (1 + a)) m) := by
  have h' := h.isNilHecke
  refine (h.isCut_nilLong (by omega)).eq
    ((h.isCut_nilCyc (by omega)).mul
      (IsCut.nilLong fun a ha => h.isCut_cross (a := 1 + a) (by omega))) ?_
  rw [nilLong_succ]
  symm
  exact semiconjBy_nilLong fun a ha => by
    rw [SemiconjBy, add_comm 1 a, h'.nilCyc_mul_cross ha (by omega)]

/-- Up to `e`, the longest word is the word that drags the first strand away followed by the
longest word of the strands before the last. -/
theorem nilLong_succ_eq_cycUp_mul (h : IsNilHeckeAt e X T n) {m : ℕ} (hm : m + 1 ≤ n) :
    e * nilLong T (m + 1) = e * (nilCycUp T m * nilLong T m) :=
  (h.isCut_nilLong (by omega)).eq ((h.isCut_nilCycUp (by omega)).mul (h.isCut_nilLong (by omega)))
    (h.isNilHecke.nilLong_succ_eq_nilCycUp_mul hm)

end Words

/-- The operators of a string: for each `q` the projection onto its word, the dots and crossings
of its two blocks, the cup into the next word and the cap back. -/
structure StringData (A : Type*) where
  /-- The projection onto the word. -/
  P : ℕ → A
  /-- The dots of the left block. -/
  X : ℕ → ℕ → A
  /-- The crossings of the left block. -/
  T : ℕ → ℕ → A
  /-- The dots of the right block. -/
  Y : ℕ → ℕ → A
  /-- The crossings of the right block. -/
  U : ℕ → ℕ → A
  /-- The cup between the two blocks. -/
  cup : ℕ → A
  /-- The cap between the two blocks. -/
  cap : ℕ → A

variable {A : Type*} [Ring A]

namespace StringData

variable (S : StringData A) (l r q : ℕ)

/-- The longest words of the two blocks. -/
def long : A := S.P q * (nilLong (S.T q) (l + q) * nilLong (S.U q) (r + q))

/-- The staircases of the two blocks. -/
def stair : A := nilStair (S.X q) (l + q) * nilStair (S.Y q) (r + q)

/-- The idempotent of the divided powers. -/
def idem : A := S.long l r q * S.stair l r q

/-- The differential: a cup between the idempotents. -/
def rise : A := S.idem l r q * S.cup q * S.idem l r (q + 1)

/-- The map back: the longest words, a cap and the staircases. -/
def fall : A := S.long l r (q + 1) * S.cap q * S.stair l r q

end StringData

/-- The relations of a string whose left block at `q` has `l + q` strands and whose right block
has `r + q` strands: nilHecke relations in each block, blocks commuting with each other, and the
interchange of cups and caps with the strands that they do not touch. -/
structure IsStringData (S : StringData A) (l r : ℕ) : Prop where
  left : ∀ q, IsNilHeckeAt (S.P q) (S.X q) (S.T q) (l + q)
  right : ∀ q, IsNilHeckeAt (S.P q) (S.Y q) (S.U q) (r + q)
  dot_dot : ∀ q a b, a < l + q → b < r + q → Commute (S.X q a) (S.Y q b)
  dot_cross : ∀ q a b, a < l + q → b + 1 < r + q → Commute (S.X q a) (S.U q b)
  cross_dot : ∀ q a b, a + 1 < l + q → b < r + q → Commute (S.T q a) (S.Y q b)
  cross_cross : ∀ q a b, a + 1 < l + q → b + 1 < r + q → Commute (S.T q a) (S.U q b)
  proj_cup : ∀ q, S.P q * S.cup q = S.cup q
  cup_proj : ∀ q, S.cup q * S.P (q + 1) = S.cup q
  cap_proj : ∀ q, S.cap q * S.P q = S.cap q
  cup_left : ∀ q a, a + 1 < l + q → SemiconjBy (S.cup q) (S.T (q + 1) a) (S.T q a)
  cup_right : ∀ q a, a + 1 < r + q → SemiconjBy (S.cup q) (S.U (q + 1) (1 + a)) (S.U q a)
  cap_left : ∀ q a, a + 1 < l + q → SemiconjBy (S.cap q) (S.T q a) (S.T (q + 1) a)
  cap_right : ∀ q a, a + 1 < r + q → SemiconjBy (S.cap q) (S.U q a) (S.U (q + 1) (1 + a))

namespace IsStringData

variable {S : StringData A} {l r : ℕ} (h : IsStringData S l r)

include h

/-- The longest word of the left block commutes with the staircase of the right block. -/
theorem commute_long_stair (q : ℕ) :
    Commute (nilLong (S.U q) (r + q)) (nilStair (S.X q) (l + q)) :=
  (semiconjBy_nilLong (g := nilStair (S.X q) (l + q)) fun b hb =>
    (semiconjBy_nilStair fun a ha => (h.dot_cross q a b (by omega) hb).symm).symm).symm

/-- The longest words and the staircases give the idempotent: the longest words absorb it. -/
theorem long_stair_long (q : ℕ) : S.long l r q * S.stair l r q * S.long l r q = S.long l r q := by
  have c1 : Commute (S.P q) (nilLong (S.T q) (l + q)) := (h.left q).nilLong_comm le_rfl
  have c2 : Commute (S.P q) (nilLong (S.U q) (r + q)) := (h.right q).nilLong_comm le_rfl
  have c3 : Commute (S.P q) (nilStair (S.X q) (l + q)) := ((h.left q).isCut_nilStair le_rfl).comm
  have c4 : Commute (S.P q) (nilStair (S.Y q) (r + q)) := ((h.right q).isCut_nilStair le_rfl).comm
  have c5 := h.commute_long_stair q
  have c6 : Commute (nilLong (S.T q) (l + q)) (nilStair (S.Y q) (r + q)) :=
    semiconjBy_nilStair fun b hb =>
      (semiconjBy_nilLong fun a ha => (h.cross_dot q a b ha (by omega)).symm).symm
  have c7 : Commute (nilLong (S.T q) (l + q)) (nilLong (S.U q) (r + q)) :=
    semiconjBy_nilLong fun b hb =>
      (semiconjBy_nilLong fun a ha => (h.cross_cross q a b ha hb).symm).symm
  have e1 : S.long l r q * S.stair l r q * S.long l r q =
      S.P q * (nilLong (S.T q) (l + q) * nilStair (S.X q) (l + q) * nilLong (S.T q) (l + q)) *
        (S.P q *
          (nilLong (S.U q) (r + q) * nilStair (S.Y q) (r + q) * nilLong (S.U q) (r + q))) := by
    simp only [StringData.long, StringData.stair, mul_assoc]
    simp only [c5.left_comm, c6.symm.left_comm, c7.symm.left_comm, c4.symm.left_comm,
      c3.symm.left_comm, c2.symm.left_comm, c1.symm.left_comm]
  rw [e1, (h.left q).long_mul_stair_mul_long le_rfl, (h.right q).long_mul_stair_mul_long le_rfl,
    StringData.long, mul_assoc, c1.symm.left_comm, ← mul_assoc (S.P q) (S.P q), (h.left q).idem]

/-- The idempotent of the divided powers fixes the longest words on its right. -/
theorem idem_mul_long (q : ℕ) : S.idem l r q * S.long l r q = S.long l r q :=
  h.long_stair_long q

/-- A cup followed by the longest words of the larger blocks is the longest words of the smaller
blocks, the cup, and the words that drag the two new strands out. -/
theorem cup_mul_long (q : ℕ) :
    S.cup q * S.long l r (q + 1) =
      S.long l r q * S.cup q * (nilCyc (S.T (q + 1)) (l + q) * nilCycUp (S.U (q + 1)) (r + q)) := by
  have hL := semiconjBy_nilLong (m := l + q) fun a ha => h.cup_left q a ha
  have hR := semiconjBy_nilLong (T := fun a => S.U (q + 1) (1 + a)) (m := r + q) fun a ha =>
    h.cup_right q a ha
  have hC : Commute (nilLong (fun a => S.U (q + 1) (1 + a)) (r + q))
      (nilCyc (S.T (q + 1)) (l + q)) :=
    semiconjBy_nilCyc fun a ha =>
      (semiconjBy_nilLong fun b hb => h.cross_cross (q + 1) a (1 + b) (by omega) (by omega)).symm
  have hc : Commute (S.P (q + 1)) (nilLong (S.T (q + 1)) (l + q + 1)) :=
    (h.left (q + 1)).nilLong_comm le_rfl
  calc S.cup q * S.long l r (q + 1)
      = S.cup q * (nilLong (S.T (q + 1)) (l + q + 1) *
          (S.P (q + 1) * nilLong (S.U (q + 1)) (r + (q + 1)))) := by
        rw [hc.symm.left_comm, StringData.long, add_assoc]
    _ = S.cup q * (S.P (q + 1) * (nilLong (S.T (q + 1)) (l + q + 1) *
          (nilLong (fun a => S.U (q + 1) (1 + a)) (r + q) * nilCycUp (S.U (q + 1)) (r + q)))) := by
        rw [← add_assoc r q 1, nilLong_succ_eq_shift_mul (h.right (q + 1)) (m := r + q) le_rfl,
          hc.symm.left_comm]
    _ = S.cup q * nilLong (S.T (q + 1)) (l + q) * nilLong (fun a => S.U (q + 1) (1 + a)) (r + q) *
          (nilCyc (S.T (q + 1)) (l + q) * nilCycUp (S.U (q + 1)) (r + q)) := by
        rw [← mul_assoc (S.cup q), h.cup_proj, nilLong_succ]
        simp only [mul_assoc, hC.left_comm]
    _ = _ := by
        rw [hL.eq, mul_assoc (nilLong _ _) (S.cup q), hR.eq, StringData.long]
        conv_lhs => rw [← h.proj_cup q]
        have c1 : Commute (S.P q) (nilLong (S.T q) (l + q)) := (h.left q).nilLong_comm le_rfl
        have c2 : Commute (S.P q) (nilLong (S.U q) (r + q)) := (h.right q).nilLong_comm le_rfl
        simp only [mul_assoc, c2.symm.left_comm, c1.symm.left_comm]

/-- The longest words of the larger blocks followed by the cap absorb the idempotent of the
smaller blocks. -/
theorem long_cap_stair_long (q : ℕ) :
    S.long l r (q + 1) * S.cap q * S.stair l r q * S.long l r q = S.long l r (q + 1) * S.cap q := by
  have hL := semiconjBy_nilLong (m := l + q) fun a ha => h.cap_left q a ha
  have hR := semiconjBy_nilLong (T' := fun a => S.U (q + 1) (1 + a)) (m := r + q) fun a ha =>
    h.cap_right q a ha
  have hC : Commute (nilLong (S.T (q + 1)) (l + q)) (nilCyc (S.U (q + 1)) (r + q)) :=
    semiconjBy_nilCyc fun b hb =>
      (semiconjBy_nilLong fun a ha => (h.cross_cross (q + 1) a b (by omega) (by omega)).symm).symm
  have hc : Commute (S.P (q + 1)) (nilLong (S.U (q + 1)) (r + (q + 1))) :=
    (h.right (q + 1)).nilLong_comm le_rfl
  have hc' : Commute (S.P (q + 1)) (nilCycUp (S.T (q + 1)) (l + q)) :=
    ((h.left (q + 1)).isCut_nilCycUp (by omega)).comm
  have key : S.long l r (q + 1) * S.cap q =
      S.P (q + 1) * (nilCycUp (S.T (q + 1)) (l + q) * nilCyc (S.U (q + 1)) (r + q)) * S.cap q *
        S.long l r q := by
    calc S.long l r (q + 1) * S.cap q
        = S.P (q + 1) * (nilCycUp (S.T (q + 1)) (l + q) * nilLong (S.T (q + 1)) (l + q)) *
            nilLong (S.U (q + 1)) (r + (q + 1)) * S.cap q := by
          rw [← nilLong_succ_eq_cycUp_mul (h.left (q + 1)) (m := l + q) le_rfl, StringData.long,
            add_assoc]
          simp only [mul_assoc]
      _ = nilCycUp (S.T (q + 1)) (l + q) * nilLong (S.T (q + 1)) (l + q) *
            (S.P (q + 1) * nilLong (S.U (q + 1)) (r + (q + 1))) * S.cap q := by
          have hm : Commute (S.P (q + 1)) (nilLong (S.T (q + 1)) (l + q)) :=
            (h.left (q + 1)).nilLong_comm (by omega)
          simp only [mul_assoc, hm.left_comm, hc'.left_comm]
      _ = S.P (q + 1) * (nilCycUp (S.T (q + 1)) (l + q) * nilCyc (S.U (q + 1)) (r + q)) *
            (nilLong (S.T (q + 1)) (l + q) * (nilLong (fun a => S.U (q + 1) (1 + a)) (r + q) *
              S.cap q)) := by
          rw [← add_assoc r q 1,
            nilLong_succ_eq_nilCyc_mul_shift (h.right (q + 1)) (m := r + q) le_rfl]
          have hm : Commute (S.P (q + 1)) (nilLong (S.T (q + 1)) (l + q)) :=
            (h.left (q + 1)).nilLong_comm (by omega)
          simp only [mul_assoc, hm.symm.left_comm, hc'.symm.left_comm, hC.left_comm]
      _ = _ := by
          rw [← hR.eq, ← mul_assoc (nilLong (S.T (q + 1)) (l + q)), ← hL.eq]
          conv_lhs => rw [← h.cap_proj q]
          rw [StringData.long]
          have c1 : Commute (S.P q) (nilLong (S.T q) (l + q)) := (h.left q).nilLong_comm le_rfl
          simp only [mul_assoc]
  rw [key]
  simp only [mul_assoc]
  rw [← mul_assoc (S.long l r q), h.long_stair_long]

/-- The map back absorbs the idempotent of the smaller blocks. -/
theorem fall_mul_idem (q : ℕ) : S.fall l r q * S.idem l r q = S.fall l r q := by
  rw [StringData.fall, StringData.idem, ← mul_assoc, h.long_cap_stair_long]

/-- The map back absorbs the idempotent of the larger blocks. -/
theorem idem_mul_fall (q : ℕ) : S.idem l r (q + 1) * S.fall l r q = S.fall l r q := by
  rw [StringData.fall, ← mul_assoc, ← mul_assoc, h.idem_mul_long]

/-- The differential followed by the map back: a cup, the longest words of the larger blocks, the
cap and the staircases. -/
theorem rise_mul_fall (q : ℕ) :
    S.rise l r q * S.fall l r q = S.cup q * S.long l r (q + 1) * (S.cap q * S.stair l r q) := by
  rw [StringData.rise, mul_assoc, h.idem_mul_fall, StringData.fall]
  simp only [← mul_assoc]
  congr 2
  rw [mul_assoc _ (S.cup q), h.cup_mul_long]
  simp only [← mul_assoc]
  rw [h.idem_mul_long]

/-- The map back followed by the differential. -/
theorem fall_mul_rise (q : ℕ) :
    S.fall l r q * S.rise l r q = S.long l r (q + 1) * S.cap q * S.cup q *
      (nilCyc (S.T (q + 1)) (l + q) * nilCycUp (S.U (q + 1)) (r + q)) * S.stair l r (q + 1) := by
  rw [StringData.rise, ← mul_assoc, ← mul_assoc, h.fall_mul_idem, StringData.idem,
    StringData.fall, ← mul_assoc, mul_assoc (_ * _) (S.cup q), h.cup_mul_long]
  simp only [← mul_assoc]
  rw [h.long_cap_stair_long]

variable {k : Type*} [CommRing k] [Algebra k A]

/-- **The loop**: if a cup, the crossings of its legs with their neighbours and a cap compose to
the cap followed by the cup minus dots and bubbles of the degree of the EF relation, then the
differential followed by the map back is the map back followed by the differential minus
`(-1) ^ (l + q)` times the value of the bubble of degree zero on the divided powers. -/
theorem rise_mul_fall_succ (q : ℕ) (B : ℕ → A) (κ : k)
    (hloop : S.cup (q + 1) * (S.T (q + 2) (l + q) * S.U (q + 2) 0) * S.cap (q + 1) =
      S.cap q * S.cup q - ∑ f₁ ∈ Finset.range (l + r + 2 * q + 1),
        ∑ f₂ ∈ Finset.range (l + r + 2 * q + 1 - f₁),
          S.Y (q + 1) 0 ^ f₁ * B f₂ * S.X (q + 1) (l + q) ^ (l + r + 2 * q - f₁ - f₂) *
            S.P (q + 1))
    (hBX : ∀ f, Commute (B f) (S.X (q + 1) (l + q)))
    (hBT : ∀ f a, a < l + q → Commute (B f) (S.T (q + 1) a))
    (hBU : ∀ f a, a < r + q → Commute (B f) (S.U (q + 1) a))
    (hB0 : B 0 * S.P (q + 1) = κ • S.P (q + 1)) :
    S.rise l r (q + 1) * S.fall l r (q + 1) =
      S.fall l r q * S.rise l r q - (((-1 : ℤ) ^ (l + q)) • κ • S.idem l r (q + 1)) := by
  set CF := nilCyc (S.T (q + 1)) (l + q) with hCF
  set CE := nilCycUp (S.U (q + 1)) (r + q) with hCE
  -- the loop between the longest words
  have h1 : S.rise l r (q + 1) * S.fall l r (q + 1) =
      S.long l r (q + 1) * (S.cup (q + 1) * (S.T (q + 2) (l + q) * S.U (q + 2) 0) * S.cap (q + 1)) *
        (CF * CE) * S.stair l r (q + 1) := by
    have hT : SemiconjBy (S.cap (q + 1)) CF (nilCyc (S.T (q + 2)) (l + q)) :=
      semiconjBy_nilCyc fun a ha => h.cap_left (q + 1) a (by omega)
    have hU : SemiconjBy (S.cap (q + 1)) CE (nilCycUp (fun a => S.U (q + 2) (1 + a)) (r + q)) :=
      semiconjBy_nilCycUp fun a ha => h.cap_right (q + 1) a (by omega)
    have hc : Commute (nilCyc (S.T (q + 2)) (l + q)) (S.U (q + 2) 0) :=
      (semiconjBy_nilCyc fun a ha =>
        (h.cross_cross (q + 2) a 0 (by omega) (by omega)).symm).symm
    rw [h.rise_mul_fall, h.cup_mul_long, show l + (q + 1) = l + q + 1 by omega,
      show r + (q + 1) = r + q + 1 by omega,
      nilCyc_succ, nilCycUp_succ']
    simp only [mul_assoc, hc.left_comm]
    rw [← mul_assoc _ (S.cap (q + 1)), ← hU.eq, mul_assoc (S.cap (q + 1)),
      ← mul_assoc (nilCyc _ _) (S.cap (q + 1)), ← hT.eq]
    simp only [mul_assoc]
  -- the words of one block between a power of a dot and a longest word
  have kL : ∀ a, a ≤ l + q →
      S.P (q + 1) * (nilLong (S.T (q + 1)) (l + (q + 1)) * S.X (q + 1) (l + q) ^ a * CF) =
      if a = l + q then
        ((-1 : ℤ) ^ (l + q)) • (S.P (q + 1) * nilLong (S.T (q + 1)) (l + (q + 1)))
      else 0 := fun a ha =>
    (h.left (q + 1)).mul_dot_pow_mul_nilCyc (by omega) ((h.left (q + 1)).nilLong_comm le_rfl)
      (fun _ hc => (h.left (q + 1)).nilLong_mul_cross (by omega) le_rfl) ha
  have kR : ∀ a, a ≤ r + q →
      S.P (q + 1) * (nilLong (S.U (q + 1)) (r + (q + 1)) * S.Y (q + 1) 0 ^ a * CE) =
      if a = r + q then S.P (q + 1) * nilLong (S.U (q + 1)) (r + (q + 1)) else 0 := fun a ha =>
    (h.right (q + 1)).mul_dot_pow_mul_nilCycUp (by omega) ((h.right (q + 1)).nilLong_comm le_rfl)
      (fun _ hc => (h.right (q + 1)).nilLong_mul_cross (by omega) le_rfl) ha
  have hPL : Commute (S.P (q + 1)) (nilLong (S.T (q + 1)) (l + (q + 1))) :=
    (h.left (q + 1)).nilLong_comm le_rfl
  have hPR : Commute (S.P (q + 1)) (nilLong (S.U (q + 1)) (r + (q + 1))) :=
    (h.right (q + 1)).nilLong_comm le_rfl
  have hPX : ∀ a, Commute (S.P (q + 1)) (S.X (q + 1) (l + q) ^ a) := fun a =>
    (show Commute _ _ from (h.left (q + 1)).dot_idem _ (by omega)).pow_right a
  have hPF : Commute (S.P (q + 1)) CF := ((h.left (q + 1)).isCut_nilCyc (by omega)).comm
  have hLX : ∀ a, Commute (nilLong (S.U (q + 1)) (r + (q + 1))) (S.X (q + 1) (l + q) ^ a) :=
    fun a =>
    ((show Commute (S.X (q + 1) (l + q)) (nilLong (S.U (q + 1)) (r + (q + 1))) from
      semiconjBy_nilLong fun b hb => h.dot_cross (q + 1) _ b (by omega) hb).pow_left a).symm
  have hFY : ∀ a, Commute CF (S.Y (q + 1) 0 ^ a) := fun a =>
    (show Commute (S.Y (q + 1) 0) CF from semiconjBy_nilCyc fun b hb =>
      (h.cross_dot (q + 1) b 0 (by omega) (by omega)).symm).symm.pow_right a
  have hXY : ∀ a b, Commute (S.X (q + 1) (l + q) ^ a) (S.Y (q + 1) 0 ^ b) := fun a b =>
    (h.dot_dot (q + 1) _ 0 (by omega) (by omega)).pow_pow a b
  have hLF : Commute (nilLong (S.U (q + 1)) (r + (q + 1))) CF :=
    semiconjBy_nilCyc fun a ha =>
      (show Commute (S.T (q + 1) a) (nilLong (S.U (q + 1)) (r + (q + 1))) from
        semiconjBy_nilLong fun b hb => h.cross_cross (q + 1) a b (by omega) hb).symm
  have hBF : ∀ f, Commute (B f) CF := fun f => semiconjBy_nilCyc fun a ha => hBT f a ha
  have hBE : ∀ f, Commute (B f) CE := fun f => semiconjBy_nilCycUp fun a ha => hBU f a ha
  have hPE : Commute (S.P (q + 1)) CE := ((h.right (q + 1)).isCut_nilCycUp (by omega)).comm
  have term : ∀ f₁ ∈ Finset.range (l + r + 2 * q + 1),
      ∀ f₂ ∈ Finset.range (l + r + 2 * q + 1 - f₁),
      S.long l r (q + 1) *
          (S.Y (q + 1) 0 ^ f₁ * B f₂ * S.X (q + 1) (l + q) ^ (l + r + 2 * q - f₁ - f₂) *
            S.P (q + 1)) * (CF * CE) * S.stair l r (q + 1) =
        if f₁ = r + q ∧ f₂ = 0 then
          ((-1 : ℤ) ^ (l + q)) • κ • S.idem l r (q + 1) else 0 := by
    intro f₁ h₁ f₂ h₂
    have h₁' := Finset.mem_range.1 h₁
    have h₂' := Finset.mem_range.1 h₂
    generalize hf₃ : l + r + 2 * q - f₁ - f₂ = f₃
    have e : S.long l r (q + 1) * (S.Y (q + 1) 0 ^ f₁ * B f₂ * S.X (q + 1) (l + q) ^ f₃ *
        S.P (q + 1)) * (CF * CE) * S.stair l r (q + 1) =
        S.P (q + 1) * (nilLong (S.T (q + 1)) (l + (q + 1)) * S.X (q + 1) (l + q) ^ f₃ * CF) *
          (nilLong (S.U (q + 1)) (r + (q + 1)) * S.Y (q + 1) 0 ^ f₁ * CE) *
            (B f₂ * S.P (q + 1) * S.stair l r (q + 1)) := by
      rw [StringData.long, mul_assoc (S.Y (q + 1) 0 ^ f₁), ((hBX f₂).pow_right f₃).eq]
      simp only [mul_assoc, hPF.left_comm, hPE.left_comm, (hBF f₂).left_comm,
        (hBE f₂).left_comm]
      simp only [(hXY f₃ f₁).symm.left_comm, (hFY f₁).symm.left_comm, (hLX f₃).left_comm,
        hLF.left_comm]
    have e' : ∀ y, S.P (q + 1) *
        (nilLong (S.T (q + 1)) (l + (q + 1)) * S.X (q + 1) (l + q) ^ f₃ * CF) * y =
        nilLong (S.T (q + 1)) (l + (q + 1)) * S.X (q + 1) (l + q) ^ f₃ * CF *
          (S.P (q + 1) * y) := fun y => by
      rw [((hPL.mul_right (hPX f₃)).mul_right hPF).eq, mul_assoc]
    rw [e]
    by_cases hb : f₁ = r + q ∧ f₂ = 0
    · obtain ⟨hq, rfl⟩ := hb
      subst f₁
      rw [if_pos ⟨rfl, rfl⟩, kL f₃ (by omega), if_pos (by omega), smul_mul_assoc,
        smul_mul_assoc,
        hPL.eq, mul_assoc (nilLong _ _) (S.P (q + 1)), kR (r + q) le_rfl, if_pos rfl, hB0,
        smul_mul_assoc,
        mul_smul_comm, StringData.idem, StringData.long]
      simp only [mul_assoc, hPR.symm.left_comm, hPL.symm.left_comm]
      rw [← mul_assoc (S.P (q + 1)) (S.P (q + 1)), (h.left (q + 1)).idem]
    · rw [if_neg hb]
      rcases Nat.lt_or_ge f₁ (r + q) with hq | hq
      · rw [e', kR f₁ hq.le, if_neg (by omega), mul_zero, zero_mul]
      · rw [kL f₃ (by omega), if_neg (by omega), zero_mul, zero_mul]
  rw [h1, hloop, mul_sub, sub_mul, sub_mul, h.fall_mul_rise]
  congr 1
  · simp only [mul_assoc, hCF, hCE]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_eq_single (r + q)]
  · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_eq_single 0]
    · rw [term (r + q) (Finset.mem_range.2 (by omega)) 0 (Finset.mem_range.2 (by omega)),
        if_pos ⟨rfl, rfl⟩]
    · intro f₂ h₂ hne
      rw [term (r + q) (Finset.mem_range.2 (by omega)) f₂ h₂, if_neg (fun hh => hne hh.2)]
    · intro hne
      exact absurd (Finset.mem_range.2 (by omega)) hne
  · intro f₁ h₁ hne
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_eq_zero fun f₂ h₂ => by
      rw [term f₁ h₁ f₂ h₂, if_neg (fun hh => hne hh.1)]
  · intro hne
    exact absurd (Finset.mem_range.2 (by omega)) hne

/-- **The first term**: if a cup, the crossing of its left leg with the last strand of the left
block and a cap compose to minus bubbles times dots of the degree of the curl, then the
differential followed by the map back is `(-1) ^ l` times the value of the bubble of degree zero
on the divided powers. -/
theorem rise_mul_fall_zero {m : ℕ} (hl : l = m + 1) (hr : r = 0) (B : ℕ → A) (κ : k)
    (hcurl : S.cup 0 * S.T 1 m * S.cap 0 =
      -∑ g ∈ Finset.range (m + 1), B g * S.X 0 m ^ (m - g) * S.P 0)
    (hBX : ∀ f, Commute (B f) (S.X 0 m)) (hBT : ∀ f a, a < m → Commute (B f) (S.T 0 a))
    (hB0 : B 0 * S.P 0 = κ • S.P 0) :
    S.rise l r 0 * S.fall l r 0 = ((-1 : ℤ) ^ l) • κ • S.idem l r 0 := by
  subst hl hr
  set CF := nilCyc (S.T 0) m with hCF
  have hT : SemiconjBy (S.cap 0) CF (nilCyc (S.T 1) m) :=
    semiconjBy_nilCyc fun a ha => h.cap_left 0 a (by omega)
  have h1 : S.rise (m + 1) 0 0 * S.fall (m + 1) 0 0 =
      S.long (m + 1) 0 0 * (S.cup 0 * S.T 1 m * S.cap 0) * CF * S.stair (m + 1) 0 0 := by
    rw [h.rise_mul_fall, h.cup_mul_long, show m + 1 + 0 = m + 1 by omega, nilCyc_succ,
      show nilCycUp (S.U (0 + 1)) (0 + 0) = 1 from rfl, mul_one]
    simp only [mul_assoc]
    rw [← mul_assoc (nilCyc _ _) (S.cap 0), ← hT.eq]
    simp only [mul_assoc]
  have hPL : Commute (S.P 0) (nilLong (S.T 0) (m + 1)) := (h.left 0).nilLong_comm le_rfl
  have hPF : Commute (S.P 0) CF := ((h.left 0).isCut_nilCyc (by omega)).comm
  have kL : ∀ a, a ≤ m → S.P 0 * (nilLong (S.T 0) (m + 1) * S.X 0 m ^ a * CF) =
      if a = m then ((-1 : ℤ) ^ m) • (S.P 0 * nilLong (S.T 0) (m + 1)) else 0 := fun a ha =>
    (h.left 0).mul_dot_pow_mul_nilCyc (by omega) hPL
      (fun _ hc => (h.left 0).nilLong_mul_cross (by omega) le_rfl) ha
  have term : ∀ g ∈ Finset.range (m + 1),
      S.long (m + 1) 0 0 * (B g * S.X 0 m ^ (m - g) * S.P 0) * CF * S.stair (m + 1) 0 0 =
        if g = 0 then ((-1 : ℤ) ^ m) • κ • S.idem (m + 1) 0 0 else 0 := by
    intro g hg
    have hg' := Finset.mem_range.1 hg
    have hBF : Commute (B g) CF := semiconjBy_nilCyc fun a ha => hBT g a ha
    have e : S.long (m + 1) 0 0 * (B g * S.X 0 m ^ (m - g) * S.P 0) * CF * S.stair (m + 1) 0 0 =
        S.P 0 * (nilLong (S.T 0) (m + 1) * S.X 0 m ^ (m - g) * CF) *
          (B g * S.P 0 * S.stair (m + 1) 0 0) := by
      rw [StringData.long, ((hBX g).pow_right (m - g)).eq, add_zero, nilLong_zero, mul_one]
      simp only [mul_assoc, hPF.left_comm, hBF.left_comm]
    rw [e, kL _ (by omega)]
    by_cases h0 : g = 0
    · subst g
      rw [if_pos (by omega), if_pos rfl, smul_mul_assoc, hB0, smul_mul_assoc, mul_smul_comm,
        StringData.idem, StringData.long, add_zero, nilLong_zero, mul_one]
      simp only [mul_assoc, hPL.symm.left_comm]
      rw [← mul_assoc (S.P 0) (S.P 0), (h.left 0).idem]
    · rw [if_neg (by omega), if_neg h0, zero_mul]
  rw [h1, hcurl, mul_neg, neg_mul, neg_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_congr rfl term, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega)),
    pow_succ', neg_one_mul, neg_smul]

/-- **The first term with an empty left block**: if a cup, the crossing of its right leg with the
first strand of the right block and a cap compose to bubbles times dots of the degree of the curl,
then the differential followed by the map back is the value of the bubble of degree zero on the
divided powers. -/
theorem rise_mul_fall_zero_left {m : ℕ} (hl : l = 0) (hr : r = m + 1) (B : ℕ → A) (κ : k)
    (hcurl : S.cup 0 * S.U 1 0 * S.cap 0 =
      ∑ g ∈ Finset.range (m + 1), B g * S.Y 0 0 ^ (m - g) * S.P 0)
    (hBY : ∀ f, Commute (B f) (S.Y 0 0)) (hBU : ∀ f a, a < m → Commute (B f) (S.U 0 a))
    (hB0 : B 0 * S.P 0 = κ • S.P 0) :
    S.rise l r 0 * S.fall l r 0 = κ • S.idem l r 0 := by
  subst hl hr
  set CE := nilCycUp (S.U 0) m with hCE
  have hU : SemiconjBy (S.cap 0) CE (nilCycUp (fun a => S.U 1 (1 + a)) m) :=
    semiconjBy_nilCycUp fun a ha => h.cap_right 0 a (by omega)
  have h1 : S.rise 0 (m + 1) 0 * S.fall 0 (m + 1) 0 =
      S.long 0 (m + 1) 0 * (S.cup 0 * S.U 1 0 * S.cap 0) * CE * S.stair 0 (m + 1) 0 := by
    rw [h.rise_mul_fall, h.cup_mul_long, show m + 1 + 0 = m + 1 by omega,
      show nilCyc (S.T (0 + 1)) (0 + 0) = 1 from rfl, one_mul, nilCycUp_succ']
    simp only [mul_assoc]
    rw [← mul_assoc (nilCycUp _ _) (S.cap 0), ← hU.eq]
    simp only [mul_assoc]
  have hPR : Commute (S.P 0) (nilLong (S.U 0) (m + 1)) := (h.right 0).nilLong_comm le_rfl
  have hPE : Commute (S.P 0) CE := ((h.right 0).isCut_nilCycUp (by omega)).comm
  have kR : ∀ a, a ≤ m → S.P 0 * (nilLong (S.U 0) (m + 1) * S.Y 0 0 ^ a * CE) =
      if a = m then S.P 0 * nilLong (S.U 0) (m + 1) else 0 := fun a ha =>
    (h.right 0).mul_dot_pow_mul_nilCycUp (by omega) hPR
      (fun _ hc => (h.right 0).nilLong_mul_cross (by omega) le_rfl) ha
  have term : ∀ g ∈ Finset.range (m + 1),
      S.long 0 (m + 1) 0 * (B g * S.Y 0 0 ^ (m - g) * S.P 0) * CE * S.stair 0 (m + 1) 0 =
        if g = 0 then κ • S.idem 0 (m + 1) 0 else 0 := by
    intro g hg
    have hg' := Finset.mem_range.1 hg
    have hBE : Commute (B g) CE := semiconjBy_nilCycUp fun a ha => hBU g a ha
    have e : S.long 0 (m + 1) 0 * (B g * S.Y 0 0 ^ (m - g) * S.P 0) * CE *
        S.stair 0 (m + 1) 0 =
        S.P 0 * (nilLong (S.U 0) (m + 1) * S.Y 0 0 ^ (m - g) * CE) *
          (B g * S.P 0 * S.stair 0 (m + 1) 0) := by
      rw [StringData.long, ((hBY g).pow_right (m - g)).eq, add_zero, add_zero, nilLong_zero,
        one_mul]
      simp only [mul_assoc, hPE.left_comm, hBE.left_comm]
    rw [e, kR _ (by omega)]
    by_cases h0 : g = 0
    · subst g
      rw [if_pos (by omega), if_pos rfl, hB0, smul_mul_assoc, mul_smul_comm,
        StringData.idem, StringData.long, add_zero, add_zero, nilLong_zero, one_mul]
      simp only [mul_assoc, hPR.symm.left_comm]
      rw [← mul_assoc (S.P 0) (S.P 0), (h.right 0).idem]
    · rw [if_neg (by omega), if_neg h0, zero_mul]
  rw [h1, hcurl, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_congr rfl term, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]

/-- When both blocks are empty, the cup followed by the cap is a bubble, and the differential
followed by the map back is its value. -/
theorem rise_mul_fall_of_eq (hl : l = 0) (hr : r = 0) (κ : k)
    (hbub : S.cup 0 * S.cap 0 = κ • S.P 0) :
    S.rise l r 0 * S.fall l r 0 = κ • S.idem l r 0 := by
  subst hl hr
  have hl : S.long 0 0 0 = S.P 0 := by simp [StringData.long]
  have hs : S.stair 0 0 0 = 1 := by simp [StringData.stair]
  rw [h.rise_mul_fall, h.cup_mul_long, StringData.idem, hl, hs,
    show nilCyc (S.T (0 + 1)) (0 + 0) = 1 from rfl,
    show nilCycUp (S.U (0 + 1)) (0 + 0) = 1 from rfl,
    mul_one, mul_one, mul_one, mul_one, mul_assoc, hbub, mul_smul_comm, (h.left 0).idem]

end IsStringData

end FoamCat
