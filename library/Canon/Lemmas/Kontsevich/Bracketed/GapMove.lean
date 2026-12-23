/-
The series of the gaps of a bracketed word at a move of brackets.
-/
import Canon.Kontsevich.Combinatorial.Diagram
import Canon.Lemmas.Kontsevich.Bracketed.GapCrossing

/-!
# The series of the gaps at a move of brackets

The words `P (Q R)` and `(P Q) R` have the same letters, and the pentagon relation shows that the
series of their gaps are carried to each other by the value of the associator at the chords between
`P` and `Q` and between `Q` and `R`.  The same holds when the words are put at a leaf of another
word.

## Main results

* `Kontsevich.Bracketed.evalUnit_pentagon_letters`: the pentagon relation for a strand that passes
  three words.
* `Kontsevich.Bracketed.semiconjBy_gap_assoc`: the series of the gaps of `P (Q R)` and `(P Q) R`.
* `Kontsevich.Bracketed.semiconjBy_gap_substAt`: the same for words put at a leaf.
-/

open Associator PowerSeries
open NonAssocWord (substAt length_substAt length_mul length_coe)

noncomputable section

namespace Kontsevich.Bracketed

variable {k : Type*} [CommRing k] [Algebra ℚ k] {A : Type*} [Ring A] [Algebra k A]
  {φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
  (hφ : IsDrinfeldAssociator (1 : k) φ)

/-- The associator sees its first argument up to elements that commute with both. -/
theorem evalUnit_congr_left {x x' y : A} (h1 : Commute x' (x - x')) (h2 : Commute y (x - x')) :
    evalUnit hφ x y = evalUnit hφ x' y := by
  refine Units.ext ?_
  have := hφ.eval_add_left h1 h2
  rwa [add_sub_cancel] at this

theorem evalUnit_congr_right {x y y' : A} (h1 : Commute x (y - y')) (h2 : Commute y' (y - y')) :
    evalUnit hφ x y = evalUnit hφ x y' := by
  refine Units.ext ?_
  have := hφ.eval_add_right h1 h2
  rwa [add_sub_cancel] at this

section Pentagon

variable {u : Fin 4 → Fin 4 → A} (hsymm : ∀ i j, u i j = u j i)
  (h4T : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → u i j * (u i l + u j l) = (u i l + u j l) * u i j)
  (hcomm : ∀ i j l m, i ≠ j → l ≠ m → i ≠ l → i ≠ m → j ≠ l → j ≠ m →
      u i j * u l m = u l m * u i j)

include hsymm h4T hcomm in
theorem evalUnit_pentagon :
    evalUnit hφ (u 1 2) (u 2 3) * evalUnit hφ (u 0 1 + u 0 2) (u 1 3 + u 2 3) *
        evalUnit hφ (u 0 1) (u 1 2) =
      evalUnit hφ (u 0 1) (u 1 2 + u 1 3) * evalUnit hφ (u 0 2 + u 1 2) (u 2 3) :=
  Units.ext (hφ.eval_pentagon u hsymm h4T hcomm)

include hsymm h4T hcomm in
/-- The three forms of the pentagon relation for a strand, the strand `0`, that passes the strands
`1`, `2` and `3`: the other chords are replaced by sums of the chords to the strand `0`. -/
theorem evalUnit_pentagon_letters :
    evalUnit hφ (u 1 2) (u 2 3) * (evalUnit hφ (u 0 1 + u 0 2) (-(u 0 1 + u 0 2) - u 0 3) *
        evalUnit hφ (u 0 1) (-u 0 1 - u 0 2)) =
      evalUnit hφ (u 0 1) (-u 0 1 - (u 0 2 + u 0 3)) * evalUnit hφ (u 0 2 + u 1 2) (u 2 3) ∧
    evalUnit hφ (u 0 2 + u 1 2) (u 2 3) * evalUnit hφ (u 0 2) (u 0 1) =
      evalUnit hφ (u 0 2 + u 0 3) (u 0 1) * evalUnit hφ (u 0 2) (-u 0 2 - u 0 3) *
        evalUnit hφ (u 0 1 + u 1 2) (u 0 3 + u 2 3) ∧
    evalUnit hφ (u 0 1 + u 1 2) (u 0 3 + u 2 3) * (evalUnit hφ (-u 0 1 - u 0 2) (u 0 2) *
        evalUnit hφ (u 0 3) (u 0 1 + u 0 2)) =
      evalUnit hφ (u 0 3) (u 0 2) * evalUnit hφ (u 1 2) (u 0 2 + u 2 3) := by
  have t : ∀ {i j l}, i ≠ j → i ≠ l → j ≠ l → Commute (u i j) (u i l + u j l) := fun hij hil hjl =>
    h4T _ _ _ hij hil hjl
  -- the sum of all chords between the strands `0`, `1`, `2` and between all strands
  have a1 : Commute (u 0 1) (u 0 1 + u 0 2 + u 1 2) := by
    rw [add_assoc]
    exact (Commute.refl _).add_right (t (by decide) (by decide) (by decide))
  have a2 : Commute (u 0 2) (u 0 1 + u 0 2 + u 1 2) := by
    rw [add_comm (u 0 1), add_assoc, hsymm 1 2]
    exact (Commute.refl _).add_right (t (by decide) (by decide) (by decide))
  have b1 : Commute (u 0 2) (u 0 2 + u 0 3 + u 2 3) := by
    rw [add_assoc]
    exact (Commute.refl _).add_right (t (by decide) (by decide) (by decide))
  have b2 : Commute (u 0 3) (u 0 2 + u 0 3 + u 2 3) := by
    rw [add_comm (u 0 2), add_assoc, hsymm 2 3]
    exact (Commute.refl _).add_right (t (by decide) (by decide) (by decide))
  have c {i j l m} (hij : i ≠ j := by decide) (hlm : l ≠ m := by decide) (hil : i ≠ l := by decide)
      (him : i ≠ m := by decide) (hjl : j ≠ l := by decide) (hjm : j ≠ m := by decide) :
      Commute (u i j) (u l m) := hcomm i j l m hij hlm hil him hjl hjm
  obtain ⟨W, hW⟩ : ∃ W, W = u 0 1 + u 0 2 + u 1 2 + (u 0 3 + u 1 3 + u 2 3) := ⟨_, rfl⟩
  have w1 : Commute (u 0 1) W := by
    rw [hW]
    exact a1.add_right ((t (by decide) (by decide) (by decide)).add_right c)
  have w2 : Commute (u 0 2) W := by
    rw [hW, add_right_comm (u 0 3)]
    exact a2.add_right ((t (by decide) (by decide) (by decide)).add_right c)
  have w3 : Commute (u 0 3) W := by
    rw [hW, show u 0 1 + u 0 2 + u 1 2 + (u 0 3 + u 1 3 + u 2 3) =
      u 0 2 + u 0 3 + u 2 3 + (u 0 1 + u 3 1) + u 1 2 by rw [hsymm 3 1]; abel]
    exact (b2.add_right (t (by decide) (by decide) (by decide))).add_right c
  have d12 : Commute (u 0 1 + u 0 2) (u 1 2) := by
    rw [hsymm 0 1, hsymm 0 2]
    exact (t (by decide) (by decide) (by decide)).symm
  have d23 : Commute (u 0 2 + u 0 3) (u 2 3) := by
    rw [hsymm 0 2, hsymm 0 3]
    exact (t (by decide) (by decide) (by decide)).symm
  have e1 : u 1 3 + u 2 3 - (-(u 0 1 + u 0 2) - u 0 3) = W - u 1 2 := by rw [hW]; abel
  have e2 : u 1 2 - (-u 0 1 - u 0 2) = u 0 1 + u 0 2 + u 1 2 := by abel
  have e3 : u 1 2 + u 1 3 - (-u 0 1 - (u 0 2 + u 0 3)) = W - u 2 3 := by rw [hW]; abel
  have e4 : u 2 3 - (-u 0 2 - u 0 3) = u 0 2 + u 0 3 + u 2 3 := by abel
  have f1 : evalUnit hφ (u 0 1 + u 0 2) (u 1 3 + u 2 3) =
      evalUnit hφ (u 0 1 + u 0 2) (-(u 0 1 + u 0 2) - u 0 3) := by
    have h := (w1.add_left w2).sub_right d12
    refine evalUnit_congr_right hφ ?_ ?_ <;> rw [e1]
    exacts [h, h.neg_left.sub_left (w3.sub_right c)]
  have f2 : evalUnit hφ (u 0 1) (u 1 2) = evalUnit hφ (u 0 1) (-u 0 1 - u 0 2) := by
    refine evalUnit_congr_right hφ ?_ ?_ <;> rw [e2]
    exacts [a1, a1.neg_left.sub_left a2]
  have f3 : evalUnit hφ (u 0 1) (u 1 2 + u 1 3) =
      evalUnit hφ (u 0 1) (-u 0 1 - (u 0 2 + u 0 3)) := by
    have h : Commute (u 0 1) (W - u 2 3) := w1.sub_right c
    refine evalUnit_congr_right hφ ?_ ?_ <;> rw [e3]
    exacts [h, h.neg_left.sub_left ((w2.add_left w3).sub_right d23)]
  have f4 : evalUnit hφ (u 0 2) (u 2 3) = evalUnit hφ (u 0 2) (-u 0 2 - u 0 3) := by
    refine evalUnit_congr_right hφ ?_ ?_ <;> rw [e4]
    exacts [b1, b1.neg_left.sub_left b2]
  have f5 : evalUnit hφ (u 1 2) (u 0 2) = evalUnit hφ (-u 0 1 - u 0 2) (u 0 2) := by
    refine evalUnit_congr_left hφ ?_ ?_ <;> rw [e2]
    exacts [a1.neg_left.sub_left a2, a2]
  have p1 := evalUnit_pentagon hφ hsymm h4T hcomm
  have p2 := evalUnit_pentagon hφ (u := fun i j => u (![1, 0, 2, 3] i) (![1, 0, 2, 3] j))
    (fun i j => hsymm _ _) (fun i j l hij hil hjl => h4T _ _ _ (by decide +revert)
      (by decide +revert) (by decide +revert)) fun i j l m _ _ _ _ _ _ =>
      hcomm _ _ _ _ (by decide +revert) (by decide +revert) (by decide +revert)
        (by decide +revert) (by decide +revert) (by decide +revert)
  have p3 := evalUnit_pentagon hφ (u := fun i j => u (![1, 2, 0, 3] i) (![1, 2, 0, 3] j))
    (fun i j => hsymm _ _) (fun i j l hij hil hjl => h4T _ _ _ (by decide +revert)
      (by decide +revert) (by decide +revert)) fun i j l m _ _ _ _ _ _ =>
      hcomm _ _ _ _ (by decide +revert) (by decide +revert) (by decide +revert)
        (by decide +revert) (by decide +revert) (by decide +revert)
  change evalUnit hφ (u 0 2) (u 2 3) * evalUnit hφ (u 1 0 + u 1 2) (u 0 3 + u 2 3) *
      evalUnit hφ (u 1 0) (u 0 2) =
    evalUnit hφ (u 1 0) (u 0 2 + u 0 3) * evalUnit hφ (u 1 2 + u 0 2) (u 2 3) at p2
  change evalUnit hφ (u 2 0) (u 0 3) * evalUnit hφ (u 1 2 + u 1 0) (u 2 3 + u 0 3) *
      evalUnit hφ (u 1 2) (u 2 0) =
    evalUnit hφ (u 1 2) (u 2 0 + u 2 3) * evalUnit hφ (u 1 0 + u 2 0) (u 0 3) at p3
  rw [hsymm 1 0, add_comm (u 1 2), f4] at p2
  rw [hsymm 1 0, hsymm 2 0, add_comm (u 1 2), add_comm (u 2 3), f5] at p3
  rw [f1, f2, f3] at p1
  refine ⟨by rw [← p1, mul_assoc], ?_, ?_⟩
  · rw [← evalUnit_inv hφ (u 0 1), ← evalUnit_inv hφ (u 0 1), mul_assoc, eq_inv_mul_iff_mul_eq,
      ← mul_assoc, ← p2, mul_inv_cancel_right]
  · rw [← evalUnit_inv hφ (u 0 2) (u 0 3), eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, p3,
      ← evalUnit_inv hφ (u 0 1 + u 0 2) (u 0 3), mul_inv_cancel_right]

end Pentagon

omit [Algebra ℚ k] in
theorem mem_centralizer_pair {x y z : A} (hx : Commute z x) (hy : Commute z y) :
    z ∈ Subalgebra.centralizer k {x, y} :=
  (Subalgebra.mem_centralizer_iff k).2 (by
    rintro _ (rfl | rfl)
    exacts [hx.symm, hy.symm])

/-- The value of the associator at `x` and `y` commutes with the series with coefficients that
commute with `x` and `y`. -/
theorem commute_evalUnit {x y : A} {f : PowerSeries A}
    (h : ∀ d, coeff d f ∈ Subalgebra.centralizer k {x, y}) : Commute (evalUnit hφ x y).val f :=
  PowerSeries.commute_of_forall_coeff fun d e => by
    have he := (Subalgebra.mem_centralizer_iff k).1 (h e)
    have hm : ∀ z ∈ ({x, y} : Set A), z ∈ Subalgebra.centralizer k {coeff e f} := fun z hz =>
      (Subalgebra.mem_centralizer_iff k).2 (by rintro _ rfl; exact (he z hz).symm)
    exact ((Subalgebra.mem_centralizer_iff k).1 (coeff_evalUnit_mem hφ (hm x (Or.inl rfl))
      (hm y (Or.inr rfl)) d) _ rfl).symm

/-- The value of the associator at `x` and `y` commutes with the series of the gaps of a word whose
letters commute with `x` and `y`. -/
theorem commute_evalUnit_gap {x y : A} {a : ℕ → A} {w : NonAssocWord Unit}
    (h : ∀ p < w.length, Commute (a p) x ∧ Commute (a p) y) (i : ℕ) :
    Commute (evalUnit hφ x y).val (gap φ a w i) :=
  commute_evalUnit hφ (coeff_gap_mem hφ (fun p hp => mem_centralizer_pair (h p hp).1 (h p hp).2) i)

theorem commute_evalUnit_halfUnit {x y z : A} (hx : Commute z x) (hy : Commute z y) :
    Commute (evalUnit hφ x y).val (halfUnit k z).val :=
  commute_evalUnit hφ (coeff_halfExp_mem (mem_centralizer_pair hx hy))

omit hφ in
/-- Conjugates of elements that an element `D'` carries to each other. -/
theorem semiconjBy_conj {M : Type*} [Monoid M] {D D' L L' : Mˣ} (h : D * L' = L * D') {x x' : M}
    (hx : SemiconjBy (D' : M) x' x) :
    SemiconjBy (D : M) (L' * x' * ↑L'⁻¹) (L * x * ↑L⁻¹) := by
  have e : (L'⁻¹ * (L' * x' * ↑L'⁻¹) * L' : M) = x' := by
    simp [mul_assoc]
  have h1 : SemiconjBy ((L'⁻¹ : Mˣ) : M) (L' * x' * ↑L'⁻¹) x' := by
    have := Units.mk_semiconjBy L'⁻¹ (L' * x' * ↑L'⁻¹ : M)
    rwa [inv_inv, e] at this
  have := (Units.mk_semiconjBy L x).mul_left (hx.mul_left h1)
  rwa [← Units.val_mul, ← Units.val_mul, ← mul_assoc, ← h, mul_inv_cancel_right] at this

section Move

variable {u : Fin 4 → Fin 4 → A} (hsymm : ∀ i j, u i j = u j i)
  (h4T : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → u i j * (u i l + u j l) = (u i l + u j l) * u i j)
  (hcomm : ∀ i j l m, i ≠ j → l ≠ m → i ≠ l → i ≠ m → j ≠ l → j ≠ m →
      u i j * u l m = u l m * u i j)

include hsymm h4T hcomm in
/-- The series of the gaps of the words `P (Q R)` and `(P Q) R`.  The element `u i j` is the chord
between two of the strand `0` in front of the words and the words, numbered from `1`. -/
theorem semiconjBy_gap_assoc {a : ℕ → A} {P Q R : NonAssocWord Unit}
    (h1 : u 0 1 = letterSum a 0 P.length) (h2 : u 0 2 = letterSum a P.length Q.length)
    (h3 : u 0 3 = letterSum a (P.length + Q.length) R.length)
    (hP : ∀ p < P.length, Commute (a p) (u 0 2 + u 1 2) ∧ Commute (a p) (u 2 3))
    (hQ : ∀ p < Q.length, Commute (a (P.length + p)) (u 0 1 + u 1 2) ∧
      Commute (a (P.length + p)) (u 0 3 + u 2 3))
    (hR : ∀ p < R.length, Commute (a (P.length + Q.length + p)) (u 1 2) ∧
      Commute (a (P.length + Q.length + p)) (u 0 2 + u 2 3)) (q : ℕ) :
    SemiconjBy (evalUnit hφ (u 1 2) (u 2 3)).val (gap φ a (P * Q * R) q)
      (gap φ a (P * (Q * R)) q) := by
  obtain ⟨r1, r2, r3⟩ := evalUnit_pentagon_letters hφ hsymm h4T hcomm
  have lQR : letterSum a P.length (Q * R).length = u 0 2 + u 0 3 := by
    rw [length_mul, letterSum_add, h2, h3]
  have lPQ : letterSum a 0 (P * Q).length = u 0 1 + u 0 2 := by
    rw [length_mul, letterSum_add, zero_add, h1, h2]
  have lP : (P * Q).length = P.length + Q.length := length_mul P Q
  rcases le_total q P.length with hq | hq
  · rw [gap_mul_of_le hφ a P (Q * R) hq, gap_mul_of_le hφ a (P * Q) R (by omega),
      gap_mul_of_le hφ a P Q hq, ← h1, ← h2, lQR, lPQ, lP, ← h3]
    have := semiconjBy_conj r1 (commute_evalUnit_gap hφ hP q)
    simpa only [mul_inv_rev, evalUnit_inv, Units.val_mul, mul_assoc] using this
  have t : ∀ {i j l}, i ≠ j → i ≠ l → j ≠ l → Commute (u i j) (u i l + u j l) := fun hij hil hjl =>
    h4T _ _ _ hij hil hjl
  have c1 : Commute (evalUnit hφ (u 0 2 + u 1 2) (u 2 3)).val (halfUnit k (u 0 1)).val :=
    commute_evalUnit_halfUnit hφ (t (by decide) (by decide) (by decide)) (hcomm _ _ _ _ (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide))
  have c2 : Commute (evalUnit hφ (u 0 1 + u 1 2) (u 0 3 + u 2 3)).val (halfUnit k (u 0 2)).val :=
    commute_evalUnit_halfUnit hφ (by rw [hsymm 1 2]; exact t (by decide) (by decide) (by decide))
      (t (by decide) (by decide) (by decide))
  have s2 : letterSum (fun p => a (P.length + p)) 0 Q.length = u 0 2 := by
    rw [letterSum_shift, add_zero, h2]
  have s3 : letterSum (fun p => a (P.length + p)) Q.length R.length = u 0 3 := by
    rw [letterSum_shift, h3]
  rcases le_total q (P.length + Q.length) with hq' | hq'
  · rw [gap_mul_of_ge hφ a P (Q * R) hq, gap_mul_of_le hφ _ Q R (by omega),
      gap_mul_of_le hφ a (P * Q) R (by omega), gap_mul_of_ge hφ a P Q hq, ← h1, ← h2, lQR, lPQ, lP,
      ← h3, s2, s3]
    have := semiconjBy_conj r1 (SemiconjBy.mul_right (SemiconjBy.mul_right c1 (semiconjBy_conj r2
      (commute_evalUnit_gap hφ hQ (q - P.length)))) c1)
    simpa only [mul_inv_rev, evalUnit_inv, Units.val_mul, mul_assoc] using this
  · have t1 := halfUnit_add hφ (u 0 1) (u 0 2)
    have t2 := halfUnit_add hφ (u 0 2) (u 0 1)
    rw [add_comm (u 0 2), show -u 0 2 - u 0 1 = -u 0 1 - u 0 2 by abel] at t2
    rw [gap_mul_of_ge hφ a P (Q * R) hq, gap_mul_of_ge hφ _ Q R (by omega),
      gap_mul_of_ge hφ a (P * Q) R (by omega), ← h1, lQR, lPQ, lP, ← h3, s2, s3]
    nth_rw 1 [t1]
    rw [t2]
    have := semiconjBy_conj r1 (SemiconjBy.mul_right (SemiconjBy.mul_right c1 (semiconjBy_conj r2
      (SemiconjBy.mul_right (SemiconjBy.mul_right c2 (semiconjBy_conj r3
        (commute_evalUnit_gap hφ hR (q - (P.length + Q.length))))) c2))) c1)
    simpa only [mul_inv_rev, evalUnit_inv, Units.val_mul, mul_assoc, Nat.sub_sub, ← add_assoc]
      using this

include hsymm h4T hcomm in
/-- **The series of the gaps at a move of brackets.**  They are carried to each other by the value
of the associator. -/
theorem semiconjBy_gap_substAt {t : FreeMagma Unit} {i : ℕ} (hi : i < t.length) {a : ℕ → A}
    {P Q R : NonAssocWord Unit} (h1 : u 0 1 = letterSum a i P.length)
    (h2 : u 0 2 = letterSum a (i + P.length) Q.length)
    (h3 : u 0 3 = letterSum a (i + (P.length + Q.length)) R.length)
    (hP : ∀ p < P.length, Commute (a (i + p)) (u 0 2 + u 1 2) ∧ Commute (a (i + p)) (u 2 3))
    (hQ : ∀ p < Q.length, Commute (a (i + (P.length + p))) (u 0 1 + u 1 2) ∧
      Commute (a (i + (P.length + p))) (u 0 3 + u 2 3))
    (hR : ∀ p < R.length, Commute (a (i + (P.length + Q.length + p))) (u 1 2) ∧
      Commute (a (i + (P.length + Q.length + p))) (u 0 2 + u 2 3))
    (ho : ∀ p, p < i ∨ i + (P.length + Q.length + R.length) ≤ p →
      Commute (a p) (u 1 2) ∧ Commute (a p) (u 2 3)) (q : ℕ) :
    SemiconjBy (evalUnit hφ (u 1 2) (u 2 3)).val (gap φ a (substAt (P * Q * R) t i) q)
      (gap φ a (substAt (P * (Q * R)) t i) q) := by
  have l1 : (P * Q * R).length = P.length + Q.length + R.length := by simp only [length_mul]
  have l2 : (P * (Q * R)).length = P.length + Q.length + R.length := by
    simp only [length_mul, add_assoc]
  obtain ⟨n, hn⟩ : ∃ n, n = P.length + Q.length + R.length := ⟨_, rfl⟩
  rw [← hn] at l1 l2 ho
  have hs : letterSum a i n = u 0 1 + u 0 2 + u 0 3 := by
    rw [hn, letterSum_add, letterSum_add, h1, h2, h3]
  have hb : ∀ p, Commute (collect a i n p) (u 1 2) ∧ Commute (collect a i n p) (u 2 3) := by
    intro p
    rcases lt_trichotomy p i with h | rfl | h
    · rw [collect_of_lt _ _ h]
      exact ho p (Or.inl h)
    · rw [collect_self, hs]
      have t : ∀ {i j l}, i ≠ j → i ≠ l → j ≠ l → Commute (u l i + u l j) (u i j) :=
        fun {i j l} hij hil hjl => by
          rw [hsymm l i, hsymm l j]
          exact (h4T _ _ _ hij hil hjl).symm
      refine ⟨(t (by decide) (by decide) (by decide)).add_left (hcomm _ _ _ _ (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)), ?_⟩
      rw [add_assoc]
      exact Commute.add_left (hcomm _ _ _ _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)) (t (by decide) (by decide) (by decide))
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [collect_add_one _ _ (by omega)]
      exact ho _ (Or.inr (by omega))
  rcases Nat.lt_or_ge q i with h | h
  · rw [gap_substAt_of_le hφ _ _ hi h.le, gap_substAt_of_le hφ _ _ hi h.le, l1, l2]
    exact commute_evalUnit_gap hφ (fun p _ => hb p) q
  rcases Nat.lt_or_ge (i + n) q with h' | h'
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h'.le
    have e1 := gap_substAt_of_ge hφ (P * Q * R) a hi (Nat.le_add_right i r)
    have e2 := gap_substAt_of_ge hφ (P * (Q * R)) a hi (Nat.le_add_right i r)
    rw [l1, add_right_comm] at e1
    rw [l2, add_right_comm] at e2
    rw [e1, e2]
    exact commute_evalUnit_gap hφ (fun p _ => hb p) _
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨L, R', hS, hw⟩ := exists_gap_substAt hφ hi (collect a i n)
    obtain ⟨hL, hR'⟩ := hS (Subalgebra.centralizer k {u 1 2, u 2 3}) fun p =>
      mem_centralizer_pair (hb p).1 (hb p).2
    rw [hw (P * Q * R) a (by rw [l1]) r (by omega), hw (P * (Q * R)) a (by rw [l2]) r (by omega)]
    refine SemiconjBy.mul_right (SemiconjBy.mul_right (commute_evalUnit hφ hL)
      (semiconjBy_gap_assoc hφ hsymm h4T hcomm ?_ ?_ ?_ hP hQ hR r)) (commute_evalUnit hφ hR')
    · rw [letterSum_shift, add_zero, h1]
    · rw [letterSum_shift, h2]
    · rw [letterSum_shift, h3]

end Move

end Kontsevich.Bracketed
