/-
Ladders with rungs of label one on lists of labels and the relations between them.
-/
import Canon.FoamCategories.SkewHowe
import Canon.Lemmas.FoamCategories.SkewHowe.RungCommute

/-!
# Words of rungs on lists of labels

* `FoamCat.rungAt`, `FoamCat.shiftAt`: a rung of label one at a position of a list of labels and
  the labels above it.
* `FoamCat.rungsDiagram`: the ladder of a word of rungs, the first letter at the bottom.
* `FoamCat.rungsDiagram_switch`, `FoamCat.rungsDiagram_commute_near`,
  `FoamCat.rungsDiagram_commute_far`: the commutation relations of `U̇_q(gl_m)` between these
  ladders.
-/

universe u

open PresentedBicategory QuantumGroup Skein Skein.CKM Skein.PlanarWebSignature
  Skein.PlanarWebCategory

namespace FoamCat

variable {n : ℕ} {K : Type u} [CommRing K]

/-- The labels after a rung of label one: `(1, p)` moves a unit from the upright `p + 1` to `p`,
`(-1, p)` the other way. -/
def shiftAt (e : ℤˣ) (p : ℕ) (l : List ℕ) : List ℕ :=
  if e = 1 then l.take p ++ [l.getD p 0 + 1, l.getD (p + 1) 0 - 1] ++ l.drop (p + 2)
  else l.take p ++ [l.getD p 0 - 1, l.getD (p + 1) 0 + 1] ++ l.drop (p + 2)

variable (n K) in
/-- The rung of label one between the uprights `p` and `p + 1`. -/
def rungAt (e : ℤˣ) (p : ℕ) (l : List ℕ) : (signature n).Diagram K :=
  whisk K (labelWord n (l.take p)) (labelWord n (l.drop (p + 2)))
    (if e = 1 then rungE K 1 (l.getD p 0) (l.getD (p + 1) 0)
      else rungF K 1 (l.getD p 0) (l.getD (p + 1) 0))

variable (n K) in
/-- The ladder of a word of rungs, its first letter at the bottom. -/
def rungsDiagram : List (ℤˣ × ℕ) → List ℕ → (signature n).Diagram K
  | [], _ => 1
  | (e, p) :: w, l => rungAt n K e p l * rungsDiagram w (shiftAt e p l)

/-- The labels above a word of rungs. -/
def shiftWord : List (ℤˣ × ℕ) → List ℕ → List ℕ
  | [], l => l
  | (e, p) :: w, l => shiftWord w (shiftAt e p l)

/-- The word of a list of labels with one more label in front. -/
theorem labelWord_cons (a : ℕ) (l : List ℕ) : labelWord n (a :: l) = (strand n a) ++ labelWord n l
    := by
  simp [labelWord]

/-- The word of the empty list. -/
theorem labelWord_nil : labelWord n ([] : List ℕ) = [] := rfl

section Cut

variable (P R : List ℕ)

/-- The rung just after the labels `P`. -/
theorem rungAt_cut (e : ℤˣ) (a b : ℕ) : rungAt n K e P.length (P ++ a :: b :: R) =
    whisk K (labelWord n P) (labelWord n R)
      (if e = 1 then rungE K 1 a b else rungF K 1 a b) := by
  simp [rungAt]

/-- The rung one place after the labels `P`. -/
theorem rungAt_cut_succ (e : ℤˣ) (a b c : ℕ) :
    rungAt n K e (P.length + 1) (P ++ a :: b :: c :: R) =
      whisk K (labelWord n P) (labelWord n R) (whisk K (strand n a) []
        (if e = 1 then rungE K 1 b c else rungF K 1 b c)) := by
  have h := rungAt_cut (n := n) (K := K) (P ++ [a]) R e b c
  simp only [List.length_append, List.length_singleton, List.append_assoc,
    List.singleton_append] at h
  rw [h, labelWord_append, labelWord_cons, labelWord_nil, List.append_nil, whisk_whisk]
  simp

/-- The rung just after the labels `P`, with one upright more. -/
theorem rungAt_cut_left (e : ℤˣ) (a b c : ℕ) :
    rungAt n K e P.length (P ++ a :: b :: c :: R) =
      whisk K (labelWord n P) (labelWord n R) (whisk K [] (strand n c)
        (if e = 1 then rungE K 1 a b else rungF K 1 a b)) := by
  rw [rungAt_cut, labelWord_cons, whisk_whisk]
  simp

/-- The labels above a rung just after `P`. -/
theorem shiftAt_cut (e : ℤˣ) (a b : ℕ) : shiftAt e P.length (P ++ a :: b :: R) =
    P ++ (if e = 1 then a + 1 else a - 1) :: (if e = 1 then b - 1 else b + 1) :: R := by
  by_cases h : e = 1 <;> simp [shiftAt, h]

/-- The labels above a rung one place after `P`. -/
theorem shiftAt_cut_succ (e : ℤˣ) (a b c : ℕ) :
    shiftAt e (P.length + 1) (P ++ a :: b :: c :: R) =
      P ++ a :: (if e = 1 then b + 1 else b - 1) :: (if e = 1 then c - 1 else c + 1) :: R := by
  have h := shiftAt_cut (P ++ [a]) R e b c
  simpa using h

end Cut

variable (v : Kˣ)

/-- Ladders of straight strands beside a relation. -/
theorem diagEq_whisk_labels (P R : List ℕ) {x y : List ℕ} {m m' : (signature n).Diagram K}
    (h : DiagEq (relations n v) (labelWord n x) (labelWord n y) m m') :
    DiagEq (relations n v) (labelWord n (P ++ (x ++ R))) (labelWord n (P ++ (y ++ R)))
      (whisk K (labelWord n P) (labelWord n R) m) (whisk K (labelWord n P) (labelWord n R) m') :=
  (h.whisk _ _).cast (by simp [labelWord_append]) (by simp [labelWord_append])

/-- The commutator of `E` and `F` at one node. -/
theorem rungsDiagram_switch (P R : List ℕ) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    DiagEq (relations n v) (labelWord n (P ++ a :: b :: R)) (labelWord n (P ++ a :: b :: R))
      (rungsDiagram n K [(-1, P.length), (1, P.length)] (P ++ a :: b :: R))
      (rungsDiagram n K [(1, P.length), (-1, P.length)] (P ++ a :: b :: R) +
        qInt v ((a : ℤ) - b) • 1) := by
  have e := diagEq_whisk_labels v P R (x := [a, b]) (y := [a, b])
    (by simpa [labelWord_cons, labelWord_nil] using diagEq_switch_one v (K := K) ha hb)
  simpa [rungsDiagram, shiftAt_cut, rungAt_cut, map_mul, map_add] using e

/-- Two rungs at separated places exchange their heights. -/
theorem rungsDiagram_commute_far (P Q R : List ℕ) (e e' : ℤˣ) (a b c d : ℕ) :
    DiagEq (relations n v) (labelWord n (P ++ a :: b :: (Q ++ c :: d :: R)))
      (labelWord n (shiftWord [(e, P.length), (e', P.length + 2 + Q.length)]
        (P ++ a :: b :: (Q ++ c :: d :: R))))
      (rungsDiagram n K [(e, P.length), (e', P.length + 2 + Q.length)]
        (P ++ a :: b :: (Q ++ c :: d :: R)))
      (rungsDiagram n K [(e', P.length + 2 + Q.length), (e, P.length)]
        (P ++ a :: b :: (Q ++ c :: d :: R))) := by
  have hm : ∀ (f : ℤˣ) (x y : ℕ),
      (if f = 1 then rungE (n := n) K 1 x y else rungF K 1 x y) ∈
        webSpan K ((strand n x) ++ (strand n y))
          ((strand n (if f = 1 then x + 1 else x - 1)) ++ (strand n (if f = 1 then y - 1 else y +
              1))) := fun f x y => by
    by_cases h : f = 1 <;> simp only [h, if_true, if_false]
    exacts [rungE_mem_sub 1 x y, rungF_mem_sub 1 x y]
  have e₀ := diagEq_slide (rel := relations n v) (labelWord n P) (labelWord n Q) (labelWord n R)
    (hm e a b) (hm e' c d)
  set a' := if e = 1 then a + 1 else a - 1 with ha'
  set b' := if e = 1 then b - 1 else b + 1 with hb'
  set c' := if e' = 1 then c + 1 else c - 1 with hc'
  set d' := if e' = 1 then d - 1 else d + 1 with hd'
  have hr : ∀ x y : ℕ, rungAt n K e' (P.length + 2 + Q.length) (P ++ x :: y :: (Q ++ c :: d :: R)) =
      whisk K (labelWord n P ++ ((strand n x) ++ ((strand n y) ++ labelWord n Q))) (labelWord n R)
        (if e' = 1 then rungE K 1 c d else rungF K 1 c d) := fun x y => by
    have h := rungAt_cut (n := n) (K := K) (P ++ x :: y :: Q) R e' c d
    simp only [List.length_append, List.length_cons, List.append_assoc, List.cons_append] at h
    rw [show P.length + 2 + Q.length = P.length + (Q.length + 1 + 1) by omega, h,
      labelWord_append, labelWord_cons, labelWord_cons]
  have hl : ∀ x y : ℕ, rungAt n K e P.length (P ++ a :: b :: (Q ++ x :: y :: R)) =
      whisk K (labelWord n P) (labelWord n Q ++ ((strand n x) ++ ((strand n y) ++ labelWord n R)))
        (if e = 1 then rungE K 1 a b else rungF K 1 a b) := fun x y => by
    rw [rungAt_cut, labelWord_append, labelWord_cons, labelWord_cons]
  have hsr : ∀ x y : ℕ, shiftAt e' (P.length + 2 + Q.length) (P ++ x :: y :: (Q ++ c :: d :: R)) =
      P ++ x :: y :: (Q ++ c' :: d' :: R) := fun x y => by
    have h := shiftAt_cut (P ++ x :: y :: Q) R e' c d
    simp only [List.length_append, List.length_cons, List.append_assoc, List.cons_append] at h
    rw [show P.length + 2 + Q.length = P.length + (Q.length + 1 + 1) by omega, h]
  simp only [rungsDiagram, shiftWord, shiftAt_cut, hsr, hr, hl, mul_one, ← ha', ← hb']
  simp only [List.append_assoc] at e₀
  exact e₀.cast (by simp [labelWord_append, labelWord_cons])
    (by simp [labelWord_append, labelWord_cons])

/-- Rungs in opposite directions at neighbouring nodes commute. -/
theorem rungsDiagram_commute_near (P R : List ℕ) {a b c : ℕ} (hb : b ≤ n) (e : ℤˣ) :
    DiagEq (relations n v) (labelWord n (P ++ a :: b :: c :: R))
      (labelWord n (shiftWord [(-e, P.length + 1), (e, P.length)] (P ++ a :: b :: c :: R)))
      (rungsDiagram n K [(-e, P.length + 1), (e, P.length)] (P ++ a :: b :: c :: R))
      (rungsDiagram n K [(e, P.length), (-e, P.length + 1)] (P ++ a :: b :: c :: R)) := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · have h : DiagEq (relations n v) ((strand n a) ++ ((strand n b) ++ (strand n c)))
        ((strand n (a + 1)) ++ ((strand n (b - 1 - 1)) ++ (strand n (c + 1))))
        (whisk K (strand n a) [] (rungF K 1 b c) * whisk K [] (strand n (c + 1)) (rungE K 1 a (b -
            1)))
        (whisk K [] (strand n c) (rungE K 1 a b) * whisk K (strand n (a + 1)) [] (rungF K 1 (b - 1)
            c)) := by
      rw [show b - 1 - 1 = b - 2 by omega]
      by_cases h2 : 2 ≤ b
      · exact diagEq_commuteEF v h2 hb
      · rw [rungE_eq_zero_of_lt (a := a) (b := b - 1) (show b - 1 < 1 ∨ n < a + 1 by omega),
          rungF_eq_zero_of_lt (a := b - 1) (b := c) (show b - 1 < 1 ∨ n < c + 1 by omega)]
        simp only [map_zero, mul_zero]
        exact DiagEq.refl (zero_mem _)
    have e₀ := diagEq_whisk_labels v P R (x := [a, b, c]) (y := [a + 1, b - 1 - 1, c + 1])
      (by simpa [labelWord_cons, labelWord_nil] using h)
    simpa [rungsDiagram, shiftWord, rungAt_cut_left, rungAt_cut_succ, shiftAt_cut, shiftAt_cut_succ,
      map_mul] using e₀
  · have h : DiagEq (relations n v) ((strand n a) ++ ((strand n b) ++ (strand n c)))
        ((strand n (a - 1)) ++ ((strand n (b + 1 + 1)) ++ (strand n (c - 1))))
        (whisk K (strand n a) [] (rungE K 1 b c) * whisk K [] (strand n (c - 1)) (rungF K 1 a (b +
            1)))
        (whisk K [] (strand n c) (rungF K 1 a b) * whisk K (strand n (a - 1)) [] (rungE K 1 (b + 1)
            c)) := by
      by_cases hm : 1 ≤ a ∧ b + 2 ≤ n ∧ 1 ≤ c
      · exact (diagEq_commuteFE v hm.1 hm.2.1 hm.2.2).symm
      · have hl : whisk K (strand n a) [] (rungE (n := n) K 1 b c) *
            whisk K [] (strand n (c - 1)) (rungF K 1 a (b + 1)) = 0 := by
          by_cases hc : 1 ≤ c
          · rw [rungF_eq_zero_of_lt (show a < 1 ∨ n < b + 1 + 1 by omega), map_zero, mul_zero]
          · rw [rungE_eq_zero_of_lt (show c < 1 ∨ n < b + 1 by omega), map_zero, zero_mul]
        have hr : whisk K [] (strand n c) (rungF (n := n) K 1 a b) *
            whisk K (strand n (a - 1)) [] (rungE K 1 (b + 1) c) = 0 := by
          by_cases ha : 1 ≤ a
          · rw [rungE_eq_zero_of_lt (show c < 1 ∨ n < b + 1 + 1 by omega), map_zero, mul_zero]
          · rw [rungF_eq_zero_of_lt (show a < 1 ∨ n < b + 1 by omega), map_zero, zero_mul]
        rw [hl, hr]
        exact DiagEq.refl (zero_mem _)
    have e₀ := diagEq_whisk_labels v P R (x := [a, b, c]) (y := [a - 1, b + 1 + 1, c - 1])
      (by simpa [labelWord_cons, labelWord_nil] using h)
    simpa [rungsDiagram, shiftWord, rungAt_cut_left, rungAt_cut_succ, shiftAt_cut, shiftAt_cut_succ,
      map_mul] using e₀

end FoamCat
