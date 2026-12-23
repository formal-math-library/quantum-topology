/-
Linear forms in three parameters and combinations of segments between them.
-/
import Canon.Lemmas.Greene.VertexBasis.Standard

/-!
# Segments with linear ends

The vertex bases of the families of linear changemakers are combinations of segments whose ends are
linear forms in at most three parameters.  The pairing of two such combinations is a linear form
again as soon as the ends can be compared for all parameters at once, and that is a finite
computation with the coefficients.

## Main definitions

* `FurtherProofs.VertexBasis.Form`: linear forms with natural coefficients.
* `FurtherProofs.VertexBasis.IsForm`, `IsComb`: a number as the value of a form, a vector as a
  combination of segments; the instances read them off an expression.

## Main statements

* `FurtherProofs.VertexBasis.dotProduct_eq`: the pairing of two combinations.
-/

namespace FurtherProofs.VertexBasis

open Greene Matrix

/-- A linear form in three parameters: its constant and its coefficients. -/
structure Form where
  /-- The constant. -/
  k : ℕ
  /-- The coefficient of the first parameter. -/
  a : ℕ
  /-- The coefficient of the second parameter. -/
  b : ℕ
  /-- The coefficient of the third parameter. -/
  c : ℕ

namespace Form

/-- The value of a form. -/
def eval (a b c : ℕ) (f : Form) : ℕ := f.k + f.a * a + f.b * b + f.c * c

/-- The comparison of all coefficients. -/
def le (f g : Form) : Bool :=
  Nat.ble f.k g.k && (Nat.ble f.a g.a && (Nat.ble f.b g.b && Nat.ble f.c g.c))

/-- The sum of two forms. -/
def add (f g : Form) : Form := ⟨f.k + g.k, f.a + g.a, f.b + g.b, f.c + g.c⟩

/-- The difference of two forms, for a smaller second one. -/
def sub (f g : Form) : Form := ⟨f.k - g.k, f.a - g.a, f.b - g.b, f.c - g.c⟩

/-- The next form. -/
def succ (f : Form) : Form := ⟨f.k + 1, f.a, f.b, f.c⟩

/-- The larger of two comparable forms. -/
def max (f g : Form) : Form := bif f.le g then g else f

/-- The smaller of two comparable forms. -/
def min (f g : Form) : Form := bif f.le g then f else g

variable {a b c : ℕ} {f g : Form}

/-- Comparable forms have comparable values. -/
theorem eval_le (h : f.le g = true) : f.eval a b c ≤ g.eval a b c := by
  simp only [le, Bool.and_eq_true, Nat.ble_eq] at h
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.1 (Nat.mul_le_mul_right _ h.2.1))
    (Nat.mul_le_mul_right _ h.2.2.1)) (Nat.mul_le_mul_right _ h.2.2.2)

/-- The value of a sum. -/
theorem eval_add : (f.add g).eval a b c = f.eval a b c + g.eval a b c := by
  simp only [eval, add]
  ring

/-- The value of the next form. -/
theorem eval_succ : f.succ.eval a b c = f.eval a b c + 1 := by
  simp only [eval, succ]
  ring

/-- The value of a difference. -/
theorem eval_sub (h : g.le f = true) : (f.sub g).eval a b c = f.eval a b c - g.eval a b c := by
  refine Nat.eq_sub_of_add_eq ?_
  rw [← eval_add]
  simp only [le, Bool.and_eq_true, Nat.ble_eq] at h
  simp only [eval, add, sub, Nat.sub_add_cancel h.1, Nat.sub_add_cancel h.2.1,
    Nat.sub_add_cancel h.2.2.1, Nat.sub_add_cancel h.2.2.2]

/-- The value of the larger form. -/
theorem eval_max (h : (f.le g || g.le f) = true) :
    (f.max g).eval a b c = Max.max (f.eval a b c) (g.eval a b c) := by
  rw [max]
  cases hf : f.le g
  · rw [hf, Bool.false_or] at h
    exact (max_eq_left (eval_le h)).symm
  · exact (max_eq_right (eval_le hf)).symm

/-- The value of the smaller form. -/
theorem eval_min (h : (f.le g || g.le f) = true) :
    (f.min g).eval a b c = Min.min (f.eval a b c) (g.eval a b c) := by
  rw [min]
  cases hf : f.le g
  · rw [hf, Bool.false_or] at h
    exact (min_eq_right (eval_le h)).symm
  · exact (min_eq_left (eval_le hf)).symm

end Form

/-- A segment between two forms, with a sign. -/
structure Piece where
  /-- Whether the sign is negative. -/
  neg : Bool
  /-- The first index. -/
  s : Form
  /-- The index after the last one. -/
  e : Form

/-- A combination of segments. -/
abbrev Comb := List Piece

namespace Comb

variable {n : ℕ} {a b c : ℕ}

/-- The opposite combination. -/
def opp (J : Comb) : Comb := J.map fun p => ⟨!p.neg, p.s, p.e⟩

/-- The vector of a piece. -/
def pieceVec (a b c : ℕ) (p : Piece) : Fin (n + 1) → ℤ :=
  bif p.neg then -seg (p.s.eval a b c) (p.e.eval a b c) else seg (p.s.eval a b c) (p.e.eval a b c)

/-- The vector of a combination. -/
def vec (a b c : ℕ) : Comb → Fin (n + 1) → ℤ
  | [] => 0
  | p :: J => pieceVec a b c p + vec a b c J

/-- The vector of a concatenation. -/
theorem vec_append (J K : Comb) :
    (vec a b c (J ++ K) : Fin (n + 1) → ℤ) = vec a b c J + vec a b c K := by
  induction J with
  | nil => exact (zero_add _).symm
  | cons p J ih => rw [List.cons_append, vec, ih, vec, add_assoc]

/-- The vector of the opposite combination. -/
theorem vec_opp (J : Comb) : (vec a b c J.opp : Fin (n + 1) → ℤ) = -vec a b c J := by
  induction J with
  | nil => exact neg_zero.symm
  | cons p J ih =>
    rw [vec, neg_add, ← ih]
    obtain ⟨_ | _, s, e⟩ := p
    · rfl
    · exact congrArg (· + _) (neg_neg _).symm

/-- The common indices of two segments. -/
def overlap (p q : Piece) : Form :=
  bif p.e.le q.s || q.e.le p.s then ⟨0, 0, 0, 0⟩ else (p.e.min q.e).sub (p.s.max q.s)

/-- Whether the ends of two segments can be compared. -/
def fits (p q : Piece) : Bool :=
  (p.e.le q.s || q.e.le p.s) || ((p.s.le q.s || q.s.le p.s) &&
    ((p.e.le q.e || q.e.le p.e) && (p.s.max q.s).le (p.e.min q.e)))

/-- The pairing of two segments. -/
theorem seg_dotProduct {p q : Piece} (h : fits p q = true) (hp : p.e.eval a b c ≤ n + 1) :
    (seg (p.s.eval a b c) (p.e.eval a b c) : Fin (n + 1) → ℤ) ⬝ᵥ
      seg (q.s.eval a b c) (q.e.eval a b c) = ((overlap p q).eval a b c : ℤ) := by
  rw [seg_dotProduct_seg hp, overlap]
  cases hd : p.e.le q.s || q.e.le p.s
  · rw [fits, hd, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [cond_false, Form.eval_sub h.2.2, Form.eval_min h.2.1, Form.eval_max h.1]
  · rw [cond_true, Nat.cast_inj]
    refine (Nat.sub_eq_zero_of_le ?_).trans (by simp [Form.eval])
    rcases Bool.or_eq_true _ _ ▸ hd with hd | hd
    · exact (min_le_left _ _).trans ((Form.eval_le hd).trans (le_max_right _ _))
    · exact (min_le_right _ _).trans ((Form.eval_le hd).trans (le_max_left _ _))

/-- The common indices of a piece and the pieces of a combination, of equal or of opposite sign. -/
def row (sg : Bool) (p : Piece) : Comb → Form
  | [] => ⟨0, 0, 0, 0⟩
  | q :: K => bif sg ^^ (p.neg ^^ q.neg) then row sg p K else (overlap p q).add (row sg p K)

/-- The common indices of the pieces of two combinations, of equal or of opposite sign. -/
def count (sg : Bool) : Comb → Comb → Form
  | [], _ => ⟨0, 0, 0, 0⟩
  | p :: J, K => (row sg p K).add (count sg J K)

/-- The pairing of a piece with a combination. -/
theorem pieceVec_dotProduct {p : Piece} {K : Comb} (h : (K.all fun q => fits p q) = true)
    (hp : p.e.eval a b c ≤ n + 1) :
    (pieceVec a b c p : Fin (n + 1) → ℤ) ⬝ᵥ vec a b c K =
      ((row false p K).eval a b c : ℤ) - (row true p K).eval a b c := by
  induction K with
  | nil => simp [vec, row, Form.eval]
  | cons q K ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [vec, dotProduct_add, ih h.2]
    have := seg_dotProduct (n := n) h.1 hp
    obtain ⟨_ | _, s, e⟩ := p <;> obtain ⟨_ | _, s', e'⟩ := q <;>
      simp only [pieceVec, row, Bool.xor_false, Bool.xor_true,
        Bool.not_true, Bool.not_false, cond_true, cond_false, Form.eval_add, Nat.cast_add,
        neg_dotProduct, dotProduct_neg, neg_neg] at this ⊢ <;> rw [this] <;> ring

/-- **The pairing of two combinations.** -/
theorem vec_dotProduct_vec {J K : Comb} (h : (J.all fun p => K.all fun q => fits p q) = true)
    (hJ : ∀ p ∈ J, p.e.eval a b c ≤ n + 1) :
    (vec a b c J : Fin (n + 1) → ℤ) ⬝ᵥ vec a b c K =
      ((count false J K).eval a b c : ℤ) - (count true J K).eval a b c := by
  induction J with
  | nil => simp [vec, count, Form.eval]
  | cons p J ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [vec, add_dotProduct, ih h.2 fun q hq => hJ q (List.mem_cons_of_mem _ hq),
      pieceVec_dotProduct h.1 (hJ p List.mem_cons_self), count, count, Form.eval_add,
      Form.eval_add]
    push_cast
    ring

end Comb

/-- A number that is the value of a form. -/
class IsForm (a b c t : ℕ) (f : outParam Form) : Prop where
  /-- The value of the form. -/
  eq : f.eval a b c = t

namespace IsForm

variable {a b c s t : ℕ} {f g : Form}

/-- A numeral. -/
instance (k : ℕ) : IsForm a b c (no_index (OfNat.ofNat k)) ⟨k, 0, 0, 0⟩ :=
  ⟨(by simp [Form.eval] : Form.eval a b c ⟨k, 0, 0, 0⟩ = k)⟩

/-- The first parameter. -/
instance : IsForm a b c a ⟨0, 1, 0, 0⟩ := ⟨by simp [Form.eval]⟩

/-- The second parameter. -/
instance : IsForm a b c b ⟨0, 0, 1, 0⟩ := ⟨by simp [Form.eval]⟩

/-- The third parameter. -/
instance : IsForm a b c c ⟨0, 0, 0, 1⟩ := ⟨by simp [Form.eval]⟩

/-- A sum. -/
instance [hs : IsForm a b c s f] [ht : IsForm a b c t g] : IsForm a b c (s + t) (f.add g) :=
  ⟨by rw [Form.eval_add, hs.eq, ht.eq]⟩

end IsForm

/-- A vector that is a combination of segments. -/
class IsComb (a b c : ℕ) {n : ℕ} (x : Fin (n + 1) → ℤ) (J : outParam Comb) : Prop where
  /-- The vector of the combination. -/
  eq : J.vec a b c = x

namespace IsComb

variable {n a b c s t : ℕ} {f g : Form} {x y : Fin (n + 1) → ℤ} {J K : Comb}

/-- A segment. -/
instance [hs : IsForm a b c s f] [ht : IsForm a b c t g] :
    IsComb a b c (seg s t : Fin (n + 1) → ℤ) [⟨false, f, g⟩] :=
  ⟨by rw [← hs.eq, ← ht.eq]; exact add_zero _⟩

/-- A unit vector. -/
instance [ht : IsForm a b c t f] :
    IsComb a b c (unit t : Fin (n + 1) → ℤ) [⟨false, f, f.succ⟩] :=
  ⟨by rw [← seg_self_succ, ← ht.eq, ← Form.eval_succ]; exact add_zero _⟩

/-- A sum. -/
instance [hx : IsComb a b c x J] [hy : IsComb a b c y K] : IsComb a b c (x + y) (J ++ K) :=
  ⟨by rw [Comb.vec_append, hx.eq, hy.eq]⟩

/-- An opposite vector. -/
instance [hx : IsComb a b c x J] : IsComb a b c (-x) J.opp :=
  ⟨by rw [Comb.vec_opp, hx.eq]⟩

/-- A difference. -/
instance [hx : IsComb a b c x J] [hy : IsComb a b c y K] : IsComb a b c (x - y) (J ++ K.opp) :=
  ⟨by rw [Comb.vec_append, Comb.vec_opp, hx.eq, hy.eq, sub_eq_add_neg]⟩

/-- A vector of norm two. -/
instance [ht : IsForm a b c t f] :
    IsComb a b c (stepVec (t + 1) : Fin (n + 1) → ℤ)
      [⟨false, f, f.succ⟩, ⟨true, f.succ, f.succ.succ⟩] :=
  ⟨by
    rw [stepVec, Nat.add_sub_cancel, ← seg_self_succ, ← seg_self_succ, ← ht.eq,
      ← Form.eval_succ, ← Form.eval_succ, sub_eq_add_neg]
    exact congrArg (_ + ·) (add_zero _)⟩

end IsComb

end FurtherProofs.VertexBasis
