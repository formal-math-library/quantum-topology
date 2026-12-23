/-
Identities between elements with braid relations, decided by reversing words.
-/
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Group

/-!
# Reversing words

Let the elements `x i` of a group satisfy some braid relations and some commutation relations. A
quotient `u⁻¹ v` of two products of them is a quotient `v' u'⁻¹` the other way round: the relation
of the first letters `s` of `u` and `t` of `v` says what `s⁻¹ t` is, and one goes on. A word that
becomes empty in this way is one in the group; if the relations are those of an Artin group of
finite type, then every word that is one there becomes empty (Dehornoy, Brieskorn and Saito).

## Main definitions

* `Published2.Links.Wajnryb.HasPattern m x`: the family `x` has the relations of the pattern `m`.
* `Published2.Links.Wajnryb.reverse`: the reversed quotient.
* `Published2.Links.Wajnryb.vanishes`: the word becomes empty.

## Main result

* `Published2.Links.Wajnryb.HasPattern.lift_eq`: if the quotient of two words becomes empty, they
  have the same value on every family with the relations.
-/

namespace Published2.Links.Wajnryb

variable {G : Type*} [Group G] {m : ℕ → ℕ → Option Bool} {x : ℕ → G}

/-- The elements `x i` and `x j` satisfy the braid relation if `m i j` is `true` and commute if it
is `false`; of other pairs nothing is said. -/
def HasPattern (m : ℕ → ℕ → Option Bool) (x : ℕ → G) : Prop :=
  ∀ i j, (m i j = some true → x i * x j * x i = x j * x i * x j) ∧
    (m i j = some false → Commute (x i) (x j))

/-- Words `v'` and `u'` with `u⁻¹ v = v' u'⁻¹`, found in at most `k` nested steps. -/
def reverse (m : ℕ → ℕ → Option Bool) : ℕ → List ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, _, _ => none
  | _ + 1, [], v => some (v, [])
  | _ + 1, s :: u, [] => some ([], s :: u)
  | k + 1, s :: u, t :: v =>
    bif s.beq t then reverse m k u v else
      (m s t).bind fun b =>
        (reverse m k u (bif b then [t, s] else [t])).bind fun p =>
          (reverse m k (bif b then [s, t] else [s]) v).bind fun q =>
            (reverse m k p.2 q.1).map fun r => (p.1 ++ r.1, q.2 ++ r.2)

/-- Words `p` and `q` with `w = p q⁻¹`. -/
def quotient (m : ℕ → ℕ → Option Bool) (k : ℕ) : List (ℕ × Bool) → Option (List ℕ × List ℕ)
  | [] => some ([], [])
  | (s, b) :: w => (quotient m k w).bind fun p =>
      bif b then some (s :: p.1, p.2) else
        (reverse m k [s] p.1).map fun r => (r.1, p.2 ++ r.2)

/-- The word becomes empty by reversing. -/
def vanishes (m : ℕ → ℕ → Option Bool) (k : ℕ) (w : List (ℕ × Bool)) : Bool :=
  match quotient m k w with
  | none => false
  | some (p, q) => match reverse m k p q with
    | some ([], []) => true
    | _ => false

namespace HasPattern

variable (hx : HasPattern m x)
include hx

/-- Reversing does not change the value of a quotient. -/
theorem inv_mul_eq_of_reverse {k : ℕ} {u v : List ℕ} {p : List ℕ × List ℕ}
    (h : reverse m k u v = some p) :
    (u.map x).prod⁻¹ * (v.map x).prod = (p.1.map x).prod * (p.2.map x).prod⁻¹ := by
  induction k generalizing u v p with
  | zero => simp [reverse] at h
  | succ k ih =>
    match u, v with
    | [], v => simp only [reverse, Option.some.injEq] at h; subst h; simp
    | s :: u, [] => simp only [reverse, Option.some.injEq] at h; subst h; simp
    | s :: u, t :: v =>
      rw [reverse] at h
      cases hst : s.beq t with
      | true =>
        rw [hst, cond_true] at h
        have := ih h
        obtain rfl := Nat.eq_of_beq_eq_true hst
        simpa [mul_assoc] using this
      | false =>
        rw [hst, cond_false] at h
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨b, hb, a, ha, c, hc, r, hr, rfl⟩ := h
        have ea := ih ha
        have ec := ih hc
        have er := ih hr
        have key : (x s)⁻¹ * x t = ((bif b then [t, s] else [t]).map x).prod *
            ((bif b then [s, t] else [s]).map x).prod⁻¹ := by
          cases b with
          | true =>
            have := (hx s t).1 hb
            simp only [cond_true, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
              mul_one, mul_inv_rev]
            rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, this]
            group
          | false =>
            have := (hx s t).2 hb
            simp only [cond_false, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
              mul_one]
            exact this.inv_left.eq
        simp only [List.map_cons, List.prod_cons, List.map_append, List.prod_append, mul_inv_rev]
        calc _ = (u.map x).prod⁻¹ * ((x s)⁻¹ * x t) * (v.map x).prod := by group
          _ = ((u.map x).prod⁻¹ * ((bif b then [t, s] else [t]).map x).prod) *
              (((bif b then [s, t] else [s]).map x).prod⁻¹ * (v.map x).prod) := by rw [key]; group
          _ = (a.1.map x).prod * ((a.2.map x).prod⁻¹ * (c.1.map x).prod) *
              (c.2.map x).prod⁻¹ := by rw [ea, ec]; group
          _ = _ := by rw [er]; group

/-- The value of a word is that of its quotient. -/
theorem prod_eq_of_quotient {k : ℕ} {w : List (ℕ × Bool)} {p : List ℕ × List ℕ}
    (h : quotient m k w = some p) :
    FreeGroup.lift x (FreeGroup.mk w) = (p.1.map x).prod * (p.2.map x).prod⁻¹ := by
  induction w generalizing p with
  | nil => simp only [quotient, Option.some.injEq] at h; subst h; simp
  | cons a w ih =>
    obtain ⟨s, b⟩ := a
    simp only [quotient, Option.bind_eq_some_iff] at h
    obtain ⟨q, hq, h⟩ := h
    have hw := ih hq
    rw [FreeGroup.lift_mk] at hw ⊢
    cases b with
    | true =>
      simp only [cond_true, Option.some.injEq] at h
      subst h
      simp [hw, mul_assoc]
    | false =>
      simp only [cond_false, Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      have := hx.inv_mul_eq_of_reverse hr
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
      simp only [List.map_cons, List.prod_cons, cond_false, hw, List.map_append, List.prod_append,
        mul_inv_rev, ← mul_assoc, this]

/-- **Two words whose quotient becomes empty have the same value** on every family with the
relations. -/
theorem lift_eq {w w' : FreeGroup ℕ} {k : ℕ} (h : vanishes m k (w * w'⁻¹).toWord = true) :
    FreeGroup.lift x w = FreeGroup.lift x w' := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← FreeGroup.mk_toWord (x := w * w'⁻¹)]
  unfold vanishes at h
  split at h
  · simp at h
  · next p q hpq =>
    split at h
    · next hr =>
      rw [hx.prod_eq_of_quotient hpq]
      have := hx.inv_mul_eq_of_reverse hr
      simp only [List.map_nil, List.prod_nil, inv_one, mul_one, inv_mul_eq_one] at this
      rw [this, mul_inv_cancel]
    · simp at h

end HasPattern

end Published2.Links.Wajnryb
