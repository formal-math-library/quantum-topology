import Canon.Lemmas.StatementNotions.Supercohomology.Closed

/-!
# The phases of a cocycle whose Majorana layer is a coboundary

When the Majorana layer `n` of a supercohomology cocycle is the coboundary of a cochain `i`, the
fermion layer can be changed to a cocycle `a`, and the phases have an explicit correction, after
which they bound the sign of `a ∪₁ a + b ∪ a`, where `b` is the sum of the twist and `n`.
-/

namespace FurtherProofs.EmergentFermions

open StatementNotions StatementNotions.BitExpr Supercocycle Supersimplex

variable {ι : Type} {t n : ι → ι → ι → ZMod 2} {β : ι → ι → ι → ι → ZMod 2}

/-- The fermion layer made a cocycle by a cochain whose coboundary is the Majorana layer. -/
def closedFermion (i : ι → ι → ZMod 2) (t n : ι → ι → ι → ZMod 2) (β : ι → ι → ι → ι → ZMod 2)
    (a b c d : ι) : ZMod 2 :=
  β a b c d + (t a b c + n a b c) * i c d

/-- The exponent of the correction of the phases by a cochain whose coboundary is the Majorana
layer. -/
def trivialisationRoot (i : ι → ι → ZMod 2) (t n : ι → ι → ι → ZMod 2)
    (β : ι → ι → ι → ι → ZMod 2) (a b c d e : ι) : ZMod 8 :=
  2 * (2 * lift (n a d e * β a b c d + n a b e * β b c d e +
      n a c e * (t a b c + n a b c) * n c d e + i c e * (t a b c + n a b c) * β a c d e +
      i d e * (closedFermion i t n β a b c d +
        closedFermion i t n β a b c d * (t a b d + n a b d + (t b c d + n b c d)) +
        (t b c d + n b c d) * β a b d e))) +
    2 * (lift (i d e) * (lift ((t a b d + n a b d) * (t b c d + n b c d)) -
      lift ((t a b c + n a b c) * (t a c d + n a c d)))) -
    lift ((t a b c + n a b c) * n c d e)

/-- The value of a cochain of degree one on an edge, where `c` is its coboundary and `d` holds its
values on the edges at the first vertex. -/
def edge (c d : ℕ) : Fin 7 → Fin 7 → BitExpr
  | 0, j => tuple d j 0 0
  | i, j => BitExpr.liftAdd (tuple c i j 0) (BitExpr.liftAdd (tuple d j 0 0) (tuple d i 0 0))

theorem lift_edge (x : ℕ → ι → ι → ι → ι → ZMod 2) (v : Fin 7 → ι) (c d : ℕ) {i : ι → ι → ZMod 2}
    (hi : ∀ p q r, n p q r = i q r + i p r + i p q) (hx : x c = fun p q r _ => n p q r)
    (hy : x d = fun p q _ _ => i p q) (j k : Fin 7) :
    lift (i (v j) (v k)) = eval (values x v) (edge c d j k) := by
  have h (j : Fin 7) : lift (i (v 0) (v j)) = eval (values x v) (tuple d j 0 0) := by
    rw [← lift_tuple, hy]
  have h' (j k : Fin 7) : lift (n (v 0) (v j) (v k)) = eval (values x v) (tuple c j k 0) := by
    rw [← lift_tuple, hx]
  unfold edge
  split
  · exact h k
  · have h1 := hi (v 0) (v j) (v k)
    have h2 : i (v j) (v k) = n (v 0) (v j) (v k) + (i (v 0) (v k) + i (v 0) (v j)) := by
      have h3 : (2 : ZMod 2) = 0 := rfl
      rw [h1]
      linear_combination -(i (v 0) (v k) + i (v 0) (v j)) * h3
    rw [h2, lift_add, lift_add, h, h, h']
    rfl

set_option maxRecDepth 100000 in
/-- The corrected phases bound the sign of `a ∪₁ a + b ∪ a`. -/
theorem trivialisationRoot_coboundary {i : ι → ι → ZMod 2}
    (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hi : ∀ p q r, n p q r = i q r + i p r + i p q)
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e) (v : Fin 7 → ι) :
    let N := trivialisationRoot i t n β
    let A := closedFermion i t n β
    exponent t β (fermionCoboundary t n) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) +
      (N (v 1) (v 2) (v 3) (v 4) (v 5) - N (v 0) (v 2) (v 3) (v 4) (v 5) +
        N (v 0) (v 1) (v 3) (v 4) (v 5) - N (v 0) (v 1) (v 2) (v 4) (v 5) +
        N (v 0) (v 1) (v 2) (v 3) (v 5) - N (v 0) (v 1) (v 2) (v 3) (v 4)) =
      2 * (2 * lift (cupOneSelf A (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) +
        (t (v 0) (v 1) (v 2) + n (v 0) (v 1) (v 2)) * A (v 2) (v 3) (v 4) (v 5))) := by
  let x : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun p q r _ => t p q r
    | 1 => fun p q r _ => n p q r
    | 2 => fun p q _ _ => i p q
    | _ => β
  have hn (a b c d : ι) : n b c d + n a c d + n a b d + n a b c = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp only [hi]
    linear_combination (i a b + i a c + i a d + i b c + i b d + i c d) * h2
  have h0 := lift_triangle x v 0 ht rfl
  have h1 := lift_triangle x v 1 hn rfl
  have h2 := lift_edge x v 1 2 hi rfl rfl
  have h3 := lift_tetrahedron x v 3 hβ rfl h0 h1
  simp only [trivialisationRoot, closedFermion, exponent, cupOneSelf, cupTwo, fermionCoboundary,
    lift_add, lift_mul, h0, h1, h2, h3, sub_eq_add_neg, eval_add, eval_mul, eval_neg, eval_two,
    eval_liftAdd]
  exact eval_eq_eval _ _ (by decide +kernel)

/-- The exponent of the scalar by which the crossings of two lines differ from that of their
product. -/
def pairRoot (e a b b' : ZMod 2) : ZMod 8 := 2 * (2 * lift (e * a * b')) - 2 * lift (e * b * b')

set_option maxRecDepth 100000 in
/-- The change of the correction with the cochain. -/
theorem trivialisationRoot_shift {i i' : ι → ι → ZMod 2} {f : ι → ZMod 2}
    (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hi : ∀ p q r, n p q r = i q r + i p r + i p q) (hi' : ∀ p q, i' p q = i p q + (f p + f q))
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e) (v : Fin 7 → ι) :
    let A := closedFermion i t n β
    let b p q r := t p q r + n p q r
    let e := f (v 2) + f (v 3)
    let e' := f (v 3) + f (v 4)
    let a := A (v 0) (v 1) (v 2) (v 3) + b (v 0) (v 1) (v 2) * e
    trivialisationRoot i' t n β (v 0) (v 1) (v 2) (v 3) (v 4) +
        (2 * (2 * lift (e' * a)) +
          pairRoot e' (A (v 0) (v 1) (v 3) (v 4)) (b (v 0) (v 1) (v 3)) (b (v 1) (v 2) (v 3)) +
          2 * (2 * lift (e' * a * (b (v 0) (v 1) (v 3) + b (v 1) (v 2) (v 3))))) =
      trivialisationRoot i t n β (v 0) (v 1) (v 2) (v 3) (v 4) +
        (2 * (2 * lift (e * A (v 0) (v 2) (v 3) (v 4) * b (v 0) (v 1) (v 2))) +
          pairRoot e' (A (v 0) (v 2) (v 3) (v 4)) (b (v 0) (v 2) (v 3)) (b (v 0) (v 1) (v 2))) := by
  let x : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun p q r _ => t p q r
    | 1 => fun p q r _ => n p q r
    | 2 => fun p q _ _ => i p q
    | 3 => β
    | _ => fun _ p _ _ => f p
  have hn (a b c d : ι) : n b c d + n a c d + n a b d + n a b c = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp only [hi]
    linear_combination (i a b + i a c + i a d + i b c + i b d + i c d) * h2
  have h0 := lift_triangle x v 0 ht rfl
  have h1 := lift_triangle x v 1 hn rfl
  have h2 := lift_edge x v 1 2 hi rfl rfl
  have h3 := lift_tetrahedron x v 3 hβ rfl h0 h1
  have h4 (j : Fin 7) : lift (f (v j)) = eval (values x v) (tuple 4 j 0 0) :=
    lift_tuple x v 4 j 0 0
  simp only [trivialisationRoot, closedFermion, pairRoot, hi', lift_add, lift_mul, h0, h1, h2, h3,
    h4, sub_eq_add_neg, eval_add, eval_mul, eval_neg, eval_two, eval_liftAdd]
  exact eval_eq_eval _ _ (by decide +kernel)

end FurtherProofs.EmergentFermions
