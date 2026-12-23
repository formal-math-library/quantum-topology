import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Trivialisation
import Canon.Lemmas.StatementNotions.Supercohomology.Gauge

/-!
# Scalars that compare the data of two cocycles

If a supercohomology cocycle changes by a coboundary, its data as a fermion delooping change by a
monoidal homomorphism. We write down the exponents of the scalars of this homomorphism, for a change
of the fermion layer, of the twist and of the Majorana layer.

## Main definitions

* `FurtherProofs.EmergentFermions.homomorphismSign`: the sign in the law of the scalars.
* `FurtherProofs.EmergentFermions.sourceRoot`, `FurtherProofs.EmergentFermions.targetRoot`: the
  exponents of the factors by which the scalars change with their variables.
* `FurtherProofs.EmergentFermions.gaugeCell`, `FurtherProofs.EmergentFermions.retwistCell`,
  `FurtherProofs.EmergentFermions.majoranaCell`: the exponents of the scalars.
-/

namespace FurtherProofs.EmergentFermions

open StatementNotions StatementNotions.BitExpr Supercocycle Supersimplex

variable {ι : Type}

/-- The exponent of the sign in the law of the scalars of a monoidal homomorphism. -/
def homomorphismSign (r : ι → ι → ZMod 2) (q b : ι → ι → ι → ZMod 2)
    (A B : ι → ι → ι → ι → ZMod 2) (a₀ a₁ a₂ a₃ a₄ : ι) : ZMod 2 :=
  A a₀ a₁ a₂ a₃ * q a₀ a₃ a₄ + q a₁ a₂ a₃ * B a₀ a₁ a₃ a₄ +
    A a₁ a₂ a₃ a₄ * (r a₀ a₁ + q a₀ a₁ a₄) + q a₀ a₁ a₂ * B a₀ a₂ a₃ a₄ +
    q a₀ a₁ a₂ * q a₂ a₃ a₄ + q a₂ a₃ a₄ * (b a₀ a₁ a₂ + B a₀ a₁ a₂ a₄)

/-- The exponent of the change of the source of an associativity cell with its variables. -/
def sourceRoot (r : ι → ι → ZMod 2) (q b : ι → ι → ι → ZMod 2) (e e' : ZMod 2)
    (a₀ a₁ a₂ a₃ : ι) : ZMod 8 :=
  2 * (2 * lift (e' * (q a₀ a₁ a₂ + r a₀ a₁ * e))) +
    pairRoot e' (q a₀ a₂ a₃) (r a₀ a₂) (b a₀ a₁ a₂) +
    2 * (2 * lift (e' * (q a₀ a₁ a₂ + r a₀ a₁ * e) * (r a₀ a₂ + b a₀ a₁ a₂)))

/-- The exponent of the change of the target of an associativity cell with its variables. -/
def targetRoot (r : ι → ι → ZMod 2) (q b : ι → ι → ι → ZMod 2) (A : ι → ι → ι → ι → ZMod 2)
    (e e' : ZMod 2) (a₀ a₁ a₂ a₃ : ι) : ZMod 8 :=
  2 * (2 * lift (e * (A a₀ a₁ a₂ a₃ + q a₁ a₂ a₃) * r a₀ a₁)) +
    (pairRoot e' (q a₁ a₂ a₃) (r a₁ a₂) (r a₀ a₁) +
      pairRoot e' (A a₀ a₁ a₂ a₃) (b a₀ a₁ a₂) (r a₁ a₂ + r a₀ a₁))

/-- The exponent of the sign of the associativity cells for a change of the fermion layer. -/
def gaugeCell (k : ι → ι → ι → ZMod 2) (i : ι → ι → ZMod 2) (t n : ι → ι → ι → ZMod 2)
    (β : ι → ι → ι → ι → ZMod 2) (a b c d : ι) : ZMod 2 :=
  k a b c * (n a c d + k a c d) + k b c d * (n a b d + k a b d) +
    (k a b d + k b c d) * β a b c d +
    i c d * (k a b c + (k a b c + k a c d) * (t a b c + n a b c))

variable {t n : ι → ι → ι → ZMod 2} {β : ι → ι → ι → ι → ZMod 2}

set_option maxRecDepth 100000 in
theorem gaugeCell_coboundary (k : ι → ι → ι → ZMod 2) {i : ι → ι → ZMod 2}
    (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hi : ∀ p q r, n p q r = i q r + i p r + i p q)
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e) (v : Fin 7 → ι) :
    let β' a b c d := β a b c d + coboundaryTwo k a b c d
    let N a b c d := 2 * (2 * lift (gaugeCell k i t n β a b c d))
    2 * (2 * lift (gaugeSign k t n β (v 0) (v 1) (v 2) (v 3) (v 4))) +
        (trivialisationRoot i t n β' (v 0) (v 1) (v 2) (v 3) (v 4) +
          (N (v 0) (v 1) (v 2) (v 3) + N (v 0) (v 1) (v 3) (v 4) + N (v 1) (v 2) (v 3) (v 4))) =
      2 * (2 * lift (homomorphismSign 0 k (fun a b c => t a b c + n a b c) (closedFermion i t n β)
        (closedFermion i t n β') (v 0) (v 1) (v 2) (v 3) (v 4))) +
        (trivialisationRoot i t n β (v 0) (v 1) (v 2) (v 3) (v 4) +
          (N (v 0) (v 2) (v 3) (v 4) + N (v 0) (v 1) (v 2) (v 4))) := by
  let x : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun p q r _ => t p q r
    | 1 => fun p q r _ => n p q r
    | 2 => fun p q _ _ => i p q
    | 3 => β
    | _ => fun _ => k
  have hn (a b c d : ι) : n b c d + n a c d + n a b d + n a b c = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp only [hi]
    linear_combination (i a b + i a c + i a d + i b c + i b d + i c d) * h2
  have h0 := lift_triangle x v 0 ht rfl
  have h1 := lift_triangle x v 1 hn rfl
  have h2 := lift_edge x v 1 2 hi rfl rfl
  have h3 := lift_tetrahedron x v 3 hβ rfl h0 h1
  have h4 (i j l : Fin 7) : lift (k (v i) (v j) (v l)) = eval (values x v) (tuple 4 i j l) :=
    lift_tuple x v 4 i j l
  simp only [gaugeSign, gaugeCell, homomorphismSign, cross, coboundaryTwo, trivialisationRoot,
    closedFermion, fermionCoboundary, Pi.zero_apply, zero_add,
    lift_add, lift_mul, h0, h1, h2, h3, h4, sub_eq_add_neg, eval_add, eval_mul, eval_neg, eval_two,
    eval_liftAdd]
  exact eval_eq_eval _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
theorem gaugeCell_shift (k : ι → ι → ι → ZMod 2) {i i' : ι → ι → ZMod 2} {f : ι → ZMod 2}
    (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hi : ∀ p q r, n p q r = i q r + i p r + i p q) (hi' : ∀ p q, i' p q = i p q + (f p + f q))
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e) (v : Fin 7 → ι) :
    let β' a b c d := β a b c d + coboundaryTwo k a b c d
    let b a₀ a₁ a₂ := t a₀ a₁ a₂ + n a₀ a₁ a₂
    let e := f (v 1) + f (v 2)
    let e' := f (v 2) + f (v 3)
    2 * (2 * lift (gaugeCell k i' t n β (v 0) (v 1) (v 2) (v 3))) +
        sourceRoot 0 k b e e' (v 0) (v 1) (v 2) (v 3) =
      2 * (2 * lift (gaugeCell k i t n β (v 0) (v 1) (v 2) (v 3))) +
        targetRoot 0 k b (closedFermion i t n β') e e' (v 0) (v 1) (v 2) (v 3) := by
  let x : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun p q r _ => t p q r
    | 1 => fun p q r _ => n p q r
    | 2 => fun p q _ _ => i p q
    | 3 => β
    | 4 => fun _ => k
    | _ => fun _ p _ _ => f p
  have hn (a b c d : ι) : n b c d + n a c d + n a b d + n a b c = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp only [hi]
    linear_combination (i a b + i a c + i a d + i b c + i b d + i c d) * h2
  have h0 := lift_triangle x v 0 ht rfl
  have h1 := lift_triangle x v 1 hn rfl
  have h2 := lift_edge x v 1 2 hi rfl rfl
  have h3 := lift_tetrahedron x v 3 hβ rfl h0 h1
  have h4 (i j l : Fin 7) : lift (k (v i) (v j) (v l)) = eval (values x v) (tuple 4 i j l) :=
    lift_tuple x v 4 i j l
  have h5 (j : Fin 7) : lift (f (v j)) = eval (values x v) (tuple 5 j 0 0) :=
    lift_tuple x v 5 j 0 0
  have h6 : lift 0 = 0 := rfl
  simp only [gaugeCell, sourceRoot, targetRoot, pairRoot, coboundaryTwo, closedFermion, hi',
    Pi.zero_apply, zero_add, zero_mul, mul_zero, h6, add_zero, neg_zero,
    lift_add, lift_mul, h0, h1, h2, h3, h4, h5, sub_eq_add_neg, eval_add, eval_mul,
    eval_two, eval_liftAdd]
  exact eval_eq_eval _ _ (by decide +kernel)

/-- The exponent of the scalars of the associativity cells for a change of the twist. -/
def retwistCell (r i : ι → ι → ZMod 2) (t n : ι → ι → ι → ZMod 2)
    (β : ι → ι → ι → ι → ZMod 2) (a b c d : ι) : ZMod 8 :=
  2 * (2 * lift ((r a b * i b d + r b c * i c d) * (β a b c d + r a b * n b c d) +
      r a b * n b c d * (n a b c + n a c d) +
      (r a b * i b c + r a b * i b c * (t a b c + n a b c + r a c)) * i c d)) +
    2 * (lift (i c d) * (lift (r a c * (t a b c + n a b c)) - lift (r a b * r b c) -
      lift ((r a b + r b c) * (t a b c + n a b c + (r b c + r a c + r a b))))) -
    lift (r a b * n b c d)

set_option maxRecDepth 100000 in
theorem retwistCell_coboundary (r : ι → ι → ZMod 2) {i : ι → ι → ZMod 2}
    (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hi : ∀ p q r, n p q r = i q r + i p r + i p q)
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e) (v : Fin 7 → ι) :
    let t' a b c := t a b c + (r b c + r a c + r a b)
    let β' a b c d := β a b c d + r a b * n b c d
    let N := retwistCell r i t n β
    retwistRoot r t n β (v 0) (v 1) (v 2) (v 3) (v 4) +
        (trivialisationRoot i t' n β' (v 0) (v 1) (v 2) (v 3) (v 4) +
          (N (v 0) (v 1) (v 2) (v 3) + N (v 0) (v 1) (v 3) (v 4) + N (v 1) (v 2) (v 3) (v 4))) =
      2 * (2 * lift (homomorphismSign r (fun a b c => r a b * i b c)
        (fun a b c => t' a b c + n a b c) (closedFermion i t n β)
        (closedFermion i t' n β') (v 0) (v 1) (v 2) (v 3) (v 4))) +
        (trivialisationRoot i t n β (v 0) (v 1) (v 2) (v 3) (v 4) +
          (N (v 0) (v 2) (v 3) (v 4) + N (v 0) (v 1) (v 2) (v 4))) := by
  let x : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun p q r _ => t p q r
    | 1 => fun p q r _ => n p q r
    | 2 => fun p q _ _ => i p q
    | 3 => β
    | _ => fun _ p q _ => r p q
  have hn (a b c d : ι) : n b c d + n a c d + n a b d + n a b c = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp only [hi]
    linear_combination (i a b + i a c + i a d + i b c + i b d + i c d) * h2
  have h0 := lift_triangle x v 0 ht rfl
  have h1 := lift_triangle x v 1 hn rfl
  have h2 := lift_edge x v 1 2 hi rfl rfl
  have h3 := lift_tetrahedron x v 3 hβ rfl h0 h1
  have h4 (i j : Fin 7) : lift (r (v i) (v j)) = eval (values x v) (tuple 4 i j 0) :=
    lift_tuple x v 4 i j 0
  simp only [retwistRoot, retwistCell, homomorphismSign, cross, trivialisationRoot,
    closedFermion, fermionCoboundary,
    lift_add, lift_mul, h0, h1, h2, h3, h4, sub_eq_add_neg, eval_add, eval_mul, eval_neg, eval_two,
    eval_liftAdd]
  exact eval_eq_eval _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
theorem retwistCell_shift (r : ι → ι → ZMod 2) {i i' : ι → ι → ZMod 2} {f : ι → ZMod 2}
    (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hi : ∀ p q r, n p q r = i q r + i p r + i p q) (hi' : ∀ p q, i' p q = i p q + (f p + f q))
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e) (v : Fin 7 → ι) :
    let t' a b c := t a b c + (r b c + r a c + r a b)
    let β' a b c d := β a b c d + r a b * n b c d
    let q a b c := r a b * i b c
    let e := f (v 1) + f (v 2)
    let e' := f (v 2) + f (v 3)
    retwistCell r i' t n β (v 0) (v 1) (v 2) (v 3) +
        sourceRoot r q (fun a b c => t a b c + n a b c) e e' (v 0) (v 1) (v 2) (v 3) =
      retwistCell r i t n β (v 0) (v 1) (v 2) (v 3) +
        targetRoot r q (fun a b c => t' a b c + n a b c) (closedFermion i t' n β') e e'
          (v 0) (v 1) (v 2) (v 3) := by
  let x : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun p q r _ => t p q r
    | 1 => fun p q r _ => n p q r
    | 2 => fun p q _ _ => i p q
    | 3 => β
    | 4 => fun _ p q _ => r p q
    | _ => fun _ p _ _ => f p
  have hn (a b c d : ι) : n b c d + n a c d + n a b d + n a b c = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp only [hi]
    linear_combination (i a b + i a c + i a d + i b c + i b d + i c d) * h2
  have h0 := lift_triangle x v 0 ht rfl
  have h1 := lift_triangle x v 1 hn rfl
  have h2 := lift_edge x v 1 2 hi rfl rfl
  have h3 := lift_tetrahedron x v 3 hβ rfl h0 h1
  have h4 (i j : Fin 7) : lift (r (v i) (v j)) = eval (values x v) (tuple 4 i j 0) :=
    lift_tuple x v 4 i j 0
  have h5 (j : Fin 7) : lift (f (v j)) = eval (values x v) (tuple 5 j 0 0) :=
    lift_tuple x v 5 j 0 0
  simp only [retwistCell, sourceRoot, targetRoot, pairRoot, closedFermion, hi',
    lift_add, lift_mul, h0, h1, h2, h3, h4, h5, sub_eq_add_neg, eval_add, eval_mul, eval_neg,
    eval_two, eval_liftAdd]
  exact eval_eq_eval _ _ (by decide +kernel)

/-- The exponent of the scalars of the associativity cells for a change of the Majorana layer. -/
def majoranaCell (s i : ι → ι → ZMod 2) (t n : ι → ι → ι → ZMod 2)
    (β : ι → ι → ι → ι → ZMod 2) (a b c d : ι) : ZMod 8 :=
  let m a b c := n a b c + twist s a b c
  let β' a b c d := β a b c d + (t a b c + twist s a b c) * s c d + cupOne (twist s) n a b c d
  let A' a b c d := β' a b c d + (t a b c + m a b c) * (i c d + s c d)
  2 * (2 * lift (s a b * i b c * (A' a b c d + (s b c * i c d + s b d * n b c d)) +
      i c d * ((s a b + s b c) * (A' a b c d + (t a b c + m a b c)) + s a b * s b d * n b c d) +
      (s a c * n a b c + s a d * n a c d) * (β a b c d + (t a b c + n a b c) * i c d) +
      (s a d + s c d * n a b c) * β a b c d + (n a b d + n b c d) * (β a b c d + β' a b c d) +
      n b c d * m b c d * twist s a b d + n a b c * m a b c * twist s a c d)) +
    2 * (lift (i c d) * (lift (s a c * (t a b c + n a b c)) - lift (s a b * s b c) -
      lift ((s a b + s b c) * (t a b c + m a b c))) +
      (lift (s c d * n a b c) - lift (s c d * n a b c * (t a b c + m a b c)) +
        (lift (s a d * n a b d * n b c d) - lift (s a d * n a b c * n a c d)))) -
    lift (s a b * n b c d)

set_option maxRecDepth 100000 in
theorem majoranaCell_coboundary (s : ι → ι → ZMod 2) {i : ι → ι → ZMod 2}
    (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hi : ∀ p q r, n p q r = i q r + i p r + i p q)
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e) (v : Fin 7 → ι) :
    let n' a b c := n a b c + twist s a b c
    let γ a b c d := (t a b c + twist s a b c) * s c d
    let β' a b c d := β a b c d + γ a b c d + cupOne (twist s) n a b c d
    let i' a b := i a b + s a b
    let N := majoranaCell s i t n β
    stackRoot t n (twist s) β γ (v 0) (v 1) (v 2) (v 3) (v 4) -
        trivialisationRoot s t (twist s) γ (v 0) (v 1) (v 2) (v 3) (v 4) +
        (trivialisationRoot i' t n' β' (v 0) (v 1) (v 2) (v 3) (v 4) +
          (N (v 0) (v 1) (v 2) (v 3) + N (v 0) (v 1) (v 3) (v 4) + N (v 1) (v 2) (v 3) (v 4))) =
      2 * (2 * lift (homomorphismSign s (fun a b c => s a b * i b c + s a c * n a b c)
        (fun a b c => t a b c + n' a b c) (closedFermion i t n β)
        (closedFermion i' t n' β') (v 0) (v 1) (v 2) (v 3) (v 4))) +
        (trivialisationRoot i t n β (v 0) (v 1) (v 2) (v 3) (v 4) +
          (N (v 0) (v 2) (v 3) (v 4) + N (v 0) (v 1) (v 2) (v 4))) := by
  let x : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun p q r _ => t p q r
    | 1 => fun p q r _ => n p q r
    | 2 => fun p q _ _ => i p q
    | 3 => β
    | _ => fun _ p q _ => s p q
  have hn (a b c d : ι) : n b c d + n a c d + n a b d + n a b c = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp only [hi]
    linear_combination (i a b + i a c + i a d + i b c + i b d + i c d) * h2
  have h0 := lift_triangle x v 0 ht rfl
  have h1 := lift_triangle x v 1 hn rfl
  have h2 := lift_edge x v 1 2 hi rfl rfl
  have h3 := lift_tetrahedron x v 3 hβ rfl h0 h1
  have h4 (i j : Fin 7) : lift (s (v i) (v j)) = eval (values x v) (tuple 4 i j 0) :=
    lift_tuple x v 4 i j 0
  simp only [stackRoot, intCast_stackExponent, stackSign, cross, cupOne, majoranaCell, twist,
    homomorphismSign, trivialisationRoot, closedFermion, fermionCoboundary,
    lift_add, lift_mul, h0, h1, h2, h3, h4, sub_eq_add_neg, eval_add, eval_mul, eval_neg, eval_two,
    eval_liftAdd]
  exact eval_eq_eval _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
theorem majoranaCell_shift (s : ι → ι → ZMod 2) {i i' : ι → ι → ZMod 2} {f : ι → ZMod 2}
    (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hi : ∀ p q r, n p q r = i q r + i p r + i p q) (hi' : ∀ p q, i' p q = i p q + (f p + f q))
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e) (v : Fin 7 → ι) :
    let n' a b c := n a b c + twist s a b c
    let γ a b c d := (t a b c + twist s a b c) * s c d
    let β' a b c d := β a b c d + γ a b c d + cupOne (twist s) n a b c d
    let q a b c := s a b * i b c + s a c * n a b c
    let e := f (v 1) + f (v 2)
    let e' := f (v 2) + f (v 3)
    majoranaCell s i' t n β (v 0) (v 1) (v 2) (v 3) +
        sourceRoot s q (fun a b c => t a b c + n a b c) e e' (v 0) (v 1) (v 2) (v 3) =
      majoranaCell s i t n β (v 0) (v 1) (v 2) (v 3) +
        targetRoot s q (fun a b c => t a b c + n' a b c)
          (closedFermion (fun a b => i a b + s a b) t n' β') e e' (v 0) (v 1) (v 2) (v 3) := by
  let x : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun p q r _ => t p q r
    | 1 => fun p q r _ => n p q r
    | 2 => fun p q _ _ => i p q
    | 3 => β
    | 4 => fun _ p q _ => s p q
    | _ => fun _ p _ _ => f p
  have hn (a b c d : ι) : n b c d + n a c d + n a b d + n a b c = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp only [hi]
    linear_combination (i a b + i a c + i a d + i b c + i b d + i c d) * h2
  have h0 := lift_triangle x v 0 ht rfl
  have h1 := lift_triangle x v 1 hn rfl
  have h2 := lift_edge x v 1 2 hi rfl rfl
  have h3 := lift_tetrahedron x v 3 hβ rfl h0 h1
  have h4 (i j : Fin 7) : lift (s (v i) (v j)) = eval (values x v) (tuple 4 i j 0) :=
    lift_tuple x v 4 i j 0
  have h5 (j : Fin 7) : lift (f (v j)) = eval (values x v) (tuple 5 j 0 0) :=
    lift_tuple x v 5 j 0 0
  simp only [majoranaCell, cupOne, twist, sourceRoot, targetRoot, pairRoot, closedFermion, hi',
    lift_add, lift_mul, h0, h1, h2, h3, h4, h5, sub_eq_add_neg, eval_add, eval_mul, eval_neg,
    eval_two, eval_liftAdd]
  exact eval_eq_eval _ _ (by decide +kernel)

section Normal

variable {i s : ι → ι → ZMod 2} (hs : ∀ a, s a a = 0) (hi : ∀ a, i a a = 0)
  (ht : ∀ a b, t a a b = 0 ∧ t a b b = 0) (hn : ∀ a b, n a a b = 0 ∧ n a b b = 0)
  (hβ : ∀ a b c, β a a b c = 0 ∧ β a b b c = 0 ∧ β a b c c = 0)
include hs hi ht hn hβ

theorem retwistCell_self (a b c : ι) : retwistCell s i t n β a a b c = 0 ∧
    retwistCell s i t n β a b b c = 0 ∧ retwistCell s i t n β a b c c = 0 := by
  have h0 : lift 0 = 0 := rfl
  simp [retwistCell, hs, hi, ht, hn, hβ, h0, CharTwo.add_self_eq_zero]

theorem majoranaCell_self (a b c : ι) : majoranaCell s i t n β a a b c = 0 ∧
    majoranaCell s i t n β a b b c = 0 ∧ majoranaCell s i t n β a b c c = 0 := by
  have h0 : lift 0 = 0 := rfl
  simp [majoranaCell, cupOne, twist, hs, hi, ht, hn, hβ, h0, CharTwo.add_self_eq_zero]

end Normal

end FurtherProofs.EmergentFermions
