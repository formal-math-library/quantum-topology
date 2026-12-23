import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Moves

/-!
# Two changes of the fermion layer

Two changes of the fermion layer of a supercohomology cocycle by coboundaries are one change by
their sum, up to the coboundary of signs.  Changes of the fermion layer commute with those of the
phases, and both are stacks with changes of the zero cocycle.
-/

namespace FurtherProofs.EmergentFermions

open StatementNotions StatementNotions.BitExpr Supercocycle Supersimplex

variable {ι : Type}

set_option maxRecDepth 100000 in
/-- The exponents of the signs of a sum of two changes of the fermion layer. -/
theorem gaugeSign_add {t n : ι → ι → ι → ZMod 2} {β : ι → ι → ι → ι → ZMod 2}
    (k k' : ι → ι → ι → ZMod 2) (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hn : ∀ a b c d, n b c d + n a c d + n a b d + n a b c = 0)
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e) (v : Fin 7 → ι) :
    let E a b c d := k a b c * k' a c d + k b c d * k' a b d +
      (k a b d + k b c d) * coboundaryTwo k' a b c d
    gaugeSign (fun a b c => k a b c + k' a b c) t n β (v 0) (v 1) (v 2) (v 3) (v 4) =
      gaugeSign k' t n β (v 0) (v 1) (v 2) (v 3) (v 4) +
        gaugeSign k t n (fun a b c d => β a b c d + coboundaryTwo k' a b c d)
          (v 0) (v 1) (v 2) (v 3) (v 4) +
        (E (v 1) (v 2) (v 3) (v 4) + E (v 0) (v 2) (v 3) (v 4) + E (v 0) (v 1) (v 3) (v 4) +
          E (v 0) (v 1) (v 2) (v 4) + E (v 0) (v 1) (v 2) (v 3)) := by
  let x : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun p q r _ => t p q r
    | 1 => fun p q r _ => n p q r
    | 2 => β
    | 3 => fun _ => k
    | _ => fun _ => k'
  have h0 := lift_triangle x v 0 ht rfl
  have h1 := lift_triangle x v 1 hn rfl
  have h2 := lift_tetrahedron x v 2 hβ rfl h0 h1
  have h3 (i j l : Fin 7) : lift (k (v i) (v j) (v l)) = eval (values x v) (tuple 3 i j l) :=
    lift_tuple x v 3 i j l
  have h4 (i j l : Fin 7) : lift (k' (v i) (v j) (v l)) = eval (values x v) (tuple 4 i j l) :=
    lift_tuple x v 4 i j l
  have h5 : ∀ a b : ZMod 2, 2 * (2 * lift a) = 2 * (2 * lift b) → a = b := by
    unfold lift
    decide
  refine h5 _ _ ?_
  simp only [gaugeSign, cross, coboundaryTwo, fermionCoboundary, lift_add, lift_mul, h0, h1, h2,
    h3, h4, eval_mul, eval_liftAdd, eval_two]
  exact eval_eq_eval _ _ (by decide +kernel)

/-- Two changes of the fermion layer are one change by their sum, up to a coboundary. -/
theorem gauge_add (k k' : ι → ι → ι → ZMod 2) (x : Supersimplex ι) :
    gauge (fun a b c => k a b c + k' a b c) 0 x =
      rephase (fun a b c d => (-1) ^ (k a b c * k' a c d + k b c d * k' a b d +
        (k a b d + k b c d) * coboundaryTwo k' a b c d).val) (gauge k 0 (gauge k' 0 x)) := by
  ext a b c : 4
  · rfl
  · rfl
  · funext d
    simp only [gauge, change, rephase, coboundaryTwo]
    ring
  · funext d e
    have h1 (u v : ZMod 2) : 2 * (2 * lift u) + 2 * (2 * lift v) = 2 * (2 * lift (u + v)) := by
      revert u v
      unfold lift
      decide
    have h2 (w : ZMod 8) (u : ZMod 2) : w - 2 * (2 * lift u) = w + 2 * (2 * lift u) := by
      revert w u
      unfold lift
      decide
    simp only [gauge, change, rephase, neg_one_pow_val, ← root_add, ← root_sub, mul_assoc,
      Pi.zero_apply, sub_zero, add_zero, h2, h1]
    exact congrArg (fun z => x.phase a b c d e * root (2 * (2 * lift z))) (gaugeSign_add k k'
      (twist_closed x.parity) x.majorana_coboundary x.coboundary_fermion ![a, b, c, d, e, e, e])

variable (F F' : ι → ι → ι → ι → ℂˣ) (k : ι → ι → ι → ZMod 2) (x y : Supersimplex ι)

/-- Two changes of the phases are one. -/
theorem rephase_rephase : rephase F (rephase F' x) = rephase (F * F') x := by
  refine Supersimplex.ext rfl rfl rfl ?_
  funext a b c d e
  refine Additive.ofMul.injective ?_
  simp only [rephase, Pi.mul_apply, ofMul_mul, ofMul_div]
  abel

/-- Changes of the phases and of the fermion layer commute. -/
theorem gauge_rephase : gauge k 0 (rephase F x) =
    rephase F (gauge k 0 x) :=
  Supersimplex.ext rfl rfl rfl
    (funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      mul_right_comm _ _ _)

/-- A change of the phases of a stack. -/
theorem stack_rephase (h : y.parity = x.parity) :
    stack x (rephase F y) h = rephase F (stack x y h) := by
  refine Supersimplex.ext rfl rfl rfl ?_
  funext a b c d e
  simp only [stack, rephase]
  exact (congrArg (· * _) (mul_assoc _ _ _).symm).trans (mul_right_comm _ _ _)

/-- The stack with a change of the zero cocycle is a change of the cocycle. -/
theorem stack_gauge_zeroWith {γ : ι → ι → ZMod 2} (h : γ = x.parity) :
    stack x (gauge k 0 (zeroWith γ)) h = gauge k 0 x := by
  subst h
  refine Supersimplex.ext rfl ?_ ?_ ?_
  · funext a b c
    exact add_zero _
  · funext a b c d
    simp [stack, gauge, change, zeroWith, zero, cupOne]
  · funext a b c d e
    have h (u v : ZMod 2) : 2 * (2 * lift u) + 2 * (2 * lift v) = 2 * (2 * lift (u + v)) := by
      revert u v
      unfold lift
      decide
    simp only [stack, gauge, change, zeroWith, zero, stackRoot, one_mul, mul_assoc,
      ← root_add]
    refine congrArg (fun z => x.phase a b c d e * root z) ?_
    simp only [stackExponent, stackSign, cupOne, gaugeSign, cross, fermionCoboundary, mul_zero,
      zero_mul, add_zero, zero_add, sub_zero, ZMod.val_zero, Nat.cast_zero, Int.cast_zero,
      Pi.zero_apply, h]
    refine congrArg (fun z => 2 * (2 * lift z)) ?_
    ring

end FurtherProofs.EmergentFermions
