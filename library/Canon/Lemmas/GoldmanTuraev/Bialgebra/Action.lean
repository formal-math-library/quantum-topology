/-
The action of classes on the free group by the double bracket of the gap formulas.
-/
import Canon.Lemmas.GoldmanTuraev.Gap.Jacobi
import Mathlib.Tactic.LinearCombination

/-!
# The action of classes on the free group

Multiplying the two entries of the double bracket makes every class a derivation `σ_c` of the free
group.  The value of the triple bracket makes this action compatible with the double bracket.

## Main definitions and results

* `GoldmanTuraev.Gap.classAction`: the derivation `σ_c`.
* `GoldmanTuraev.Gap.classAction_doubleBracket`: `(σ_c ⊗ 1 + 1 ⊗ σ_c) D = D(σ_c, ·) + D(·, σ_c)`.
* `GoldmanTuraev.Gap.classAction_of_left`, `GoldmanTuraev.Gap.classBracket_of_right`: a generator
  acts trivially and its class is central.
-/

open FreeGroup (of)

noncomputable section

namespace GoldmanTuraev.Gap

section Spread

variable (K : Type*) [Field K] {α β δ : Type*}

/-- The linear extension of a map with values in formal sums. -/
abbrev spread (f : α → β →₀ K) : (α →₀ K) →ₗ[K] (β →₀ K) := Finsupp.linearCombination K f

variable {K}

theorem spread_single (f : α → β →₀ K) (a : α) (r : K) :
    spread K f (Finsupp.single a r) = r • f a :=
  Finsupp.linearCombination_single _ _ _

theorem spread_push (f : β → δ →₀ K) (g : α → β) (u : α →₀ K) :
    spread K f (push K g u) = spread K (fun a => f (g a)) u :=
  Finsupp.linearCombination_mapDomain _ _ _

theorem push_spread (g : β → δ) (f : α → β →₀ K) (u : α →₀ K) :
    push K g (spread K f u) = spread K (fun a => push K g (f a)) u :=
  Finsupp.apply_linearCombination _ _ _ _

theorem spread_spread (g : β → δ →₀ K) (f : α → β →₀ K) (u : α →₀ K) :
    spread K g (spread K f u) = spread K (fun a => spread K g (f a)) u :=
  Finsupp.apply_linearCombination _ _ _ _

theorem spread_add (f g : α → β →₀ K) (u : α →₀ K) :
    spread K (fun a => f a + g a) u = spread K f u + spread K g u := by
  simp only [Finsupp.linearCombination_apply, smul_add, Finsupp.sum_add]

theorem spread_neg (f : α → β →₀ K) (u : α →₀ K) :
    spread K (fun a => -f a) u = -spread K f u := by
  simp only [Finsupp.linearCombination_apply, smul_neg, Finsupp.sum_neg]

theorem spread_sub (f g : α → β →₀ K) (u : α →₀ K) :
    spread K (fun a => f a - g a) u = spread K f u - spread K g u := by
  simp only [sub_eq_add_neg, spread_add, spread_neg]

theorem spread_smul (r : K) (f : α → β →₀ K) (u : α →₀ K) :
    spread K (fun a => r • f a) u = r • spread K f u := by
  simp only [Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_comm r]

theorem spread_zero (u : α →₀ K) : spread K (fun _ : α => (0 : β →₀ K)) u = 0 := by
  simp [Finsupp.linearCombination_apply]

theorem spread_single_eq_push (f : α → β) (u : α →₀ K) :
    spread K (fun a => Finsupp.single (f a) 1) u = push K f u := by
  simp only [Finsupp.linearCombination_apply, Finsupp.smul_single_one]
  rfl

theorem spread_congr {f g : α → β →₀ K} (h : ∀ a, f a = g a) (u : α →₀ K) :
    spread K f u = spread K g u := by rw [funext h]

/-- Two sums may be taken in either order. -/
theorem spread_push_comm (F : α → δ → β) (u : α →₀ K) (v : δ →₀ K) :
    spread K (fun a => push K (F a) v) u = spread K (fun d => push K (fun a => F a d) u) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero, spread_zero]
  | add v w hv hw => simp only [map_add, spread_add, hv, hw]
  | single d r =>
    simp only [push_single, spread_single]
    conv_lhs => simp only [← Finsupp.smul_single_one _ r, spread_smul, spread_single_eq_push]

end Spread

variable {n : ℕ} {K : Type*} [Field K]

theorem push_eq_of_swap {β : Type*} (f : FreeGroup (Fin n) × FreeGroup (Fin n) → β)
    (a b : FreeGroup (Fin n)) :
    push K f (doubleBracket K b a) = -push K (fun z => f (z.2, z.1)) (doubleBracket K a b) := by
  rw [doubleBracket_swap, map_neg, push_push]
  rfl

theorem spread_eq_of_swap {β : Type*} (f : FreeGroup (Fin n) × FreeGroup (Fin n) → β →₀ K)
    (a b : FreeGroup (Fin n)) :
    spread K f (doubleBracket K b a) = -spread K (fun z => f (z.2, z.1)) (doubleBracket K a b) := by
  rw [doubleBracket_swap, map_neg, spread_push]
  rfl

theorem outL_eq (a : FreeGroup (Fin n)) : outL a = fun z => (a * z.1, z.2) := rfl

theorem outR_eq (a : FreeGroup (Fin n)) : outR a = fun z => (z.1, z.2 * a) := rfl

theorem inL_eq (a : FreeGroup (Fin n)) : inL a = fun z => (z.1, a * z.2) := rfl

theorem inR_eq (a : FreeGroup (Fin n)) : inR a = fun z => (z.1 * a, z.2) := rfl

theorem loopL_eq (a : FreeGroup (Fin n)) : loopL a = fun z => (z.1, a * z.2) := rfl

theorem loopR_eq (a : FreeGroup (Fin n)) : loopR a = fun z => (z.1, z.2 * a) := rfl

theorem splitLoop_eq : @splitLoop n = fun z => (ConjClasses.mk z.2, z.1) := rfl

theorem doubleBracket_one_right (a : FreeGroup (Fin n)) : doubleBracket K a 1 = 0 := by
  rw [doubleBracket_swap 1 a, doubleBracket_one_left, map_zero, neg_zero]

/-- The double bracket of two generators, in one formula. -/
theorem doubleBracket_of (i j : Fin n) :
    doubleBracket K (of i) (of j) = halfSign K ((j : ℤ) - i) •
        (-Finsupp.single (of i, of j) 1 + Finsupp.single (of i * of j, 1) 1 +
          Finsupp.single (1, of j * of i) 1 - Finsupp.single (of j, of i) 1) +
      (if i = j then (1 / 2 : K) else 0) •
        (-Finsupp.single (of i * of j, 1) 1 + Finsupp.single (1, of i * of j) 1) := by
  by_cases h : i = j
  · subst h
    rw [doubleBracket_of_self, if_pos rfl, sub_self, halfSign_zero, zero_smul, zero_add]
  · rw [doubleBracket_of_ne h, if_neg h, zero_smul, add_zero]

/-- A map with a product rule that vanishes on the generators vanishes. -/
theorem eq_zero_of_mul_rule {α : Type*} [AddCommGroup α] (f : FreeGroup (Fin n) → α)
    (L R : FreeGroup (Fin n) → α →+ α) (h : ∀ a b, f (a * b) = R b (f a) + L a (f b))
    (hR : ∀ m, R 1 m = m) (hL : ∀ a, Function.Injective (L a)) (hof : ∀ i, f (of i) = 0)
    (a : FreeGroup (Fin n)) : f a = 0 := by
  have h1 : f 1 = 0 := by
    have := h 1 1
    rw [mul_one, hR, left_eq_add] at this
    exact hL 1 (this.trans (map_zero _).symm)
  induction a using FreeGroup.induction_on with
  | C1 => exact h1
  | of i => exact hof i
  | inv_of i hi =>
    refine hL (of i) ?_
    have := h (of i) (of i)⁻¹
    rw [mul_inv_cancel, h1, hof, map_zero, zero_add] at this
    rw [map_zero]
    exact this.symm
  | mul a b ha hb => rw [h, ha, hb, map_zero, map_zero, add_zero]

variable [CharZero K]

/-- The value of the triple bracket, contracted by any map of triples. -/
theorem doubleBracket_triple {β : Type*}
    (f : FreeGroup (Fin n) × FreeGroup (Fin n) × FreeGroup (Fin n) → β)
    (a b c : FreeGroup (Fin n)) :
    spread K (fun z => push K (fun u => f (u.2, u.1, z.1)) (doubleBracket K a z.2))
        (doubleBracket K b c) -
      spread K (fun z => push K (fun u => f (z.2, u.2, u.1)) (doubleBracket K b z.1))
        (doubleBracket K a c) -
      spread K (fun z => push K (fun u => f (u.2, z.1, u.1)) (doubleBracket K z.2 c))
        (doubleBracket K a b) = (1 / 4 : K) • push K f (eightTerms K a b c) := by
  have h := congrArg (push K f) (sub_eq_zero.1 (tripleDefect_eq_zero (K := K) a b c))
  rw [map_smul] at h
  rw [← h, tripleBracket, bracketFirst, bracketFirst, bracketFirst,
    swappedBracket_eq_neg c a]
  simp only [swappedBracket_eq_neg c]
  simp only [swappedBracket, map_add, map_neg, spread_push, push_spread, spread_neg, push_push,
    Function.comp_def, appendEntry, cycleEntries, Prod.swap]
  abel

omit [CharZero K]

/-! ### The action -/

variable (K) in
/-- The derivation of the free group given by a class. -/
def classAction : ConjClasses (FreeGroup (Fin n)) → FreeGroup (Fin n) → (FreeGroup (Fin n) →₀ K) :=
  Quotient.lift (fun a g => push K (fun z => z.2 * z.1) (doubleBracket K a g)) fun a a' h => by
    obtain ⟨k, rfl⟩ := isConj_iff.1 h
    funext g
    have hcomm : ∀ a b : FreeGroup (Fin n),
        push K (fun z => z.2 * z.1) (doubleBracket K (a * b) g) =
          push K (fun z => z.2 * z.1) (doubleBracket K (b * a) g) := fun a b => by
      simp only [doubleBracket_mul_left, map_add, push_push, Function.comp_def, outL, outR,
        mul_assoc]
      abel
    show _ = push K (fun z => z.2 * z.1) (doubleBracket K (k * a * k⁻¹) g)
    rw [hcomm, ← mul_assoc, inv_mul_cancel, one_mul]

theorem classAction_mk (a g : FreeGroup (Fin n)) :
    classAction K (ConjClasses.mk a) g = push K (fun z => z.2 * z.1) (doubleBracket K a g) :=
  rfl

/-- **The action is by derivations.** -/
theorem classAction_mul (c : ConjClasses (FreeGroup (Fin n))) (g h : FreeGroup (Fin n)) :
    classAction K c (g * h) =
      push K (fun q => q * h) (classAction K c g) +
        push K (fun q => g * q) (classAction K c h) := by
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c
  simp only [classAction_mk, doubleBracket_mul_right, map_add, push_push, Function.comp_def, inL,
    inR, mul_assoc]

theorem classAction_one_left (g : FreeGroup (Fin n)) :
    classAction K (ConjClasses.mk 1) g = 0 := by
  rw [classAction_mk, doubleBracket_one_left, map_zero]

theorem classAction_one_right (c : ConjClasses (FreeGroup (Fin n))) :
    classAction K c 1 = 0 := by
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c
  rw [classAction_mk, doubleBracket_one_right, map_zero]

/-- The bracket of classes is the class of the action. -/
theorem classBracket_eq_classAction (c : ConjClasses (FreeGroup (Fin n))) (g : FreeGroup (Fin n)) :
    classBracket K c (ConjClasses.mk g) = push K ConjClasses.mk (classAction K c g) := by
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c
  rw [classBracket_mk, classAction_mk, push_push]
  exact push_congr (fun z => conjClasses_mk_mul_comm _ _) _

/-- A generator acts trivially. -/
theorem classAction_of_left (i : Fin n) (g : FreeGroup (Fin n)) :
    classAction K (ConjClasses.mk (of i)) g = 0 := by
  refine eq_zero_of_mul_rule (fun g => classAction K (ConjClasses.mk (of i)) g)
    (fun a => (push K fun q => a * q).toAddMonoidHom)
    (fun b => (push K fun q => q * b).toAddMonoidHom) (classAction_mul _)
    (fun m => push_id K _ mul_one m)
    (fun a => Finsupp.mapDomain_injective (mul_right_injective a)) (fun j => ?_) g
  simp only [classAction_mk, doubleBracket_of, map_add, map_sub, map_neg, map_smul, push_single,
    mul_one, one_mul]
  split <;> simp_all

/-- The class of a generator is central for the bracket. -/
theorem classBracket_of_right (c : ConjClasses (FreeGroup (Fin n))) (i : Fin n) :
    classBracket K c (ConjClasses.mk (of i)) = 0 := by
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c
  suffices h : ∀ k, push K (fun z => ConjClasses.mk (z.1 * z.2 * k))
      (doubleBracket K a (of i)) = 0 by simpa only [classBracket_mk, mul_one] using h 1
  have hmul : ∀ a b k : FreeGroup (Fin n),
      push K (fun z => ConjClasses.mk (z.1 * z.2 * k)) (doubleBracket K (a * b) (of i)) =
        push K (fun z => ConjClasses.mk (z.1 * z.2 * (b * k))) (doubleBracket K a (of i)) +
          push K (fun z => ConjClasses.mk (z.1 * z.2 * (k * a))) (doubleBracket K b (of i)) :=
    fun a b k => by
      rw [doubleBracket_mul_left, map_add, push_push, push_push]
      congr 1 <;> refine push_congr (fun z => ?_) _
      · simp only [Function.comp_apply, outR, mul_assoc]
      · simp only [Function.comp_apply, outL, mul_assoc]
        rw [conjClasses_mk_mul_comm a]
        simp only [mul_assoc]
  induction a using FreeGroup.induction_on with
  | C1 => intro k; rw [doubleBracket_one_left, map_zero]
  | of j =>
    intro k
    simp only [doubleBracket_of, map_add, map_sub, map_neg, map_smul, push_single, mul_one,
      one_mul]
    split <;> simp_all
  | inv_of j hj =>
    intro k
    have h := hmul (of j)⁻¹ (of j) ((of j)⁻¹ * k)
    rw [inv_mul_cancel, doubleBracket_one_left, map_zero, mul_inv_cancel_left, hj, add_zero] at h
    exact h.symm
  | mul a b ha hb => intro k; rw [hmul, ha, hb, add_zero]

variable [CharZero K]

/-- **The double bracket is equivariant under the action.** -/
theorem classAction_doubleBracket (c : ConjClasses (FreeGroup (Fin n)))
    (g h : FreeGroup (Fin n)) :
    spread K (fun z => push K (fun q => (q, z.2)) (classAction K c z.1) +
        push K (fun q => (z.1, q)) (classAction K c z.2)) (doubleBracket K g h) =
      spread K (fun q => doubleBracket K q h) (classAction K c g) +
        spread K (fun q => doubleBracket K g q) (classAction K c h) := by
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c
  have h1 := doubleBracket_triple (K := K) (fun p => (p.2.2, p.1 * p.2.1)) a g h
  have h2 := doubleBracket_triple (K := K) (fun p => (p.1 * p.2.1, p.2.2)) a h g
  rw [spread_eq_of_swap _ g h] at h2
  simp only [fun f y => push_eq_of_swap (K := K) (n := n) (β := FreeGroup (Fin n) ×
    FreeGroup (Fin n)) f y h] at h2
  simp only [fun f y => push_eq_of_swap (K := K) (n := n) (β := FreeGroup (Fin n) ×
    FreeGroup (Fin n)) f g y] at h2
  simp only [eightTerms, map_add, map_sub, push_single, one_mul, mul_one, ← mul_assoc,
    spread_neg] at h1 h2
  simp only [classAction_mk, push_push, spread_push, spread_add, Function.comp_def,
    doubleBracket_mul_left, doubleBracket_mul_right, outL_eq, outR_eq, inL_eq, inR_eq]
  linear_combination (norm := module) h1 - h2

end GoldmanTuraev.Gap

end
