/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Farey.WordTrace
import Canon.Lemmas.Cluster.SnakeGraph.BandVariable
import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The bands of the powers of a closed list of turns

If the turns of a list lead from a dart back to it, the sums of the bands of the repetitions of
the list, over the products of the crossed variables, satisfy the recurrence of the Dickson
polynomials of the first kind.  In an evaluation their values in the field are therefore those
polynomials in the value of the list, with the value of the weight of the turns as parameter.

## Main results

* `FurtherTheory.BandPower.bandValue_recurrence`: the recurrence.
* `FurtherTheory.BandPower.toF_bandValue`: the Dickson polynomials.
* `FurtherTheory.BandPower.toP_bandValue_eq_one`: at nonnegative coefficients the auxiliary sums
  are one.
* `FurtherTheory.BandPower.toP_weight_turns`: the parameter is the product of the coefficients.
-/

open Cluster.Farey Polynomial

noncomputable section

namespace FurtherTheory.BandPower

variable {D L : Type*} [Field L] (C : Chart D L)

/-- The turns of a concatenation. -/
theorem turns_append (l l' : List Bool) : turns (l ++ l') = turns l ++ turns l' := by
  induction l with
  | nil => simp [turns]
  | cons b l ih => simp [turns, ih, List.append_assoc]

/-- The turns of a list lead to the last dart of its strip. -/
theorem dest_turns (e : D) (l : List Bool) :
    C.dest e (turns l) = stripEnd C.rot C.glue e l := by
  induction l generalizing e with
  | nil => rfl
  | cons b l ih =>
    rw [turns, C.dest_append, stripEnd, ← ih]
    cases b <;> rfl

/-- The list repeated `k` times. -/
def repeated (k : ℕ) (l : List Bool) : List Bool :=
  (List.replicate k l).flatten

/-- One more repetition. -/
theorem repeated_succ (k : ℕ) (l : List Bool) : repeated (k + 1) l = l ++ repeated k l := by
  simp [repeated, List.replicate_succ]

/-- The length of a repeated list. -/
theorem length_repeated (k : ℕ) (l : List Bool) : (repeated k l).length = k * l.length := by
  induction k with
  | zero => simp [repeated]
  | succ k ih => rw [repeated_succ, List.length_append, ih]; ring

variable {C} {e : D} {l : List Bool}

/-- The trace of two rounds more, from that of one more and none: the theorem of Cayley and
Hamilton in the plane. -/
theorem wordTrace_recurrence (he : stripEnd C.rot C.glue e l = e) (k : ℕ) :
    C.wordTrace e (turns (repeated (k + 2) l)) =
      C.wordTrace e (turns l) * C.wordTrace e (turns (repeated (k + 1) l)) -
        C.weight e (turns l) * C.wordTrace e (turns (repeated k l)) := by
  have hd : C.dest e (turns l) = e := (dest_turns C e l).trans he
  have hstep : ∀ j z, C.act e (turns (repeated (j + 1) l)) z =
      C.act e (turns l) (C.act e (turns (repeated j l)) z) := fun j z => by
    rw [repeated_succ, turns_append, C.act_append, hd]
  have hdet : det₂ (C.act e (turns l) (1, 0)) (C.act e (turns l) (0, 1)) =
      C.weight e (turns l) := by
    rw [C.det₂_act, hd, div_self (C.x_ne_zero e)]
    simp [det₂]
  have hlin : ∀ z : L × L, C.act e (turns l) z =
      (z.1 * (C.act e (turns l) (1, 0)).1 + z.2 * (C.act e (turns l) (0, 1)).1,
        z.1 * (C.act e (turns l) (1, 0)).2 + z.2 * (C.act e (turns l) (0, 1)).2) := fun z => by
    simpa using C.act_linear e (turns l) z.1 z.2 (1, 0) (0, 1)
  have hch : ∀ z : L × L, C.act e (turns l) (C.act e (turns l) z) =
      (C.wordTrace e (turns l) * (C.act e (turns l) z).1 - C.weight e (turns l) * z.1,
        C.wordTrace e (turns l) * (C.act e (turns l) z).2 - C.weight e (turns l) * z.2) := by
    intro z
    rw [← hdet, hlin (C.act e (turns l) z), hlin z]
    simp only [Chart.wordTrace, det₂]
    ext <;> simp <;> ring
  simp only [Chart.wordTrace, hstep (k + 1), hstep k, hch]
  ring

/-- The product of the variables crossed by the band of a list. -/
def crossed (C : Chart D L) (e : D) (l : List Bool) : L :=
  (((stripDarts C.rot C.glue e l).take l.length).map C.x).prod

/-- The sum of the band of a list over the product of the crossed variables. -/
def bandValue (C : Chart D L) (e : D) (l : List Bool) : L :=
  bandSum C.rot C.glue C.x C.y e l / crossed C e l

/-- A product of variables is positive. -/
theorem crossed_mem (e : D) (l : List Bool) : crossed C e l ∈ C.pos := by
  unfold crossed
  induction (stripDarts C.rot C.glue e l).take l.length with
  | nil => exact C.pos.one_mem
  | cons d t ih =>
    rw [List.map_cons, List.prod_cons]
    exact C.pos.mul_mem (C.x_mem d) ih

/-- The value of a band is positive. -/
theorem bandValue_mem (e : D) (l : List Bool) : bandValue C e l ∈ C.pos :=
  C.pos.div_mem (C.bandSum_mem e l) (crossed_mem e l)

/-- The trace of the turns is the value of the band up to sign. -/
theorem wordTrace_turns (e : D) (l : List Bool) :
    C.wordTrace e (turns l) = (-1) ^ l.length * bandValue C e l := by
  rw [bandValue, ← mul_div_assoc, eq_div_iff (C.pos.ne_zero (crossed_mem e l))]
  exact C.trace_band e l

/-- The band of the empty list has value two. -/
theorem bandValue_nil (e : D) : bandValue C e [] = 1 + 1 := by
  simp [bandValue, crossed, bandSum, stripState]

/-- **The recurrence of the values of repeated bands.** -/
theorem bandValue_recurrence (he : stripEnd C.rot C.glue e l = e) (k : ℕ) :
    bandValue C e (repeated (k + 2) l) + C.weight e (turns l) * bandValue C e (repeated k l) =
      bandValue C e l * bandValue C e (repeated (k + 1) l) := by
  have h := wordTrace_recurrence he k
  simp only [wordTrace_turns, length_repeated] at h
  have hs : ((-1 : L) ^ (k * l.length)) * (-1) ^ (k * l.length) = 1 := by
    rw [← mul_pow]; simp
  have hl : ((-1 : L) ^ l.length) * (-1) ^ l.length = 1 := by
    rw [← mul_pow]; simp
  rw [show (k + 2) * l.length = k * l.length + l.length + l.length by ring,
    show (k + 1) * l.length = k * l.length + l.length by ring] at h
  simp only [pow_add] at h
  generalize (-1 : L) ^ (k * l.length) = a at h hs
  generalize (-1 : L) ^ l.length = b at h hl
  linear_combination a * h -
    (bandValue C e (repeated (k + 2) l) * b * b + C.weight e (turns l) * bandValue C e (repeated k
        l)
      - bandValue C e l * bandValue C e (repeated (k + 1) l) * b * b) * hs -
    (bandValue C e (repeated (k + 2) l) - bandValue C e l * bandValue C e (repeated (k + 1) l)) * hl

section Evaluation

variable {P F : Type*} [ClusterAlgebra.CoefficientSemifield P] [Field F]
  (E : C.Evaluation P F)

/-- The Dickson recurrence has the Dickson polynomials as solution, also after scaling. -/
theorem eq_dickson_of_recurrence {f : ℕ → F} {u p : F} {s : F} (hs : s ≠ 0) (h0 : f 0 = 2)
    (h1 : f 1 = u) (h : ∀ k, f (k + 2) + p * f k = u * f (k + 1)) (k : ℕ) :
    f k = s ^ k * (dickson 1 (p / s ^ 2) k).eval (u / s) := by
  induction k using Nat.twoStepInduction with
  | zero => rw [h0, dickson_zero]; norm_num
  | one => rw [h1, dickson_one, eval_X, pow_one, mul_div_cancel₀ _ hs]
  | more k h2 h3 =>
    have e := h k
    rw [h2, h3] at e
    rw [dickson_add_two, eval_sub, eval_mul, eval_mul, eval_X, eval_C]
    simp only [pow_add] at e ⊢
    field_simp at e ⊢
    linear_combination e

/-- **The values in the field of repeated bands are Dickson polynomials** in the normalised value
of the list, with the parameter `p / s²`, where `p` and `s` are the semifield values of the weight
and of the list. -/
theorem toF_bandValue (he : stripEnd C.rot C.glue e l = e) (k : ℕ) :
    E.toF (bandValue C e (repeated k l)) =
      E.coeff (E.toP (bandValue C e l)) ^ k *
        (dickson 1 (E.coeff (E.toP (C.weight e (turns l)) / E.toP (bandValue C e l) ^ 2)) k).eval
          (E.normalized (bandValue C e l)) := by
  rw [map_div, map_pow]
  refine eq_dickson_of_recurrence (f := fun k => E.toF (bandValue C e (repeated k l)))
    (E.coeff_ne_zero _) ?_ ?_ (fun j => ?_) k
  · show E.toF (bandValue C e []) = 2
    rw [bandValue_nil, E.toF_add C.pos.one_mem C.pos.one_mem, E.toP_one_and_toF_one.2]
    norm_num
  · show E.toF (bandValue C e (repeated 1 l)) = _
    simp [repeated]
  · have hw := C.mono_le (C.weight_mem e (turns l))
    show E.toF _ + _ * E.toF _ = E.toF _ * E.toF _
    rw [← E.toF_mono (C.weight_mem e (turns l)), ← E.toF_mul hw (bandValue_mem e _),
      ← E.toF_add (bandValue_mem e _) (C.pos.mul_mem hw (bandValue_mem e _)),
      ← E.toF_mul (bandValue_mem e _) (bandValue_mem e _), bandValue_recurrence he j]

/-- The semifield value of a band is that of its sum. -/
theorem toP_bandValue (e : D) (l : List Bool) :
    E.toP (bandValue C e l) = E.toP (bandSum C.rot C.glue C.x C.y e l) := by
  have h := E.toP_mul (bandValue_mem (C := C) e l) (crossed_mem e l)
  have h1 : E.toP (crossed C e l) = 1 := (E.toF_prod_x _).2.2
  rw [h1, mul_one, bandValue, div_mul_cancel₀ _ (C.pos.ne_zero (crossed_mem e l))] at h
  exact h.symm

/-- **At coefficients without negative exponents in a tropical semifield the auxiliary sum of a
band is one**, the empty monomial absorbing the others. -/
theorem toP_bandValue_eq_one (N : P → Prop) (h1 : N 1) (hmul : ∀ a b, N a → N b → N (a * b))
    (hadd : ∀ a b, N a → N b → N (a + b)) (habs : ∀ a, N a → 1 + a = 1)
    (hy : ∀ d, N (E.toP (C.y d))) (e : D) (l : List Bool) : E.toP (bandValue C e l) = 1 := by
  let _ := Cluster.RankTwo.semiringWithZero P
  let U : WithZero P → Prop := fun a => a = 0 ∨ ∃ r : P, a = r ∧ N r
  have Uadd : ∀ {a b}, U a → U b → U (a + b) := by
    rintro a b (rfl | ⟨r, rfl, hr⟩) (rfl | ⟨r', rfl, hr'⟩)
    · exact Or.inl (add_zero _)
    · exact Or.inr ⟨r', zero_add _, hr'⟩
    · exact Or.inr ⟨r, add_zero _, hr⟩
    · exact Or.inr ⟨r + r', WithZero.coe_add r r' |>.symm, hadd _ _ hr hr'⟩
  have Umul : ∀ (r : P), N r → ∀ {a}, U a → U ((r : WithZero P) * a) := by
    rintro r hr a (rfl | ⟨r', rfl, hr'⟩)
    · exact Or.inl (mul_zero _)
    · exact Or.inr ⟨r * r', (WithZero.coe_mul r r').symm, hmul _ _ hr hr'⟩
  have Uabs : ∀ {a}, U a → (1 : WithZero P) + a = 1 := by
    rintro a (rfl | ⟨r, rfl, hr⟩)
    · exact add_zero _
    · rw [← WithZero.coe_one, ← WithZero.coe_add, habs r hr]
  have U1 : U 1 := Or.inr ⟨1, WithZero.coe_one.symm, h1⟩
  let X : D → WithZero P := fun _ => 1
  let Y : D → WithZero P := fun d => ((E.toP (C.y d) : P) : WithZero P)
  have key : ∀ (l : List Bool) (e : D) (s : WithZero P × WithZero P),
      (U s.1 → U s.2 → U (stripState C.rot C.glue X Y e l s).2) ∧
      (s.1 = 1 → U s.2 → (stripState C.rot C.glue X Y e l s).1 = 1) := by
    intro l
    induction l with
    | nil => exact fun e s => ⟨fun _ h => h, fun h _ => h⟩
    | cons b l ih =>
      intro e s
      cases b with
      | false =>
        refine ⟨fun ha hb => (ih _ _).1 (by simpa [stripStep, X] using ha)
          (by simpa [stripStep, X] using Umul _ (hy _) (Uadd ha hb)), fun ha hb => (ih _ _).2
            (by simpa [stripStep, X] using ha)
            (by simpa [stripStep, X] using Umul _ (hy _) (Uadd (ha ▸ U1) hb))⟩
      | true =>
        refine ⟨fun ha hb => (ih _ _).1 (by simpa [stripStep, X] using Uadd ha hb)
          (by simpa [stripStep, X] using Umul _ (hy _) hb), fun ha hb => (ih _ _).2
            (by simpa [stripStep, X, ha] using Uabs hb)
            (by simpa [stripStep, X] using Umul _ (hy _) hb)⟩
  have h := C.map_bandSum (fun a => ((E.toP a : P) : WithZero P)) (fun {a b} ha hb =>
      ⟨by rw [E.toP_add ha hb, WithZero.coe_add], by rw [E.toP_mul ha hb, WithZero.coe_mul]⟩)
    (by rw [E.toP_one_and_toF_one.1, WithZero.coe_one]) e l
  simp only [E.toP_x, WithZero.coe_one] at h
  rw [← toP_bandValue E e l, bandSum,
    (key l e (1, 0)).2 rfl (Or.inl rfl), Uabs ((key l e (0, 1)).1 (Or.inl rfl) U1),
    ← WithZero.coe_one, WithZero.coe_inj] at h
  exact h

/-- The weight of turns times the coefficient of the first dart is the product of the
coefficients along the strip. -/
theorem y_mul_weight_turns (e : D) (l : List Bool) :
    C.y e * C.weight e (turns l) = ((stripDarts C.rot C.glue e l).map C.y).prod := by
  induction l generalizing e with
  | nil => simp [turns, Chart.weight, stripDarts]
  | cons b l ih =>
    have key : C.weight e (turns (b :: l)) =
        C.y (stripNext C.rot C.glue e b) * C.weight (stripNext C.rot C.glue e b) (turns l) := by
      cases b <;> simp [turns, turn, Chart.weight, stripNext, C.y_glue]
    rw [key, ih, stripDarts, List.map_cons, List.prod_cons]

/-- The strip of a list ends at the last of its darts. -/
theorem stripDarts_eq_take_append (e : D) (l : List Bool) :
    stripDarts C.rot C.glue e l =
      (stripDarts C.rot C.glue e l).take l.length ++ [stripEnd C.rot C.glue e l] := by
  induction l generalizing e with
  | nil => simp [stripDarts, stripEnd]
  | cons b l ih =>
    rw [stripDarts, stripEnd, List.length_cons, List.take_succ_cons, List.cons_append, ← ih]

/-- The weight of closed turns is the product of the coefficients of the crossed darts. -/
theorem weight_turns (he : stripEnd C.rot C.glue e l = e) :
    C.weight e (turns l) = (((stripDarts C.rot C.glue e l).take l.length).map C.y).prod := by
  have h := y_mul_weight_turns (C := C) e l
  rw [stripDarts_eq_take_append (C := C) e l, he, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton, mul_comm _ (C.y e)] at h
  exact mul_left_cancel₀ (C.mono_ne_zero (C.y_mem e)) h

/-- The semifield value of the weight of closed turns is the product of those of the coefficients
of the crossed darts. -/
theorem toP_weight_turns (he : stripEnd C.rot C.glue e l = e) :
    E.toP (C.weight e (turns l)) =
      (((stripDarts C.rot C.glue e l).take l.length).map fun d => E.toP (C.y d)).prod := by
  rw [weight_turns he]
  induction (stripDarts C.rot C.glue e l).take l.length with
  | nil => simp [E.toP_one_and_toF_one.1]
  | cons d t ih =>
    have hm : (t.map C.y).prod ∈ C.mono := by
      refine C.mono.list_prod_mem fun a ha => ?_
      obtain ⟨d', -, rfl⟩ := List.mem_map.1 ha
      exact C.y_mem d'
    rw [List.map_cons, List.prod_cons, E.toP_mul (C.mono_le (C.y_mem d)) (C.mono_le hm), ih,
      List.map_cons, List.prod_cons]

end Evaluation

end FurtherTheory.BandPower
