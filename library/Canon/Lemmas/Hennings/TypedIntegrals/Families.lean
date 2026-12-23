/-
Families of circles for integrals of any type.
-/
import Canon.Lemmas.Hennings.TypedIntegrals.Circles

/-!
# Families of circles for integrals of any type

One of the circles of a framed diagram can be brought to the front. If the integrals have values in
the object `L`, then this costs the scalar of the sign of the permutation. So the changes of a first
circle are changes of every circle of a family.

## Main results

* `AdditionalLemmas.Hennings.contraction_ofFn_reverse_upper`: some upper circles run backwards.
* `AdditionalLemmas.Hennings.contraction_ofFn_base_lower_even`: the base point of a lower circle.
-/

open CategoryTheory MonoidalCategory Kuperberg

universe w v u

namespace AdditionalLemmas.Hennings

/-- A member of a family replaced and brought to the front. -/
theorem ofFn_update_comp_swap {Y : Type*} {g : ℕ} (f : Fin (g + 1) → Y) (p : Fin (g + 1)) (y : Y) :
    List.ofFn (Function.update f p y ∘ Equiv.swap 0 p) =
      y :: List.ofFn fun k : Fin g => f (Equiv.swap 0 p k.succ) := by
  rw [List.ofFn_succ, Function.comp_apply, Equiv.swap_apply_left, Function.update_self]
  refine congrArg _ (congrArg List.ofFn (funext fun k => Function.update_of_ne (fun h => ?_) _ _))
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
  exact Fin.succ_ne_zero k h

/-- A member of a family replaced and brought to the front: the two lists have the same entries. -/
theorem perm_ofFn_update {Y : Type*} {g : ℕ} (f : Fin (g + 1) → Y) (p : Fin (g + 1)) (y : Y) :
    (List.ofFn (Function.update f p y)).Perm
      (y :: List.ofFn fun k : Fin g => f (Equiv.swap 0 p k.succ)) := by
  rw [← ofFn_update_comp_swap]
  exact (Equiv.Perm.ofFn_comp_perm _ _).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  {H : C} [HopfObj H] {L : C} (P : TypedIntegrals H L) {X : Type w} [DecidableEq X] {g : ℕ}

/-- A lower circle of a family replaced and brought to the front. -/
theorem contraction_ofFn_update_lower (f : Fin (g + 1) → ℤ × List X) (p : Fin (g + 1))
    (y : ℤ × List X) (upper : List (ℤ × List X)) (n t : X → ℤ)
    (hn : ((List.ofFn (Function.update f p y)).flatMap Prod.snd).Nodup) :
    contraction P (List.ofFn (Function.update f p y)) upper n t =
      signScalar L (Equiv.swap 0 p).sign ≫
        contraction P (y :: List.ofFn fun k : Fin g => f (Equiv.swap 0 p k.succ)) upper n t := by
  rw [← ofFn_update_comp_swap, contraction_ofFn_comp_perm_lower P _ _ _ _ hn, End.mul_def,
    unit_comm (contraction P _ _ _ _), signScalar_comp_assoc P.exists_inverse, Int.units_mul_self,
    signScalar_one, End.one_def, Category.id_comp]

/-- An upper circle of a family replaced and brought to the front. -/
theorem contraction_ofFn_update_upper {lower : List (ℤ × List X)}
    (hn : (lower.flatMap Prod.snd).Nodup) (f : Fin (g + 1) → ℤ × List X) (p : Fin (g + 1))
    (y : ℤ × List X) (n t : X → ℤ) :
    contraction P lower (List.ofFn (Function.update f p y)) n t =
      signScalar L (Equiv.swap 0 p).sign ≫
        contraction P lower (y :: List.ofFn fun k : Fin g => f (Equiv.swap 0 p k.succ)) n t := by
  rw [← ofFn_update_comp_swap, contraction_ofFn_comp_perm P hn, End.mul_def,
    unit_comm (contraction P _ _ _ _), signScalar_comp_assoc P.exists_inverse, Int.units_mul_self,
    signScalar_one, End.one_def, Category.id_comp]

/-- One of the upper circles runs backwards. -/
theorem contraction_ofFn_update_reverse {lower : List (ℤ × List X)}
    (hn : (lower.flatMap Prod.snd).Nodup) (f : Fin g → ℤ × List X) (p : Fin g) (n t : X → ℤ)
    (s : ℤ) :
    contraction P lower (List.ofFn (Function.update f p (1 - (f p).1, (f p).2.reverse)))
        (fun y => if y ∈ (f p).2 then n y + (1 - 2 * (f p).1) else n y)
        (fun y => if y ∈ (f p).2 then t y + s else t y) =
      signScalar L (-1) ≫ contraction P lower (List.ofFn f) n t := by
  cases g with
  | zero => exact p.elim0
  | succ g =>
    have h := contraction_ofFn_update_upper P hn f p (f p) n t
    rw [Function.update_eq_self] at h
    rw [h, contraction_ofFn_update_upper P hn, contraction_reverse_upper P lower _ _ _ n t hn,
      ← Category.assoc, unit_comm (signScalar L _), Category.assoc]

/-- **Some upper circles run backwards.** The upper circles `p` with `r p` run backwards, and the
twist along them changes by the constants `s p`. -/
theorem contraction_ofFn_reverse_upper {lower : List (ℤ × List X)}
    (hL : (lower.flatMap Prod.snd).Nodup) (f : Fin g → ℤ × List X) (n t : X → ℤ) (j : X → Fin g)
    (hj : ∀ p x, x ∈ (f p).2 ↔ j x = p) (r : Fin g → Prop) [DecidablePred r] (s : Fin g → ℤ) :
    contraction P lower (List.ofFn fun p => if r p then (1 - (f p).1, (f p).2.reverse) else f p)
        (fun x => if r (j x) then n x + (1 - 2 * (f (j x)).1) else n x)
        (fun x => if r (j x) then t x + s (j x) else t x) =
      signScalar L (∏ p, if r p then -1 else 1) * contraction P lower (List.ofFn f) n t := by
  have key : ∀ S : Finset (Fin g), contraction P lower
      (List.ofFn fun p => if p ∈ S then (1 - (f p).1, (f p).2.reverse) else f p)
        (fun x => if j x ∈ S then n x + (1 - 2 * (f (j x)).1) else n x)
        (fun x => if j x ∈ S then t x + s (j x) else t x) =
      signScalar L (∏ p ∈ S, -1) ≫ contraction P lower (List.ofFn f) n t := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, signScalar_one, End.one_def, Category.id_comp]
      simp
    | insert p S hp ih =>
      rw [Finset.prod_insert hp, ← signScalar_comp P.exists_inverse, Category.assoc, ← ih]
      refine .trans ?_ (contraction_ofFn_update_reverse P hL _ p _ _ (s p))
      simp only [if_neg hp, hj]
      congr 1
      · refine congrArg List.ofFn (funext fun q => ?_)
        by_cases hq : q = p
        · subst hq
          simp
        · simp [hq]
      · funext x
        by_cases hx : j x = p
        · simp [hx, hp]
        · simp [hx]
      · funext x
        by_cases hx : j x = p
        · simp [hx, hp]
        · simp [hx]
  have h := key (Finset.univ.filter r)
  rw [Finset.prod_filter] at h
  rw [End.mul_def, unit_comm]
  simpa using h

/-- **The base point of a lower circle of a family passes its first crossing**, which carries an
even power of the antipode. -/
theorem contraction_ofFn_base_lower_even (L' U : Fin g → ℤ × List X) (i j : Fin g)
    {l u₁ u₂ : List X} {x : X} (n t : X → ℤ) (hi : (L' i).2 = x :: l) (hj : (U j).2 = u₁ ++ x :: u₂)
    (hL : ((List.ofFn L').flatMap Prod.snd).Nodup) (hn : Even (n x)) :
    contraction P (List.ofFn (Function.update L' i ((L' i).1, l ++ [x])))
        (List.ofFn (Function.update U j ((U j).1 + 1, (U j).2)))
        (fun y => if y = x then n y + 2 * (L' i).1 else if y ∈ u₂ then n y + 2 else n y)
        (fun y => if y = x then t y + ((L' i).1 - 1) else if y ∈ u₂ then t y - 1 else t y) =
      contraction P (List.ofFn L') (List.ofFn U) n t := by
  cases g with
  | zero => exact i.elim0
  | succ g =>
    have e₁ := perm_ofFn_update L' i
    have hi' : L' i = ((L' i).1, x :: l) := Prod.ext rfl hi
    have hj' : U j = ((U j).1, u₁ ++ x :: u₂) := Prod.ext rfl hj
    have hL' : ((List.ofFn (Function.update L' i (L' i))).flatMap Prod.snd).Nodup := by
      rwa [Function.update_eq_self]
    have h₁ := ((e₁ _).flatMap_right Prod.snd).nodup_iff.1 hL'
    have h₂ : ((List.ofFn (Function.update L' i ((L' i).1, l ++ [x]))).flatMap
        Prod.snd).Nodup := by
      refine ((e₁ _).flatMap_right Prod.snd).nodup_iff.2 ?_
      rw [hi', List.flatMap_cons] at h₁
      exact ((List.perm_append_singleton x l).append_right _).nodup_iff.2 h₁
    have h₃ := contraction_ofFn_update_lower P L' i (L' i) (List.ofFn U) n t hL'
    have h₄ := contraction_ofFn_update_upper P h₁ U j (U j) n t
    rw [Function.update_eq_self] at h₃ h₄
    rw [contraction_ofFn_update_lower P L' i _ _ _ _ h₂,
      contraction_ofFn_update_upper P (((e₁ _).flatMap_right Prod.snd).nodup_iff.1 h₂), h₃, h₄, hj]
    rw [hi'] at h₁
    refine congrArg _ (congrArg _ ((contraction_base_lower_even P _ _ (L' i).1 (U j).1 l u₁ u₂ n t
      h₁ hn).trans ?_))
    rw [← hi', ← hj']

end AdditionalLemmas.Hennings
