/-
Split quotients along a renaming of the generators of the complex.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.SplitQuotient

/-!
# Renamed quotients

Split quotients and equivalence cycles go along a bijection of the generators that carries one
matrix to the other, also when both idempotents are renamed by one injective map.

## Main results

* `FloerTheory.BorderedUniqueness.IsSplitQuotient.transport`: the quotient.
* `FloerTheory.BorderedUniqueness.HasEquivalenceCycle.transport`: its cycles.
-/

namespace FloerTheory.BorderedUniqueness

open Matrix

variable {A Y X X' : Type*} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [Fintype X]
  [Fintype X'] {s s' : A → ZMod 2} {t t' : Y → ZMod 2} {f : ZMod 2 → ZMod 2}
  (hf : Function.Injective f) (hs : ∀ a, s' a = f (s a)) (ht : ∀ y, t' y = f (t y))
  {e : {p : A × Y // s p.1 = t p.2} → X} {e' : {p : A × Y // s' p.1 = t' p.2} → X'} (κ : X ≃ X')
  (he : ∀ p p', p.1 = p'.1 → e' p' = κ (e p)) {d : Matrix X X (ZMod 2)}
  {d' : Matrix X' X' (ZMod 2)} (hd : ∀ x y, d' (κ x) (κ y) = d x y)
  {dA : Matrix A A (ZMod 2)} {dR : Matrix Y Y (ZMod 2)}

omit [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] in
include hf hs ht in
/-- The pairs are the same. -/
theorem pair_iff (a : A) (y : Y) : s' a = t' y ↔ s a = t y := by
  rw [hs, ht, hf.eq_iff]

omit [Fintype A] [Fintype Y] [Fintype X] [Fintype X'] in
include hf hs ht he hd in
/-- **Renamed split quotients.** -/
theorem IsSplitQuotient.transport (h : IsSplitQuotient e d dA dR) :
    IsSplitQuotient e' d' dA dR := by
  obtain ⟨hinj, hout, hblock⟩ := h
  have hval : ∀ p' : {p : A × Y // s' p.1 = t' p.2},
      e' p' = κ (e ⟨p'.1, (pair_iff hf hs ht _ _).1 p'.2⟩) := fun p' => he _ _ rfl
  refine ⟨fun p q hpq => ?_, fun x hx q => ?_, fun p q => ?_⟩
  · rw [hval, hval] at hpq
    exact Subtype.ext (congrArg Subtype.val (hinj (κ.injective hpq)) :)
  · obtain ⟨x, rfl⟩ := κ.surjective x
    rw [hval, hd]
    refine hout x ?_ _
    rintro ⟨p, rfl⟩
    exact hx ⟨⟨p.1, (pair_iff hf hs ht _ _).2 p.2⟩, he p _ rfl⟩
  · rw [hval p, hval q, hd]
    exact hblock _ _

include hf hs ht he hd in
/-- **Renamed equivalence cycles.** -/
theorem HasEquivalenceCycle.transport (h : HasEquivalenceCycle e d dA dR) :
    HasEquivalenceCycle e' d' dA dR := by
  obtain ⟨c, hc, hm, cm, K, a, b, hK, ha, hb, cK, e₁, e₂⟩ := h
  have hq : quotientMatrix e' (c ∘ κ.symm) = quotientMatrix e c := by
    ext x y
    simp only [quotientMatrix]
    by_cases hxy : s x = t y
    · rw [dif_pos ((pair_iff hf hs ht x y).2 hxy), dif_pos hxy, Function.comp_apply,
        he ⟨(x, y), hxy⟩ _ rfl, κ.symm_apply_apply]
    · rw [dif_neg fun h' => hxy ((pair_iff hf hs ht x y).1 h'), dif_neg hxy]
  refine ⟨c ∘ κ.symm, ?_, ?_⟩
  · ext x
    obtain ⟨x, rfl⟩ := κ.surjective x
    rw [vecMul, dotProduct, ← κ.sum_comp]
    simp only [Function.comp_apply, κ.symm_apply_apply, hd, Pi.zero_apply]
    exact congrFun hc x
  · rw [hq]
    refine ⟨fun x y hne => hm x y ?_, cm, K, a, b, fun y x hne => hK y x ?_,
      fun x y hne => ha x y ?_, fun x y hne => hb x y ?_, cK, e₁, e₂⟩ <;>
      intro e <;> apply hne <;> simp [hs, ht, e]

end FloerTheory.BorderedUniqueness
