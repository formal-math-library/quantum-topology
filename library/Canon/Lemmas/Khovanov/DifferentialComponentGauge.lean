/-
Other signs on the edges of the cube give the components of the Khovanov differential up to
signs of the states.
-/
import Canon.Lemmas.Khovanov.CubeGauge
import Canon.Lemmas.Khovanov.DifferentialComponent

/-!
# The signs of the edges of the cube are a harmless choice

The Khovanov differential needs a sign on every edge of the cube of smoothings, such that the
two ways around every square face have opposite signs.  The library takes `-1` to the number of
1-smoothings before the crossing that changes.  Any other such signs differ from these by signs
of the states (`KhovanovB.CubeGauge.exists_gauge`), so multiplying the chains over every state
by the sign of the state carries the components of the differential built with the other signs
to the components `KhovanovB.differentialComponent`.

## Main results

* `KhovanovB.exists_sign_differentialComponent`: signs of the edges with opposite signs around
  the square faces give the components of the differential, up to signs of the states.
* `KhovanovB.exists_linearEquiv_differentialComponent`: the complex built with such signs is
  isomorphic to the Khovanov complex, by a linear automorphism of the chains that keeps the
  bigrading.
* `KhovanovB.neg_one_pow_card_after_antisymm`: the signs that count the 1-smoothings after the
  crossing have opposite signs around the square faces.
-/

namespace KhovanovB

open Diagram Finset

universe u

/-- Signs of the edges of the cube of `D` with opposite signs around every square face give,
with the maps of the edges, the components of the Khovanov differential up to signs of the
states. -/
theorem exists_sign_differentialComponent (R : Type u) [CommRing R] (D : PD)
    (ε : D.State → D.Crossing → ℤ) (h1 : ∀ s c, ε s c = 1 ∨ ε s c = -1)
    (hε : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      ε s c * ε (Function.update s c true) c' = -(ε s c' * ε (Function.update s c' true) c)) :
    ∃ η : D.State → ℤ, (∀ s, η s = 1 ∨ η s = -1) ∧
      ∀ (c : D.Crossing) (f : EnhancedState D → R) (y : EnhancedState D),
        differentialComponent R D c (fun x => (η x.state : R) * f x) y =
          (η y.state : R) * edgeMap R D c (fun x => (ε x.state c : R) * f x) y := by
  obtain ⟨η, hη, h⟩ := CubeGauge.exists_gauge ε
    (fun s c => by rcases h1 s c with h | h <;> rw [h] <;> norm_num) hε
  refine ⟨η, fun s => mul_self_eq_one_iff.1 (hη s), fun c f y => ?_⟩
  rw [differentialComponent_eq_edgeMap, edgeMap_apply, edgeMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h0 : edgeIncidence mulCoeff comulCoeff D c x y = 0
  · rw [h0, Int.cast_zero, mul_zero, mul_zero, mul_zero]
  · obtain ⟨h2, h3⟩ := edgeIncidence_ne_zero h0
    have h4 : ε x.state c = η x.state * edgeSign x.state c * η y.state := by
      rw [h3]
      exact h x.state c h2
    have h5 : ((η y.state : ℤ) : R) * (η y.state : ℤ) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → R) (hη y.state)
    rw [h4]
    push_cast
    linear_combination (-(η x.state : R) * (edgeSign x.state c : R) * f x *
      (edgeIncidence mulCoeff comulCoeff D c x y : R)) * h5

/-- Signs of the edges of the cube of `D` with opposite signs around every square face give a
complex isomorphic to the Khovanov complex: a linear automorphism of the chains that keeps the
chains of every height and degree carries the maps of the edges with these signs to the
components of the Khovanov differential, and their sum to the Khovanov differential. -/
theorem exists_linearEquiv_differentialComponent (R : Type u) [CommRing R] (D : PD)
    (ε : D.State → D.Crossing → ℤ) (h1 : ∀ s c, ε s c = 1 ∨ ε s c = -1)
    (hε : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      ε s c * ε (Function.update s c true) c' = -(ε s c' * ε (Function.update s c' true) c)) :
    ∃ T : (EnhancedState D → R) ≃ₗ[R] (EnhancedState D → R),
      (∀ (i j : ℤ) (f : EnhancedState D → R),
        f ∈ bracketPiece R D i j → T f ∈ bracketPiece R D i j) ∧
      (∀ (c : D.Crossing) (f : EnhancedState D → R),
        differentialComponent R D c (T f) =
          T (edgeMap R D c fun x => (ε x.state c : R) * f x)) ∧
      ∀ f : EnhancedState D → R,
        differential R D (T f) = T (∑ c, edgeMap R D c fun x => (ε x.state c : R) * f x) := by
  obtain ⟨η, hη, h⟩ := exists_sign_differentialComponent R D ε h1 hε
  have hη2 : ∀ s, ((η s : ℤ) : R) * (η s : ℤ) = 1 := fun s => by
    rcases hη s with h | h <;> rw [h] <;> simp
  let m : (EnhancedState D → R) →ₗ[R] (EnhancedState D → R) :=
    { toFun := fun f x => (η x.state : R) * f x
      map_add' := fun f g => funext fun x => mul_add _ _ _
      map_smul' := fun r f => funext fun x => mul_left_comm _ _ _ }
  have hm : Function.Involutive m := fun f => funext fun x => by
    show (η x.state : R) * ((η x.state : R) * f x) = f x
    rw [← mul_assoc, hη2, one_mul]
  refine ⟨LinearEquiv.ofInvolutive m hm, fun i j f hf x hx => hf x fun h0 => hx ?_,
    fun c f => funext fun y => h c f y, fun f => ?_⟩
  · show (η x.state : R) * f x = 0
    rw [h0, mul_zero]
  · rw [differential_eq_sum_differentialComponent, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun c _ => funext fun y => h c f y

/-- Changing a crossing `k` to the 1-smoothing changes the sign `-1` to the number of
1-smoothings after the crossing `c` exactly when `k` comes after `c`. -/
theorem neg_one_pow_card_after_update {n : ℕ} (s : Fin n → Bool) (k c : Fin n)
    (hk : s k = false) :
    (-1 : ℤ) ^ (univ.filter fun j : Fin n => c < j ∧ Function.update s k true j = true).card =
      if c < k then -(-1 : ℤ) ^ (univ.filter fun j : Fin n => c < j ∧ s j = true).card
      else (-1 : ℤ) ^ (univ.filter fun j : Fin n => c < j ∧ s j = true).card := by
  by_cases hkc : c < k
  · rw [if_pos hkc]
    have : (univ.filter fun j : Fin n => c < j ∧ Function.update s k true j = true) =
        insert k (univ.filter fun j : Fin n => c < j ∧ s j = true) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases hj : j = k
      · subst hj; simp [hkc]
      · simp [hj]
    rw [this, card_insert_of_notMem (by simp [hk]), pow_succ]
    ring
  · rw [if_neg hkc]
    congr 2
    ext j
    simp only [mem_filter, mem_univ, true_and]
    by_cases hj : j = k
    · subst hj; simp [hkc, hk]
    · rw [Function.update_of_ne hj]

/-- The signs `-1` to the number of 1-smoothings after the crossing that changes have opposite
signs around every square face of the cube. -/
theorem neg_one_pow_card_after_antisymm {n : ℕ} (s : Fin n → Bool) {c c' : Fin n}
    (hne : c ≠ c') (hc : s c = false) (hc' : s c' = false) :
    (-1 : ℤ) ^ (univ.filter fun j : Fin n => c < j ∧ s j = true).card *
        (-1 : ℤ) ^ (univ.filter fun j : Fin n =>
          c' < j ∧ Function.update s c true j = true).card =
      -((-1 : ℤ) ^ (univ.filter fun j : Fin n => c' < j ∧ s j = true).card *
        (-1 : ℤ) ^ (univ.filter fun j : Fin n =>
          c < j ∧ Function.update s c' true j = true).card) := by
  rw [neg_one_pow_card_after_update s c c' hc, neg_one_pow_card_after_update s c' c hc']
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_neg (not_lt_of_gt h), if_pos h]; ring
  · rw [if_pos h, if_neg (not_lt_of_gt h)]; ring

end KhovanovB
