/-
Endomorphisms of the identity bimodule that read one input.
-/
import Canon.Lemmas.FurtherTheory.BorderedKnot.OneInputMaps
import Canon.Lemmas.FurtherTheory.BorderedKnot.ShortMorphisms

/-!
# Endomorphisms of the identity bimodule

The identity bimodule returns its one input.  The maps from it to itself that read one input are
linear maps of the slice algebra, and their differential measures how far these are from derivations
that commute with the differential.

This file contains lemmas and an auxiliary definition for them only.

## Main definitions

* `FurtherTheory.oneInput`: the morphism given by a linear map.

## Main results

* `FurtherTheory.differential_counting`: multiplication by the number of exterior generators is a
  derivation whose differential is that of the algebra.
-/

namespace FurtherTheory

open BorderedKnot SliceAlgebra DAOperations

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ} (g : PureElement m k S → SliceAlgebra m k S)

/-- The morphism from the identity bimodule to itself that reads one input `a` and returns `g a`. -/
noncomputable abbrev oneInput : DAMaps (identityBimodule m k S) (identityBimodule m k S) :=
  returning g

/-- Without input the differential is zero. -/
theorem differential_returning_nil (x y : IdemState m k) :
    (oneInput g).differential x [] y = 0 := by
  have h0 : ∀ z w, oneInput g z [] w = 0 := returning_of_length g (by simp)
  rw [DAMaps.differential_nil, h0, map_zero, zero_add,
    Finset.sum_eq_zero fun z _ => by rw [h0, mul_zero],
    Finset.sum_eq_zero fun z _ => by rw [h0, zero_mul], add_zero]

/-- On one input the differential measures by how much the maps do not commute with that of the
algebra. -/
theorem differential_returning_single (x : IdemState m k) (a : PureElement m k S)
    (y : IdemState m k) :
    (oneInput g).differential x [a] y =
      if a.left = x ∧ a.right = y then SliceAlgebra.differential (g a) +
        extend g (SliceAlgebra.differential (basisElem a)) else 0 := by
  have h0 : ∀ z w, oneInput g z [] w = 0 := returning_of_length g (by simp)
  have h1 : ∀ z w, (identityBimodule m k S).op z [] w = 0 := identityBimodule_op (by simp)
  rw [DAMaps.differential_single, Finset.sum_eq_zero fun z _ => by rw [h1, zero_mul],
    Finset.sum_eq_zero fun z _ => by rw [h0, mul_zero],
    Finset.sum_eq_zero fun z _ => by rw [h0, zero_mul],
    Finset.sum_eq_zero fun z _ => by rw [h1, mul_zero], add_zero, add_zero, add_zero,
    show extend (fun b => oneInput g x [b] y) (SliceAlgebra.differential (basisElem a)) = _ from
      extend_returning g x y _ fun p hp => states_of_differential (a := a) hp]
  by_cases h : a.left = x ∧ a.right = y
  · rw [if_pos h, if_pos h, show oneInput g x [a] y = g a from if_pos h]
  · rw [if_neg h, if_neg h, show oneInput g x [a] y = 0 from if_neg h, map_zero, add_zero]

/-- On two inputs the differential measures by how much the maps are no derivation. -/
theorem differential_returning_pair (x : IdemState m k) (a b : PureElement m k S)
    (y : IdemState m k) :
    (oneInput g).differential x [a, b] y =
      if a.left = x ∧ b.right = y then extend g (basisElem a * basisElem b) +
        if a.right = b.left then basisElem a * g b + g a * basisElem b else 0 else 0 := by
  have h0 : ∀ as, as.length ≠ 1 → ∀ z w, oneInput g z as w = 0 := fun _ h =>
    returning_of_length g h
  have h1 : ∀ as, as.length ≠ 1 → ∀ z w, (identityBimodule m k S).op z as w = 0 := fun _ h =>
    identityBimodule_op h
  have hz : ∀ f : PureElement m k S → SliceAlgebra m k S, (∀ p, f p = 0) → ∀ v, extend f v = 0 :=
    fun f hf v => by rw [funext hf, extend_zero]
  have t1 : ∑ z, (identityBimodule m k S).op x [] z * oneInput g z [a, b] y = 0 :=
    Finset.sum_eq_zero fun z _ => by rw [h1 [] (by simp), zero_mul]
  have t2 : ∑ z, (identityBimodule m k S).op x [a, b] z * oneInput g z [] y = 0 :=
    Finset.sum_eq_zero fun z _ => by rw [h0 [] (by simp), mul_zero]
  have t3 : ∑ z, oneInput g x [] z * (identityBimodule m k S).op z [a, b] y = 0 :=
    Finset.sum_eq_zero fun z _ => by rw [h0 [] (by simp), zero_mul]
  have t4 : ∑ z, oneInput g x [a, b] z * (identityBimodule m k S).op z [] y = 0 :=
    Finset.sum_eq_zero fun z _ => by rw [h1 [] (by simp), mul_zero]
  rw [DAMaps.differential_pair, h0 [a, b] (by simp), map_zero, zero_add,
    hz _ fun u => h0 [u, b] (by simp) x y, hz _ fun u => h0 [a, u] (by simp) x y, add_zero,
    zero_add, t1, t2, t3, t4, zero_add, add_zero, zero_add, add_zero,
    show extend (fun b => oneInput g x [b] y) (basisElem a * basisElem b) = _ from
      extend_returning g x y _ fun p hp => ⟨(states_of_mul hp).1, (states_of_mul hp).2.1⟩]
  have e1 := sum_returning basisElem g x y a b
  have e2 := sum_returning g basisElem x y a b
  refine (congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) e1 e2)).trans ?_
  by_cases h : a.left = x ∧ b.right = y
  · by_cases h' : a.right = b.left
    · rw [if_pos h, if_pos h, if_pos ⟨h.1, h.2, h'⟩, if_pos ⟨h.1, h.2, h'⟩, if_pos h']
    · rw [if_pos h, if_pos h, if_neg fun e => h' e.2.2, if_neg fun e => h' e.2.2, if_neg h',
        add_zero]
  · rw [if_neg h, if_neg h, if_neg fun e => h ⟨e.1, e.2.1⟩, if_neg fun e => h ⟨e.1, e.2.1⟩,
      add_zero, add_zero]

/-- On longer lists the differential is zero. -/
theorem differential_returning_of_length {as : List (PureElement m k S)} (h : 3 ≤ as.length)
    (x y : IdemState m k) :
    (oneInput g).differential x as y = 0 := by
  have h0 : ∀ z (as : List (PureElement m k S)) w, 2 ≤ as.length → oneInput g z as w = 0 :=
    fun z as w h => returning_of_length g (by omega) z w
  have h1 : ∀ z (as : List (PureElement m k S)) w, 2 ≤ as.length → (identityBimodule m k S).op z as w = 0 :=
    fun z as w h => identityBimodule_op (by omega) z w
  exact DAMaps.differential_eq_zero_of_long h1 h1 h0 x as y (by omega) h

/-- Multiplication by the number of exterior generators is a derivation, and the differential of the
algebra is its differential. -/
theorem differential_counting :
    (oneInput (m := m) (k := k) (S := S) counted).differential =
      oneInput fun a => SliceAlgebra.differential (basisElem a) := by
  refine funext fun x => funext fun as => funext fun y => ?_
  match as with
  | [] => exact differential_returning_nil counted x y
  | [a] =>
    rw [differential_returning_single]
    show _ = if _ then _ else _
    refine if_congr Iff.rfl ?_ rfl
    rw [extend_counted fun p hp => (card_of_differential hp).1, counted, map_nsmul]
    rcases hn : a.gens.card with _ | n
    · rw [differential_basisElem, Finset.card_eq_zero.1 hn, Finset.sum_empty, smul_zero, add_zero]
    · rw [Nat.add_sub_cancel, succ_nsmul', add_assoc, ZModModule.add_self, add_zero]
  | [a, b] =>
    rw [differential_returning_pair, extend_counted fun p hp => (states_of_mul hp).2.2]
    show _ = (0 : SliceAlgebra m k S)
    split_ifs with h h'
    · rw [counted, counted, mul_smul_comm, smul_mul_assoc, ← add_smul, add_comm b.gens.card,
        ZModModule.add_self]
    · rw [mul_def, mulHom_basisElem, PureElement.mul, if_neg fun e => h' e.1, add_zero]
      exact smul_zero _
    · rfl
  | a :: b :: c :: r => exact differential_returning_of_length counted (by simp) x y

end FurtherTheory
