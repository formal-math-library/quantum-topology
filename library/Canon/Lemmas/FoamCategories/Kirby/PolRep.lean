import Canon.Lemmas.FoamCategories.Kirby.DottedSymmetrizer
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The polynomial representation of parallel strands

Parallel strands indexed by `ι` act on functions on subsets of `ι`, written as functions
`(ι → Bool) → k`: the value at `s` is the coefficient of the square-free monomial of the strands
where `s` is true (Hogancamp–Rose–Wedrich, §3.4). The turnback of two strands and the dots satisfy
the relations of the dotted Temperley–Lieb category.

## Main results

* `FoamCat.Kirby.dottedTLTwo_pol`: the relations on `n + 1` strands.
-/

namespace FoamCat.Kirby.Pol

open Equiv

variable (k : Type*) [CommRing k] {ι : Type*} [DecidableEq ι]

/-- The turnback of the strands `a` and `b` in the polynomial representation. -/
def turn (a b : ι) : Module.End k ((ι → Bool) → k) where
  toFun f s := if s a = s b then 0 else f s + f (s ∘ swap a b)
  map_add' f g := by
    funext s
    simp only [Pi.add_apply]
    split_ifs
    · rw [add_zero]
    · ring
  map_smul' c f := by
    funext s
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs
    · rw [mul_zero]
    · ring

/-- The dot on the strand `j`: multiplication by its variable. -/
def dot (j : ι) : Module.End k ((ι → Bool) → k) where
  toFun f s := if s j then f (Function.update s j false) else 0
  map_add' f g := by
    funext s
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    funext s
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

variable {k}

/-- The value of a turnback. -/
theorem turn_apply (a b : ι) (f : (ι → Bool) → k) (s : ι → Bool) :
    turn k a b f s = if s a = s b then 0 else f s + f (s ∘ swap a b) := rfl

/-- The value of a dot. -/
theorem dot_apply (j : ι) (f : (ι → Bool) → k) (s : ι → Bool) :
    dot k j f s = if s j then f (Function.update s j false) else 0 := rfl

/-- Exchanging two values of a function with different values there is updating both. -/
theorem comp_swap_eq (a b : ι) (s : ι → Bool) :
    s ∘ swap a b = Function.update (Function.update s a (s b)) b (s a) :=
  (Equiv.comp_swap_eq_update a b s).trans (by
    rcases eq_or_ne a b with rfl | h
    · rfl
    · rw [Function.update_comm h.symm])

/-- A circle has the value two. -/
theorem turn_sq (a b : ι) : turn k a b * turn k a b = 2 * turn k a b := by
  ext f s
  simp only [Module.End.mul_apply, turn_apply, two_mul, LinearMap.add_apply, Pi.add_apply,
    Function.comp_apply, swap_apply_left, swap_apply_right]
  by_cases hs : s a = s b
  · simp [hs]
  · rw [if_neg hs, if_neg hs, if_neg (Ne.symm hs)]
    have : (s ∘ swap a b) ∘ swap a b = s := by funext i; simp
    rw [this]
    abel

/-- The zigzag relation of two turnbacks with a common strand. -/
theorem turn_zigzag {a b c : ι} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    turn k a b * turn k b c * turn k a b = turn k a b ∧
      turn k b c * turn k a b * turn k b c = turn k b c := by
  constructor <;>
  · ext f s
    have upd : ∀ i v, s i = v → Function.update s i v = s := by
      rintro i v rfl
      exact Function.update_eq_self i s
    simp only [Module.End.mul_apply, turn_apply, comp_swap_eq]
    cases ha : s a <;> cases hb : s b <;> cases hc : s c <;>
      simp [ha, hb, hc, upd, hab, hbc, hac, hab.symm, hbc.symm, hac.symm,
        Function.update_comm, Function.update_idem] <;>
      abel

/-- Turnbacks of disjoint pairs commute. -/
theorem turn_comm {a b c d : ι} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    turn k a b * turn k c d = turn k c d * turn k a b := by
  ext f s
  have h1 : (s ∘ swap a b) c = s c ∧ (s ∘ swap a b) d = s d := by
    simp [swap_apply_of_ne_of_ne hac.symm hbc.symm, swap_apply_of_ne_of_ne had.symm hbd.symm]
  have h2 : (s ∘ swap c d) a = s a ∧ (s ∘ swap c d) b = s b := by
    simp [swap_apply_of_ne_of_ne hac had, swap_apply_of_ne_of_ne hbc hbd]
  have h3 : (s ∘ swap a b) ∘ swap c d = (s ∘ swap c d) ∘ swap a b := by
    funext i
    simp only [Function.comp_apply]
    congr 1
    rw [swap_apply_def, swap_apply_def, swap_apply_def, swap_apply_def]
    split_ifs <;> simp_all
  simp only [Module.End.mul_apply, turn_apply, h1, h2, h3]
  split_ifs <;> first | rfl | abel

/-- Two dots on one strand vanish. -/
theorem dot_sq (j : ι) : dot k j * dot k j = 0 := by
  ext f s
  simp [dot_apply]

/-- Dots commute. -/
theorem dot_comm (i j : ι) : dot k i * dot k j = dot k j * dot k i := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  ext f s
  simp only [Module.End.mul_apply, dot_apply, Function.update_of_ne h,
    Function.update_of_ne h.symm, Function.update_comm h]
  split_ifs <;> rfl

/-- A dot slides around either half of a turnback, and the neck can be cut. -/
theorem dot_turn {a b : ι} (h : a ≠ b) :
    dot k a * turn k a b = dot k b * turn k a b ∧
      turn k a b * dot k a = turn k a b * dot k b ∧
      dot k a + dot k b = turn k a b * dot k a + dot k a * turn k a b := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext f s
    have upd : ∀ i v, s i = v → Function.update s i v = s := by
      rintro i v rfl
      exact Function.update_eq_self i s
    have upd' : ∀ v w, s a = v →
        Function.update (Function.update s b w) a v = Function.update s b w := by
      intro v w hv
      rw [← hv, ← Function.update_of_ne h w s, Function.update_eq_self]
    simp only [Module.End.mul_apply, LinearMap.add_apply, Pi.add_apply, dot_apply, turn_apply,
      comp_swap_eq]
    cases ha : s a <;> cases hb : s b <;>
      simp [ha, hb, upd, upd', h, h.symm, Function.update_comm h, Function.update_idem] <;>
      first | rfl | abel

/-- A turnback commutes with the dots on the other strands. -/
theorem dot_turn_far {a b j : ι} (ha : j ≠ a) (hb : j ≠ b) :
    dot k j * turn k a b = turn k a b * dot k j := by
  ext f s
  have h1 : Function.update s j false ∘ swap a b = Function.update (s ∘ swap a b) j false := by
    rw [Function.update_comp_equiv]
    simp [swap_apply_of_ne_of_ne ha hb]
  simp only [Module.End.mul_apply, dot_apply, turn_apply, Function.update_of_ne ha.symm,
    Function.update_of_ne hb.symm, h1, Function.comp_apply, swap_apply_of_ne_of_ne ha hb]
  split_ifs <;> simp

end Pol

open Pol in
/-- The polynomial representation satisfies the relations of the dotted Temperley–Lieb category
on `n + 1` strands. -/
theorem dottedTLTwo_pol (k : Type*) [CommRing k] (n : ℕ) :
    DottedTLTwo (fun i : Fin n => turn k i.castSucc i.succ) (fun j : Fin (n + 1) => dot k j) where
  sq i := turn_sq i.castSucc i.succ
  zigzag_right i j h := by
    have hj : j.castSucc = i.succ := by ext; simp [← h]
    rw [hj]
    exact (turn_zigzag (Fin.castSucc_lt_succ (i := i)).ne
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)).1
  zigzag_left i j h := by
    have hj : j.castSucc = i.succ := by ext; simp [← h]
    rw [hj]
    exact (turn_zigzag (Fin.castSucc_lt_succ (i := i)).ne
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)).2
  comm i j h := turn_comm (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
    (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
  dot_sq := Pol.dot_sq
  dot_comm := Pol.dot_comm
  dot_e i := (dot_turn (Fin.castSucc_lt_succ (i := i)).ne).1
  e_dot i := (dot_turn (Fin.castSucc_lt_succ (i := i)).ne).2.1
  neck i := (dot_turn (Fin.castSucc_lt_succ (i := i)).ne).2.2
  far i j h₁ h₂ := dot_turn_far h₁ h₂

end FoamCat.Kirby
