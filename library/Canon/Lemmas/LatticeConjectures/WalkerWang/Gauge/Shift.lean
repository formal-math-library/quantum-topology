import Canon.Lemmas.FusionTheory.Vacuum
import Canon.Lemmas.FusionTheory.WalkerWang.VisitUnitary
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Lift

/-!
# Shifts of lifted labels by elements over the vacuum

Lifted labels of a configuration are unique up to elements `l` with `proj l = one`. For such `l`
the associator and the exchange with the vacuum are trivial, so the cochain `μ` and the bicharacter
`c` of a lift change under a shift by explicit factors: with `g_l x = μ (l, x)`,

`μ (x + l, y + m) = μ (x, y) · g_{l+m} (x + y) / (g_l x · g_m y) · μ (l, m) / c (m, x)`.

The factors `g` cancel over the two ends of an edge.

## Main results

* `LatticeConjectures.PointedLift.μ_shift`: the change of a vertex weight.
* `LatticeConjectures.PointedLift.c_eq_div_left`, `c_eq_div_right`: the bicharacter against an
  element over the vacuum.
-/

namespace LatticeConjectures

open FusionTheory

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

namespace PointedLift

variable {B : T.Braiding} {A : Type*} [AddCommGroup A] (K : PointedLift B A) {l m : A}

/-- The coboundary of the cochain is one where the first argument lies over the vacuum. -/
theorem μ_cocycle_left (hl : K.proj l = T.one) (x y : A) :
    K.μ x y * K.μ l (x + y) = K.μ (l + x) y * K.μ l x := by
  obtain ⟨ψ⟩ := K.nonempty_V x y
  have h := K.F_eq l x y
  rw [hl] at h
  have h1 := h _ ⟨_, T.unitR _, ψ⟩ ⟨_, T.unitR _, ψ⟩
  rw [T.F_vacuum_left, if_pos rfl, eq_comm, Circle.coe_eq_one, div_eq_one] at h1
  exact h1

/-- The coboundary of the cochain is one where the middle argument lies over the vacuum. -/
theorem μ_cocycle_mid (hl : K.proj l = T.one) (x y : A) :
    K.μ l y * K.μ x (l + y) = K.μ (x + l) y * K.μ x l := by
  obtain ⟨ψ⟩ := K.nonempty_V x y
  have h := K.F_eq x l y
  rw [hl] at h
  have h1 := h _ ⟨_, T.unitL _, ψ⟩ ⟨_, ψ, T.unitR _⟩
  rw [T.F_vacuum_middle, if_pos rfl, eq_comm, Circle.coe_eq_one, div_eq_one] at h1
  exact h1

/-- The bicharacter with an element over the vacuum on the right is a ratio of cochains. -/
theorem c_eq_div_right (hl : K.proj l = T.one) (x : A) : K.c x l = K.μ x l / K.μ l x := by
  have h := K.R_eq x l
  rw [hl] at h
  have h1 := h _ (T.unitL _) (T.unitR _)
  rw [B.R_vacuum_right, eq_comm, Circle.coe_eq_one, div_eq_one] at h1
  exact eq_div_of_mul_eq' h1

/-- The bicharacter with an element over the vacuum on the left is a ratio of cochains. -/
theorem c_eq_div_left (hl : K.proj l = T.one) (x : A) : K.c l x = K.μ l x / K.μ x l := by
  have h := K.R_eq l x
  rw [hl] at h
  have h1 := h _ (T.unitR _) (T.unitL _)
  rw [B.R_vacuum_left, eq_comm, Circle.coe_eq_one, div_eq_one] at h1
  exact eq_div_of_mul_eq' h1

/-- An element over the vacuum has trivial monodromy with every element. -/
theorem c_mul_c_eq_one (hl : K.proj l = T.one) (x : A) : K.c l x * K.c x l = 1 := by
  rw [K.c_eq_div_left hl, K.c_eq_div_right hl, div_mul_div_cancel, div_self']

/-- The bicharacter with an element over the vacuum on the right is the inverse of that with it
on the left. -/
theorem c_eq_inv_swap (hl : K.proj l = T.one) (x : A) : K.c x l = (K.c l x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (K.c_mul_c_eq_one hl x)

/-- The change of the cochain when its first argument moves by an element over the vacuum. -/
theorem μ_add_left (hl : K.proj l = T.one) (x y : A) :
    K.μ (x + l) y = K.μ x y * K.μ l (x + y) / K.μ l x := by
  rw [eq_div_iff_mul_eq', add_comm x l, K.μ_cocycle_left hl]

/-- The change of the cochain when its second argument moves by an element over the vacuum. -/
theorem μ_add_right (hm : K.proj m = T.one) (x y : A) :
    K.μ x (y + m) = K.μ x y * K.μ m (x + y) / (K.μ m y * K.c m x) := by
  have h1 := K.μ_cocycle_mid hm x y
  rw [K.μ_add_left hm, add_comm m y, mul_comm (K.μ m y)] at h1
  rw [eq_div_iff_mul_eq', ← mul_assoc, h1, K.c_eq_div_left hm]
  simp [div_eq_mul_inv, mul_assoc]

/-- The ratio of the cochain at the sum of two elements over the vacuum. -/
theorem μ_vacuum_add (hl : K.proj l = T.one) (x : A) :
    K.μ l (m + x) = K.μ (l + m) x * K.μ l m / K.μ m x := by
  rw [eq_div_iff_mul_eq', mul_comm, K.μ_cocycle_left hl]

/-- The change of a vertex weight when both lifted labels move over the vacuum. -/
theorem μ_shift (hl : K.proj l = T.one) (hm : K.proj m = T.one) (x y : A) :
    K.μ (x + l) (y + m) = K.μ x y * (K.μ (l + m) (x + y) / (K.μ l x * K.μ m y)) *
      (K.μ l m / K.c m x) := by
  rw [K.μ_add_left hl, K.μ_add_right hm, show x + (y + m) = m + (x + y) by abel,
    K.μ_vacuum_add hl]
  simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

end PointedLift

end LatticeConjectures
