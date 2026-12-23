/-
The number of solutions modulo `N` of a system of linear equations with a diagonal form.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Counting the solutions of `M v = 0` modulo `N` from a diagonal form

Let `M` be a square matrix with integer entries and let `U M V = diag (d₁, …, d_r)` with `U` and
`V` invertible over the integers, for instance its Smith normal form.  For `N ≠ 0` the system
`M v = 0` has exactly `∏ gcd (dᵢ, N)` solutions `v` with entries in `ℤ/N`.

## Main results

* `ZMod.card_intCast_mul_eq_zero`: the equation `d x = 0` has `gcd (d, N)` solutions in `ℤ/N`.
* `Matrix.card_mulVec_eq_zero_of_diagonal`: the number of solutions of `M v = 0` modulo `N`
  from a diagonal form of `M`.
-/

/-- The equation `d * x = 0` has `gcd (d, N)` solutions `x` in `ℤ/N`, for `N ≠ 0`. -/
theorem ZMod.card_intCast_mul_eq_zero (N : ℕ) [NeZero N] (d : ℤ) :
    Nat.card {x : ZMod N // (d : ZMod N) * x = 0} = Nat.gcd d.natAbs N := by
  have hN : N ≠ 0 := NeZero.ne N
  -- the equation for `d` is the equation for `|d|`
  have habs : ∀ x : ZMod N, (d : ZMod N) * x = 0 ↔ ((d.natAbs : ℕ) : ZMod N) * x = 0 := by
    intro x
    rcases Int.natAbs_eq d with h | h
    · rw [← Int.cast_natCast, ← h]
    · rw [← Int.cast_natCast]
      nth_rewrite 1 [h]
      rw [Int.cast_neg, neg_mul, neg_eq_zero]
  set a : ZMod N := ((d.natAbs : ℕ) : ZMod N) with ha
  set f : ZMod N →+ ZMod N := AddMonoidHom.mulLeft a with hf
  have hker : Nat.card {x : ZMod N // (d : ZMod N) * x = 0} = Nat.card f.ker :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      rw [habs, AddMonoidHom.mem_ker]
      rfl)
  have hrange : f.range = AddSubgroup.zmultiples a := by
    ext y
    rw [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(x.val : ℤ), ?_⟩
      change _ = a * x
      rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
    · rintro ⟨k, rfl⟩
      refine ⟨(k : ZMod N), ?_⟩
      change a * (k : ZMod N) = _
      rw [zsmul_eq_mul, mul_comm]
  have h1 : Nat.card (ZMod N) = Nat.card (ZMod N ⧸ f.ker) * Nat.card f.ker :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  have h2 : Nat.card (ZMod N ⧸ f.ker) = N / N.gcd d.natAbs := by
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, hrange,
      Nat.card_zmultiples, ha, ZMod.addOrderOf_coe _ hN]
  rw [Nat.card_zmod, h2] at h1
  rw [hker, Nat.gcd_comm]
  have hg : N.gcd d.natAbs ∣ N := Nat.gcd_dvd_left _ _
  obtain ⟨q, hq⟩ := hg
  have hg0 : 0 < N.gcd d.natAbs := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hN)
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hq
      exact absurd hq hN
    · exact h
  have hdiv : N / N.gcd d.natAbs = q := Nat.div_eq_of_eq_mul_right hg0 hq
  rw [hdiv] at h1
  have h3 : q * N.gcd d.natAbs = q * Nat.card f.ker := by
    rw [← h1, mul_comm]
    exact hq.symm
  exact (Nat.eq_of_mul_eq_mul_left hq0 h3).symm

namespace Matrix

open Matrix

/-- **Counting solutions from a diagonal form.**  Let `M`, `U`, `V` be square matrices with
integer entries such that `U M V` is the diagonal matrix with the entries `d i`, and let `U` have
a left inverse and `V` a right inverse.  For `N ≠ 0` the number of vectors `v` with entries in
`ℤ/N` and `M v = 0` is the product of the numbers `gcd (d i, N)`. -/
theorem card_mulVec_eq_zero_of_diagonal {r : ℕ} (M U U' V V' : Matrix (Fin r) (Fin r) ℤ)
    (d : Fin r → ℤ) (hD : U * M * V = diagonal d) (hU : U' * U = 1) (hV : V * V' = 1) (N : ℕ)
    [NeZero N] :
    Nat.card {v : Fin r → ZMod N // (M.map (Int.cast : ℤ → ZMod N)) *ᵥ v = 0} =
      ∏ i, Nat.gcd (d i).natAbs N := by
  set φ : ℤ →+* ZMod N := Int.castRingHom (ZMod N) with hφ
  have hmap : ∀ X : Matrix (Fin r) (Fin r) ℤ, X.map (Int.cast : ℤ → ZMod N) = X.map φ :=
    fun _ => rfl
  have hV' : V' * V = 1 := mul_eq_one_comm.1 hV
  have hVm : V.map φ * V'.map φ = 1 := by
    rw [← Matrix.map_mul, hV, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hVm' : V'.map φ * V.map φ = 1 := by
    rw [← Matrix.map_mul, hV', Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hUm : U'.map φ * U.map φ = 1 := by
    rw [← Matrix.map_mul, hU, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hDm : U.map φ * M.map φ * V.map φ = diagonal fun i => (d i : ZMod N) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hD, Matrix.diagonal_map (map_zero φ)]
    rfl
  -- the solutions of `M v = 0` correspond to the solutions of the diagonal system
  have e : {v : Fin r → ZMod N // (M.map φ) *ᵥ v = 0} ≃
      {u : Fin r → ZMod N // ∀ i, (d i : ZMod N) * u i = 0} :=
    { toFun := fun v => ⟨V'.map φ *ᵥ v.1, by
        have h : (diagonal fun i => (d i : ZMod N)) *ᵥ (V'.map φ *ᵥ v.1) = 0 := by
          rw [← hDm, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hVm, Matrix.mul_one,
            ← mulVec_mulVec, v.2, mulVec_zero]
        intro i
        have hi := congrFun h i
        rwa [mulVec_diagonal] at hi⟩
      invFun := fun u => ⟨V.map φ *ᵥ u.1, by
        have h : (diagonal fun i => (d i : ZMod N)) *ᵥ u.1 = 0 := by
          funext i
          rw [mulVec_diagonal]
          exact u.2 i
        rw [← hDm, ← mulVec_mulVec, ← mulVec_mulVec] at h
        have h' := congrArg (fun x => U'.map φ *ᵥ x) h
        simp only [mulVec_mulVec, mulVec_zero] at h'
        rw [← Matrix.mul_assoc, hUm, Matrix.one_mul, ← mulVec_mulVec] at h'
        exact h'⟩
      left_inv := fun v => Subtype.ext (by
        change V.map φ *ᵥ (V'.map φ *ᵥ v.1) = v.1
        rw [mulVec_mulVec, hVm, one_mulVec])
      right_inv := fun u => Subtype.ext (by
        change V'.map φ *ᵥ (V.map φ *ᵥ u.1) = u.1
        rw [mulVec_mulVec, hVm', one_mulVec]) }
  have e' : {u : Fin r → ZMod N // ∀ i, (d i : ZMod N) * u i = 0} ≃
      ∀ i, {x : ZMod N // (d i : ZMod N) * x = 0} :=
    { toFun := fun u i => ⟨u.1 i, u.2 i⟩
      invFun := fun x => ⟨fun i => (x i).1, fun i => (x i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hmap, Nat.card_congr (e.trans e'), Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => ZMod.card_intCast_mul_eq_zero N (d i)

end Matrix
