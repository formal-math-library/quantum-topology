import Canon.Khovanov.ArcAlgebra.SpringerFibre
import Canon.Lemmas.Khovanov.SpringerFibre.Homeo

/-!
# The `(n, n)` Springer fibre and the union of the tori

`Khovanov.SpringerFibre (twoBlockNilpotent n)` is homeomorphic to the union `S̃` of the tori
`{x : (ℂP¹)^{2n} | x (a i) = x i}` over the crossingless matchings `a`.
-/

noncomputable section

open Module

namespace Khovanov.SpringerFibre

variable {n : ℕ}

/-- The nilpotent map of two blocks is the lowering map. -/
theorem twoBlockNilpotent_eq_lower (n : ℕ) : twoBlockNilpotent n = lower n := by
  refine LinearMap.ext fun v => ?_
  ext p
  rfl

/-- The ambient space has dimension `2n`. -/
theorem finrank_amb (n : ℕ) : finrank ℂ (Amb n) = 2 * n := by
  rw [finrank_euclideanSpace, Fintype.card_prod]
  simp

/-- A flag continued constantly above the top is a point of the Springer fibre. -/
def ofStepFlag (F : StepFlag n) : SpringerFibre (twoBlockNilpotent n) :=
  ⟨fun i => F.space ⟨min i (2 * n), by omega⟩,
    fun i => by rw [F.finrank_space, finrank_amb],
    monotone_nat_of_le_succ fun i => by
      by_cases h : i < 2 * n
      · have h' := F.le_succ ⟨i, h⟩
        simpa [Nat.min_eq_left h.le, Nat.min_eq_left (Nat.succ_le_of_lt h)] using h'
      · simp [Nat.min_eq_right (not_lt.1 h),
          Nat.min_eq_right (Nat.le_succ_of_le (not_lt.1 h))],
    fun i => by
      simp only [twoBlockNilpotent_eq_lower]
      by_cases h : i < 2 * n
      · have h' := F.lower_le ⟨i, h⟩
        simpa [Nat.min_eq_left h.le, Nat.min_eq_left (Nat.succ_le_of_lt h)] using h'
      · have htop : F.space ⟨min i (2 * n), by omega⟩ = ⊤ := by
          refine Submodule.eq_top_of_finrank_eq ?_
          rw [F.finrank_space, finrank_amb]
          exact Nat.min_eq_right (not_lt.1 h)
        rw [htop]
        exact le_top⟩

/-- The members up to the dimension of a point of the Springer fibre. -/
def toStepFlagOfFibre (V : SpringerFibre (twoBlockNilpotent n)) : StepFlag n where
  space i := V.space i
  finrank_space i := by
    rw [V.finrank_space, finrank_amb]
    omega
  le_succ i := V.monotone_space (by simp)
  lower_le i := by
    rw [← twoBlockNilpotent_eq_lower]
    exact V.map_space_succ_le i

/-- The Springer fibre is the space of flags lowered by a step. -/
def homeomorphStepFlag (n : ℕ) : SpringerFibre (twoBlockNilpotent n) ≃ₜ StepFlag n where
  toFun := toStepFlagOfFibre
  invFun := ofStepFlag
  left_inv V := by
    refine SpringerFlag.ext (funext fun i => ?_)
    by_cases h : i ≤ 2 * n
    · exact congrArg V.space (Nat.min_eq_left h)
    · have htop : ∀ j, 2 * n ≤ j → V.space j = ⊤ := fun j hj => Submodule.eq_top_of_finrank_eq (by
        rw [V.finrank_space, finrank_amb]
        omega)
      exact (htop _ (le_of_eq (Nat.min_eq_right (by omega)).symm)).trans (htop i (by omega)).symm
  right_inv F := StepFlag.ext (funext fun i => by
    simp only [toStepFlagOfFibre, ofStepFlag, SpringerFlag.space_mk, Nat.min_eq_left
        (Nat.le_of_lt_succ i.2)])
  continuous_toFun := by
    rw [continuous_induced_rng]
    have h : Continuous fun (V : SpringerFibre (twoBlockNilpotent n)) (i : ℕ) =>
        (V.space i).starProjection := continuous_induced_dom
    exact continuous_pi fun i => (continuous_apply (i : ℕ)).comp h
  continuous_invFun := by
    rw [continuous_induced_rng]
    have h : Continuous (StepFlag.proj (n := n)) := continuous_induced_dom
    exact continuous_pi fun i =>
      (continuous_apply (⟨min i (2 * n), by omega⟩ : Fin (2 * n + 1))).comp h

/-- The `(n, n)` Springer fibre is homeomorphic to the union `S̃` of the tori. -/
def homeomorphTori (n : ℕ) : SpringerFibre (twoBlockNilpotent n) ≃ₜ DiagonalTori n :=
  (homeomorphStepFlag n).trans (homeomorphDiagonal n)

end Khovanov.SpringerFibre
