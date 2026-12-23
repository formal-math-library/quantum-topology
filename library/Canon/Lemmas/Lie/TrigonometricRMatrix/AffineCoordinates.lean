import Canon.Lemmas.Lie.TrigonometricRMatrix.ExtendedLabels

/-!
# Coordinates on the labels of the extended diagram

Let `θ` be the highest root. A root `β` and an integer congruent to its height modulo
`height θ + 1` are the value and the sum of exactly one family of integer coefficients of the
labels, and for every root or zero weight all coefficients of such a family have one sign.

## Main results

* `LieAlgebra.BelavinDrinfeld.exists_labelCoeff`: existence of the coordinates.
* `LieAlgebra.BelavinDrinfeld.labelCoeff_unique`: their uniqueness.
* `LieAlgebra.BelavinDrinfeld.labelCoeff_sign`: their sign.
-/

noncomputable section

open Module LieModule
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}

/-- The integer combination of the labels with given coefficients. -/
def labelSum (b : (rootSystem H).Base) (θ : H.root) (c : Option b.support → ℤ) : Dual ℂ H :=
  ∑ o, c o • o.elim (-(rootSystem H).root θ) (simpleRoot b)

theorem labelSum_add (c d : Option b.support → ℤ) :
    labelSum b θ (c + d) = labelSum b θ c + labelSum b θ d := by
  simp [labelSum, add_smul, Finset.sum_add_distrib]

theorem labelSum_neg (c : Option b.support → ℤ) : labelSum b θ (-c) = -labelSum b θ c := by
  simp [labelSum]

theorem labelSum_zero : labelSum b θ (0 : Option b.support → ℤ) = 0 := by simp [labelSum]

/-- It is the combination of the extended simple roots. -/
theorem labelSum_def {hθ : ∀ β : H.root, b.height β ≤ b.height θ} (c : Option b.support → ℤ) :
    labelSum b θ c = ∑ o, c o • extendedSimpleRoot b θ hθ o := rfl

theorem labelSum_eq (c : Option b.support → ℤ) :
    labelSum b θ c = (∑ j, c (some j) • simpleRoot b j) - c none • (rootSystem H).root θ := by
  rw [labelSum, Fintype.sum_option, sub_eq_add_neg, add_comm]
  simp

/-- The integer coordinates of a root. -/
theorem root_eq_sum_simpleRoot (β : H.root) :
    (rootSystem H).root β = ∑ j, rootCoef b β j • simpleRoot b j := by
  rw [root_eq_sum_rootCoef b β]
  exact Finset.sum_congr rfl fun j _ ↦ Int.cast_smul_eq_zsmul ℂ _ _

variable (hθ : ∀ β : H.root, b.height β ≤ b.height θ)
include hθ

omit hθ in
/-- Coordinates of a root and an integer congruent to its height. -/
theorem exists_labelCoeff (β : H.root) (k : ℤ) :
    ∃ c : Option b.support → ℤ, c none = k ∧ labelSum b θ c = (rootSystem H).root β ∧
      ∑ o, c o = b.height β + k * (b.height θ + 1) := by
  set n := rootCoef b θ
  set f := rootCoef b β
  have hn : (rootSystem H).root θ = ∑ j, n j • simpleRoot b j := root_eq_sum_simpleRoot θ
  have hf : (rootSystem H).root β = ∑ j, f j • simpleRoot b j := root_eq_sum_simpleRoot β
  have hht := height_eq_sum_rootCoef b θ
  have hhf := height_eq_sum_rootCoef b β
  refine ⟨fun o ↦ o.elim k fun j ↦ f j + k * n j, rfl, ?_, ?_⟩
  · rw [labelSum_eq, hn, hf]
    simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  · rw [Fintype.sum_option, hhf, hht]
    simp [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
    abel

/-- Coefficients of one value that agree at the extra label agree. -/
theorem labelCoeff_eq_of_none {c d : Option b.support → ℤ}
    (h : labelSum b θ c = labelSum b θ d) (h0 : c none = d none) : c = d := by
  have h' := eq_zero_of_sum_extendedSimpleRoot hθ (fun o ↦ (((c o - d o : ℤ)) : ℂ)) ?_
    (o₀ := none) (by simp [h0])
  · exact funext fun o ↦ sub_eq_zero.mp (Int.cast_eq_zero (α := ℂ) |>.mp (congrFun h' o))
  simp only [Int.cast_smul_eq_zsmul, sub_smul, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr h

/-- The coefficients of the value zero. -/
theorem exists_eq_mul_of_labelSum_eq_zero {c : Option b.support → ℤ}
    (h : labelSum b θ c = 0) :
    ∃ a : Option b.support → ℤ, (∀ o, 1 ≤ a o) ∧ ∑ o, a o = b.height θ + 1 ∧
      ∀ o, c o = c none * a o := by
  set n := rootCoef b θ
  have hn : (rootSystem H).root θ = ∑ j, n j • simpleRoot b j := root_eq_sum_simpleRoot θ
  have hn1 : ∀ j, 1 ≤ n j := one_le_rootCoef_highest hθ
  have hht := height_eq_sum_rootCoef b θ
  refine ⟨fun o ↦ o.elim 1 n, fun o ↦ ?_, ?_, congrFun (labelCoeff_eq_of_none hθ (h.trans ?_) ?_)⟩
  · cases o
    · exact le_rfl
    · exact hn1 _
  · rw [Fintype.sum_option, hht, add_comm]; rfl
  · rw [labelSum_eq, hn]
    simp [mul_smul, Finset.smul_sum]
  · simp

/-- The coefficients are determined by their value and their sum. -/
theorem labelCoeff_unique {c d : Option b.support → ℤ}
    (h : labelSum b θ c = labelSum b θ d) (hs : ∑ o, c o = ∑ o, d o) : c = d := by
  have h0 : labelSum b θ (c + -d) = 0 := by rw [labelSum_add, labelSum_neg, h, add_neg_cancel]
  obtain ⟨a, -, ha, hcd⟩ := exists_eq_mul_of_labelSum_eq_zero hθ h0
  have hsum : ∑ o, (c + -d) o = 0 := by simp [Finset.sum_add_distrib, hs]
  rw [Finset.sum_congr rfl fun o _ ↦ hcd o, ← Finset.mul_sum, ha, mul_eq_zero] at hsum
  refine labelCoeff_eq_of_none hθ h ?_
  have h1 := one_le_height_highest hθ
  have := hsum.resolve_right (by omega)
  simp only [Pi.add_apply, Pi.neg_apply] at this
  omega

/-- The coefficients of a root or of zero have one sign. -/
theorem labelCoeff_sign {c : Option b.support → ℤ} {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) (hx0 : x ≠ 0) :
    (∀ o, 0 ≤ c o) ∨ ∀ o, c o ≤ 0 := by
  by_cases h0 : labelSum b θ c = 0
  · obtain ⟨a, ha, -, hc⟩ := exists_eq_mul_of_labelSum_eq_zero hθ h0
    rcases le_total 0 (c none) with h | h
    · exact Or.inl fun o ↦ hc o ▸ mul_nonneg h (zero_le_one.trans (ha o))
    · exact Or.inr fun o ↦ hc o ▸ mul_nonpos_of_nonpos_of_nonneg h (zero_le_one.trans (ha o))
  let χ : Weight ℂ H g := ⟨_, fun hb ↦ hx0 (by rwa [rootSpace, hb, LieSubmodule.mem_bot] at hx)⟩
  have hχ : χ.IsNonZero := fun e ↦ h0 (DFunLike.coe_injective e)
  set β : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
  have hβ : labelSum b θ c = (rootSystem H).root β := DFunLike.coe_injective rfl
  set n := rootCoef b θ
  set f := rootCoef b β
  have hn : (rootSystem H).root θ = ∑ j, n j • simpleRoot b j := root_eq_sum_simpleRoot θ
  have hn1 : ∀ j, 1 ≤ n j := one_le_rootCoef_highest hθ
  have hf : (rootSystem H).root β = ∑ j, f j • simpleRoot b j := root_eq_sum_simpleRoot β
  have hc : c = fun o ↦ o.elim (c none) fun j ↦ f j + c none * n j := by
    refine labelCoeff_eq_of_none hθ ?_ rfl
    rw [hβ, hf, labelSum_eq, hn]
    simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  have hb : ∀ j, -n j ≤ f j ∧ f j ≤ n j := fun j ↦
    ⟨neg_rootCoef_highest_le hθ β j, rootCoef_le_highest hθ β j⟩
  rcases lt_trichotomy (c none) 0 with h | h | h
  · refine Or.inr fun o ↦ ?_
    rw [hc]
    cases o with
    | none => exact h.le
    | some j =>
      simp only [Option.elim_some]
      nlinarith [hn1 j, hb j]
  · by_cases hpos : b.IsPos β
    · refine Or.inl fun o ↦ ?_
      rw [hc]
      cases o with
      | none => exact h.ge
      | some j => simpa [h] using rootCoef_nonneg b hpos j
    · refine Or.inr fun o ↦ ?_
      rw [hc]
      cases o with
      | none => exact h.le
      | some j => simpa [h] using rootCoef_nonpos b hpos j
  · refine Or.inl fun o ↦ ?_
    rw [hc]
    cases o with
    | none => exact h.le
    | some j =>
      simp only [Option.elim_some]
      nlinarith [hn1 j, hb j]

/-- Coefficients of one sign with sum zero vanish. -/
theorem labelCoeff_eq_zero_of_sum_eq_zero {c : Option b.support → ℤ} {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) (hx0 : x ≠ 0) (hs : ∑ o, c o = 0) :
    c = 0 := by
  funext o
  rcases labelCoeff_sign hθ hx hx0 with h | h
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun o _ ↦ h o).mp hs o (Finset.mem_univ o)
  · exact (Finset.sum_eq_zero_iff_of_nonpos fun o _ ↦ h o).mp hs o (Finset.mem_univ o)

/-- Coefficients with positive sum are nonnegative. -/
theorem labelCoeff_nonneg {c : Option b.support → ℤ} {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) (hx0 : x ≠ 0) (hs : 0 < ∑ o, c o)
    (o : Option b.support) : 0 ≤ c o := by
  rcases labelCoeff_sign hθ hx hx0 with h | h
  · exact h o
  · exact absurd (Finset.sum_nonpos fun o _ ↦ h o) (not_le.mpr hs)

/-- Coefficients with negative sum are nonpositive. -/
theorem labelCoeff_nonpos {c : Option b.support → ℤ} {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) (hx0 : x ≠ 0) (hs : ∑ o, c o < 0)
    (o : Option b.support) : c o ≤ 0 := by
  rcases labelCoeff_sign hθ hx hx0 with h | h
  · exact absurd (Finset.sum_nonneg fun o _ ↦ h o) (not_le.mpr hs)
  · exact h o

end LieAlgebra.BelavinDrinfeld

end
