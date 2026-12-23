/-
The dimensions of the objects of the small diagrams of Blanchet's category.
-/
import Canon.Homfly.SUNSkein
import Canon.Lemmas.Homfly.SUNSkein.ColumnImage
import Canon.Lemmas.Homfly.SUNSkein.PointValues
import Canon.Lemmas.Homfly.SUNSkein.PurifiedPoint
import Canon.Lemmas.Homfly.SUNSkein.Ribbon
import Canon.Lemmas.Homfly.SUNSkein.RowTwo
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Dimensions

The dimension of the object of `μ` is the product over the cells `(i, j)` of `[N + j - i]` over
their hook lengths.  Here the two diagrams of two cells: the row has `[N] [N + 1] / [2]` and the
column `[N] [N - 1] / [2]`.

* `Homfly.SUNSkeinCategory.ribbonDim_young_of_trace`: the dimension is the trace of the Young
  idempotent.
* `Homfly.SUNSkeinCategory.ribbonDim_young_row_two`,
  `Homfly.SUNSkeinCategory.ribbonDim_young_column_two`: the values.
-/

open CategoryTheory MonoidalCategory BraidRep YoungDiagram QuantumGroup

universe w

noncomputable section

namespace Homfly.SUNSkeinCategory

variable {k : Type w} [Field k] {N : ℕ} (x s : kˣ)

/-- The dimension of the object of a diagram is the trace of its Young idempotent. -/
theorem ribbonDim_young_of_trace {μ : YoungDiagram} (hμ : μ ∈ completionLabels s) {a : k}
    (ha : TensorCat.ribbonTrace (CouponSkeinCategory.twist (k := k) (N := N) x s)
      (youngMorphism x s (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) μ) =
        a • 𝟙 (𝟙_ (CouponSkeinCategory k N x s))) :
    TensorCat.ribbonDim (twist (k := k) (N := N) x s) (young x s μ) =
      a • 𝟙 (𝟙_ (SUNSkeinCategory k N x s)) := by
  have hy := youngMorphism_comp_self_of_mem x s _
    (CouponSkeinCategory.crossing_point (k := k) (N := N) x s) hμ
  refine ObjectProperty.hom_ext _ ?_
  change TensorCat.ribbonDim (TensorIdeal.Quotient.natIsoId (sunNegligibleIdeal k N x s)
      (TensorCat.karoubiTwist (CouponSkeinCategory.twist (k := k) (N := N) x s)))
        (young x s μ).obj = a • 𝟙 (𝟙_ (purifiedCouponSkein k N x s))
  rw [young_obj x s hμ hy]
  exact TensorCat.ribbonDim_quotientCompletion_idem (CouponSkeinCategory.twist x s)
    (sunNegligibleIdeal k N x s) _ _ hy a ha

/-- The trace of the antisymmetriser of two points is `[N] [N - 1] / [2]`. -/
theorem ribbonTrace_antisymmetriser_two_eq (hN : 0 < N) :
    TensorCat.ribbonTrace (CouponSkeinCategory.twist (k := k) (N := N) x s)
        (antisymmetriser x s (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) 2) =
      (qInt s N * qInt s ((N : ℤ) - 1) / ((s : k) + ((s⁻¹ : kˣ) : k))) •
        𝟙 (𝟙_ (CouponSkeinCategory k N x s)) := by
  refine (CouponSkeinCategory.ribbonTrace_antisymmetriser_two (N := N) x s).trans ?_
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have h := qInt_natCast_succ' s m
  rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] at h
  push_cast
  rw [add_sub_cancel_right, h, pow_succ (s : k) m]
  have hs := s.ne_zero
  have hx := x.ne_zero
  field_simp
  ring

/-- **The dimension of the column of two cells is `[N] [N - 1] / [2]`.** -/
theorem ribbonDim_young_column_two (hN : 0 < N) (h2 : (s : k) + ((s⁻¹ : kˣ) : k) ≠ 0) :
    TensorCat.ribbonDim (twist (k := k) (N := N) x s)
        (young x s (ofRowLens [1, 1] (by decide))) =
      (qInt s N * qInt s ((N : ℤ) - 1) / ((s : k) + ((s⁻¹ : kˣ) : k))) •
        𝟙 (𝟙_ (SUNSkeinCategory k N x s)) := by
  have hcol : (ofRowLens [1, 1] (by decide) : YoungDiagram).colLen 1 = 0 :=
    Nat.eq_zero_of_not_pos fun h => by
      have := mem_iff_lt_colLen.2 h
      revert this
      decide
  refine ribbonDim_young_of_trace x s (mem_completionLabels_of_card_le_two h2 (by decide)) ?_
  rw [youngMorphism_of_column x s _ hcol]
  exact ribbonTrace_antisymmetriser_two_eq x s hN

/-- **The dimension of the row of two cells is `[N] [N + 1] / [2]`.** -/
theorem ribbonDim_young_row_two (hN : 0 < N) (h2 : (s : k) + ((s⁻¹ : kˣ) : k) ≠ 0) :
    TensorCat.ribbonDim (twist (k := k) (N := N) x s)
        (young x s (ofRowLens [2] (by decide))) =
      (qInt s N * qInt s ((N : ℤ) + 1) / ((s : k) + ((s⁻¹ : kˣ) : k))) •
        𝟙 (𝟙_ (SUNSkeinCategory k N x s)) := by
  refine ribbonDim_young_of_trace x s (mem_completionLabels_of_card_le_two h2 (by decide)) ?_
  let θ := CouponSkeinCategory.twist (k := k) (N := N) x s
  let W : CouponSkeinCategory k N x s := CouponSkeinCategory.obj x s [false]
  have h1 : TensorCat.ribbonTrace θ (𝟙 (tensorPow W 2)) =
      (qInt s N ^ 2) • 𝟙 (𝟙_ (CouponSkeinCategory k N x s)) := by
    have h := CouponSkeinCategory.ribbonTrace_two_strands (N := N) x s (1 : k) 0
    rw [one_smul, zero_smul, add_zero, one_mul, zero_mul, add_zero] at h
    exact h
  have h3 : TensorCat.ribbonTrace θ (show tensorPow W 2 ⟶ tensorPow W 2 from
        youngMorphism x s W (ofRowLens [2] (by decide))) +
      TensorCat.ribbonTrace θ (show tensorPow W 2 ⟶ tensorPow W 2 from
        antisymmetriser x s W 2) = (qInt s N ^ 2) • 𝟙 _ := by
    rw [← TensorCat.ribbonTrace_add, ← h1]
    exact congrArg _ (youngMorphism_row_two_add_antisymmetriser x s W h2)
  refine (eq_sub_of_add_eq h3).trans ?_
  refine (congrArg (_ - ·) (ribbonTrace_antisymmetriser_two_eq x s hN)).trans ?_
  rw [← sub_smul]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hs := s.ne_zero
  have e' := qInt_natCast_succ' s (m + 1)
  have e := qInt_natCast_succ' s m
  rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] at e e'
  push_cast at e' ⊢
  have hm : qInt s (m : ℤ) = (s : k) * qInt s ((m : ℤ) + 1) - (s : k) ^ (m + 1) := by
    rw [e]; field_simp; ring
  rw [add_sub_cancel_right, e', hm, pow_succ (s : k) m]
  generalize qInt s ((m : ℤ) + 1) = B
  generalize hP : (s : k) ^ m = P
  rw [Units.val_inv_eq_inv_val] at h2
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff h2]
  field_simp
  ring

end Homfly.SUNSkeinCategory

end
