import Canon.Lemmas.Lie.TrigonometricRMatrix.AffineCoordinates
import Canon.Lemmas.Lie.TrigonometricRMatrix.AffineRoots

/-!
# Labels and standard levels

Integer coordinates on the labels of the extended diagram give a root and a level. The sum of the
coordinates is positive exactly when the level is at least the standard one, and an additive
degree of the roots extends to a linear degree of the coordinates with the period on the value
zero. A root of least level is a label or the sum of a root and a label of least levels.

## Main definitions

* `LieAlgebra.BelavinDrinfeld.labelDegree`, `coordDegree`: the degree of a label and of
  coordinates.

## Main results

* `LieAlgebra.BelavinDrinfeld.startLevel_le_iff`: positivity of coordinates.
* `LieAlgebra.BelavinDrinfeld.exists_level_decomposition`,
  `LieAlgebra.BelavinDrinfeld.label_ne_add`: the labels are the indecomposable ones.
-/

noncomputable section

open Module LieModule
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}

/-- The degree of a label for degrees of the roots and a period. -/
def labelDegree (b : (rootSystem H).Base) (θ : H.root) (N : ℕ) (deg : H.root → ℤ)
    (o : Option b.support) : ℤ :=
  o.elim ((N : ℤ) - deg θ) fun i ↦ deg i.1

/-- The degree of integer coordinates on the labels. -/
def coordDegree (b : (rootSystem H).Base) (θ : H.root) (N : ℕ) (deg : H.root → ℤ)
    (c : Option b.support → ℤ) : ℤ :=
  ∑ o, c o * labelDegree b θ N deg o

variable {N : ℕ} {deg : H.root → ℤ}

theorem coordDegree_add (c d : Option b.support → ℤ) :
    coordDegree b θ N deg (c + d) = coordDegree b θ N deg c + coordDegree b θ N deg d := by
  simp [coordDegree, add_mul, Finset.sum_add_distrib]

open Classical in
theorem coordDegree_single (o : Option b.support) :
    coordDegree b θ N deg (Pi.single o 1) = labelDegree b θ N deg o := by
  simp [coordDegree, Pi.single_apply]

/-- An additive degree is the sum over the coordinates. -/
theorem deg_eq_sum_rootCoef (hdeg : ∃ a : H, ∀ β : H.root, (deg β : ℂ) = β.1 a) (β : H.root) :
    deg β = ∑ i, rootCoef b β i * deg i.1 := by
  obtain ⟨a, ha⟩ := hdeg
  refine Int.cast_injective (α := ℂ) ?_
  push_cast
  rw [ha, apply_eq_sum_rootCoef b β a]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ha]

variable (hθ : ∀ β : H.root, b.height β ≤ b.height θ)
include hθ

/-- The sum and the degree of the coordinates of a root. -/
theorem coord_root {c : Option b.support → ℤ} {β : H.root}
    (hc : labelSum b θ c = (rootSystem H).root β) :
    ∑ o, c o = b.height β + c none * (b.height θ + 1) ∧
      ((∃ a : H, ∀ γ : H.root, (deg γ : ℂ) = γ.1 a) →
        coordDegree b θ N deg c = deg β + N * c none) := by
  have hc' : c = fun o ↦ o.elim (c none) fun j ↦ rootCoef b β j + c none * rootCoef b θ j := by
    refine labelCoeff_eq_of_none hθ ?_ rfl
    rw [hc, labelSum_eq, root_eq_sum_simpleRoot (b := b) β, root_eq_sum_simpleRoot (b := b) θ]
    simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  refine ⟨?_, fun hdeg ↦ ?_⟩
  · rw [hc', Fintype.sum_option, height_eq_sum_rootCoef b β, height_eq_sum_rootCoef b θ]
    simp [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
    abel
  · rw [deg_eq_sum_rootCoef (b := b) hdeg β, hc', coordDegree, Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, labelDegree, add_mul, Finset.sum_add_distrib,
      deg_eq_sum_rootCoef (b := b) hdeg θ, mul_assoc, ← Finset.mul_sum]
    ring

/-- The sum and the degree of the coordinates of zero. -/
theorem coord_zero {c : Option b.support → ℤ} (hc : labelSum b θ c = 0) :
    ∑ o, c o = c none * (b.height θ + 1) ∧
      ((∃ a : H, ∀ γ : H.root, (deg γ : ℂ) = γ.1 a) →
        coordDegree b θ N deg c = N * c none) := by
  have hc' : c = fun o ↦ o.elim (c none) fun j ↦ c none * rootCoef b θ j := by
    refine labelCoeff_eq_of_none hθ ?_ rfl
    rw [hc, labelSum_eq, root_eq_sum_simpleRoot (b := b) θ]
    simp [mul_smul, Finset.smul_sum]
  refine ⟨?_, fun hdeg ↦ ?_⟩
  · rw [hc', Fintype.sum_option, height_eq_sum_rootCoef b θ]
    simp [Finset.mul_sum, mul_add]
    abel
  · rw [hc', coordDegree, Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, labelDegree,
      deg_eq_sum_rootCoef (b := b) hdeg θ, mul_assoc, ← Finset.mul_sum]
    ring

/-- Coordinates of a root have positive sum exactly when their level is a standard one. -/
theorem startLevel_le_iff {c : Option b.support → ℤ} {β : H.root}
    (hc : labelSum b θ c = (rootSystem H).root β) :
    (startLevel b β ≤ c none ↔ 0 < ∑ o, c o) ∧ ∑ o, c o ≠ 0 := by
  let := (rootSystem H).indexNeg
  rw [(coord_root (N := 0) (deg := 0) hθ hc).1]
  have h1 := hθ β
  have h2 := hθ (-β)
  rw [b.height_reflectionPerm_self] at h2
  have h0 := b.height_ne_zero β
  have hne : b.height β + c none * (b.height θ + 1) ≠ 0 := by
    rcases lt_trichotomy (c none) 0 with h | h | h
    · have : c none * (b.height θ + 1) ≤ -1 * (b.height θ + 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · simp [h, h0]
    · have : 1 * (b.height θ + 1) ≤ c none * (b.height θ + 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  refine ⟨?_, hne⟩
  by_cases hβ : b.IsPos β
  · rw [startLevel_of_pos b hβ]
    rw [b.isPos_iff] at hβ
    constructor
    · intro h
      have : 0 ≤ c none * (b.height θ + 1) := mul_nonneg h (by omega)
      omega
    · intro h
      by_contra hlt
      have : c none * (b.height θ + 1) ≤ -1 * (b.height θ + 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  · rw [startLevel_of_not b hβ]
    rw [b.isPos_iff] at hβ
    constructor
    · intro h
      have : 1 * (b.height θ + 1) ≤ c none * (b.height θ + 1) :=
        mul_le_mul_of_nonneg_right h (by omega)
      omega
    · intro h
      by_contra hlt
      have : c none * (b.height θ + 1) ≤ 0 * (b.height θ + 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega

open Classical in
/-- The level of a label and its degree. -/
theorem startLevel_labelIndex (o : Option b.support) :
    startLevel b (labelIndex b θ o) = (Pi.single o 1 : Option b.support → ℤ) none ∧
      ((∃ a : H, ∀ γ : H.root, (deg γ : ℂ) = γ.1 a) →
        labelDegree b θ N deg o =
          deg (labelIndex b θ o) + N * startLevel b (labelIndex b θ o)) := by
  have h1 : startLevel b (labelIndex b θ o) = (Pi.single o 1 : Option b.support → ℤ) none := by
    cases o with
    | none =>
      rw [Pi.single_eq_same]
      refine startLevel_of_not b fun h ↦ ?_
      let := (rootSystem H).indexNeg
      exact (RootPairing.Base.IsPos.neg_iff_not b θ).mp h (isPos_of_forall_height_le hθ)
    | some i =>
      rw [Pi.single_eq_of_ne (by simp)]
      exact startLevel_of_pos b (b.isPos_of_mem_support i.2)
  refine ⟨h1, fun hdeg ↦ ?_⟩
  have hl : labelSum b θ (Pi.single o 1) = (rootSystem H).root (labelIndex b θ o) := by
    rw [root_labelIndex (hθ := hθ)]
    simp [labelSum_def (hθ := hθ), Pi.single_apply]
  rw [h1, ← (coord_root hθ hl).2 hdeg, coordDegree_single]

/-- A root of least level is a label or a sum of a root and a label of least levels. -/
theorem exists_level_decomposition {β : H.root} (hne : ∀ o, β ≠ labelIndex b θ o) :
    ∃ (γ : H.root) (o : Option b.support),
      (rootSystem H).root β = (rootSystem H).root γ + (rootSystem H).root (labelIndex b θ o) ∧
      startLevel b β = startLevel b γ + startLevel b (labelIndex b θ o) := by
  let := (rootSystem H).indexNeg
  by_cases hβ : b.IsPos β
  · obtain ⟨j, hj, hj'⟩ := hβ.exists_mem_support_pos_pairingIn
    rw [(rootSystem H).zero_lt_pairingIn_iff'] at hj'
    have hij : β ≠ j := fun h ↦ hne (some ⟨j, hj⟩) h
    obtain ⟨γ, hγ⟩ := (rootSystem H).root_sub_root_mem_of_pairingIn_pos hj' hij
    refine ⟨γ, some ⟨j, hj⟩,
        by rw [hγ, root_labelIndex (hθ := hθ)]; exact (sub_add_cancel _ _).symm, ?_⟩
    have hpos : b.IsPos γ := by
      have h1 := b.height_sub hγ
      rw [b.height_one_of_mem_support hj] at h1
      rw [RootPairing.Base.isPos_iff']
      rw [RootPairing.Base.isPos_iff] at hβ
      omega
    rw [startLevel_of_pos b hβ, startLevel_of_pos b hpos]
    exact (zero_add (0 : ℤ)).symm.trans
      (congrArg _ (startLevel_of_pos b (b.isPos_of_mem_support hj)).symm)
  · have hneg := (RootPairing.Base.IsPos.neg_iff_not b β).mpr hβ
    obtain ⟨i, δ, hδ⟩ := exists_add_simple hθ hneg fun h ↦ hne none (by
      rw [show labelIndex b θ none = -θ from rfl, ← h, neg_neg])
    refine ⟨-δ, some i, ?_, ?_⟩
    · rw [BelavinDrinfeldTriple.root_neg, root_labelIndex (hθ := hθ), hδ,
          BelavinDrinfeldTriple.root_neg]
      change _ = _ + (rootSystem H).root i.1
      abel
    · have hδpos := hneg.add (b.isPos_of_mem_support i.2) hδ
      rw [startLevel_of_not b hβ,
        startLevel_of_not b fun h ↦ (RootPairing.Base.IsPos.neg_iff_not b δ).mp h hδpos]
      exact (add_zero (1 : ℤ)).symm.trans
        (congrArg _ (startLevel_of_pos b (b.isPos_of_mem_support i.2)).symm)

/-- A label is no sum of two roots with the same sum of levels. -/
theorem label_ne_add {α γ : H.root} {o : Option b.support}
    (h : (rootSystem H).root (labelIndex b θ o) = (rootSystem H).root α + (rootSystem H).root γ) :
    startLevel b (labelIndex b θ o) ≠ startLevel b α + startLevel b γ := by
  intro hl
  have hh := b.height_add h
  have h1 := hθ α
  have h2 := hθ γ
  have key : ∀ δ : H.root, (startLevel b δ = 0 ∧ 0 < b.height δ) ∨
      (startLevel b δ = 1 ∧ b.height δ < 0) := fun δ ↦ by
    by_cases hδ : b.IsPos δ
    · exact Or.inl ⟨startLevel_of_pos b hδ, (b.isPos_iff).mp hδ⟩
    · refine Or.inr ⟨startLevel_of_not b hδ, ?_⟩
      rw [RootPairing.Base.isPos_iff] at hδ
      have := b.height_ne_zero δ
      omega
  cases o with
  | none =>
    let := (rootSystem H).indexNeg
    have hn : b.height (labelIndex b θ none) = -b.height θ := b.height_reflectionPerm_self θ
    have hh' := one_le_height_highest hθ
    have hl1 : startLevel b (labelIndex b θ none) = 1 := by
      rcases key (labelIndex b θ none) with ⟨-, h3⟩ | ⟨h3, -⟩
      · omega
      · exact h3
    have h3 := hθ (-α)
    have h4 := hθ (-γ)
    rw [b.height_reflectionPerm_self] at h3 h4
    rcases key α with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rcases key γ with ⟨hc, hc'⟩ | ⟨hc, hc'⟩ <;> omega
  | some i =>
    have hi : b.height (labelIndex b θ (some i)) = 1 := b.height_one_of_mem_support i.2
    rcases key α with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rcases key γ with ⟨hc, hc'⟩ | ⟨hc, hc'⟩ <;>
      rcases key (labelIndex b θ (some i)) with ⟨he, he'⟩ | ⟨he, he'⟩ <;> omega

end LieAlgebra.BelavinDrinfeld

end
