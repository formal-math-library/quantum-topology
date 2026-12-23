/-
A triangular table of linear forms made by adding neighbours.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Tables of forms

`tableRow ρ c a` starts from the coordinate forms and is a multiple `ρ a c` of the sum of two
neighbours of the level before.  When the multiples are not zero, the forms of level `c` span the
space of those that vanish on the first `c` columns of the inverse of the table's left edge, and
none of their combinations fits into a window of `c` coordinates.

## Main definitions and statements

* `FockGoncharov.tableRow`, `FockGoncharov.edgeMatrix`.
* `FockGoncharov.eq_zero_of_kills`, `FockGoncharov.exists_eq_smul_of_kills`: the forms in windows.
* `FockGoncharov.factor_eq_of_forall_kills`: the multiples are determined.
-/

open Matrix

namespace FockGoncharov

variable {K : Type*} [Field K] {m : ℕ}

/-- The form at level `c` and place `a`. -/
def tableRow (ρ : ℕ → ℕ → K) : ℕ → ℕ → Fin m → K
  | 0, a => fun j => if (j : ℕ) = a then 1 else 0
  | c + 1, a => ρ a c • (tableRow ρ c a + tableRow ρ c (a + 1))

/-- The factors of a table are not zero. -/
def IsFullTable (m : ℕ) (ρ : ℕ → ℕ → K) : Prop :=
  ∀ a c, a + c + 1 < m → ρ a c ≠ 0

/-- The left edge of a table. -/
def edgeMatrix (ρ : ℕ → ℕ → K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i => tableRow ρ i 0

variable {ρ ρ' : ℕ → ℕ → K}

theorem tableRow_eq_zero {c a : ℕ} {j : Fin m} (h : (j : ℕ) < a ∨ a + c < (j : ℕ)) :
    tableRow ρ c a j = 0 := by
  induction c generalizing a with
  | zero => exact if_neg (by omega)
  | succ c ih =>
    simp only [tableRow, Pi.smul_apply, Pi.add_apply]
    rw [ih (by omega), ih (by omega), add_zero, smul_zero]

theorem tableRow_first_ne_zero (hρ : IsFullTable m ρ) {c a : ℕ} (h : a + c < m) :
    tableRow ρ c a (⟨a, by omega⟩ : Fin m) ≠ 0 := by
  induction c with
  | zero => simp [tableRow]
  | succ c ih =>
    simp only [tableRow, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [tableRow_eq_zero (a := a + 1) (by left; simp only; omega), add_zero]
    exact mul_ne_zero (hρ a c (by omega)) (ih (by omega))

theorem tableRow_last_ne_zero (hρ : IsFullTable m ρ) {c a : ℕ} (h : a + c < m) :
    tableRow ρ c a (⟨a + c, h⟩ : Fin m) ≠ 0 := by
  induction c generalizing a with
  | zero => simp [tableRow]
  | succ c ih =>
    simp only [tableRow, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [tableRow_eq_zero (a := a) (c := c) (by right; simp only; omega), zero_add]
    have e : (⟨a + (c + 1), h⟩ : Fin m) = ⟨a + 1 + c, by omega⟩ := Fin.ext (by simp only; omega)
    rw [e]
    exact mul_ne_zero (hρ a c (by omega)) (ih (by omega))

theorem tableRow_congr (h : ∀ a c, a + c + 1 < m → ρ a c = ρ' a c) {c a : ℕ} (hc : a + c < m) :
    (tableRow ρ c a : Fin m → K) = tableRow ρ' c a := by
  induction c generalizing a with
  | zero => rfl
  | succ c ih => rw [tableRow, tableRow, h a c (by omega), ih (by omega), ih (by omega)]

theorem det_edgeMatrix_ne_zero (hρ : IsFullTable m ρ) :
    (edgeMatrix ρ : Matrix (Fin m) (Fin m) K).det ≠ 0 := by
  rw [det_of_isLowerTriangular (edgeMatrix ρ) fun i j hij => tableRow_eq_zero (Or.inr ?_)]
  · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    have h := tableRow_last_ne_zero hρ (a := 0) (c := (i : ℕ)) (by omega)
    simpa [edgeMatrix] using h
  · simpa using hij

/-- The forms of level `c`. -/
def levelSpan (ρ : ℕ → ℕ → K) (m c : ℕ) : Submodule K (Fin m → K) :=
  Submodule.span K ((fun a => tableRow ρ c a) '' {a | a + c < m})

theorem tableRow_mem_levelSpan {c d a : ℕ} (h : a + c + d < m) :
    tableRow ρ (c + d) a ∈ levelSpan ρ m c := by
  induction d generalizing a with
  | zero => exact Submodule.subset_span ⟨a, h, rfl⟩
  | succ d ih =>
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (ih (by omega)) (ih (by omega)))

/-- The forms of a level lie among the rows of the left edge from that level on. -/
theorem tableRow_mem_span_edge (hρ : IsFullTable m ρ) {c a : ℕ} (h : a + c < m) :
    tableRow ρ c a ∈ Submodule.span K (edgeMatrix ρ '' {i : Fin m | c ≤ i}) := by
  induction a generalizing c with
  | zero => exact Submodule.subset_span ⟨⟨c, by omega⟩, le_refl c, rfl⟩
  | succ a ih =>
    have e : tableRow ρ c (a + 1) = (ρ a c)⁻¹ • (tableRow ρ (c + 1) a : Fin m → K) -
        tableRow ρ c a := by
      rw [tableRow, inv_smul_smul₀ (hρ a c (by omega)), add_sub_cancel_left]
    rw [e]
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (ih (by omega))
    exact Submodule.span_mono (Set.image_mono fun i hi => le_trans (Nat.le_succ c) hi)
      (ih (by omega))

/-- The forms of level `c` vanish on the first `c` columns of the inverse of the left edge. -/
theorem tableRow_vecMul_eq_zero (hρ : IsFullTable m ρ) {c a : ℕ} (h : a + c < m) {r : Fin m}
    (hr : (r : ℕ) < c) : (tableRow ρ c a ᵥ* (edgeMatrix ρ)⁻¹) r = 0 := by
  refine Submodule.span_induction (p := fun v _ => (v ᵥ* (edgeMatrix ρ)⁻¹) r = 0) ?_ ?_ ?_ ?_
    (tableRow_mem_span_edge hρ h)
  · rintro _ ⟨i, hi, rfl⟩
    have e := congrFun (congrFun
      (mul_nonsing_inv (edgeMatrix ρ) (isUnit_iff_ne_zero.2 (det_edgeMatrix_ne_zero hρ))) i) r
    rw [one_apply_ne (fun he => absurd hr (by rw [← he]; exact not_lt.2 hi))] at e
    exact e
  · simp
  · exact fun x y _ _ hx hy => by rw [add_vecMul, Pi.add_apply, hx, hy, add_zero]
  · exact fun s x _ hx => by rw [smul_vecMul, Pi.smul_apply, hx, smul_zero]

/-- A form that vanishes on the first `c` columns has level `c`. -/
theorem mem_levelSpan_of_kills (hρ : IsFullTable m ρ) {c : ℕ} {v : Fin m → K}
    (hv : ∀ r : Fin m, (r : ℕ) < c → (v ᵥ* (edgeMatrix ρ)⁻¹) r = 0) : v ∈ levelSpan ρ m c := by
  have e : v = (v ᵥ* (edgeMatrix ρ)⁻¹) ᵥ* edgeMatrix ρ := by
    rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_edgeMatrix_ne_zero hρ)),
      vecMul_one]
  rw [e, vecMul_eq_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases lt_or_ge (i : ℕ) c with h | h
  · rw [hv i h, zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    have := tableRow_mem_levelSpan (ρ := ρ) (m := m) (c := c) (d := d) (a := 0) (by omega)
    rwa [← hd] at this

/-- The expansion of a form of level `c` that vanishes outside a window. -/
theorem exists_level_coeff (hρ : IsFullTable m ρ) {a b c : ℕ} {v : Fin m → K}
    (hv : v ∈ levelSpan ρ m c) (hlo : ∀ j : Fin m, (j : ℕ) < a → v j = 0)
    (hhi : ∀ j : Fin m, b ≤ (j : ℕ) → v j = 0) :
    ∃ t : ℕ → K, (∀ p, t p ≠ 0 → a ≤ p ∧ p + c < b) ∧
      v = ∑ p ∈ Finset.range (m - c), t p • (tableRow ρ c p : Fin m → K) := by
  classical
  obtain ⟨t, ht, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 hv
  have hsupp : ∀ p, t p ≠ 0 → p + c < m := fun p hp =>
    (Finsupp.mem_supported K t).1 ht (Finsupp.mem_support_iff.2 hp)
  have hsum : Finsupp.linearCombination K (fun p => (tableRow ρ c p : Fin m → K)) t =
      ∑ p ∈ Finset.range (m - c), t p • (tableRow ρ c p : Fin m → K) := by
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset t (s := Finset.range (m - c)) (fun p hp => Finset.mem_range.2
        (by have := hsupp p (Finsupp.mem_support_iff.1 hp); omega))
        (fun p x => x • (tableRow ρ c p : Fin m → K)) (fun p _ => zero_smul K _)]
  refine ⟨t, fun p hp => ?_, hsum⟩
  have heval : ∀ j : Fin m, Finsupp.linearCombination K
      (fun p => (tableRow ρ c p : Fin m → K)) t j =
        ∑ q ∈ t.support, t q * tableRow ρ c q j := fun j => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
    rfl
  have hne : t.support.Nonempty := ⟨p, Finsupp.mem_support_iff.2 hp⟩
  constructor
  · refine le_trans ?_ (Finset.min'_le _ p (Finsupp.mem_support_iff.2 hp))
    by_contra hlt
    set q₀ := t.support.min' hne
    have hq₀ := Finsupp.mem_support_iff.1 (t.support.min'_mem hne)
    have h0 := hlo ⟨q₀, by have := hsupp q₀ hq₀; omega⟩ (by simp only; omega)
    rw [heval, Finset.sum_eq_single q₀ (fun q hq hne' => by
        rw [tableRow_eq_zero (Or.inl ?_), mul_zero]
        have := Finset.min'_le _ q hq
        simp only
        omega) (fun h => absurd (t.support.min'_mem hne) h)] at h0
    exact mul_ne_zero hq₀ (tableRow_first_ne_zero hρ (hsupp q₀ hq₀)) h0
  · refine lt_of_le_of_lt (Nat.add_le_add_right
      (Finset.le_max' _ p (Finsupp.mem_support_iff.2 hp)) c) ?_
    by_contra hlt
    set q₀ := t.support.max' hne
    have hq₀ := Finsupp.mem_support_iff.1 (t.support.max'_mem hne)
    have h0 := hhi ⟨q₀ + c, hsupp q₀ hq₀⟩ (by simp only; omega)
    rw [heval, Finset.sum_eq_single q₀ (fun q hq hne' => by
        rw [tableRow_eq_zero (Or.inr ?_), mul_zero]
        have := Finset.le_max' _ q hq
        simp only
        omega) (fun h => absurd (t.support.max'_mem hne) h)] at h0
    exact mul_ne_zero hq₀ (tableRow_last_ne_zero hρ (hsupp q₀ hq₀)) h0

/-- No form of level `c` fits into a window of `c` coordinates. -/
theorem eq_zero_of_kills (hρ : IsFullTable m ρ) {a c : ℕ} {v : Fin m → K}
    (hlo : ∀ j : Fin m, (j : ℕ) < a → v j = 0) (hhi : ∀ j : Fin m, a + c ≤ (j : ℕ) → v j = 0)
    (hv : ∀ r : Fin m, (r : ℕ) < c → (v ᵥ* (edgeMatrix ρ)⁻¹) r = 0) : v = 0 := by
  obtain ⟨t, ht, rfl⟩ := exists_level_coeff hρ (mem_levelSpan_of_kills hρ hv) hlo hhi
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases h : t p = 0
  · rw [h, zero_smul]
  · have := ht p h; omega

/-- The forms of level `c` in a window of `c + 1` coordinates are multiples of one. -/
theorem exists_eq_smul_of_kills (hρ : IsFullTable m ρ) {a c : ℕ} (h : a + c < m) {v : Fin m → K}
    (hlo : ∀ j : Fin m, (j : ℕ) < a → v j = 0) (hhi : ∀ j : Fin m, a + c < (j : ℕ) → v j = 0)
    (hv : ∀ r : Fin m, (r : ℕ) < c → (v ᵥ* (edgeMatrix ρ)⁻¹) r = 0) :
    ∃ s : K, v = s • tableRow ρ c a := by
  obtain ⟨t, ht, rfl⟩ :=
    exists_level_coeff hρ (b := a + c + 1) (mem_levelSpan_of_kills hρ hv) hlo fun j hj => hhi j hj
  refine ⟨t a, Finset.sum_eq_single a (fun p _ hp => ?_)
    fun hn => absurd (Finset.mem_range.2 (by omega)) hn⟩
  by_cases h0 : t p = 0
  · rw [h0, zero_smul]
  · have := ht p h0; omega

/-- **The factors are determined**, once those at the left end are `1`. -/
theorem factor_eq_of_forall_kills (hρ : IsFullTable m ρ) (hρ' : IsFullTable m ρ')
    (h0 : ∀ c, ρ 0 c = 1) (h0' : ∀ c, ρ' 0 c = 1)
    (h : ∀ c a : ℕ, a + c < m → ∀ r : Fin m, (r : ℕ) < c →
      (tableRow ρ' c a ᵥ* (edgeMatrix ρ)⁻¹) r = 0) :
    ∀ a c, a + c + 1 < m → ρ' a c = ρ a c := by
  have hs : ∀ c a, a + c < m → ∃ s : K, (tableRow ρ' c a : Fin m → K) = s • tableRow ρ c a :=
    fun c a hca => exists_eq_smul_of_kills hρ hca (fun j hj => tableRow_eq_zero (Or.inl hj))
      (fun j hj => tableRow_eq_zero (Or.inr hj)) (h c a hca)
  choose s hs using hs
  -- the two coefficients of a form of the next level
  have hstep : ∀ c a (hca : a + c + 1 < m),
      ρ' a c * s c a (by omega) = s (c + 1) a (by omega) * ρ a c ∧
      ρ' a c * s c (a + 1) (by omega) = s (c + 1) a (by omega) * ρ a c := by
    intro c a hca
    have e := hs (c + 1) a (by omega)
    simp only [tableRow] at e
    rw [hs c a (by omega), hs c (a + 1) (by omega)] at e
    have e1 := congrFun e ⟨a, by omega⟩
    have e2 := congrFun e ⟨a + 1 + c, by omega⟩
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at e1 e2
    have z1 : tableRow ρ c (a + 1) (⟨a, by omega⟩ : Fin m) = 0 :=
      tableRow_eq_zero (Or.inl (by simp only; omega))
    have z2 : tableRow ρ c a (⟨a + 1 + c, by omega⟩ : Fin m) = 0 :=
      tableRow_eq_zero (Or.inr (by simp only; omega))
    rw [z1, mul_zero, add_zero, add_zero] at e1
    rw [z2, mul_zero, zero_add, zero_add] at e2
    exact ⟨mul_right_cancel₀ (tableRow_first_ne_zero hρ (show a + c < m by omega))
        (by linear_combination e1),
      mul_right_cancel₀ (tableRow_last_ne_zero hρ (show a + 1 + c < m by omega))
        (by linear_combination e2)⟩
  have hs1 : ∀ a c (hca : a + c < m), s c a hca = 1 := by
    intro a
    induction a with
    | zero =>
      intro c
      induction c with
      | zero =>
        intro hca
        have e := congrFun (hs 0 0 hca) ⟨0, by omega⟩
        simp [tableRow] at e
        exact e.symm
      | succ c ih =>
        intro hca
        have e := (hstep c 0 (by omega)).1
        rw [h0, h0', ih, one_mul, mul_one] at e
        exact e.symm
    | succ a ih =>
      intro c hca
      have e1 := (hstep c a (by omega)).1
      have e2 := (hstep c a (by omega)).2
      rw [ih] at e1
      have hne : ρ' a c ≠ 0 := hρ' a c (by omega)
      exact mul_left_cancel₀ hne (e2.trans e1.symm)
  intro a c hac
  have e := (hstep c a (by omega)).1
  rwa [hs1, hs1, mul_one, one_mul] at e

end FockGoncharov
