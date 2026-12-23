import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Involution.Arrows
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Involution.Congruence

/-!
# The arrows at a row that is mutated

At heights with a local minimum in the row `p` the vertices of this row have no arrows between
them, and the arrows at the place `(a, p)` go to the values of the rows above and beneath at `a`
and come from those at `a - 1` and at `a + 1`.  So the mutations of the row pull the form back as
the exchange of the layers does.

## Main statements

* `GarsideBaxter.DonaldsonThomas.Involution.formAt_single`: the form at a vertex of the row.
* `GarsideBaxter.DonaldsonThomas.Involution.matrix_row`: its arrows.
* `GarsideBaxter.DonaldsonThomas.Involution.two_mul_foldl_row`: the form after the row.
-/

open Cluster Finset

namespace GarsideBaxter.DonaldsonThomas.Involution

variable {m : ℕ}

/-- A row sees the inner vertices as themselves. -/
theorem rowValue_single_inner {v : TriangleVertex m} (hx : v.x ≠ 0) (hy : v.y ≠ 0) (hz : v.z ≠ 0)
    (t q a : ℕ) (hqa : a + q ≤ m) :
    rowValue m t (placeValue (Pi.single v (1 : ℤ))) q a =
      if a = v.x ∧ q = v.z then 1 else 0 := by
  have := v.valid
  simp only [rowValue, placeValue_single]
  split_ifs <;> omega

/-- The sum of the values of the rows above and beneath at the same place. -/
def outValue (m : ℕ) (ℓ : ℕ → ℕ) (φ : ℕ → ℕ → ℤ) (p a : ℕ) : ℤ :=
  rowValue m (ℓ (p + 1)) φ (p + 1) a + rowValue m (ℓ (p - 1)) φ (p - 1) a

/-- The sum of the values of the rows above and beneath on the other two sides. -/
def inValue (m : ℕ) (ℓ : ℕ → ℕ) (φ : ℕ → ℕ → ℤ) (p a : ℕ) : ℤ :=
  rowValue m (ℓ (p + 1)) φ (p + 1) (a - 1) + rowValue m (ℓ (p - 1)) φ (p - 1) (a + 1)

/-- The vertices inside the face in the row `i + 1`. -/
def IsRowVertex (i : ℕ) (v : TriangleVertex m) : Prop :=
  v.z = i + 1 ∧ v.x ≠ 0 ∧ v.y ≠ 0

variable {s i : ℕ} {ℓ : ℕ → ℕ}

/-- **The form at a vertex of a row that is a local minimum.** -/
theorem formAt_single (hlow : ℓ i = ℓ (i + 1)) (hup : ℓ (i + 1 + 1) = ℓ (i + 1) + 1)
    {v : TriangleVertex m} (hv : IsRowVertex i v) (f : TriangleVertex m → ℤ) :
    formAt m ℓ (Pi.single v 1) f =
      2 * (outValue m ℓ (placeValue f) v.z v.x - inValue m ℓ (placeValue f) v.z v.x) := by
  obtain ⟨hz, hx, hy⟩ := hv
  have := v.valid
  set φ := pairValue (Pi.single v 1) f with hφ
  have hfst : ∀ t q a, a + q ≤ m →
      (rowValue m t φ q a).1 = if a = v.x ∧ q = v.z then 1 else 0 := fun t q a h => by
    rw [hφ]
    unfold pairValue
    rw [rowValue_pair]
    exact rowValue_single_inner hx hy (by omega) t q a h
  have hsnd : ∀ t q a, (rowValue m t φ q a).2 = rowValue m t (placeValue f) q a := fun t q a => by
    rw [hφ]
    unfold pairValue
    rw [rowValue_pair]
  have htop : topTerm m (ℓ (m - 1)) φ = 0 := by
    have e : ∀ a q, (a = 0 ∨ a + q = m ∨ m < a + q) → (φ a q).1 = 0 := fun a q h => by
      simp only [hφ, pairValue, placeValue_single]
      exact if_neg (by omega)
    simp [topTerm, wedge, e (ℓ (m - 1)) (m - ℓ (m - 1)) (by omega),
      e 0 (m - ℓ (m - 1)) (.inl rfl), e (ℓ (m - 1) + 1) (m - (ℓ (m - 1) + 1)) (by omega),
      e 0 (m - (ℓ (m - 1) + 1)) (.inl rfl)]
  rw [formAt_apply, ← hφ, stateForm, htop, add_zero,
    sum_eq_add_of_mem i (i + 1) (mem_range.2 (by omega)) (mem_range.2 (by omega)) (by omega)
      fun q hq hne => by
        rw [mem_range] at hq
        rw [strip_fst_zero (fun t ht => (hfst _ _ _ (by omega)).trans (if_neg (by omega)))
          fun t ht => (hfst _ _ _ (by omega)).trans (if_neg (by omega)), mul_zero],
    strip_single_upper (k := v.x) (by omega)
      (fun t ht => (hfst _ _ _ (by omega)).trans (if_neg (by omega)))
      fun t ht => (hfst _ _ _ (by omega)).trans (if_congr (by omega) rfl rfl),
    strip_single_lower (k := v.x) (by omega) (fun t ht => (hfst _ _ _ (by omega)).trans
      (if_congr (by omega) rfl rfl))
      fun t ht => (hfst _ _ _ (by omega)).trans (if_neg (by omega))]
  simp only [hsnd, stripSign, hlow, hup, outValue, inValue, hz, add_tsub_cancel_right]
  rw [if_pos trivial, if_neg (Nat.succ_ne_self _), if_pos (by omega), if_pos (by omega),
    if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  ring

/-- The coefficients of a value of a row give it. -/
theorem sum_rowValue_single_mul (t q a : ℕ) (f : TriangleVertex m → ℤ) :
    ∑ j, rowValue m t (placeValue (Pi.single j 1)) q a * f j =
      rowValue m t (placeValue f) q a := by
  have e : ∀ a p, ∑ j, placeValue (Pi.single j (1 : ℤ)) a p * f j = placeValue f a p :=
    fun a p => by
      simp only [placeValue]
      split_ifs with h
      · simp [Pi.single_apply]
      · simp
  simp only [rowValue]
  split_ifs <;> simp only [add_mul, sum_add_distrib, e]

/-- The two sums at a unit: neither is negative and one of them is zero. -/
theorem outValue_single_nonneg (j : TriangleVertex m) {p a : ℕ} (ha : a ≠ 0)
    (hap : a + p < m) (h₁ : 0 < ℓ (p + 1)) (h₂ : ℓ (p + 1) ≤ p) :
    0 ≤ outValue m ℓ (placeValue (Pi.single j 1)) p a ∧
      0 ≤ inValue m ℓ (placeValue (Pi.single j 1)) p a ∧
      (outValue m ℓ (placeValue (Pi.single j 1)) p a = 0 ∨
        inValue m ℓ (placeValue (Pi.single j 1)) p a = 0) := by
  have := j.valid
  simp only [outValue, inValue, rowValue_inner _ _ ha (show a + (p - 1) ≠ m by omega),
    rowValue_inner _ _ (show a + 1 ≠ 0 by omega) (show a + 1 + (p - 1) ≠ m by omega)]
  simp only [rowValue, show p + 1 ≠ 0 by omega, ha, if_false, placeValue_single]
  split_ifs <;> omega

variable {M S : Matrix (TriangleVertex m) (TriangleVertex m) ℤ}

/-- **The arrows at a vertex of a row that is a local minimum.** -/
theorem matrix_row (hlow : ℓ i = ℓ (i + 1)) (hup : ℓ (i + 1 + 1) = ℓ (i + 1) + 1)
    (hle : ℓ (i + 1) ≤ i) (hM : ∀ a b, 2 * M a b + S a b =
      formAt m ℓ (Pi.single a 1) (Pi.single b 1))
    {v : TriangleVertex m} (hv : IsRowVertex i v) (hS : ∀ b, S v b = 0) (j : TriangleVertex m) :
    M v j = outValue m ℓ (placeValue (Pi.single j 1)) v.z v.x -
        inValue m ℓ (placeValue (Pi.single j 1)) v.z v.x ∧
      max (M v j) 0 = outValue m ℓ (placeValue (Pi.single j 1)) v.z v.x ∧
      max (-M v j) 0 = inValue m ℓ (placeValue (Pi.single j 1)) v.z v.x := by
  have h := hM v j
  rw [hS, formAt_single hlow hup hv] at h
  obtain ⟨hz, hx, hy⟩ := hv
  have := v.valid
  have := outValue_single_nonneg (ℓ := ℓ) j hx (show v.x + v.z < m by omega)
    (by rw [hz, hup]; omega) (by rw [hz, hup]; omega)
  omega

/-- The vertices of the row have no arrows between them. -/
theorem matrix_row_row (hlow : ℓ i = ℓ (i + 1)) (hup : ℓ (i + 1 + 1) = ℓ (i + 1) + 1)
    (hle : ℓ (i + 1) ≤ i) (hM : ∀ a b, 2 * M a b + S a b =
      formAt m ℓ (Pi.single a 1) (Pi.single b 1))
    {v w : TriangleVertex m} (hv : IsRowVertex i v) (hw : IsRowVertex i w)
    (hS : ∀ b, S v b = 0) : M v w = 0 := by
  obtain ⟨hwz, hwx, hwy⟩ := hw
  have := v.valid
  obtain ⟨hvz, hvx, hvy⟩ := hv
  rw [(matrix_row hlow hup hle hM ⟨hvz, hvx, hvy⟩ hS w).1, outValue, inValue,
    rowValue_single_inner hwx hwy (by omega) _ _ _ (by omega),
    rowValue_single_inner hwx hwy (by omega) _ _ _ (by omega),
    rowValue_single_inner hwx hwy (by omega) _ _ _ (by omega),
    rowValue_single_inner hwx hwy (by omega) _ _ _ (by omega)]
  split_ifs <;> omega

/-- **The form after the mutations of a row** that is a local minimum. -/
theorem two_mul_foldl_row {ℓ' : ℕ → ℕ} (hm : i + 3 ≤ m) (hlow : ℓ i = ℓ (i + 1))
    (hup : ℓ (i + 1 + 1) = ℓ (i + 1) + 1) (hle : ∀ q ≤ m, ℓ q ≤ q) (htop : ℓ m = m)
    (hrow : ℓ' (i + 1) = ℓ (i + 1) + 1)
    (hne : ∀ q ≤ m, q ≠ i + 1 → ¬(i + 3 = m ∧ q = i + 1 + 1) → ℓ' q = ℓ q)
    (hnext : i + 3 = m → ℓ' (i + 1 + 1) = ℓ (i + 1) + 1 + 1)
    (hskew : ∀ a b, M a b = -M b a)
    (hS : ∀ v, IsRowVertex i v → ∀ b, S v b = 0 ∧ S b v = 0)
    (hM : ∀ a b, 2 * M a b + S a b = formAt m ℓ (Pi.single a 1) (Pi.single b 1))
    {ks : List (TriangleVertex m)} (hnd : ks.Nodup) (hmem : ∀ v, v ∈ ks ↔ IsRowVertex i v) :
    IsIndependent M ks ∧ ∀ a b, 2 * ks.foldl (matrixMutation id) M a b + S a b =
      formAt m ℓ' (Pi.single a 1) (Pi.single b 1) := by
  have hli : ℓ (i + 1) ≤ i := hlow ▸ hle i (by omega)
  have hind : IsIndependent M ks :=
    ⟨hnd, fun v hv w hw => matrix_row_row hlow hup hli hM ((hmem v).1 hv) ((hmem w).1 hw)
      fun b => (hS v ((hmem v).1 hv) b).1⟩
  refine ⟨hind, fun a b => ?_⟩
  rw [two_mul_foldl_matrixMutation (formAt m ℓ) hskew hind
    (fun v hv w => ⟨(hS v ((hmem v).1 hv) w).2, (hS v ((hmem v).1 hv) w).1⟩) hM a b]
  have hpull : ∀ f : TriangleVertex m → ℤ, ∀ c q,
      placeValue (pullback M ks f) c q = mutateRow m ℓ (i + 1) (placeValue f) c q := by
    intro f c q
    by_cases h : q = i + 1 ∧ c ≠ 0 ∧ c + (i + 1) < m
    · obtain ⟨rfl, hc, hcm⟩ := h
      rw [placeValue_of _ (by omega), pullback_apply, if_pos ((hmem _).2 ⟨rfl, hc, by simp; omega⟩),
        mutateRow, if_pos ⟨rfl, hc, hcm⟩]
      congr 1
      · rw [sum_congr rfl fun j _ => congrArg (· * f j)
          (matrix_row hlow hup hli hM (v := .of c (m - c - (i + 1)) (i + 1) _)
            ⟨rfl, hc, by simp; omega⟩ (fun b => (hS _ ⟨rfl, hc, by simp; omega⟩ b).1) j).2.1]
        simp only [outValue, add_mul, sum_add_distrib, sum_rowValue_single_mul]
      · rw [placeValue_of _ (by omega)]
    · rw [mutateRow, if_neg h]
      simp only [placeValue]
      split_ifs with h'
      · rw [pullback_apply, if_neg fun hk => h ?_]
        obtain ⟨hz, hx, hy⟩ := (hmem _).1 hk
        simp only at hz hx hy
        omega
      · rfl
  rw [formAt_apply, formAt_apply, stateForm_mutateRow hm hli hle htop hlow rfl hup hrow hne hnext
    (isCornerFree_pairValue _ _)]
  refine congrArg (stateForm m ℓ) (funext fun c => funext fun q => ?_)
  simp only [pairValue, hpull, mutateRow]
  split_ifs with h
  · unfold pairValue
    rw [rowValue_pair, rowValue_pair]
    rfl
  · rfl

end GarsideBaxter.DonaldsonThomas.Involution
