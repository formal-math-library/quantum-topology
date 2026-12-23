import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Involution.Points

/-!
# The arrows of a triangle from its strips

A strip on which the first values single out one point only sees the second values at the
neighbours of that point.  So the form of a triangle, on two units, is the matrix of the quiver
of the triangle.

## Main statements

* `GarsideBaxter.DonaldsonThomas.Involution.strip_single_lower`, `strip_single_upper`: a strip at a
  unit of its lower or of its upper row.
* `GarsideBaxter.DonaldsonThomas.Involution.triangleForm_single`: the form of a triangle on units.
-/

open Cluster Finset

namespace GarsideBaxter.DonaldsonThomas.Involution

variable {m n k : ℕ}

/-- A strip with all first values zero vanishes. -/
theorem strip_fst_zero {P Q : ℕ → ℤ × ℤ} (hP : ∀ a ≤ n, (P a).1 = 0)
    (hQ : ∀ a < n, (Q a).1 = 0) : strip n P Q = 0 := by
  rw [strip, sum_eq_zero, sum_eq_zero, add_zero] <;> intro a ha <;> rw [mem_range] at ha
  · simp only [wedge, hQ a (by omega), hQ (a + 1) (by omega), hP (a + 1) (by omega)]
    ring
  · simp only [wedge, hQ a ha, hP a ha.le, hP (a + 1) ha]
    ring

/-- A strip whose first values are a unit in the lower row: the second values at the neighbours
of the unit, signed. -/
theorem strip_single_lower (hk : k ≤ n) {P Q : ℕ → ℤ × ℤ}
    (hP : ∀ a ≤ n, (P a).1 = if a = k then 1 else 0) (hQ : ∀ a < n, (Q a).1 = 0) :
    strip n P Q = (if k < n then (P (k + 1)).2 - (Q k).2 else 0) +
      (if 0 < k then (Q (k - 1)).2 - (P (k - 1)).2 else 0) +
      if 0 < k ∧ k < n then (Q (k - 1)).2 - (Q k).2 else 0 := by
  have hfst : ∀ a ∈ range n,
      wedge (P a) (P (a + 1)) + wedge (P (a + 1)) (Q a) + wedge (Q a) (P a) =
      (if a = k then (P (k + 1)).2 - (Q k).2 else 0) +
        if a + 1 = k then (Q (k - 1)).2 - (P (k - 1)).2 else 0 := fun a ha => by
    rw [mem_range] at ha
    simp only [wedge, hP a ha.le, hP (a + 1) ha, hQ a ha]
    split_ifs with h₁ h₂ <;> subst_vars <;> first | omega | simp [sub_eq_add_neg, add_comm]
  have hsnd : ∀ a ∈ range (n - 1),
      wedge (Q a) (Q (a + 1)) + wedge (Q (a + 1)) (P (a + 1)) + wedge (P (a + 1)) (Q a) =
        if a + 1 = k then (Q (k - 1)).2 - (Q k).2 else 0 := fun a ha => by
    rw [mem_range] at ha
    simp only [wedge, hP (a + 1) (by omega), hQ a (by omega), hQ (a + 1) (by omega)]
    split_ifs with h <;> subst_vars <;> simp [sub_eq_add_neg, add_comm]
  rw [strip, sum_congr rfl hfst, sum_congr rfl hsnd, sum_add_distrib, sum_ite_eq']
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    simp only [add_left_inj, sum_ite_eq', mem_range, Nat.succ_pos, if_true, true_and,
      show i < n by omega, show i < n - 1 ↔ i + 1 < n by omega]

/-- A strip whose first values are a unit in the upper row: the second values at the neighbours
of the unit, signed. -/
theorem strip_single_upper (hk : k < n) {P Q : ℕ → ℤ × ℤ} (hP : ∀ a ≤ n, (P a).1 = 0)
    (hQ : ∀ a < n, (Q a).1 = if a = k then 1 else 0) :
    strip n P Q = (P k).2 - (P (k + 1)).2 +
      (if k + 1 < n then (Q (k + 1)).2 - (P (k + 1)).2 else 0) +
      if 0 < k then (P k).2 - (Q (k - 1)).2 else 0 := by
  have hfst : ∀ a ∈ range n,
      wedge (P a) (P (a + 1)) + wedge (P (a + 1)) (Q a) + wedge (Q a) (P a) =
      if a = k then (P k).2 - (P (k + 1)).2 else 0 := fun a ha => by
    rw [mem_range] at ha
    simp only [wedge, hP a ha.le, hP (a + 1) ha, hQ a ha]
    split_ifs with h <;> subst_vars <;> simp [sub_eq_add_neg, add_comm]
  have hsnd : ∀ a ∈ range (n - 1),
      wedge (Q a) (Q (a + 1)) + wedge (Q (a + 1)) (P (a + 1)) + wedge (P (a + 1)) (Q a) =
        (if a = k then (Q (k + 1)).2 - (P (k + 1)).2 else 0) +
          if a + 1 = k then (P k).2 - (Q (k - 1)).2 else 0 := fun a ha => by
    rw [mem_range] at ha
    simp only [wedge, hP (a + 1) (by omega), hQ a (by omega), hQ (a + 1) (by omega)]
    split_ifs with h₁ h₂ <;> subst_vars <;> first | omega | simp [sub_eq_add_neg, add_comm]
  rw [strip, sum_congr rfl hfst, sum_congr rfl hsnd, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp only [mem_range, hk, if_true, show k < n - 1 ↔ k + 1 < n by omega, add_assoc]
  congr 2
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    simp only [add_left_inj, sum_ite_eq', mem_range, Nat.succ_pos, if_true,
      show i < n - 1 by omega]

/-- The unit at a vertex, read at the places. -/
theorem placeValue_single (v : TriangleVertex m) (a p : ℕ) :
    placeValue (Pi.single v (1 : ℤ)) a p = if a = v.x ∧ p = v.z then 1 else 0 := by
  have h := v.valid
  by_cases hap : a = v.x ∧ p = v.z
  · rw [if_pos hap, hap.1, hap.2, placeValue_vertex, Pi.single_eq_same]
  · rw [if_neg hap, placeValue]
    split_ifs with h'
    · exact Pi.single_eq_of_ne (fun e => hap ⟨congrArg TriangleVertex.x e,
        congrArg TriangleVertex.z e⟩) 1
    · rfl

/-- The form of a triangle on two units is the entry of the matrix of its quiver. -/
theorem triangleForm_single (i j : TriangleVertex m) :
    triangleForm m (pairValue (Pi.single i 1) (Pi.single j 1)) = triangleMatrix m i j := by
  obtain ⟨x, y, z, hi⟩ := i
  obtain ⟨x', y', z', hj⟩ := j
  set φ := pairValue (Pi.single (TriangleVertex.of x y z hi) 1)
    (Pi.single (TriangleVertex.of x' y' z' hj) 1)
  have h₁ : ∀ a p, (φ a p).1 = if a = x ∧ p = z then 1 else 0 := placeValue_single _
  have h₂ : ∀ a p, (φ a p).2 = if a = x' ∧ p = z' then 1 else 0 := placeValue_single _
  have hlow : strip (m - z) (fun a => φ a z) (fun a => φ a (z + 1)) = _ :=
    strip_single_lower (k := x) (by omega) (fun a _ => (h₁ a z).trans (by simp))
      fun a _ => (h₁ a (z + 1)).trans (by simp)
  have hnear : (x' = x + 1 ∧ z' = z) ∨ (x' + 1 = x ∧ z' = z) ∨ (x' = x ∧ z' = z + 1) ∨
      (x' + 1 = x ∧ z' = z + 1) ∨ (x' = x ∧ z' + 1 = z) ∨ (x' = x + 1 ∧ z' + 1 = z) ∨
      (¬(x' = x + 1 ∧ z' = z) ∧ ¬(x' + 1 = x ∧ z' = z) ∧ ¬(x' = x ∧ z' = z + 1) ∧
        ¬(x' + 1 = x ∧ z' = z + 1) ∧ ¬(x' = x ∧ z' + 1 = z) ∧
          ¬(x' = x + 1 ∧ z' + 1 = z)) := by
    omega
  rw [triangleForm, triangleMatrix_apply, triangleArrow, triangleArrow]
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · rw [sum_eq_single 0 (fun p _ hp => strip_fst_zero (fun a _ => (h₁ a p).trans (by simp [hp]))
      fun a _ => (h₁ a (p + 1)).trans (by simp)) (by simp; omega), hlow]
    simp only [h₂]
    clear! φ
    rcases hnear with h | h | h | h | h | h | h <;>
      simp (disch := omega) only [if_pos, if_neg, sub_self, sub_zero, zero_sub, add_zero,
        zero_add, true_and, and_true] <;>
      omega
  · obtain ⟨p₀, rfl⟩ : ∃ p, z = p + 1 := ⟨z - 1, by omega⟩
    have hup : strip (m - p₀) (fun a => φ a p₀) (fun a => φ a (p₀ + 1)) = _ :=
      strip_single_upper (k := x) (by omega) (fun a _ => (h₁ a p₀).trans (by simp))
        fun a _ => (h₁ a (p₀ + 1)).trans (by simp)
    rw [sum_eq_add_of_mem p₀ (p₀ + 1) (mem_range.2 (by omega)) (mem_range.2 (by omega))
      (by omega)
      fun p _ hp => strip_fst_zero (fun a _ => (h₁ a p).trans (by simp [hp.2]))
        fun a _ => (h₁ a (p + 1)).trans (by simp; omega), hup, hlow]
    simp only [h₂]
    clear! φ
    rcases hnear with h | h | h | h | h | h | h <;>
      simp (disch := omega) only [if_pos, if_neg, sub_self, sub_zero, zero_sub, add_zero,
        zero_add, ite_self] <;>
      (try split_ifs) <;> first | omega | (simp at *; omega)

end GarsideBaxter.DonaldsonThomas.Involution
