/-
The reduced Euler characteristics of the classes of a rational surgery and τ = 0.
-/
import Canon.Lemmas.KnotFloer.PlusCone.ConeEuler
import Canon.Lemmas.KnotFloer.PlusCone.SurgeryLabels
import Canon.Lemmas.KnotFloer.PlusCone.TorsionSum

/-!
# Euler characteristics of the classes of `p / q` and `-p / q'`

Twice the sum over the classes of `p / q` of the reduced Euler characteristics is the sum of the
bottoms of the towers plus `q Δ''(1)`, and for `-p / q'` it is that of the corrections against
the unknot minus `q' Δ''(1)`.  So if the classes of the two surgeries correspond and `Δ''(1) = 0`,
the corrections have equal sums, which forces `V₀ = 0` and `τ = 0`.  This is the argument of Ni
and Wu read on relatively graded groups.

## Main results

* `KnotFloer.PlusCone.two_mul_reducedEuler_sum`, `two_mul_reducedEuler_sum_neg`: the two totals.
* `KnotFloer.PlusCone.isLeast_bottoms_of_equiv`, `vee_eq_zero_and_bottom_eq_of_equiv`,
  `KnotFloer.PlusCone.tau_eq_zero_of_equiv`: the conclusions.
-/

noncomputable section

open HeegaardFloer Finsupp

namespace KnotFloer.PlusCone

open SurgeryFormula HatCone

variable {G : Type*} {C : KnotComplex G} (hC : HasFlipEquivalence C)

/-- The labels of the class `i` are negative exactly for negative `n`. -/
theorem label_neg_iff {P q : ℕ} (hq : 1 ≤ q) (i : Fin P) (n : ℤ) :
    ((i : ℤ) + P * n) / q < 0 ↔ n < 0 := by
  have hi : ((i : ℕ) : ℤ) < P := by exact_mod_cast i.isLt
  have hi0 : (0 : ℤ) ≤ (i : ℕ) := Int.natCast_nonneg _
  refine ⟨fun h => ?_, fun h => Int.ediv_neg_of_neg_of_pos (by nlinarith) (by omega)⟩
  by_contra hn
  have : (0 : ℤ) ≤ ((i : ℤ) + P * n) / q := Int.ediv_nonneg (by nlinarith) (by omega)
  omega

/-- **The total for `P / q`.** -/
theorem two_mul_reducedEuler_sum (hcol : HasSphereColumn C) (h0 : eulerMoment C 0 = 1)
    (h1 : eulerMoment C 1 = 0) {P q : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q) :
    ∃ β χ : Fin P → ℤ,
      (∀ i : Fin P, IsLeast (towerDegrees (ZMod 2)
          (coneHomologyDegree C hC (fun n => ((i : ℤ) + P * n) / q) 1)) (β i) ∧
        HasReducedEuler (coneHomologyDegree C hC (fun n => ((i : ℤ) + P * n) / q) 1) (χ i)) ∧
      2 * ∑ i, χ i = ∑ i, β i + q * eulerMoment C 2 := by
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨b, hb, -⟩ := hc.exists_sphereSeq
  obtain ⟨B, hB1, hBA, hwin⟩ := exists_common_window C
  have hqB : 1 ≤ (q : ℤ) * B := one_le_mul_of_one_le_of_one_le (by omega) hB1
  set M := -((q : ℤ) * B) with hM
  set N := (q : ℤ) * B with hN
  have hclass : ∀ i : Fin P, ∃ δ : ℤ, IsLeast (towerDegrees (ZMod 2)
      (coneHomologyDegree C hC (fun n => ((i : ℤ) + P * n) / q) 1)) (2 * δ) ∧
      HasReducedEuler (coneHomologyDegree C hC (fun n => ((i : ℤ) + P * n) / q) 1)
        (δ + ∑ n ∈ Finset.Ico M N, foldedTorsion C (((i : ℤ) + P * n) / q)) := by
    intro i
    obtain ⟨σ, hσ, hσs, hσ0⟩ := exists_halfShift fun n => ((i : ℤ) + P * n) / q
    obtain ⟨δ, hδ, hχ⟩ := exists_reducedEuler_of_isWindow hC hb
      (hwin B le_rfl P q hP hq i 1 (by simp)) hσ
    refine ⟨δ, hδ, ?_⟩
    rwa [← sum_torsionSum_sub_shift (C := C) hσs hσ0 (show M ≤ 0 by omega) (show 0 ≤ N by omega)
      (label_neg_iff hq i), ← add_assoc, ← sub_eq_add_neg]
  choose δ hδ hχ using hclass
  refine ⟨fun i => 2 * δ i,
    fun i => δ i + ∑ n ∈ Finset.Ico M N, foldedTorsion C (((i : ℤ) + P * n) / q),
    fun i => ⟨hδ i, hχ i⟩, ?_⟩
  rw [Finset.sum_add_distrib, mul_add, two_mul_sum_foldedTorsion h0 h1 hBA hB1 hP hq,
    Finset.mul_sum]

/-- **The total for `-P / q`.** -/
theorem two_mul_reducedEuler_sum_neg (hcol : HasSphereColumn C) (h0 : eulerMoment C 0 = 1)
    (h1 : eulerMoment C 1 = 0) {P q : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q) :
    ∃ β χ : Fin P → ℤ,
      (∀ i : Fin P, IsLeast (towerDegrees (ZMod 2)
          (coneHomologyDegree C hC (fun n => ((i : ℤ) + -(P : ℤ) * n) / q) 1)) (β i) ∧
        HasReducedEuler (coneHomologyDegree C hC (fun n => ((i : ℤ) + -(P : ℤ) * n) / q) 1) (χ i)) ∧
      2 * ∑ i, χ i = ∑ i, (β i + 1 - 2 * ((i : ℤ) / q)) - q * eulerMoment C 2 := by
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨b, hb, -⟩ := hc.exists_sphereSeq
  obtain ⟨B, hB1, hBA, hwin⟩ := exists_common_window C
  have hqB : 1 ≤ (q : ℤ) * B := one_le_mul_of_one_le_of_one_le (by omega) hB1
  set M := -((q : ℤ) * B) with hM
  set N := (q : ℤ) * B with hN
  have hclass : ∀ i : Fin P, ∃ δ : ℤ, IsLeast (towerDegrees (ZMod 2)
      (coneHomologyDegree C hC (fun n => ((i : ℤ) + -(P : ℤ) * n) / q) 1)) (2 * δ - 1) ∧
      HasReducedEuler (coneHomologyDegree C hC (fun n => ((i : ℤ) + -(P : ℤ) * n) / q) 1)
        (δ - (i : ℤ) / q - ∑ n ∈ Finset.Ico M N, foldedTorsion C (((i : ℤ) + P * n) / q)) := by
    intro i
    obtain ⟨σ, hσ, hσs, hσ0⟩ := exists_halfShift fun n => ((i : ℤ) + -(P : ℤ) * n) / q
    have hrev : (fun k => ((i : ℤ) + -(P : ℤ) * -k) / q) = fun n => ((i : ℤ) + P * n) / q := by
      simp
    obtain ⟨δ, hδ, hχ⟩ := exists_reducedEuler_of_isWindow_neg hC hb
      (hrev.symm ▸ hwin B le_rfl P q hP hq i (-1) (by simp) :
        IsWindow C (fun k => ((i : ℤ) + -(P : ℤ) * -k) / q) (-1) M N) hσ
    refine ⟨δ, hδ, ?_⟩
    simp only [neg_mul_neg] at hχ
    have hfold := sum_torsionSum_add_shift (C := C) (σ := fun n => σ (-n))
      (s := fun n => ((i : ℤ) + P * n) / q) (fun n => by
        have h := hσs (-n)
        rw [neg_mul_neg] at h
        simp only [show -(n - 1) = -n + 1 by ring]
        exact h) (by simpa using hσ0) (show M ≤ 0 by omega) (show 0 ≤ N by omega)
      (label_neg_iff hq i)
    simp only [mul_zero, add_zero] at hfold
    rwa [sub_sub, hfold, ← sub_sub] at hχ
  choose δ hδ hχ using hclass
  refine ⟨fun i => 2 * δ i - 1, fun i =>
    δ i - (i : ℤ) / q - ∑ n ∈ Finset.Ico M N, foldedTorsion C (((i : ℤ) + P * n) / q),
    fun i => ⟨hδ i, hχ i⟩, ?_⟩
  rw [Finset.sum_sub_distrib, mul_sub, two_mul_sum_foldedTorsion h0 h1 hBA hB1 hP hq,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Opposite surgeries with corresponding classes have the bottoms of the unknot.**  If the Euler
characteristic has value one at one, first and second moment zero, and the cones of the classes of
`P / q` and `-P / q'` correspond along a bijection, then every tower starts where that of the
unknot does. -/
theorem isLeast_bottoms_of_equiv (hcol : HasSphereColumn C) (h0 : eulerMoment C 0 = 1)
    (h1 : eulerMoment C 1 = 0) (h2 : eulerMoment C 2 = 0) {P q q' : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q)
    (hq' : 1 ≤ q') (π : Fin P ≃ Fin P)
    (hequiv : ∀ i : Fin P, HasRelativelyGradedEquiv (R := ZMod 2)
      (coneHomologyDegree C hC (fun n => ((i : ℤ) + P * n) / q) 1)
      (coneHomologyDegree C hC (fun n => ((π i : ℤ) + -(P : ℤ) * n) / q') 1)) (i : Fin P) :
    IsLeast (towerDegrees (ZMod 2)
        (coneHomologyDegree C hC (fun n => ((i : ℤ) + P * n) / q) 1)) 0 ∧
      IsLeast (towerDegrees (ZMod 2)
        (coneHomologyDegree C hC (fun n => ((i : ℤ) + -(P : ℤ) * n) / q') 1))
        (2 * ((i : ℤ) / q') - 1) := by
  classical
  obtain ⟨β, χ, hβ, hsum⟩ := two_mul_reducedEuler_sum hC hcol h0 h1 hP hq
  obtain ⟨β', χ', hβ', hsum'⟩ := two_mul_reducedEuler_sum_neg hC hcol h0 h1 hP hq'
  have hχ : ∑ i, χ i = ∑ i, χ' i :=
    Fintype.sum_equiv π χ χ' fun i => ((hβ i).2.of_equiv (hequiv i)).unique (hβ' (π i)).2
  rw [hχ, hsum', h2, mul_zero, mul_zero, sub_zero, add_zero] at hsum
  let ext' : (Fin P → ℤ) → ℤ → ℤ := fun f i =>
    if h : i.toNat < P then f ⟨i.toNat, h⟩ else 0
  have hext : ∀ f i (hi : i ∈ Finset.Ico (0 : ℤ) P),
      ext' f i = f ⟨i.toNat, by have := Finset.mem_Ico.1 hi; omega⟩ := fun f i hi =>
    dif_pos _
  have he : ∀ f (i : Fin P), ext' f ((i : ℕ) : ℤ) = f i := fun f i => by
    simp only [ext', Int.toNat_natCast, i.isLt, dite_true]
  suffices key : ∀ j ∈ Finset.Ico (0 : ℤ) P, ext' β j = 0 ∧ ext' β' j = 2 * (j / q') - 1 by
    have hi : ((i : ℕ) : ℤ) ∈ Finset.Ico (0 : ℤ) P :=
      Finset.mem_Ico.2 ⟨Int.natCast_nonneg _, by exact_mod_cast i.isLt⟩
    obtain ⟨e, e'⟩ := key _ hi
    rw [he] at e e'
    exact ⟨e ▸ (hβ i).1, e' ▸ (hβ' i).1⟩
  refine bottoms_eq_of_sum_eq hC hcol (p := P) (q := q) (q' := q')
    (by omega) (by omega) (by omega) (fun i hi => ?_) (fun i hi => ?_) ?_
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat, by have := Finset.mem_Ico.1 hi; omega⟩
    rw [hext β _ hi]
    exact (hβ ⟨j, by have := Finset.mem_Ico.1 hi; omega⟩).1
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat, by have := Finset.mem_Ico.1 hi; omega⟩
    rw [hext β' _ hi]
    exact (hβ' ⟨j, by have := Finset.mem_Ico.1 hi; omega⟩).1
  · have key : ∀ g : ℤ → ℤ, ∑ i ∈ Finset.Ico (0 : ℤ) P, g i = ∑ i : Fin P, g (i : ℕ) := fun g => by
      rw [Int.Ico_eq_finset_map, Finset.sum_map, sub_zero, Int.toNat_natCast,
        Fin.sum_univ_eq_sum_range (fun i => g (i : ℕ))]
      simp
    rw [key, key]
    simp only [he]
    exact hsum.symm

/-- **Opposite surgeries with corresponding classes have `V₀ = 0`.**  The tower of the class zero
of `-P / q'` starts where that of the unknot does. -/
theorem vee_eq_zero_and_bottom_eq_of_equiv (hcol : HasSphereColumn C) (h0 : eulerMoment C 0 = 1)
    (h1 : eulerMoment C 1 = 0) (h2 : eulerMoment C 2 = 0) {P q q' : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q)
    (hq' : 1 ≤ q') (π : Fin P ≃ Fin P)
    (hequiv : ∀ i : Fin P, HasRelativelyGradedEquiv (R := ZMod 2)
      (coneHomologyDegree C hC (fun n => ((i : ℤ) + P * n) / q) 1)
      (coneHomologyDegree C hC (fun n => ((π i : ℤ) + -(P : ℤ) * n) / q') 1)) :
    vee C 0 = 0 ∧ IsLeast (towerDegrees (ZMod 2)
      (coneHomologyDegree C hC (fun n => (0 + -(P : ℤ) * n) / q') 1)) (-1) := by
  obtain ⟨hp, hn⟩ := isLeast_bottoms_of_equiv hC hcol h0 h1 h2 hP hq hq' π hequiv ⟨0, hP⟩
  simp only [Nat.cast_zero, Int.zero_ediv, mul_zero, zero_sub] at hp hn
  refine ⟨?_, hn⟩
  have := hp.2 (neg_two_mul_vee_mem_towerDegrees hC hcol (i := 0) (p := P) (q := q) (by omega)
    (by omega) le_rfl (by omega))
  have := vee_nonneg hcol 0
  rw [Int.zero_ediv] at *
  omega

/-- **Opposite surgeries with corresponding classes.**  Let the Euler characteristic of the knot
complex have value one at one, first moment zero and second moment zero.  If the cones of the
classes of `P / q` and `-P / q'` have isomorphic relatively graded homology along a bijection,
then `V₀ = 0`, the hook of zero reaches the column and `τ = 0`. -/
theorem tau_eq_zero_of_equiv (hcol : HasSphereColumn C) (h0 : eulerMoment C 0 = 1)
    (h1 : eulerMoment C 1 = 0) (h2 : eulerMoment C 2 = 0) {P q q' : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q)
    (hq' : 1 ≤ q') (π : Fin P ≃ Fin P)
    (hequiv : ∀ i : Fin P, HasRelativelyGradedEquiv (R := ZMod 2)
      (coneHomologyDegree C hC (fun n => ((i : ℤ) + P * n) / q) 1)
      (coneHomologyDegree C hC (fun n => ((π i : ℤ) + -(P : ℤ) * n) / q') 1))
    {τ : ℤ} (hτ : IsLeast {m | ReachesColumn C (columnPart m)} τ) :
    vee C 0 = 0 ∧ ReachesColumn C (FloerAnalysis.hookRegion 0) ∧ τ = 0 := by
  obtain ⟨hV, hbot⟩ := vee_eq_zero_and_bottom_eq_of_equiv hC hcol h0 h1 h2 hP hq hq' π hequiv
  have hhook := reachesColumn_hook_of_vee_eq_zero hcol hV
  refine ⟨hV, hhook, ?_⟩
  have hτle := hτ.2 (reachesColumn_columnPart_of_hook hhook)
  by_contra hne
  have := zero_lt_add_one_of_mem_towerDegrees hC hcol (neg_neg_iff_pos.2 (by omega : (0 : ℤ) < P))
    (by omega : (0 : ℤ) < q') (show τ < 0 by omega) hτ.1 hbot.1
  omega

end KnotFloer.PlusCone
