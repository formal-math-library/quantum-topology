/-
The surgeries with coefficients `1` and `-1` on the torus knot `T(3, 4)`.
-/
import Canon.Lemmas.FurtherTheory.KnotFloer.SmallKnots
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConeLabels
import Mathlib.Data.Finsupp.Indicator

/-!
# Surgeries on the torus knot `T(3, 4)`

The homology of the surgery cones of `T(3, 4)` with coefficients `1` and `-1` over the field `F`
with two elements, with its degrees: `T⁺` with its bottom in degree `-2` plus `F²` in degree `-2`
and `F²` in degree `0`, and `T⁺` with its bottom in degree `0` plus `F` in degree `-1`, `F²` in
degree `-3` and `F²` in degree `-7`.

## Main results

* `FurtherTheory.SurgeryCone.exists_equiv_torusKnot_one`: coefficient `1`.
* `FurtherTheory.SurgeryCone.exists_equiv_torusKnot_neg_one`: coefficient `-1`.
-/

noncomputable section

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology KnotFloer KnotFloer.SurgeryFormula
  KnotFloer.PlusCone
open scoped Polynomial

namespace FurtherTheory.SurgeryCone

section One

/-- Over bare towers the cone for the coefficient `1` has tower classes, with the half shifts
`n (n - 1) / 2`. -/
theorem exists_towerCone_one {G : Type*} {C : KnotComplex G} (hcol : HasSphereColumn C) {m : ℤ → ℤ}
    (h : ∀ n, ∃ c, ((aTower C n).shift (m n)).IsSphereClass c) :
    ∃ P : TowerCone C id, ∀ n, 2 * P.σ n = n * (n - 1) := by
  obtain ⟨P, hP⟩ := TowerCone.exists_of_isSphereClass (s := id) hcol h
  refine ⟨P, fun n => ?_⟩
  induction n using Int.induction_on with
  | zero => simp [hP]
  | succ n ih =>
    rw [P.σ_succ, id]
    linear_combination ih
  | pred n ih =>
    have := P.σ_succ (-(n : ℤ) - 1)
    rw [sub_add_cancel, id] at this
    linear_combination ih - 2 * this

variable {P : TowerCone torusKnotComplex id} (hσ : ∀ n, 2 * P.σ n = n * (n - 1))
include hσ

/-- The labels of a level in the cone of `T(3, 4)` for the coefficient `1`. -/
theorem mem_labels_one (n R : ℤ) : n ∈ P.labels R ↔
    3 ≤ n ∧ P.σ n ≤ R ∨ n ≤ -3 ∧ P.σ (n + 1) ≤ R ∨ -1 ≤ n ∧ n ≤ 1 ∧ -1 ≤ R ∨
      (n = -2 ∨ n = 2) ∧ 0 ≤ R := by
  have h1 := hσ (-2)
  have h2 := hσ (-1)
  have h3 := hσ 0
  have h4 := hσ 1
  have h5 := hσ 2
  have hs := P.σ_succ n
  rw [id] at hs
  show -vee torusKnotComplex n ≤ R - P.σ n ↔ _
  rw [vee_torusKnotComplex, torusKnotVee]
  rcases (by omega : 3 ≤ n ∨ n ≤ -3 ∨ n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2) with
    h | h | rfl | rfl | rfl | rfl | rfl
  · rw [if_pos h]; omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
  all_goals norm_num at h1 h2 h3 h4 h5 ⊢; omega

/-- The labels of a level are finitely many. -/
theorem finite_labels_one (R : ℤ) : (P.labels R).Finite := by
  refine (Set.finite_Icc (-(|R| + 3)) (|R| + 3)).subset fun n hn => ?_
  have h0 := abs_nonneg R
  have h1 := le_abs_self R
  have := hσ n
  have := hσ (n + 1)
  rcases (mem_labels_one hσ n R).1 hn with h | h | h | h
  · constructor <;> nlinarith
  · constructor <;> nlinarith
  · constructor <;> omega
  · constructor <;> omega

omit hσ in
/-- The value of a combination of functions whose coefficients live on finitely many indices. -/
theorem linearCombination_apply_of_subset {I : Type*} {c : I → ℤ →₀ ZMod 2} {a : I →₀ ZMod 2}
    {F : Finset I} (h : a.support ⊆ F) (n : ℤ) :
    linearCombination (ZMod 2) c a n = ∑ i ∈ F, a i * c i n := by
  rw [linearCombination_apply, Finsupp.sum_of_support_subset a h (fun i a => a • c i)
    fun i _ => zero_smul _ _, Finsupp.finsetSum_apply]
  rfl

/-- The basis of the balanced functions of the cone for the coefficient `1`: the constant functions
on the labels of the levels `-1, 0, 1, …`, the functions at `-1` and `1` of level `-1` and those at
`-2` and `2` of level `0`. -/
theorem isLevelBasis_one : P.IsLevelBasis
    (Sum.elim (fun k : ℕ => k.ppred.map Sum.inl) fun _ : Fin 4 => none)
    (Sum.elim (fun k : ℕ => (k : ℤ) - 1) ![-1, -1, 0, 0])
    (Sum.elim (fun k : ℕ => indicator (finite_labels_one hσ (k - 1)).toFinset fun _ _ => 1)
      fun i => single (![-1, 1, -2, 2] i) 1) := by
  classical
  have hC := hasFlipEquivalence_torusKnotComplex
  have hlab := mem_labels_one hσ
  have hσ0 : P.σ 0 = 0 := by have := hσ 0; omega
  have hσ1 : P.σ 1 = 0 := by have := hσ 1; omega
  have hnonneg : ∀ n, 0 ≤ P.σ n := fun n => by
    have := hσ n
    rcases le_or_gt n 0 with h | h <;> nlinarith
  have hzero : ∀ n, P.σ n ≤ 0 → n = 0 ∨ n = 1 := fun n hn => by
    have := hσ n
    by_contra hne
    rcases (by omega : n ≤ -1 ∨ 2 ≤ n) with h | h <;> nlinarith
  have hind : ∀ (k : ℕ) (n : ℤ), indicator (finite_labels_one hσ (k - 1)).toFinset
      (fun _ _ => (1 : ZMod 2)) n = if n ∈ P.labels ((k : ℤ) - 1) then 1 else 0 := fun k n => by
    simp [indicator_apply]
  have hval : ∀ (R : ℤ) (k : ℕ), (k : ℤ) - 1 = R → ∀ a ∈ supported (ZMod 2) (ZMod 2)
      {i | Sum.elim (fun k : ℕ => (k : ℤ) - 1) ![-1, -1, 0, 0] i = R}, ∀ n,
      linearCombination (ZMod 2) (Sum.elim (fun k : ℕ => indicator
        (finite_labels_one hσ (k - 1)).toFinset fun _ _ => 1)
          fun i => single (![-1, 1, -2, 2] i) 1) a n =
        a (Sum.inl k) * (if n ∈ P.labels R then 1 else 0) +
          ∑ i : Fin 4, a (Sum.inr i) *
            (single (![-1, 1, -2, 2] i) (1 : ZMod 2) : ℤ →₀ ZMod 2) n := by
    rintro R k rfl a ha n
    rw [linearCombination_apply_of_subset (F := insert (Sum.inl k) (Finset.univ.image Sum.inr)),
      Finset.sum_insert (by simp), Finset.sum_image fun i _ j _ h => Sum.inr_injective h]
    · simp only [Sum.elim_inl, Sum.elim_inr, hind]
    · rintro (l | i) hl
      · have : (l : ℤ) - 1 = k - 1 := ha hl
        obtain rfl : l = k := by omega
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (k | i)
    · refine ⟨fun n hn => ?_, fun n hn => ?_⟩ <;> rw [Sum.elim_inl] at hn
      · rw [Sum.elim_inl, hind, if_neg hn]
      · obtain ⟨h1, h2⟩ := P.mem_labels_of_le hC hn
        rw [Sum.elim_inl, hind, hind, if_pos h1, if_pos h2]
    · refine ⟨fun n hn => ?_, fun n hn => ?_⟩
      · refine single_eq_of_ne fun e => hn ?_
        subst e
        rw [hlab]
        fin_cases i <;> simp
      · have h1 : P.σ (n + 1) ≤ 0 := hn.trans (by fin_cases i <;> simp)
        have h2 := hnonneg (n + 1)
        have h3 := hzero _ h1
        fin_cases i <;> simp at hn ⊢
        · omega
        · omega
        · rw [single_eq_of_ne (by omega), single_eq_of_ne (by omega)]
        · rw [single_eq_of_ne (by omega), single_eq_of_ne (by omega)]
  · have hempty : ∀ n, n ∉ P.labels (-1 - 1) := fun n hn => by
      have h1 := hnonneg n
      have h2 := hnonneg (n + 1)
      have := (hlab n _).1 hn
      omega
    rintro (k | i)
    · cases k with
      | zero =>
        refine ⟨fun n hn => absurd ?_ (hempty n), fun j hj => by simp at hj⟩
        simpa using hn
      | succ k =>
        simp only [Sum.elim_inl, Nat.ppred_succ, Option.map_some, Option.elim_some]
        refine ⟨fun n hn => ?_, fun j hj => ?_⟩
        · rw [hind, hind, if_pos, if_pos]
          · convert hn using 2
            push_cast
            ring
          · have : P.labels ((k + 1 : ℕ) - 1 - 1) ⊆ P.labels ((k + 1 : ℕ) - 1) := fun n hn => by
              have := (hlab n _).1 hn
              rw [hlab]
              omega
            exact this hn
        · obtain rfl := Option.some.inj hj
          simp
    · refine ⟨fun n hn => ?_, fun j hj => by simp at hj⟩
      have hn' := hlab n (-1)
      have h1 := hnonneg n
      have h2 := hnonneg (n + 1)
      fin_cases i
      · exact absurd hn (hempty n)
      · exact absurd hn (hempty n)
      · have := hn'.1 (by simpa using hn)
        exact single_eq_of_ne (by simp; omega)
      · have := hn'.1 (by simpa using hn)
        exact single_eq_of_ne (by simp; omega)
  · intro R a ha h0
    by_cases hR : -1 ≤ R
    · have hk : (((R + 1).toNat : ℕ) : ℤ) - 1 = R := by omega
      have hv := fun n => (hval R _ hk a ha n).symm.trans (DFunLike.congr_fun h0 n)
      have h1 : a (Sum.inl (R + 1).toNat) = 0 := by
        have := hv 0
        rw [if_pos ((hlab 0 R).2 (by omega))] at this
        simpa [Fin.sum_univ_four, single_apply] using this
      have h2 : ∀ j, a (Sum.inr j) = 0 := fun j => by
        have := hv (![-1, 1, -2, 2] j)
        rw [h1, zero_mul, zero_add] at this
        fin_cases j <;> simpa [Fin.sum_univ_four, single_apply] using this
      refine Finsupp.ext fun i => ?_
      rcases i with l | j
      · by_contra hl
        have : (l : ℤ) - 1 = R := ha (mem_support_iff.2 hl)
        obtain rfl : l = (R + 1).toNat := by omega
        exact hl h1
      · exact h2 j
    · refine support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun i hi => hR ?_)
      have := ha hi
      rcases i with l | j
      · have : (l : ℤ) - 1 = R := this
        omega
      · have : (![-1, -1, 0, 0] : Fin 4 → ℤ) j = R := this
        rw [← this]
        fin_cases j <;> simp
  · intro R f hf
    by_cases hR : -1 ≤ R
    · have hk : (((R + 1).toNat : ℕ) : ℤ) - 1 = R := by omega
      let a : ℕ ⊕ Fin 4 →₀ ZMod 2 := single (Sum.inl (R + 1).toNat) (f 0) +
        ∑ i : Fin 4, single (Sum.inr i) (if (![-1, -1, 0, 0] : Fin 4 → ℤ) i = R then
          f ((![-1, 1, -2, 2] : Fin 4 → ℤ) i) - f 0 else 0)
      have ha : a ∈ supported (ZMod 2) (ZMod 2)
          {i | Sum.elim (fun k : ℕ => (k : ℤ) - 1) ![-1, -1, 0, 0] i = R} := by
        refine add_mem (single_mem_supported _ _ hk) (sum_mem fun i _ => ?_)
        split_ifs with h
        · exact single_mem_supported _ _ h
        · rw [single_zero]
          exact zero_mem _
      refine ⟨a, ha, Finsupp.ext fun n => ?_⟩
      have ha1 : a (Sum.inl (R + 1).toNat) = f 0 := by
        simp [a]
      have ha2 : ∀ j, a (Sum.inr j) = if (![-1, -1, 0, 0] : Fin 4 → ℤ) j = R then
          f ((![-1, 1, -2, 2] : Fin 4 → ℤ) j) - f 0 else 0 := fun j => by
        simp [a, single_apply]
      rw [hval R _ hk a ha n, ha1]
      simp only [ha2, Fin.sum_univ_four, single_apply]
      have hfn := hf.1 n
      have hln := hlab n R
      have h1 := hnonneg n
      have h2 := hnonneg (n + 1)
      rcases (by omega : R = -1 ∨ R = 0 ∨ 1 ≤ R) with rfl | rfl | h
      · by_cases hn : n ∈ P.labels (-1)
        · rw [if_pos hn]
          have := hln.1 hn
          obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
          all_goals simp
        · rw [if_neg hn, hfn hn]
          have : n ≠ -1 ∧ n ≠ 1 := by
            constructor <;> rintro rfl <;> exact hn ((hlab _ _).2 (by omega))
          simp [this.1.symm, this.2.symm]
      · by_cases hn : n ∈ P.labels 0
        · rw [if_pos hn]
          have h3 := hf.2 (-1) (by simp [hσ0])
          have h4 := hf.2 0 (by simp [hσ1])
          have := hln.1 hn
          have h5 := hzero n
          have h6 := hzero (n + 1)
          obtain rfl | rfl | rfl | rfl | rfl : n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 := by omega
          all_goals simp at h3 h4 ⊢
          · exact h3
          · exact h4.symm
        · rw [if_neg hn, hfn hn]
          have : n ≠ -2 ∧ n ≠ 2 := by
            constructor <;> rintro rfl <;> exact hn ((hlab _ _).2 (by omega))
          simp [this.1.symm, this.2.symm]
      · have h3 : ∀ i : Fin 4, (![-1, -1, 0, 0] : Fin 4 → ℤ) i ≠ R := fun i => by
          fin_cases i <;> simp <;> omega
        simp only [if_neg (h3 _), zero_mul, add_zero]
        by_cases hn : n ∈ P.labels R
        · rw [if_pos hn, mul_one]
          refine P.eq_of_mem_balanced hC (n₀ := 0) (fun m hm hmR => ?_) (fun m hm hmR => ?_) hf hn
          · have h4 := (hlab _ R).1 hmR
            have h5 := hσ 2
            obtain rfl | rfl | h6 : m = 0 ∨ m = 1 ∨ 2 ≤ m := by omega
            · simpa [hσ1] using (by omega : 0 ≤ R)
            · norm_num at h5 ⊢
              omega
            · omega
          · have h4 := (hlab _ R).1 hmR
            have h5 := hσ (-1)
            obtain rfl | rfl | h6 : m = -1 ∨ m = -2 ∨ m ≤ -3 := by omega
            · simpa [hσ0] using (by omega : 0 ≤ R)
            · norm_num at h5 ⊢
              omega
            · omega
        · rw [if_neg hn, hfn hn, mul_zero]
    · refine ⟨0, zero_mem _, Finsupp.ext fun n => ?_⟩
      rw [map_zero, hf.1 n fun hn => ?_]
      · rfl
      · have h1 := hnonneg n
        have h2 := hnonneg (n + 1)
        have := (hlab n R).1 hn
        omega

omit hσ in
/-- **The surgery with coefficient `1` on the torus knot `T(3, 4)`.**  As a graded module over
`F₂[U]` the homology of the cone is `T⁺ ⊕ F² ⊕ F²` with the bottom of the tower in degree `-2`
and the other summands in degrees `-2` and `0`. -/
theorem exists_equiv_torusKnot_one (hC : HasFlipEquivalence torusKnotComplex) :
    ∃ Φ : coneHomology torusKnotComplex hC id 1 ≃ₗ[(ZMod 2)[X]]
        Module.AEval' (lowering (Sum.elim (fun k : ℕ => k.ppred.map Sum.inl)
          fun _ : Fin 4 => none)),
      ∀ k x, x ∈ coneHomologyDegree torusKnotComplex hC id 1 k ↔
        (Module.AEval'.of _).symm (Φ x) ∈ supported (ZMod 2) (ZMod 2)
          {i | Sum.elim (fun n : ℕ => 2 * (n : ℤ) - 2) ![-2, -2, 0, 0] i = k} := by
  obtain ⟨P, hσ⟩ := exists_towerCone_one hasSphereColumn_torusKnotComplex
    exists_isSphereClass_torusKnotComplex
  have hunb : ∀ R, ∃ n, R < P.σ n := fun R => ⟨|R| + 3, by
    have h1 := le_abs_self R
    have := abs_nonneg R
    have := hσ (|R| + 3)
    nlinarith⟩
  obtain ⟨Φ, hΦ⟩ := P.exists_equiv_of_unbounded hC hunb (isLevelBasis_one hσ)
  have hset : (fun i : ℕ ⊕ Fin 4 => 2 * Sum.elim (fun k : ℕ => (k : ℤ) - 1) ![-1, -1, 0, 0] i) =
      Sum.elim (fun n : ℕ => 2 * (n : ℤ) - 2) ![-2, -2, 0, 0] := by
    funext i
    rcases i with k | i
    · simp only [Sum.elim_inl]
      ring
    · fin_cases i <;> simp
  refine ⟨Φ, fun k x => (hΦ k x).trans ?_⟩
  rw [← hset]

end One

section NegOne

/-- Over bare towers the cone for the coefficient `-1` has tower classes, with the half shifts
`-n (n - 1) / 2`. -/
theorem exists_towerCone_neg_one {G : Type*} {C : KnotComplex G} (hcol : HasSphereColumn C)
    {m : ℤ → ℤ} (h : ∀ n, ∃ c, ((aTower C n).shift (m n)).IsSphereClass c) :
    ∃ P : TowerCone C fun k => -k, ∀ n, 2 * P.σ n = -(n * (n - 1)) := by
  obtain ⟨P, hP⟩ := TowerCone.exists_of_isSphereClass (s := fun k => -k) hcol fun n => h (-n)
  refine ⟨P, fun n => ?_⟩
  induction n using Int.induction_on with
  | zero => simp [hP]
  | succ n ih =>
    rw [P.σ_succ]
    linear_combination ih
  | pred n ih =>
    have := P.σ_succ (-(n : ℤ) - 1)
    rw [sub_add_cancel] at this
    linear_combination ih - 2 * this

variable {P : TowerCone torusKnotComplex fun k => -k} (hσ : ∀ n, 2 * P.σ n = -(n * (n - 1)))
include hσ

/-- The labels of a level in the cone of `T(3, 4)` for the coefficient `-1`. -/
theorem mem_labels_neg_one (n R : ℤ) : n ∈ P.labels R ↔
    3 ≤ n ∧ P.σ (n + 1) ≤ R ∨ n ≤ -3 ∧ P.σ n ≤ R ∨ n = 0 ∧ -1 ≤ R ∨
      (n = -1 ∨ n = 1) ∧ -2 ≤ R ∨ (n = -2 ∨ n = 2) ∧ -4 ≤ R := by
  have h1 := hσ (-2)
  have h2 := hσ (-1)
  have h3 := hσ 0
  have h4 := hσ 1
  have h5 := hσ 2
  have hs : P.σ (n + 1) = P.σ n + -n := P.σ_succ n
  show -vee torusKnotComplex (-n) ≤ R - P.σ n ↔ _
  rw [vee_torusKnotComplex, torusKnotVee]
  rcases (by omega : 3 ≤ n ∨ n ≤ -3 ∨ n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2) with
    h | h | rfl | rfl | rfl | rfl | rfl
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
  · rw [if_pos (by omega)]; omega
  all_goals norm_num at h1 h2 h3 h4 h5 ⊢; omega

/-- The balanced functions of the cone for the coefficient `-1`: multiples of the one at `0` of
level `-1`, of those at `-1` and `1` of level `-2` and of those at `-2` and `2` of level `-4`. -/
theorem isLevelBasis_neg_one : P.IsLevelBasis (fun _ : Fin 5 => none) ![-1, -2, -2, -4, -4]
    fun i => single (![0, -1, 1, -2, 2] i) 1 := by
  classical
  have hlab := mem_labels_neg_one hσ
  have hval : ∀ (a : Fin 5 →₀ ZMod 2) n, linearCombination (ZMod 2)
      (fun i => single ((![0, -1, 1, -2, 2] : Fin 5 → ℤ) i) (1 : ZMod 2)) a n =
        ∑ i, a i * (single ((![0, -1, 1, -2, 2] : Fin 5 → ℤ) i) (1 : ZMod 2) : ℤ →₀ ZMod 2) n :=
    fun a n => linearCombination_apply_of_subset (Finset.subset_univ _) n
  have e1 : P.σ (-2) = -3 := by have := hσ (-2); omega
  have e2 : P.σ (-1) = -1 := by have := hσ (-1); omega
  have e3 : P.σ 0 = 0 := by have := hσ 0; omega
  have e4 : P.σ 1 = 0 := by have := hσ 1; omega
  have e5 : P.σ 2 = -1 := by have := hσ 2; omega
  have e6 : P.σ 3 = -3 := by have := hσ 3; omega
  have hgt : ∀ i : Fin 5, (![-1, -2, -2, -4, -4] : Fin 5 → ℤ) i <
      P.σ ((![0, -1, 1, -2, 2] : Fin 5 → ℤ) i) ∧ (![-1, -2, -2, -4, -4] : Fin 5 → ℤ) i <
        P.σ ((![0, -1, 1, -2, 2] : Fin 5 → ℤ) i + 1) := fun i => by
    fin_cases i <;> simp [e1, e2, e3, e4, e5, e6]
  refine ⟨fun i => ⟨fun n hn => ?_, fun n hn => ?_⟩,
    fun i => ⟨fun n hn => ?_, fun j hj => by simp at hj⟩, fun R a ha h0 => ?_, fun R f hf => ?_⟩
  · refine single_eq_of_ne fun e => hn ?_
    subst e
    rw [hlab]
    fin_cases i <;> simp
  · have := hgt i
    rw [single_eq_of_ne fun e => ?_, single_eq_of_ne fun e => ?_]
    · exact absurd hn (not_le.2 (by rw [e]; exact this.1))
    · exact absurd hn (not_le.2 (by rw [e]; exact this.2))
  · refine single_eq_of_ne fun e => ?_
    subst e
    have := (hlab _ _).1 hn
    fin_cases i <;> simp at this
  · refine Finsupp.ext fun j => ?_
    have := (hval a ((![0, -1, 1, -2, 2] : Fin 5 → ℤ) j)).symm.trans (DFunLike.congr_fun h0 _)
    fin_cases j <;> simpa [Fin.sum_univ_five, single_apply] using this
  · refine ⟨equivFunOnFinite.symm fun i => if (![-1, -2, -2, -4, -4] : Fin 5 → ℤ) i = R then
      f ((![0, -1, 1, -2, 2] : Fin 5 → ℤ) i) else 0, fun i hi => ?_, Finsupp.ext fun n => ?_⟩
    · by_contra hne
      exact (mem_support_iff.1 hi) (if_neg hne)
    · rw [hval]
      simp only [equivFunOnFinite_symm_apply_apply, Fin.sum_univ_five, single_apply]
      have hfn := hf.1 n
      have hln := hlab n R
      have h1 : 0 ≤ n → P.σ (n + 1) ≤ R → f n = 0 := fun hn h => P.eq_zero_of_up hf fun m hm => by
        have := hσ (n + 1)
        have := hσ (m + 1)
        nlinarith
      have h2 : n ≤ 0 → P.σ n ≤ R → f n = 0 := fun hn h => P.eq_zero_of_down hf fun m hm => by
        have := hσ n
        have := hσ m
        nlinarith
      have h3 : (n ∈ P.labels R → P.σ (n + 1) ≤ R ∧ 0 ≤ n ∨ P.σ n ≤ R ∧ n ≤ 0) → f n = 0 :=
        fun h => by
          by_contra hne
          rcases h (by_contra fun hn => hne (hfn hn)) with h | h
          exacts [hne (h1 h.2 h.1), hne (h2 h.2 h.1)]
      rw [hln] at h3
      rcases (by omega : 3 ≤ n ∨ n ≤ -3 ∨ n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2) with
        h | h | rfl | rfl | rfl | rfl | rfl
      · have : n ≠ 0 ∧ n ≠ -1 ∧ n ≠ 1 ∧ n ≠ -2 ∧ n ≠ 2 := by omega
        simp [h3 (by omega), this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.1.symm,
          this.2.2.2.2.symm]
      · have : n ≠ 0 ∧ n ≠ -1 ∧ n ≠ 1 ∧ n ≠ -2 ∧ n ≠ 2 := by omega
        simp [h3 (by omega), this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.1.symm,
          this.2.2.2.2.symm]
      all_goals
        simp
        refine (ite_eq_left_iff.2 fun h => ?_).symm
        norm_num [e1, e2, e3, e4, e5, e6] at h3
        exact (h3 (by omega)).symm

omit hσ in
/-- Reversed labels: the cone with consecutive labels `-k` has, with the degrees one lower, the
homology of the cone of the coefficient `-1`. -/
theorem exists_equiv_reverse {G : Type*} (C : KnotComplex G) (hC : HasFlipEquivalence C) :
    ∃ Φ : coneHomology C hC (fun k => -k) 1 ≃ₗ[(ZMod 2)[X]] coneHomology C hC id (-1),
      ∀ k x, x ∈ coneHomologyDegree C hC (fun k => -k) 1 k ↔
        Φ x ∈ coneHomologyDegree C hC id (-1) (k + 1) := by
  have hshift : ∀ k, coneShift id (-1) (-k) = coneShift (fun k => -k) 1 k := fun k => by
    simp [coneShift]
  refine exists_gradedEquiv_of_basisEquiv (commute_coneU_coneDifferential C hC _ 1)
    (commute_coneU_coneDifferential C hC id (-1))
    (Equiv.ofBijective (relabel C id Neg.neg) ⟨relabel_injective C id neg_injective,
      relabel_surjective C id neg_surjective⟩) (mapDomain_relabel_coneU C id _)
    (mapDomain_relabel_coneDifferential C hC id fun k => neg_add k 1) ?_
  rintro (⟨k, p⟩ | ⟨k, p⟩)
  · show _ + coneShift id (-1) (-k) + _ = _
    rw [hshift]
    simp [coneGrading]
  · show _ + coneShift id (-1) (-k) - 1 + _ = _
    rw [hshift]
    simp [coneGrading]

omit hσ in
/-- **The surgery with coefficient `-1` on the torus knot `T(3, 4)`.**  As a graded module over
`F₂[U]` the homology of the cone is `T⁺ ⊕ F ⊕ F² ⊕ F²` with the bottom of the tower in degree `0`
and the other summands in degrees `-1`, `-3` and `-7`. -/
theorem exists_equiv_torusKnot_neg_one (hC : HasFlipEquivalence torusKnotComplex) :
    ∃ Φ : coneHomology torusKnotComplex hC id (-1) ≃ₗ[(ZMod 2)[X]]
        Module.AEval' (lowering (Sum.elim (fun k : ℕ => k.ppred.map Sum.inl)
          fun _ : Fin 5 => none)),
      ∀ k x, x ∈ coneHomologyDegree torusKnotComplex hC id (-1) k ↔
        (Module.AEval'.of _).symm (Φ x) ∈ supported (ZMod 2) (ZMod 2)
          {i | Sum.elim (fun n : ℕ => 2 * (n : ℤ)) ![-1, -3, -3, -7, -7] i = k} := by
  obtain ⟨P, hσ⟩ := exists_towerCone_neg_one hasSphereColumn_torusKnotComplex
    exists_isSphereClass_torusKnotComplex
  have hmax : IsGreatest (Set.range P.σ) 0 := ⟨⟨0, by have := hσ 0; omega⟩, by
    rintro _ ⟨n, rfl⟩
    have := hσ n
    rcases le_or_gt n 0 with h | h <;> nlinarith⟩
  obtain ⟨Φ, hΦ⟩ := P.exists_equiv_of_isGreatest hC hmax (isLevelBasis_neg_one hσ)
  obtain ⟨Ψ, hΨ⟩ := exists_equiv_reverse torusKnotComplex hC
  refine ⟨Ψ.symm.trans Φ, fun k x => ?_⟩
  have h := hΨ (k - 1) (Ψ.symm x)
  rw [LinearEquiv.apply_symm_apply, sub_add_cancel] at h
  rw [← h, hΦ]
  have hset : {i | Sum.elim (fun n : ℕ => 2 * (0 + (n : ℤ)) - 1)
      (fun i => 2 * (![-1, -2, -2, -4, -4] : Fin 5 → ℤ) i) i = k - 1} =
        {i | Sum.elim (fun n : ℕ => 2 * (n : ℤ)) ![-1, -3, -3, -7, -7] i = k} := by
    ext i
    rcases i with n | i
    · simp
    · fin_cases i <;> simp <;> omega
  rw [hset]
  rfl

end NegOne

end FurtherTheory.SurgeryCone
