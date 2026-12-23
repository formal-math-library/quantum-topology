/-
The grid complex with some of the variables equal to one.
-/
import Canon.Lemmas.Grid.Concordance.Switch
import Canon.Lemmas.Grid.Concordance.TopClass
import Canon.Lemmas.Homology.CokernelLevels
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.Sets
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Real.Basic

/-!
# The grid complex with variables equal to one

For a set `Z` of columns the chains `Perm (Fin n) →₀ F₂[U_i : i ∉ Z]` are the grid complex with
`U_i = 1` for `i ∈ Z`.  For `t ≤ 2` the weight `(t / 2) A - M / 2 + (1 - t / 2) #U` of a monomial
gives levels, which the differential raises by at most one half, and for the columns `a`, `j` of a
component the complex with `U_j = 1` as well is the cokernel of the null-homotopic `U_j + 1` with
the shift `(1 - t) / 2`.

## Main definitions

* `Grid.Diagram.coeffsMap`: a linear map with its coefficients mapped along a ring map.
* `Grid.Diagram.setOne`: the variables of a set of columns set to one.
* `Grid.Diagram.unitDiff`, `Grid.Diagram.unitWeight`, `Grid.Diagram.weightLevel`: the complex and its
  levels.

## Main results

* `Grid.Diagram.coeffsMap_mapRange`: naturality.
* `Grid.Diagram.coeffsMap_mem_weightLevel`: maps of a degree and a level on the levels.
* `Grid.Diagram.exists_isLevelCokernel`: one variable more.

This file contains lemmas and auxiliary definitions for them only.
-/

open MvPolynomial Finset

namespace Grid.Diagram

section CoeffsMap

variable {α β γ R S : Type*} [CommRing R] [CommRing S] (e : R →+* S)

/-- The linear map whose coefficients are the images of those of `φ`. -/
noncomputable def coeffsMap (φ : (α →₀ R) →ₗ[R] (β →₀ R)) : (α →₀ S) →ₗ[S] (β →₀ S) :=
  Finsupp.linearCombination S fun x => (φ (Finsupp.single x 1)).mapRange e (map_zero e)

/-- Mapping coefficients turns a multiple into a multiple. -/
theorem mapRange_smul' (r : R) (v : β →₀ R) :
    (r • v).mapRange e (map_zero e) = e r • v.mapRange e (map_zero e) :=
  Finsupp.ext fun y => by simp

/-- **Naturality.** -/
theorem coeffsMap_mapRange (φ : (α →₀ R) →ₗ[R] (β →₀ R)) (z : α →₀ R) :
    coeffsMap e φ (z.mapRange e (map_zero e)) = (φ z).mapRange e (map_zero e) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [Finsupp.mapRange_add (map_add e), map_add, map_add,
      Finsupp.mapRange_add (map_add e), hv, hw]
  | single x r =>
    rw [Finsupp.mapRange_single, coeffsMap, Finsupp.linearCombination_single,
      show Finsupp.single x r = r • Finsupp.single x 1 by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, mapRange_smul']

/-- Two maps agree that agree on the mapped chains. -/
theorem coeffsMap_ext {f g : (α →₀ S) →ₗ[S] (β →₀ S)}
    (h : ∀ z : α →₀ R, f (z.mapRange e (map_zero e)) = g (z.mapRange e (map_zero e))) : f = g :=
  Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by simpa using h (Finsupp.single x 1))

/-- Composites. -/
theorem coeffsMap_comp (φ : (α →₀ R) →ₗ[R] (β →₀ R)) (ψ : (β →₀ R) →ₗ[R] (γ →₀ R)) :
    coeffsMap e (ψ ∘ₗ φ) = coeffsMap e ψ ∘ₗ coeffsMap e φ :=
  coeffsMap_ext e fun z => by
    rw [LinearMap.comp_apply, coeffsMap_mapRange, coeffsMap_mapRange, coeffsMap_mapRange,
      LinearMap.comp_apply]

/-- Sums. -/
theorem coeffsMap_add (φ ψ : (α →₀ R) →ₗ[R] (β →₀ R)) :
    coeffsMap e (φ + ψ) = coeffsMap e φ + coeffsMap e ψ :=
  coeffsMap_ext e fun z => by
    rw [LinearMap.add_apply, coeffsMap_mapRange, coeffsMap_mapRange, coeffsMap_mapRange,
      LinearMap.add_apply, Finsupp.mapRange_add (map_add e)]

/-- Multiples of the identity. -/
theorem coeffsMap_smul_id (r : R) :
    coeffsMap e (r • LinearMap.id : (α →₀ R) →ₗ[R] (α →₀ R)) = e r • LinearMap.id :=
  coeffsMap_ext e fun z => by
    rw [coeffsMap_mapRange, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.id_apply, mapRange_smul']

/-- Zero. -/
theorem coeffsMap_zero : coeffsMap e (0 : (α →₀ R) →ₗ[R] (β →₀ R)) = 0 :=
  coeffsMap_ext e fun z => by simp [coeffsMap_mapRange]

end CoeffsMap

variable {n : ℕ}

/-- The chains with the variables of `Z` equal to one. -/
abbrev UnitChains (n : ℕ) (Z : Finset (Fin n)) : Type :=
  Equiv.Perm (Fin n) →₀ MvPolynomial {i : Fin n // i ∉ Z} (ZMod 2)

/-- The variables of `Z` set to one. -/
noncomputable def setOne (Z : Finset (Fin n)) :
    MvPolynomial (Fin n) (ZMod 2) →ₐ[ZMod 2] MvPolynomial {i : Fin n // i ∉ Z} (ZMod 2) :=
  aeval fun i => if h : i ∉ Z then MvPolynomial.X ⟨i, h⟩ else 1

/-- The differential with the variables of `Z` equal to one, over the field. -/
noncomputable def unitDiff (G : Diagram n) (Z : Finset (Fin n)) :
    UnitChains n Z →ₗ[ZMod 2] UnitChains n Z :=
  (coeffsMap (setOne Z).toRingHom (G.differential (ZMod 2) fun _ => 1)).restrictScalars (ZMod 2)

/-- The weight of a monomial. -/
noncomputable def unitWeight (G : Diagram n) (t : ℝ) {Z : Finset (Fin n)} (x : Equiv.Perm (Fin n))
    (a : {i : Fin n // i ∉ Z} →₀ ℕ) : ℝ :=
  t / 2 * (G.totalAlexander x : ℝ) - (G.maslov x : ℝ) / 2 + (1 - t / 2) * ∑ i, (a i : ℝ)

/-- The chains of weight at most `s`. -/
noncomputable def weightLevel (G : Diagram n) (t : ℝ) (Z : Finset (Fin n)) (s : ℝ) :
    Submodule (ZMod 2) (UnitChains n Z) where
  carrier := {v | ∀ x, ∀ a ∈ (v x).support, G.unitWeight t x a ≤ s}
  zero_mem' x a ha := by simp at ha
  add_mem' {v w} hv hw x a ha := by
    rw [Finsupp.add_apply] at ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    exacts [hv x a h, hw x a h]
  smul_mem' c v hv x a ha := by
    rw [Finsupp.smul_apply] at ha
    exact hv x a (support_smul ha)

/-- The levels increase. -/
theorem weightLevel_mono (G : Diagram n) (t : ℝ) (Z : Finset (Fin n)) {s s' : ℝ} (h : s ≤ s') :
    G.weightLevel t Z s ≤ G.weightLevel t Z s' :=
  fun _ hv x a ha => (hv x a ha).trans h

variable {Z : Finset (Fin n)}

/-- A monomial with variables set to one is a monomial of no more variables. -/
theorem exists_setOne_monomial (Z : Finset (Fin n)) (b : Fin n →₀ ℕ) :
    ∃ b' : {i : Fin n // i ∉ Z} →₀ ℕ, setOne Z (monomial b 1) = monomial b' 1 ∧
      ∀ i, b' i = b i.1 := by
  induction b using Finsupp.induction with
  | zero => exact ⟨0, by simp, fun i => by simp⟩
  | single_add i k b _ _ ih =>
    obtain ⟨b', hb, hb'⟩ := ih
    rw [show (monomial (Finsupp.single i k + b) (1 : ZMod 2)) =
      MvPolynomial.X i ^ k * monomial b 1 by rw [X_pow_eq_monomial, monomial_mul, mul_one], map_mul, map_pow,
      hb, setOne, aeval_X]
    by_cases h : i ∈ Z
    · refine ⟨b', by simp [h], fun l => ?_⟩
      rw [hb', Finsupp.add_apply, Finsupp.single_eq_of_ne (fun (e : l.1 = i) => l.2 (by rw [e]; exact h)), zero_add]
    · refine ⟨Finsupp.single ⟨i, h⟩ k + b', by
        rw [dif_pos h, X_pow_eq_monomial, monomial_mul, mul_one], fun l => ?_⟩
      rw [Finsupp.add_apply, Finsupp.add_apply, hb', Finsupp.single_apply, Finsupp.single_apply]
      simp [Subtype.ext_iff]

/-- **A map of a degree and a level on the levels.**  A linear map of the grid complex that
changes the Maslov grading by `p` and the total level by at most `q` raises the weight by at most
`(t / 2) q - p / 2`. -/
theorem coeffsMap_mem_weightLevel (G : Diagram n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2)
    {φ : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →ₗ[MvPolynomial (Fin n) (ZMod 2)]
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))} {p q : ℤ}
    (hM : ∀ d, ∀ z ∈ G.maslovPiece (ZMod 2) d, φ z ∈ G.maslovPiece (ZMod 2) (d + p))
    (hA : ∀ K, ∀ z ∈ G.totalLevel K, φ z ∈ G.totalLevel (K + q))
    {s : ℝ} {v : UnitChains n Z} (hv : v ∈ G.weightLevel t Z s) :
    coeffsMap (setOne Z).toRingHom φ v ∈ G.weightLevel t Z (s + (t / 2 * q - (p : ℝ) / 2)) := by
  classical
  intro y a ha
  rw [coeffsMap, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply] at ha
  obtain ⟨x, -, ha⟩ := Finset.mem_biUnion.1 (support_sum ha)
  rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply] at ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul _ _ ha)
  rw [← support_sum_monomial_coeff (φ (Finsupp.single x 1) y), map_sum] at hc
  obtain ⟨c₀, hc₀, hc⟩ := Finset.mem_biUnion.1 (support_sum hc)
  have hone : Finsupp.single x (1 : MvPolynomial (Fin n) (ZMod 2)) ∈
      G.maslovPiece (ZMod 2) (G.maslov x) ∧ Finsupp.single x (1 : MvPolynomial (Fin n) (ZMod 2)) ∈
      G.totalLevel (G.totalAlexander x) :=
    ⟨Submodule.subset_span ⟨x, 0, by simp, by simp⟩,
      Submodule.subset_span ⟨x, 0, by simp, by simp⟩⟩
  have h1 := G.mem_maslovPiece_iff.1 (hM _ _ hone.1) y c₀ hc₀
  have h2 := G.mem_totalLevel_iff.1 (hA _ _ hone.2) y c₀ hc₀
  rw [show monomial c₀ (coeff c₀ (φ (Finsupp.single x 1) y)) =
    C (coeff c₀ (φ (Finsupp.single x 1) y)) * monomial c₀ 1 by rw [C_mul_monomial, mul_one],
    map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← algebraMap_eq, AlgHom.commutes] at hc
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_setOne_monomial Z c₀
  rw [hc₁, algebraMap_eq, C_mul_monomial, mul_one] at hc
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hc)
  have h3 : ∑ i, ((c i : ℕ) : ℝ) ≤ ∑ i, (c₀ i : ℝ) := by
    refine le_of_eq_of_le ?_ (Finset.sum_le_univ_sum_of_nonneg (s := univ.filter (· ∉ Z))
      fun i => Nat.cast_nonneg _)
    rw [Finset.sum_subtype (p := fun i => i ∉ Z) (univ.filter (· ∉ Z)) (by simp)
      fun i => (c₀ i : ℝ)]
    exact Finset.sum_congr rfl fun i _ => by rw [hc₁']
  have h4 := hv x b hb
  have h1' : (G.maslov y : ℝ) - 2 * ∑ i, (c₀ i : ℝ) = G.maslov x + p := by exact_mod_cast h1
  have h2' : (G.totalAlexander y : ℝ) - ∑ i, (c₀ i : ℝ) ≤ G.totalAlexander x + q := by
    exact_mod_cast h2
  simp only [unitWeight, Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib] at h4 ⊢
  have h5 := mul_le_mul_of_nonneg_left h2' (show 0 ≤ t / 2 by linarith [ht.1])
  have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 - t / 2 by linarith [ht.2])
  linarith

/-- The inclusion of the remaining variables. -/
noncomputable def addVar (Z : Finset (Fin n)) (j : Fin n) :
    MvPolynomial {i : Fin n // i ∉ insert j Z} (ZMod 2) →ₐ[ZMod 2]
      MvPolynomial {i : Fin n // i ∉ Z} (ZMod 2) :=
  rename fun i => ⟨i.1, fun h => i.2 (Finset.mem_insert_of_mem h)⟩

/-- One variable more set to one. -/
noncomputable def dropVarOne (Z : Finset (Fin n)) (j : Fin n) :
    MvPolynomial {i : Fin n // i ∉ Z} (ZMod 2) →ₐ[ZMod 2]
      MvPolynomial {i : Fin n // i ∉ insert j Z} (ZMod 2) :=
  aeval fun i => if h : i.1 ∉ insert j Z then MvPolynomial.X ⟨i.1, h⟩ else 1

/-- Setting one more variable to one after the others. -/
theorem dropVarOne_comp_setOne (j : Fin n) :
    (dropVarOne Z j).comp (setOne Z) = setOne (insert j Z) := by
  refine algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, setOne, setOne, aeval_X, aeval_X]
  by_cases hi : i ∈ Z
  · simp [hi]
  · rw [dif_pos hi, dropVarOne, aeval_X]

/-- The inclusion is a section. -/
theorem dropVarOne_addVar (j : Fin n) (q : MvPolynomial {i : Fin n // i ∉ insert j Z} (ZMod 2)) :
    dropVarOne Z j (addVar Z j q) = q := by
  refine AlgHom.congr_fun (φ₁ := (dropVarOne Z j).comp (addVar Z j)) (φ₂ := AlgHom.id _ _)
    (algHom_ext fun i => ?_) q
  rw [AlgHom.comp_apply, addVar, rename_X, dropVarOne, aeval_X, dif_pos i.2, AlgHom.id_apply]

/-- The kernel of setting `U_j` to one is the multiples of `U_j + 1`. -/
theorem dvd_sub_addVar_dropVarOne {j : Fin n} (hj : j ∉ Z)
    (q : MvPolynomial {i : Fin n // i ∉ Z} (ZMod 2)) :
    MvPolynomial.X ⟨j, hj⟩ + 1 ∣ q - addVar Z j (dropVarOne Z j q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [← algebraMap_eq, AlgHom.commutes, AlgHom.commutes, sub_self]
    exact dvd_zero _
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, dropVarOne, aeval_X, ← dropVarOne]
    by_cases hi : i.1 ∈ insert j Z
    · obtain rfl : i = ⟨j, hj⟩ := Subtype.ext ((Finset.mem_insert.1 hi).resolve_right i.2)
      rw [dif_neg (not_not.2 hi), map_one, mul_one]
      rw [show p * MvPolynomial.X ⟨j, hj⟩ - addVar Z j (dropVarOne Z j p) =
        (p - addVar Z j (dropVarOne Z j p)) * MvPolynomial.X ⟨j, hj⟩ +
          addVar Z j (dropVarOne Z j p) * (MvPolynomial.X ⟨j, hj⟩ + 1) by
          linear_combination (-1 : MvPolynomial {i : Fin n // i ∉ Z} (ZMod 2)) *
            CharTwo.add_self_eq_zero (addVar Z j (dropVarOne Z j p))]
      exact dvd_add (hp.mul_right _) (dvd_mul_left _ _)
    · rw [dif_pos hi, addVar, rename_X, ← addVar, ← sub_mul]
      exact hp.mul_right _

/-- A change of the coefficients that keeps no more variables keeps the levels. -/
theorem mapRange_mem_weightLevel {Z Z' : Finset (Fin n)} (G : Diagram n) {t : ℝ}
    (e : MvPolynomial {i : Fin n // i ∉ Z} (ZMod 2) →ₐ[ZMod 2]
      MvPolynomial {i : Fin n // i ∉ Z'} (ZMod 2))
    (he : ∀ a, ∀ c ∈ (e (monomial a 1)).support,
      (1 - t / 2) * ∑ i, (c i : ℝ) ≤ (1 - t / 2) * ∑ i, (a i : ℝ))
    {s : ℝ} {v : UnitChains n Z} (hv : v ∈ G.weightLevel t Z s) :
    v.mapRange e (map_zero e) ∈ G.weightLevel t Z' s := by
  classical
  intro x c hc
  rw [Finsupp.mapRange_apply, ← support_sum_monomial_coeff (v x), map_sum] at hc
  obtain ⟨a, ha, hc⟩ := Finset.mem_biUnion.1 (support_sum hc)
  rw [show monomial a (coeff a (v x)) = (coeff a (v x)) • monomial a 1 by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul] at hc
  have h1 := he a c (support_smul hc)
  have h2 := hv x a ha
  simp only [unitWeight] at h2 ⊢
  linarith

/-- Renaming or dropping variables keeps no more variables. -/
theorem sum_le_of_mem_support_dropVarOne {t : ℝ} (ht : t ≤ 2) (j : Fin n)
    (a : {i : Fin n // i ∉ Z} →₀ ℕ) :
    ∀ c ∈ (dropVarOne Z j (monomial a 1)).support,
      (1 - t / 2) * ∑ i, (c i : ℝ) ≤ (1 - t / 2) * ∑ i, (a i : ℝ) := fun c hc => by
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have h : ∀ a : {i : Fin n // i ∉ Z} →₀ ℕ, ∀ c ∈ (dropVarOne Z j (monomial a 1)).support,
      (∑ i, c i) ≤ ∑ i, a i := by
    intro a
    induction a using Finsupp.induction with
    | zero =>
      intro c hc
      simp [support_one] at hc
      simp [hc]
    | single_add i k b _ _ ih =>
      intro c hc
      rw [show (monomial (Finsupp.single i k + b) (1 : ZMod 2)) =
        MvPolynomial.X i ^ k * monomial b 1 by rw [X_pow_eq_monomial, monomial_mul, mul_one], map_mul,
        map_pow, dropVarOne, aeval_X, ← dropVarOne] at hc
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hc)
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
      refine add_le_add ?_ (ih c₂ hc₂)
      split_ifs at hc₁ with hi
      · rw [one_pow, support_one, Finset.mem_singleton] at hc₁
        simp [hc₁]
      · rw [X_pow_eq_monomial] at hc₁
        rw [Finset.mem_singleton.1 (support_monomial_subset hc₁)]
        simp [Finsupp.single_apply]
  exact_mod_cast h a c hc

/-- **One variable more.**  For a column `j` outside `Z` of the component of a column `a` in `Z`,
the complex with `U_j = 1` as well is the cokernel of `U_j + 1`, with the shift `(1 - t) / 2`. -/
theorem exists_isLevelCokernel (G : Diagram n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) {a j : Fin n}
    (ha : a ∈ Z) (hj : j ∉ Z) (hc : G.comp a = G.comp j)
    (hdd : G.differential (ZMod 2) (fun _ => 1) ∘ₗ G.differential (ZMod 2) (fun _ => 1) = 0) :
    ∃ f H p σ, Homology.IsLevelCokernel (G.unitDiff Z) (G.unitDiff (insert j Z))
      (G.weightLevel t Z) (G.weightLevel t (insert j Z)) f H p σ ((1 - t) / 2) := by
  classical
  obtain ⟨H, hH, hHA, hHM, -⟩ := G.exists_totalHomotopy hc
  set e := (setOne Z).toRingHom
  set u : MvPolynomial {i : Fin n // i ∉ Z} (ZMod 2) := MvPolynomial.X ⟨j, hj⟩ + 1
  set d := G.differential (ZMod 2) (fun _ => 1)
  have hu : e ((MvPolynomial.X a : MvPolynomial (Fin n) (ZMod 2)) + MvPolynomial.X j) = u := by
    simp [e, u, setOne, ha, hj, add_comm]
  have hu0 : u ≠ 0 := fun h => by
    have := congrArg (coeff (0 : {i : Fin n // i ∉ Z} →₀ ℕ)) h
    simp [u, coeff_X] at this
  have hweight : ∀ (x : Equiv.Perm (Fin n)) (b : {i : Fin n // i ∉ Z} →₀ ℕ),
      G.unitWeight t x (b + Finsupp.single ⟨j, hj⟩ 1) = G.unitWeight t x b + (1 - t / 2) := fun x b => by
    simp only [unitWeight, Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib,
      Finsupp.single_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    ring
  have hdlev : ∀ (s : ℝ), ∀ v ∈ G.weightLevel t Z s,
      G.unitDiff Z v ∈ G.weightLevel t Z (s + 1 / 2) := fun s v hv => by
    convert G.coeffsMap_mem_weightLevel ht (φ := d) (p := -1) (q := 0)
      (fun D z hz => G.differential_mem_maslovPiece (ZMod 2) _ hz)
      (fun K z hz => by rw [add_zero]; exact differential_mem_totalLevel hz) hv using 2
    all_goals first | rfl | (push_cast; ring)
  refine ⟨(u • (LinearMap.id : UnitChains n Z →ₗ[MvPolynomial {i : Fin n // i ∉ Z} (ZMod 2)]
      UnitChains n Z)).restrictScalars (ZMod 2),
    (coeffsMap e H).restrictScalars (ZMod 2),
    Finsupp.mapRange.linearMap (dropVarOne Z j).toLinearMap,
    Finsupp.mapRange.linearMap (addVar Z j).toLinearMap,
    ⟨fun v => ?_, fun v w h => ?_, fun v => ?_, fun v => ?_, fun v => ?_, fun v hv => ?_,
      fun v => ?_, fun hs => G.weightLevel_mono t Z hs, fun s v hv => ?_, fun s v hv => ?_,
      fun s v hv w hw => ?_, fun s v hv => ?_⟩⟩
  · show coeffsMap e d (coeffsMap e d v) = 0
    rw [← LinearMap.comp_apply, ← coeffsMap_comp, hdd, coeffsMap_zero, LinearMap.zero_apply]
  · exact Finsupp.ext fun x => mul_left_cancel₀ hu0 (DFunLike.congr_fun h x)
  · show coeffsMap e d (coeffsMap e H v) + coeffsMap e H (coeffsMap e d v) = u • v
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.add_apply, ← coeffsMap_comp,
      ← coeffsMap_comp, ← coeffsMap_add,
      show d ∘ₗ H + H ∘ₗ d = ((MvPolynomial.X a : MvPolynomial (Fin n) (ZMod 2)) + MvPolynomial.X j) • LinearMap.id from
        LinearMap.ext hH, coeffsMap_smul_id, hu]
    rfl
  · show Finsupp.mapRange (dropVarOne Z j) (map_zero _) (coeffsMap e d v) =
      coeffsMap (setOne (insert j Z)).toRingHom d (Finsupp.mapRange (dropVarOne Z j) (map_zero _) v)
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, Finsupp.mapRange_add (map_add _), hv, hw]
    | single x r =>
      rw [Finsupp.mapRange_single, coeffsMap, coeffsMap, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single]
      exact Finsupp.ext fun y => by simp [e, ← dropVarOne_comp_setOne]
  · refine Finsupp.ext fun x => ?_
    simp [u, dropVarOne, CharTwo.add_self_eq_zero]
  · refine ⟨Finsupp.onFinset v.support
      (fun x => (dvd_sub_addVar_dropVarOne hj (v x)).choose) fun x hx => ?_, Finsupp.ext fun x => ?_⟩
    · by_contra h
      refine hx ((mul_eq_zero.1 ?_).resolve_left hu0)
      rw [← (dvd_sub_addVar_dropVarOne hj (v x)).choose_spec, Finsupp.notMem_support_iff.1 h]
      simp
    · have h0 : dropVarOne Z j (v x) = 0 := DFunLike.congr_fun hv x
      show u * (dvd_sub_addVar_dropVarOne hj (v x)).choose = v x
      rw [← (dvd_sub_addVar_dropVarOne hj (v x)).choose_spec, h0, map_zero, sub_zero]
  · exact Finsupp.ext fun x => dropVarOne_addVar j (v x)
  · exact G.mapRange_mem_weightLevel _ (sum_le_of_mem_support_dropVarOne ht.2 j) hv
  · refine G.mapRange_mem_weightLevel _ (fun b c hc => le_of_eq ?_) hv
    rw [addVar, rename_monomial] at hc
    rw [Finset.mem_singleton.1 (support_monomial_subset hc)]
    congr 1
    have h := Finsupp.sum_mapDomain_index (f := fun i : {i : Fin n // i ∉ insert j Z} =>
      (⟨i.1, fun h => i.2 (Finset.mem_insert_of_mem h)⟩ : {i : Fin n // i ∉ Z})) (s := b)
      (h := fun _ k => (k : ℝ)) (fun _ => Nat.cast_zero) fun _ => Nat.cast_add
    simpa [Finsupp.sum_fintype] using h
  · intro x b hb
    by_contra hlt
    -- among the monomials above the level take one with the most `U_j`
    obtain ⟨b₀, hb₀, hmax⟩ := Finset.exists_max_image
      ((w x).support.filter fun b => ¬ G.unitWeight t x b ≤ s - (1 - t) / 2) (fun b => b ⟨j, hj⟩)
      ⟨b, Finset.mem_filter.2 ⟨hb, hlt⟩⟩
    obtain ⟨hb₀, hlt₀⟩ := Finset.mem_filter.1 hb₀
    have hco : coeff (b₀ + Finsupp.single ⟨j, hj⟩ 1) (u * w x) =
        coeff b₀ (w x) + coeff (b₀ + Finsupp.single ⟨j, hj⟩ 1) (w x) := by
      rw [add_mul, one_mul, coeff_add, mul_comm (MvPolynomial.X _), coeff_mul_X]
    have hzero : coeff (b₀ + Finsupp.single ⟨j, hj⟩ 1) (w x) = 0 := by
      by_contra h
      have h1 := hmax _ (Finset.mem_filter.2 ⟨mem_support_iff.2 h, fun h2 => hlt₀ (by
        rw [hweight] at h2; linarith [ht.2])⟩)
      simp at h1
    rw [hzero, add_zero] at hco
    have h1 := hdlev s v hv x (b₀ + Finsupp.single ⟨j, hj⟩ 1) (by
      rw [hw, mem_support_iff]
      exact hco.trans_ne (mem_support_iff.1 hb₀))
    rw [hweight] at h1
    exact hlt₀ (by linarith)
  · convert G.coeffsMap_mem_weightLevel ht (φ := H) (p := -1) (q := -1)
      (fun D z hz => by rw [← sub_eq_add_neg]; exact hHM D z hz)
      (fun K z hz => by rw [← sub_eq_add_neg]; exact hHA K z hz) hv using 2
    all_goals first | rfl | (push_cast; ring)

end Grid.Diagram
