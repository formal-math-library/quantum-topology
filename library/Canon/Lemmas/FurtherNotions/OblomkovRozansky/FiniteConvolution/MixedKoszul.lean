/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.EquivariantSplitting.TorusForm
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.RootElement
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.Unipotent

/-!
# The Koszul factorization of the mixed equations

The odd form with values in the exterior algebra of the generators defines a factorization of the
potential, a stabilisation of the Koszul complex of the entries of `g₂⁻¹ X g₁` and `g₁⁻¹ g₂` below
the diagonal. Where `X` vanishes its differentials raise a level of the generators, and so do the
unipotent radicals, so the form of the factorization on which only the torus acts is unipotent.

## Main definitions

* `FurtherNotions.OblomkovRozansky.mixedKoszul`: the factorization.

## Main results

* `FurtherNotions.OblomkovRozansky.isKoszulStabilisation_mixedKoszul`.
* `FurtherNotions.OblomkovRozansky.isUnipotent_torusForm`.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory FurtherTheory.EquivariantSplitting FurtherTheory.ExteriorMonomial
open ExteriorAlgebra (ι)

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

/-- The level of a generator: the distance from the diagonal, shifted up in the first copy and down
in the second one. -/
def rootLevel (a : Root n 2) : ℤ :=
  if a.copy = 0 then n + ((a.col : ℕ) - (a.row : ℕ) : ℤ) else ((a.col : ℕ) - (a.row : ℕ) : ℤ) - n

theorem le_rootLevel_zero (a : Root n 2) (h : a.copy = 0) : (n : ℤ) + 1 ≤ rootLevel a := by
  have := Fin.lt_def.1 a.row_lt_col
  rw [rootLevel, if_pos h]
  omega

theorem le_rootLevel_one (a : Root n 2) (h : a.copy = 1) : 1 - (n : ℤ) ≤ rootLevel a := by
  have := Fin.lt_def.1 a.row_lt_col
  rw [rootLevel, if_neg (by simp [h])]
  omega

theorem rootLevel_one_le (a : Root n 2) (h : a.copy = 1) : rootLevel a ≤ -1 := by
  have := a.col.2
  rw [rootLevel, if_neg (by simp [h])]
  omega

/-- The group moves the entries away from the diagonal. -/
theorem le_of_rootAction_ne_zero {h : EquivGroup (GL (Fin n) ℂ) n 2} {a c : Root n 2}
    (hc : rootAction n h (rootBasis n a) c ≠ 0) :
    c.copy = a.copy ∧ c.row ≤ a.row ∧ a.col ≤ c.col := by
  rw [rootAction_basis] at hc
  by_cases h₁ : c.copy = a.copy
  · rw [if_pos h₁] at hc
    have h₂ := right_ne_zero_of_mul hc
    exact ⟨h₁, not_lt.1 fun h => left_ne_zero_of_mul h₂ (borelMat_of_lt _ h),
      not_lt.1 fun h => right_ne_zero_of_mul h₂ (borelMat_of_lt _ h)⟩
  · exact absurd (if_neg h₁) hc

/-- The group keeps the levels. -/
theorem rootAction_mem (h : EquivGroup (GL (Fin n) ℂ) n 2) (a : Root n 2) :
    rootAction n h (rootBasis n a) ∈ vectorLevel (rootBasis n) rootLevel (rootLevel a) := by
  refine mem_vectorLevel fun c hc => ?_
  rw [Pi.basisFun_repr] at hc
  obtain ⟨h₁, h₂, h₃⟩ := le_of_rootAction_ne_zero hc
  have h₂ := Fin.le_def.1 h₂
  have h₃ := Fin.le_def.1 h₃
  rw [rootLevel, rootLevel, h₁]
  split_ifs <;> omega

/-- The unipotent radicals act trivially up to higher levels. -/
theorem rootAction_sub_mem (d : Root n 2) (t : ℂ) (a : Root n 2) :
    rootAction n (rootSubgroup d t) (rootBasis n a) - rootBasis n a ∈
      vectorLevel (rootBasis n) rootLevel (1 + rootLevel a) := by
  refine mem_vectorLevel fun c hc => ?_
  rw [Pi.basisFun_repr, Pi.sub_apply] at hc
  have hd (k : Fin 2) (i : Fin n) :
      borelMat n ((rootSubgroup (G := GL (Fin n) ℂ) d t).2.1 k) i i = 1 :=
    unipotents_diag ⟨_, MonoidHom.mem_ker.2 (torusPart_rootSubgroup d t)⟩ k i
  have hd' (k : Fin 2) (i : Fin n) :
      borelMat n ((rootSubgroup (G := GL (Fin n) ℂ) d t).2.1 k)⁻¹ i i = 1 := by
    have := borelMat_diag_mul_inv ((rootSubgroup (G := GL (Fin n) ℂ) d t).2.1 k) i
    rwa [hd, one_mul] at this
  by_cases hca : c = a
  · subst hca
    refine absurd ?_ hc
    rw [rootAction_basis, if_pos rfl, hd, hd', Pi.basisFun_apply, Pi.single_eq_same]
    simp [rootSubgroup]
  · rw [Pi.basisFun_apply, Pi.single_eq_of_ne hca, sub_zero, ← Pi.basisFun_apply] at hc
    obtain ⟨h₁, h₂, h₃⟩ := le_of_rootAction_ne_zero hc
    have h₄ : c.row < a.row ∨ a.col < c.col := by
      by_contra! h
      exact hca (Root.ext h₁ (le_antisymm h₂ h.1) (le_antisymm h.2 h₃))
    have h₂ := Fin.le_def.1 h₂
    have h₃ := Fin.le_def.1 h₃
    rw [Fin.lt_def, Fin.lt_def] at h₄
    rw [rootLevel, rootLevel, h₁]
    split_ifs <;> omega

variable (n) in
/-- The filtration by levels. -/
def levelFiltration (k : ℕ) : Submodule ℂ (ExteriorAlgebra ℂ (Root n 2 → ℂ)) :=
  exteriorLevel (rootBasis n) rootLevel (k - levelBound (rootLevel (n := n)))

variable (n) in
/-- The number of levels. -/
def levelCount : ℕ :=
  2 * levelBound (rootLevel (n := n)) + 1

theorem levelFiltration_zero : levelFiltration n 0 = ⊤ :=
  exteriorLevel_eq_top (by simp)

theorem levelFiltration_last : levelFiltration n (levelCount n) = ⊥ :=
  exteriorLevel_eq_bot (by rw [levelCount]; omega)

theorem levelFiltration_anti : Antitone (levelFiltration n) := fun _ _ h =>
  exteriorLevel_anti (by omega)

theorem exteriorAction_mem_levelFiltration (k : ℕ) (g : EquivGroup (GL (Fin n) ℂ) n 2) :
    ∀ w ∈ levelFiltration n k, exteriorAction (rootAction n) g w ∈ levelFiltration n k :=
  fun _ => map_mem_exteriorLevel (rootAction_mem g)

theorem rootElement_mul_mem_levelFiltration {T : Finset (Root n 2)} (hT : T ≠ ∅)
    (z : (configurationSpace n 2).Point) (k : ℕ) :
    ∀ w ∈ levelFiltration n k, rootElement n T z * w ∈ levelFiltration n (k + 1) := fun w hw =>
  exteriorLevel_anti (by push_cast; omega)
    (rootElement_mul_mem le_rootLevel_zero le_rootLevel_one hT z hw)

variable (n) in
/-- The factorization of the odd form. -/
def mixedKoszul : MixedFactorization (configurationSpace n 2) (potential n) :=
  elementFactorization (isLinearFamily_rootForm n) (rootElement_mem n) (totalSign_rootElement n)
    rootElement_smul (koszulOp_rootElement n) ⟨levelCount n, levelFiltration n,
      levelFiltration_zero, levelFiltration_last, levelFiltration_anti,
      exteriorAction_mem_levelFiltration, fun _ _ => involute_mem_exteriorLevel,
      fun _ => rootElement_mul_mem_levelFiltration⟩

theorem mixedKoszul_diff_of_ne {T : Finset (Root n 2)} (hT : T ≠ ∅)
    (z : (configurationSpace n 2).Point) (w : ExteriorAlgebra ℂ (Root n 2 → ℂ)) :
    (mixedKoszul n).diff T z w = rootElement n T z * w :=
  elementField_of_ne hT z w

theorem mixedKoszul_diff_empty (z : (configurationSpace n 2).Point)
    (w : ExteriorAlgebra ℂ (Root n 2 → ℂ)) : (mixedKoszul n).diff ∅ z w =
      CliffordAlgebra.contractLeft (rootForm z) w + rootElement n ∅ z * w :=
  elementField_empty z w

/-- The corrections and the unipotent radicals raise the levels. -/
theorem isUnipotentFiltration_mixedKoszul (n : ℕ) :
    IsUnipotentFiltration (mixedKoszul n) (levelCount n) (levelFiltration n) where
  zero := levelFiltration_zero
  last := levelFiltration_last
  antitone := levelFiltration_anti
  rep := exteriorAction_mem_levelFiltration
  sign _ _ := involute_mem_exteriorLevel
  diff T hT z k w hw := (congrArg (· ∈ levelFiltration n (k + 1))
    (mixedKoszul_diff_of_ne hT z w)).mpr (rootElement_mul_mem_levelFiltration hT z k w hw)
  unipotent a t k w hw := exteriorLevel_anti (by push_cast; omega)
    (map_sub_mem_exteriorLevel (rootAction_sub_mem a t) hw)

/-- The pairing of a generator is its equation. -/
theorem rootForm_basis (z : (configurationSpace n 2).Point) (a : Root n 2) :
    rootForm z (rootBasis n a) = mixedRow a z := by
  rw [rootForm, LinearMap.comp_apply, upper_basis, mixedRow, pairForm_apply]
  split_ifs <;> simp [trace_single_mul]

/-- The tori multiply the generators by the weights of their equations. -/
theorem rootAction_strongIncl (s : StrongGroup (GL (Fin n) ℂ) n 2) (a : Root n 2) :
    rootAction n (strongIncl _ n 2 s) (rootBasis n a) =
      (mixedRowWeight a s : ℂ) • rootBasis n a := by
  funext c
  rw [rootAction_basis, show (strongIncl (GL (Fin n) ℂ) n 2 s).2 =
    (fun k => borelDiag (s.2.1 k), s.2.2) from rfl, ← map_inv, borelMat_borelDiag,
    borelMat_borelDiag, Pi.smul_apply, Pi.basisFun_apply]
  by_cases hca : c = a
  · subst hca
    rw [if_pos rfl, Pi.single_eq_same, diagonal_apply_eq, diagonal_apply_eq, mixedRowWeight]
    rcases Fin.exists_fin_two.1 ⟨c.copy, rfl⟩ with h | h <;> simp [h, mul_assoc]
  · rw [Pi.single_eq_of_ne hca, smul_zero]
    split_ifs with h₁
    all_goals try rfl
    all_goals
      refine mul_eq_zero_of_right _ ?_
      by_cases hr : c.row = a.row
      · rw [diagonal_apply_ne _ fun h => hca (Root.ext h₁ hr h.symm), mul_zero]
      · rw [diagonal_apply_ne _ hr, zero_mul]

/-- The products with the odd form raise the exterior degree. -/
theorem card_lt_of_repr_ne_zero {T : Finset (Root n 2)} {z : (configurationSpace n 2).Point}
    {A A' : Finset (Root n 2)} (h : (rootBasis n).ExteriorAlgebra.repr
      (rootElement n T z * (rootBasis n).ExteriorAlgebra A) A' ≠ 0) : A.card < A'.card := by
  have hA : (rootBasis n).ExteriorAlgebra A ∈
      exteriorLevel (rootBasis n) (fun _ => (1 : ℤ)) A.card :=
    basis_mem_exteriorLevel (by simp)
  have key : rootElement n T z * (rootBasis n).ExteriorAlgebra A ∈
      exteriorLevel (rootBasis n) (fun _ => (1 : ℤ)) (1 + A.card) := by
    by_cases hT : T = ∅
    · subst hT
      obtain ⟨v, e, -⟩ := exists_rootElement_empty z
      rw [e]
      exact ι_mul_mem_exteriorLevel (mem_vectorLevel fun _ _ => le_rfl) hA
    · exact exteriorLevel_anti (by omega)
        (rootElement_mul_mem (j₀ := 1) (j₁ := 1) (fun _ _ => le_rfl) (fun _ _ => le_rfl) hT z hA)
  have := le_sum_of_mem_exteriorLevel key h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  omega

/-- The factorization is a stabilisation of the Koszul complex of the mixed equations. -/
theorem isKoszulStabilisation_mixedKoszul (n : ℕ) :
    IsKoszulStabilisation mixedRow mixedRowWeight (fun _ => 1) 0 (mixedKoszul n) := by
  refine ⟨(rootBasis n).ExteriorAlgebra, fun s A => ?_, fun A => ?_, fun z A A' h => ?_,
    fun T hT z A A' h => ?_⟩
  · refine (map_basis (rootBasis n) (rootAction_strongIncl s) A).trans ?_
    rw [one_mul, Units.coe_prod]
    rfl
  · rw [zero_add]
    exact involute_basis (rootBasis n) A
  · have h₁ : (rootBasis n).ExteriorAlgebra.repr
        (rootElement n ∅ z * (rootBasis n).ExteriorAlgebra A) A' = 0 :=
      by_contra fun h' => lt_asymm h (card_lt_of_repr_ne_zero h')
    have h₂ := koszul_basis (rootBasis n) 0 (fun k => mixedRow k z) A
    rw [Finset.sum_congr rfl fun k _ => congrArg (· • (rootBasis n).coord k)
      (rootForm_basis z k).symm, (rootBasis n).sum_dual_apply_smul_coord (rootForm z)] at h₂
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero, zero_mul, zero_add] at h₂
    have h₃ := repr_koszul (rootBasis n).ExteriorAlgebra mixedRow 0 z A A'
    have h₄ : (rootBasis n).ExteriorAlgebra.repr
        (CliffordAlgebra.contractLeft (rootForm z) ((rootBasis n).ExteriorAlgebra A) +
          rootElement n ∅ z * (rootBasis n).ExteriorAlgebra A) A' =
            koszulCoeff mixedRow z A A' := by
      rw [map_add, Finsupp.add_apply, h₁, add_zero, h₂]
      exact h₃.trans (by simp [koszulCoeff])
    exact (congrArg (fun w => (rootBasis n).ExteriorAlgebra.repr w A')
      (mixedKoszul_diff_empty z _)).trans h₄
  · have h₁ : (rootBasis n).ExteriorAlgebra.repr
        (rootElement n T z * (rootBasis n).ExteriorAlgebra A) A' = 0 := by
      refine by_contra fun h' => ?_
      have := card_lt_of_repr_ne_zero h'
      rcases h with h | rfl
      · exact lt_asymm h this
      · simp at this
    exact (congrArg (fun w => (rootBasis n).ExteriorAlgebra.repr w A')
      (mixedKoszul_diff_of_ne hT z _)).trans h₁

/-- The infinitesimal action raises a unipotent filtration. -/
theorem actionField_mem {X : MixedFactorization (configurationSpace n 2) (potential n)}
    {N : ℕ} {Φ : ℕ → Submodule ℂ X.carrier} (h : IsUnipotentFiltration X N Φ)
    (T : Finset (Root n 2)) (z : (configurationSpace n 2).Point) {k : ℕ} {w : X.carrier}
    (hw : w ∈ Φ k) : actionField (configurationSpace n 2) X.rational T z w ∈ Φ (k + 1) := by
  rw [actionField_apply]
  refine Submodule.sum_mem _ fun a _ => ?_
  split_ifs
  · exact h.curveDeriv_mem a hw
  · exact Submodule.zero_mem _

/-- Where `X` vanishes the differential and its corrections raise the levels. -/
theorem mixedKoszul_diff_mem {z : (configurationSpace n 2).Point} (hz : z.X = 0)
    (T : Finset (Root n 2)) {k : ℕ} {w : ExteriorAlgebra ℂ (Root n 2 → ℂ)}
    (hw : w ∈ levelFiltration n k) : (mixedKoszul n).diff T z w ∈ levelFiltration n (k + 1) := by
  by_cases hT : T = ∅
  · subst hT
    refine (congrArg (· ∈ levelFiltration n (k + 1)) (mixedKoszul_diff_empty z w)).mpr
      (add_mem (exteriorLevel_anti (by push_cast; omega)
        (contractLeft_mem_exteriorLevel (j := 1) (fun a ha => ?_) hw)) ?_)
    · rw [rootForm_basis, mixedRow] at ha
      refine rootLevel_one_le a (Fin.eq_one_of_ne_zero _ fun h => ha ?_)
      rw [if_pos h]
      simp [mixedX, hz]
    · obtain ⟨v, e, hv⟩ := exists_rootElement_empty z
      rw [e]
      refine exteriorLevel_anti (by push_cast; omega) (ι_mul_mem_exteriorLevel
        (mem_vectorLevel fun a ha => le_rootLevel_zero a (hv hz a (by simpa using ha))) hw)
  · exact (isUnipotentFiltration_mixedKoszul n).diff T hT z k w hw

/-- The levels of the monomials. -/
def monomialLevel (A : Finset (Root n 2)) : ℕ :=
  (∑ a ∈ A, rootLevel a + levelBound (rootLevel (n := n))).toNat

theorem coe_monomialLevel (A : Finset (Root n 2)) :
    (monomialLevel A : ℤ) = ∑ a ∈ A, rootLevel a + levelBound (rootLevel (n := n)) :=
  Int.toNat_of_nonneg (by have := (abs_le.1 (abs_sum_le_levelBound rootLevel A)).1; omega)

/-- The form of the factorization on which only the torus acts is unipotent. -/
theorem isUnipotent_torusForm (n : ℕ) :
    IsUnipotent (torusForm (isUnipotentFiltration_mixedKoszul n)) := by
  have hrep (h : EquivGroup (GL (Fin n) ℂ) n 2) (A : Finset (Root n 2)) :
      exteriorAction (rootAction n) (torusProj h) ((rootBasis n).ExteriorAlgebra A) =
        (∏ a ∈ A, (mixedRowWeight a (torusPart h) : ℂ)) • (rootBasis n).ExteriorAlgebra A :=
    map_basis (rootBasis n) (rootAction_strongIncl (torusPart h)) A
  refine ⟨fun g => (rootBasis n).ExteriorAlgebra.ext fun A => (hrep _ A).trans ?_,
    comp_torusProj_rootSubgroup, Finset (Root n 2), inferInstance, (rootBasis n).ExteriorAlgebra,
    monomialLevel, fun h A => ⟨_, hrep h A⟩, fun A => ⟨_, involute_basis (rootBasis n) A⟩,
    fun T z hz A A' h => ?_⟩
  · rw [Finset.prod_eq_one fun a _ => by simp [mixedRowWeight, torusPart], one_smul]
    rfl
  · have hA : (rootBasis n).ExteriorAlgebra A ∈ levelFiltration n (monomialLevel A) :=
      basis_mem_exteriorLevel (by rw [coe_monomialLevel]; omega)
    have hd : (torusForm (isUnipotentFiltration_mixedKoszul n)).diff T z
        ((rootBasis n).ExteriorAlgebra A) ∈ levelFiltration n (monomialLevel A + 1) :=
      add_mem (mixedKoszul_diff_mem hz T hA)
        (actionField_mem (isUnipotentFiltration_mixedKoszul n) T z hA)
    have := le_sum_of_mem_exteriorLevel hd h
    have := coe_monomialLevel A
    have := coe_monomialLevel A'
    omega

end FurtherNotions.OblomkovRozansky
