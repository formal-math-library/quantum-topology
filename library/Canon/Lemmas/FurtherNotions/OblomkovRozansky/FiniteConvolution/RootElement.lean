/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.ExteriorLevel
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.PairElement

/-!
# The generators of the mixed equations

The entries above the diagonal of a pair of matrices are dual to the equations of the unit in the
mixed frame. On their exterior algebra there is an odd form whose Koszul differential is the
potential.

## Main definitions

* `FurtherNotions.OblomkovRozansky.rootAction`, `FurtherNotions.OblomkovRozansky.rootForm`: the action on
  these entries and the pairing.
* `FurtherNotions.OblomkovRozansky.rootElement`: the form.

## Main results

* `FurtherNotions.OblomkovRozansky.koszulOp_rootElement`: its Koszul differential is the potential.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory FurtherTheory.EquivariantSplitting
open ExteriorAlgebra (ι)

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

variable (n) in
/-- The pairs of strictly upper triangular matrices. -/
abbrev strictPairs : Submodule ℂ (MatrixPair n) :=
  (strictUpper n).prod (strictUpper n)

variable (n) in
/-- The pair of strictly upper triangular matrices with given entries. -/
def upper : (Root n 2 → ℂ) →ₗ[ℂ] MatrixPair n where
  toFun v := (of fun i j => if h : i < j then v ⟨0, i, j, h⟩ else 0,
    of fun i j => if h : i < j then v ⟨1, i, j, h⟩ else 0)
  map_add' v w := by
    refine Prod.ext ?_ ?_ <;> ext i j <;> by_cases h : i < j <;> simp [h]
  map_smul' c v := by
    refine Prod.ext ?_ ?_ <;> ext i j <;> by_cases h : i < j <;> simp [h]

variable (n) in
/-- The entries above the diagonal of a pair of matrices. -/
def entries : MatrixPair n →ₗ[ℂ] (Root n 2 → ℂ) where
  toFun v a := (if a.copy = 0 then v.1 else v.2) a.row a.col
  map_add' v w := funext fun a => by
    by_cases h : a.copy = 0 <;> simp [h]
  map_smul' c v := funext fun a => by
    by_cases h : a.copy = 0 <;> simp [h]

theorem entries_apply (v : MatrixPair n) (a : Root n 2) :
    entries n v a = (if a.copy = 0 then v.1 else v.2) a.row a.col :=
  rfl

theorem upper_mem (v : Root n 2 → ℂ) : upper n v ∈ strictPairs n :=
  ⟨fun _ _ h => dif_neg (not_lt.2 h), fun _ _ h => dif_neg (not_lt.2 h)⟩

theorem entries_upper (v : Root n 2 → ℂ) : entries n (upper n v) = v := by
  funext ⟨k, i, j, h⟩
  rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl <;> simp [entries_apply, upper, h]

theorem upper_entries {v : MatrixPair n} (hv : v ∈ strictPairs n) : upper n (entries n v) = v := by
  refine Prod.ext ?_ ?_ <;> ext i j <;> by_cases h : i < j
  · simp [upper, entries_apply, h]
  · simp [upper, h, hv.1 i j (not_lt.1 h)]
  · simp [upper, entries_apply, h]
  · simp [upper, h, hv.2 i j (not_lt.1 h)]

/-- The action keeps the pairs of strictly upper triangular matrices. -/
theorem pairAction_mem (h : EquivGroup (GL (Fin n) ℂ) n 2) {v : MatrixPair n}
    (hv : v ∈ strictPairs n) : pairAction n h v ∈ strictPairs n := by
  have key (b c : borelSubgroup n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ strictUpper n) :
      borelMat n b * A * borelMat n c⁻¹ ∈ strictUpper n := fun i j hij => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_contra h0
    have h1 := left_ne_zero_of_mul h0
    have hl : i ≤ l := not_lt.1 fun h => left_ne_zero_of_mul h1 (borelMat_of_lt _ h)
    have hk : k ≤ j := not_lt.1 fun h => right_ne_zero_of_mul h0 (borelMat_of_lt _ h)
    exact right_ne_zero_of_mul h1 (hA l k (hk.trans (hij.trans hl)))
  exact ⟨Submodule.smul_mem _ _ (key _ _ hv.1), Submodule.smul_mem _ _ (key _ _ hv.2)⟩

variable (n) in
/-- The action on the entries above the diagonal. -/
def rootAction : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) (Root n 2 → ℂ) where
  toFun h := entries n ∘ₗ pairAction n h ∘ₗ upper n
  map_one' := LinearMap.ext fun v => by simp [entries_upper]
  map_mul' g h := LinearMap.ext fun v => by
    simp [upper_entries (pairAction_mem h (upper_mem v))]

theorem upper_rootAction (h : EquivGroup (GL (Fin n) ℂ) n 2) (v : Root n 2 → ℂ) :
    upper n (rootAction n h v) = pairAction n h (upper n v) :=
  upper_entries (pairAction_mem h (upper_mem v))

/-- The pairing with the entries of `g₂⁻¹ X g₁` and `g₁⁻¹ g₂` below the diagonal. -/
def rootForm (z : (configurationSpace n 2).Point) : Module.Dual ℂ (Root n 2 → ℂ) :=
  pairForm z ∘ₗ upper n

theorem isLinearFamily_rootForm (n : ℕ) : IsLinearFamily (S := configurationSpace n 2)
    (rootAction n) rootForm where
  rational v := linearMap_comp_mem_regularMaps (entries n)
    ((isLinearFamily_pairForm n).rational (upper n v))
  regular v := (isLinearFamily_pairForm n).regular (upper n v)
  weight h z v := by
    rw [rootForm, LinearMap.comp_apply, upper_rootAction]
    exact (isLinearFamily_pairForm n).weight h z (upper n v)

theorem map_upper_map_entries {w : ExteriorAlgebra ℂ (MatrixPair n)} (hw : w ∈ strictProducts n) :
    ExteriorAlgebra.map (upper n) (ExteriorAlgebra.map (entries n) w) = w := by
  have h : strictProducts n ≤ LinearMap.eqLocus ((ExteriorAlgebra.map (upper n)).toLinearMap ∘ₗ
      (ExteriorAlgebra.map (entries n)).toLinearMap) LinearMap.id := by
    refine Submodule.mul_le.2 ?_
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
    have h₁ : upper n (entries n (P, 0)) = (P, 0) := upper_entries ⟨hP, zero_mem _⟩
    have h₂ : upper n (entries n (0, Q)) = (0, Q) := upper_entries ⟨zero_mem _, hQ⟩
    simp [h₁, h₂]
  exact h hw

theorem map_entries_map_upper (w : ExteriorAlgebra ℂ (Root n 2 → ℂ)) :
    ExteriorAlgebra.map (entries n) (ExteriorAlgebra.map (upper n) w) = w := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    show entries n ∘ₗ upper n = LinearMap.id from LinearMap.ext entries_upper,
    ExteriorAlgebra.map_id, AlgHom.id_apply]

variable (n) in
/-- The odd form, with values in the exterior algebra of the entries above the diagonal. -/
def rootElement (T : Finset (Root n 2)) (z : (configurationSpace n 2).Point) :
    ExteriorAlgebra ℂ (Root n 2 → ℂ) :=
  ExteriorAlgebra.map (entries n) (pairElement n T z)

/-- The form determines the one with values in the pairs of matrices. -/
theorem map_upper_rootElement (T : Finset (Root n 2)) (z : (configurationSpace n 2).Point) :
    ExteriorAlgebra.map (upper n) (rootElement n T z) = pairElement n T z := by
  by_cases hT : T = ∅
  · subst hT
    obtain ⟨P, hP, Q, hQ, e, -⟩ := exists_pairElement_empty z
    rw [rootElement, e, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι,
      upper_entries ⟨hP, hQ⟩]
  · exact map_upper_map_entries (pairElement_mem_strictProducts hT z)

theorem rootElement_mem (n : ℕ) : rootElement n ∈ (configurationSpace n 2).cochains _ := fun T =>
  linearMap_comp_mem_regularMaps (ExteriorAlgebra.map (entries n)).toLinearMap (pairElement_mem n T)

/-- The form is odd. -/
theorem totalSign_rootElement (n : ℕ) :
    Forms.totalSign (exteriorSign _) (rootElement n) = -rootElement n := by
  funext T z
  have h := congrArg (ExteriorAlgebra.map (entries n))
    (congrFun (congrFun (totalSign_pairElement n) T) z)
  simp only [Forms.totalSign, Pi.neg_apply, map_smul, map_neg, AlgHom.toLinearMap_apply] at h ⊢
  rw [rootElement, ExteriorAlgebra.involute_map]
  exact h

/-- The form has the degree `t`. -/
theorem rootElement_smul (s : StrongGroup (GL (Fin n) ℂ) n 2) (T : Finset (Root n 2))
    (z : (configurationSpace n 2).Point) : rootElement n T (strongIncl _ n 2 s • z) =
      ((monomialWeight _ T s : ℂ) * s.2.2.2) •
        exteriorAction (rootAction n) (strongIncl _ n 2 s) (rootElement n T z) := by
  rw [rootElement, pairElement_smul, map_smul, ← map_upper_rootElement]
  congr 1
  have h : ((ExteriorAlgebra.map (entries n)).comp (ExteriorAlgebra.map
      (pairAction n (strongIncl _ n 2 s)))).comp (ExteriorAlgebra.map (upper n)) =
        ExteriorAlgebra.map (rootAction n (strongIncl _ n 2 s)) := by
    rw [ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map]
    rfl
  exact AlgHom.congr_fun h _

/-- The Koszul differential of the form is the potential. -/
theorem koszulOp_rootElement (n : ℕ) : koszulOp (rootAction n) rootForm (rootElement n) =
    Forms.single ∅ fun z => algebraMap ℂ _ (potential n z) := by
  have h := (isLinearFamily_rootForm n).koszulOp_map (isLinearFamily_pairForm n).rational
    (J := upper n) (fun g v => upper_rootAction g v) (r' := pairForm) (fun z v => rfl)
    (rootElement_mem n)
  simp only [map_upper_rootElement] at h
  funext T z
  have e := congrArg (ExteriorAlgebra.map (entries n)) (congrFun (congrFun h T) z)
  rw [map_entries_map_upper] at e
  rw [← e, show (fun T z => pairElement n T z) = pairElement n from rfl, koszulOp_pairElement]
  by_cases hT : T = ∅
  · subst hT
    rw [Forms.single_apply_self, Forms.single_apply_self, AlgHom.commutes]
  · rw [Forms.single_apply_ne hT, Forms.single_apply_ne hT, Pi.zero_apply, Pi.zero_apply, map_zero]

/-- The generators of the entries above the diagonal. -/
abbrev rootBasis (n : ℕ) : Module.Basis (Root n 2) ℂ (Root n 2 → ℂ) :=
  Pi.basisFun ℂ (Root n 2)

theorem entries_mem_vectorLevel {ℓ : Root n 2 → ℤ} {j : ℤ} {v : MatrixPair n}
    (h : ∀ a, entries n v a ≠ 0 → j ≤ ℓ a) : entries n v ∈ vectorLevel (rootBasis n) ℓ j :=
  mem_vectorLevel fun a ha => h a (by simpa using ha)

/-- The coefficients with forms are combinations of products of a generator of each copy. -/
theorem rootElement_mul_mem {ℓ : Root n 2 → ℤ} {j₀ j₁ k : ℤ} (h₀ : ∀ a, a.copy = 0 → j₀ ≤ ℓ a)
    (h₁ : ∀ a, a.copy = 1 → j₁ ≤ ℓ a) {T : Finset (Root n 2)} (hT : T ≠ ∅)
    (z : (configurationSpace n 2).Point) {w : ExteriorAlgebra ℂ (Root n 2 → ℂ)}
    (hw : w ∈ exteriorLevel (rootBasis n) ℓ k) :
    rootElement n T z * w ∈ exteriorLevel (rootBasis n) ℓ (j₀ + (j₁ + k)) := by
  have h : strictProducts n ≤ (exteriorLevel (rootBasis n) ℓ (j₀ + (j₁ + k))).comap
      (LinearMap.mulRight ℂ w ∘ₗ (ExteriorAlgebra.map (entries n)).toLinearMap) := by
    refine Submodule.mul_le.2 ?_
    rintro _ ⟨P, -, rfl⟩ _ ⟨Q, -, rfl⟩
    have e : (ExteriorAlgebra.map (entries n)) (ι ℂ (P, 0) * ι ℂ (0, Q)) * w =
        ι ℂ (entries n (P, 0)) * (ι ℂ (entries n (0, Q)) * w) := by simp [mul_assoc]
    refine (congrArg (· ∈ exteriorLevel (rootBasis n) ℓ _) e).mpr (ι_mul_mem_exteriorLevel
      (entries_mem_vectorLevel fun a ha => h₀ a (by_contra fun h => ha ?_))
      (ι_mul_mem_exteriorLevel (entries_mem_vectorLevel fun a ha => h₁ a ?_) hw))
    · simp [entries_apply, h]
    · exact Fin.eq_one_of_ne_zero _ fun h => ha (by simp [entries_apply, h])
  exact h (pairElement_mem_strictProducts hT z)

/-- The coefficient without forms is a combination of generators, of the first copy where `X`
vanishes. -/
theorem exists_rootElement_empty (z : (configurationSpace n 2).Point) :
    ∃ v, rootElement n ∅ z = ι ℂ v ∧ (z.X = 0 → ∀ a, v a ≠ 0 → a.copy = 0) := by
  obtain ⟨P, -, Q, -, e, h⟩ := exists_pairElement_empty z
  refine ⟨entries n (P, Q), by rw [rootElement, e, ExteriorAlgebra.map_apply_ι], fun hX a ha =>
    by_contra fun h0 => ha ?_⟩
  simp [entries_apply, h0, h hX]

/-- The pair of matrices of a generator. -/
theorem upper_basis (a : Root n 2) : upper n (rootBasis n a) =
    if a.copy = 0 then (single a.row a.col 1, 0) else (0, single a.row a.col 1) := by
  have h : (if a.copy = 0 then (single a.row a.col (1 : ℂ), 0) else (0, single a.row a.col 1) :
      MatrixPair n) ∈ strictPairs n := by
    split_ifs
    · exact ⟨single_mem_strictUpper a.row_lt_col, zero_mem _⟩
    · exact ⟨zero_mem _, single_mem_strictUpper a.row_lt_col⟩
  rw [← upper_entries h]
  congr 1
  funext c
  rw [Pi.basisFun_apply, entries_apply, Pi.single_apply]
  obtain ⟨k, i, j, hij⟩ := a
  obtain ⟨k', i', j', hij'⟩ := c
  rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨k', rfl⟩ with rfl | rfl <;>
    simp [single_apply, Root.ext_iff, eq_comm]

/-- The coefficients of the action on a generator. -/
theorem rootAction_basis (h : EquivGroup (GL (Fin n) ℂ) n 2) (a c : Root n 2) :
    rootAction n h (rootBasis n a) c = if c.copy = a.copy then
      (if a.copy = 0 then (h.2.2.2 : ℂ) * h.2.2.1 ^ 2 else h.2.2.2) *
        (borelMat n (h.2.1 a.copy) c.row a.row * borelMat n (h.2.1 (a.copy + 1))⁻¹ a.col c.col)
      else 0 := by
  show entries n (pairAction n h (upper n (rootBasis n a))) c = _
  rw [upper_basis, entries_apply, pairAction_apply]
  obtain ⟨k, i, j, hij⟩ := a
  obtain ⟨k', i', j', hij'⟩ := c
  rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨k', rfl⟩ with rfl | rfl <;>
    simp [mul_single_mul_apply]

end FurtherNotions.OblomkovRozansky
