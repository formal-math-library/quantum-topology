import Canon.Lemmas.GarsideBaxter.Borel.InvertParameter
import Canon.QuantumGroup.QuantumAffineBorelClasses

/-!
# Negating the modes

For `q q' = 1` the map `x^±_{i,r} ↦ x^±_{i,-r}`, `k_i ↦ k_i⁻¹`, `φ^±_{i,n} ↦ φ^∓_{i,-n}` is an
isomorphism of the loop algebras at `q` and at `q'`.  Pulling back along it turns the
Kirillov–Reshetikhin module at `q'` with left end `b` into the one at `q` with left end `b⁻¹`,
with the same weight spaces.

## Main statements

* `GarsideBaxter.Borel.exists_isKirillovReshetikhin_inv`: the characters of Kirillov–Reshetikhin
  modules at `q` and at `q⁻¹` agree.
-/

namespace GarsideBaxter

open QuantumGroup QuantumGroup.QuantumAffine

namespace Borel

variable {I : Type} (C : CartanDatum I) (q q' : ℂˣ)

/-- The values on the generators of the map that negates the modes. -/
noncomputable def negModesGen : Gen I → QuantumLoop C q'
  | .inl ⟨s, i, r⟩ => toLoop C q' (x C q' s i (-r))
  | .inr (.inl ⟨i, r⟩) => toLoop C q' (h C q' i ⟨-r, neg_ne_zero.2 r.2⟩)
  | .inr (.inr (.inl ⟨s, i⟩)) => toLoop C q' (QuantumAffine.k C q' (-s) i)
  | .inr (.inr (.inr _)) => 1

/-- Negating the modes: the image of `x^±_(i,r)`. -/
@[simp]
theorem lift_negModesGen_freeX (s : ℤˣ) (i : I) (r : ℤ) :
    FreeAlgebra.lift ℂ (negModesGen C q') (freeX s i r) = toLoop C q' (x C q' s i (-r)) :=
  FreeAlgebra.lift_ι_apply _ _

/-- Negating the modes: the image of `h_(i,r)`. -/
@[simp]
theorem lift_negModesGen_freeH (i : I) (r : {r : ℤ // r ≠ 0}) :
    FreeAlgebra.lift ℂ (negModesGen C q') (freeH i r) =
      toLoop C q' (h C q' i ⟨-r, neg_ne_zero.2 r.2⟩) :=
  FreeAlgebra.lift_ι_apply _ _

/-- Negating the modes: the image of `k_i^±`. -/
@[simp]
theorem lift_negModesGen_freeK (s : ℤˣ) (i : I) :
    FreeAlgebra.lift ℂ (negModesGen C q') (freeK s i) =
      toLoop C q' (QuantumAffine.k C q' (-s) i) :=
  FreeAlgebra.lift_ι_apply _ _

/-- Negating the modes: the image of `C^±`. -/
@[simp]
theorem lift_negModesGen_freeC (s : ℤˣ) :
    FreeAlgebra.lift ℂ (negModesGen C q') (freeC (I := I) s) = 1 :=
  FreeAlgebra.lift_ι_apply _ _

/-- Negating the modes: the image of a power of `C`. -/
@[simp]
theorem lift_negModesGen_freeCPow (n : ℤ) :
    FreeAlgebra.lift ℂ (negModesGen C q') (freeCPow (I := I) n) = 1 := by
  unfold freeCPow
  split <;> rw [map_pow, lift_negModesGen_freeC, one_pow]

variable {C q q'}

/-- The map sends `φ^s_{i,n}` to `φ^{-s}_{i,-n}`. -/
theorem lift_negModesGen_freePhi (hqq : q * q' = 1) (s : ℤˣ) (i : I) (n : ℤ) :
    FreeAlgebra.lift ℂ (negModesGen C q') (freePhi C q s i n) =
      toLoop C q' (phi C q' (-s) i (-n)) := by
  have hn : ((-s : ℤˣ) : ℤ) * -n = (s : ℤ) * n := by rw [Units.val_neg, neg_mul_neg]
  rw [phi, freePhi, freePhi, hn]
  split_ifs
  · rw [map_mul, map_mul, map_mul, lift_negModesGen_freeK, map_expCoeff, map_expCoeff,
      map_expCoeff]
    congr 2
    funext m
    split_ifs with hm
    · simp
    · rw [map_smul, map_smul, map_smul, lift_negModesGen_freeH, qPow_eq_inv C hqq, inv_inv]
      simp only [h, Units.val_neg, neg_mul, Int.cast_neg]
      congr 1
      ring
  · simp

/-- The values on the generators respect the relations of the quantum affine algebra. -/
theorem lift_negModesGen_rel (hqq : q * q' = 1) {u v : FreeAlgebra ℂ (Gen I)}
    (hrel : Rel C q u v) :
    FreeAlgebra.lift ℂ (negModesGen C q') u = FreeAlgebra.lift ℂ (negModesGen C q') v := by
  have hπ := Borel.toLoop_cHalf (C := C) (q := q')
  have hp := qPow_eq_inv C hqq
  rcases hrel with ⟨s, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩
  · simp
  · simp
  · rw [map_mul, map_one, lift_negModesGen_freeK, lift_negModesGen_freeK, ← map_mul, neg_neg,
      show QuantumAffine.k C q' (-s) i * QuantumAffine.k C q' s i = 1 by
        simpa using k_mul_k_neg (C := C) (q := q') (-s) i, map_one]
  · rw [map_mul, map_mul, lift_negModesGen_freeK, lift_negModesGen_freeK, ← map_mul, ← map_mul]
    exact congrArg _ (commute_k_of_commute
      (commute_k_of_commute (k_mul_k_comm j i) (-1)).symm (-1)).eq
  · rw [map_mul, map_mul, lift_negModesGen_freeK, lift_negModesGen_freeH, ← map_mul, ← map_mul]
    exact congrArg _ (commute_k_of_commute (k_mul_h_comm i j _) (-1)).eq
  · rw [map_smul, map_mul, map_mul, lift_negModesGen_freeK, lift_negModesGen_freeX, ← map_mul,
      ← map_mul, ← map_smul]
    refine congrArg _ ?_
    have := units_zpow_mul (u := kUnit C q' i) (k_mul_x (C := C) (q := q') s i j (-r)) (-1)
    rw [zpow_neg_one, zpow_neg_one, hp, inv_zpow, inv_inv] at this
    exact this
  · have e := congrArg (toLoop C q') (mk_eq_of_rel (C := C) (q := q')
      (u := freeH i ⟨-r, neg_ne_zero.2 r.2⟩ * freeH j ⟨-t, neg_ne_zero.2 t.2⟩ -
        freeH j ⟨-t, neg_ne_zero.2 t.2⟩ * freeH i ⟨-r, neg_ne_zero.2 r.2⟩) (v := _)
      (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨i, j, _, _, rfl, rfl⟩))
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul] at e
    rw [map_sub, map_mul, map_mul, lift_negModesGen_freeH, lift_negModesGen_freeH]
    refine e.trans ?_
    split_ifs <;> first
      | (exfalso; simp only at *; omega)
      | (simp only [map_smul, map_sub, lift_negModesGen_freeCPow, sub_self, smul_zero]
         change _ • (toLoop C q' (cHalfPow C q' _) - toLoop C q' (cHalfPow C q' _)) = 0
         rw [map_cHalfPow hπ, map_cHalfPow hπ, sub_self, smul_zero])
      | simp
  · rw [map_sub, map_smul, map_mul, map_mul, map_mul, lift_negModesGen_freeH,
      lift_negModesGen_freeX, lift_negModesGen_freeX, lift_negModesGen_freeCPow, one_mul,
      map_h_commutator_x hπ, hp, qInt_inv, neg_add, neg_mul, qInt_neg, Int.cast_neg, inv_neg,
      mul_neg, mul_neg, neg_mul, neg_neg]
  · have e := congrArg (toLoop C q') (mk_eq_of_rel (C := C) (q := q')
      (u := freeX s i (-r - 1 + 1) * freeX s j (-l - 1) -
        ((qPow C q' i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) •
          (freeX s j (-l - 1) * freeX s i (-r - 1 + 1)))
      (v := _) (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
        ⟨s, i, j, -r - 1, -l - 1, rfl, rfl⟩))
    rw [hp, inv_zpow, sub_add_cancel, sub_add_cancel] at e
    simp only [map_sub, map_smul, map_mul] at e
    simp only [map_sub, map_smul, map_mul, lift_negModesGen_freeX, neg_add]
    generalize qPow C q i ^ ((s : ℤ) * C.cartan i j) = c at e ⊢
    apply smul_right_injective _ (c⁻¹ : ℂˣ).ne_zero
    simp only [x, smul_sub, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul,
      ← sub_eq_add_neg]
    linear_combination (norm := module) -e
  · simp only [map_sub, map_smul, map_mul, lift_negModesGen_freeX, lift_negModesGen_freeCPow,
      one_mul, lift_negModesGen_freePhi hqq, neg_neg]
    rw [map_x_commutator hπ, hp, inv_inv, ← neg_add, ← neg_sub (qPow C q i : ℂ), inv_neg]
    module
  · rw [map_sub, map_zero, map_mul, map_mul, lift_negModesGen_freeX, lift_negModesGen_freeX,
      ← map_mul, ← map_mul, x_mul_x_of_ne hij, sub_self]
  · have e := congrArg (toLoop C q') (mk_eq_of_rel (C := C) (q := q')
      (u := freeSerre C q' s i j (fun p => -r p) (-l)) (v := 0)
      (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr
        ⟨s, i, j, _, _, hij, rfl, rfl⟩))
    rw [map_zero, map_zero, ← AlgHom.comp_apply, freeSerre] at e
    simp only [map_sum, map_smul, map_freeX_prod, hp, qBinomial_inv] at e
    simp only [freeSerre, map_sum, map_smul, map_freeX_prod, lift_negModesGen_freeX, map_zero]
    exact e

/-- The map of the quantum affine algebra at `q` to the loop algebra at `q'` that negates the
modes and inverts the `k_i`. -/
noncomputable def negModes (hqq : q * q' = 1) : QuantumAffine C q →ₐ[ℂ] QuantumLoop C q' :=
  QuantumAffine.lift (negModesGen C q') fun _ _ => lift_negModesGen_rel hqq

/-- The images of the currents. -/
@[simp]
theorem negModes_x (hqq : q * q' = 1) (s : ℤˣ) (i : I) (r : ℤ) :
    negModes hqq (x C q s i r) = toLoop C q' (x C q' s i (-r)) := by
  rw [negModes, x, lift_mk, lift_negModesGen_freeX]

/-- The images of the `k_i^{±1}`. -/
@[simp]
theorem negModes_k (hqq : q * q' = 1) (s : ℤˣ) (i : I) :
    negModes hqq (QuantumAffine.k C q s i) = toLoop C q' (QuantumAffine.k C q' (-s) i) := by
  rw [negModes, QuantumAffine.k, lift_mk, lift_negModesGen_freeK]

/-- The images of the `φ^±_{i,n}`. -/
@[simp]
theorem negModes_phi (hqq : q * q' = 1) (s : ℤˣ) (i : I) (n : ℤ) :
    negModes hqq (phi C q s i n) = toLoop C q' (phi C q' (-s) i (-n)) := by
  rw [negModes, phi, lift_mk, lift_negModesGen_freePhi hqq]

/-- The image of `c^{±1/2}`. -/
@[simp]
theorem negModes_cHalf (hqq : q * q' = 1) (s : ℤˣ) : negModes hqq (cHalf C q s) = 1 := by
  rw [negModes, cHalf, lift_mk, lift_negModesGen_freeC]

/-- The map is onto. -/
theorem negModes_surjective (hqq : q * q' = 1) : Function.Surjective (negModes (C := C) hqq) := by
  intro u
  obtain ⟨v, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (LoopRel C q') u
  obtain ⟨w, rfl⟩ := mk_surjective v
  induction w using FreeAlgebra.induction with
  | grade0 r =>
    exact ⟨algebraMap ℂ _ r, by
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]; rfl⟩
  | grade1 g =>
    change ∃ a, negModes hqq a = toLoop C q' (mk C q' (FreeAlgebra.ι ℂ g))
    rcases g with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
    · exact ⟨x C q s i (-r), by rw [negModes_x, neg_neg]; rfl⟩
    · refine ⟨h C q i ⟨-r, neg_ne_zero.2 r.2⟩, ?_⟩
      rw [negModes, h, lift_mk, lift_negModesGen_freeH]
      simp only [neg_neg, Subtype.coe_eta]
      rfl
    · exact ⟨QuantumAffine.k C q (-s) i, by rw [negModes_k, neg_neg]; rfl⟩
    · refine ⟨1, ?_⟩
      rw [map_one]
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact (Borel.toLoop_cHalf (C := C) (q := q')).symm
      · exact (map_cHalfPow (Borel.toLoop_cHalf (C := C) (q := q')) (-1)).symm.trans
          (by simp [cHalfPow, freeCPow, freeC])
  | mul a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a' * b', by rw [map_mul, ha', hb', map_mul, map_mul]; rfl⟩
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a' + b', by rw [map_add, ha', hb', map_add, map_add]; rfl⟩

section Polynomials

open Polynomial

/-- A product of factors `1 - b X` at the point `c X`. -/
theorem prod_linear_comp (b : ℕ → ℂˣ) (c : ℂˣ) (k : ℕ) :
    (∏ t ∈ Finset.range k, (1 - Polynomial.C (b t : ℂ) * X)).comp (Polynomial.C (c : ℂ) * X) =
      ∏ t ∈ Finset.range k, (1 - Polynomial.C ((b t * c : ℂˣ) : ℂ) * X) := by
  rw [Polynomial.prod_comp]
  exact Finset.prod_congr rfl fun t _ => by simp [mul_assoc]

/-- Reversing a product of factors `1 - b X` inverts the points. -/
theorem reverse_prod_linear (b : ℕ → ℂˣ) (k : ℕ) :
    (∏ t ∈ Finset.range k, (1 - Polynomial.C (b t : ℂ) * X)).reverse =
      Polynomial.C (∏ t ∈ Finset.range k, (-(b t : ℂ))) *
        ∏ t ∈ Finset.range k, (1 - Polynomial.C (((b t)⁻¹ : ℂˣ) : ℂ) * X) := by
  induction k with
  | zero => simp [reverse, Polynomial.reflect_one]
  | succ k ih =>
    have h1 : (1 - Polynomial.C (b k : ℂ) * X).reverse =
        Polynomial.C (-(b k : ℂ)) * (1 - Polynomial.C (((b k)⁻¹ : ℂˣ) : ℂ) * X) := by
      rw [reverse, natDegree_sub_eq_right_of_natDegree_lt
        (by simp [natDegree_C_mul_X _ (b k).ne_zero]), natDegree_C_mul_X _ (b k).ne_zero,
        reflect_sub, ← C_1, reflect_C, reflect_C_mul, reflect_one_X]
      have hu : Polynomial.C (b k : ℂ) * Polynomial.C (((b k)⁻¹ : ℂˣ) : ℂ) = (1 : ℂ[X]) := by
        rw [← Polynomial.C_mul, Units.mul_inv, C_1]
      simp only [pow_one, map_neg, C_1, mul_one, one_mul]
      linear_combination -X * hu
    rw [Finset.prod_range_succ, reverse_mul_of_domain, ih, h1, Finset.prod_range_succ,
      Finset.prod_range_succ, Polynomial.C_mul]
    ring

/-- A product of factors `1 - b X` has as degree their number. -/
theorem natDegree_prod_linear (b : ℕ → ℂˣ) (k : ℕ) :
    (∏ t ∈ Finset.range k, (1 - Polynomial.C (b t : ℂ) * X)).natDegree = k := by
  rw [natDegree_prod _ _ fun t _ h => by simpa using congrArg (coeff · 0) h]
  rw [Finset.sum_congr rfl fun t _ => show (1 - Polynomial.C (b t : ℂ) * X).natDegree = 1 by
    rw [natDegree_sub_eq_right_of_natDegree_lt (by simp [natDegree_C_mul_X _ (b t).ne_zero]),
      natDegree_C_mul_X _ (b t).ne_zero]]
  simp

/-- The highest series at infinity for points `b` is the one at zero for the inverted points and
the inverted parameter, and conversely. -/
theorem series_of_inverted_points (b : ℕ → ℂˣ) (r : ℂˣ) (k : ℕ) {Φ Φ' : PowerSeries ℂ}
    (h : Φ * (((∏ t ∈ Finset.range k, (1 - Polynomial.C (b t : ℂ) * X)).comp
        (Polynomial.C ((r⁻¹ : ℂˣ) : ℂ) * X) : ℂ[X]) : PowerSeries ℂ) =
      ((Polynomial.C (((r⁻¹ : ℂˣ) : ℂ) ^
          (∏ t ∈ Finset.range k, (1 - Polynomial.C (b t : ℂ) * X)).natDegree) *
        (∏ t ∈ Finset.range k, (1 - Polynomial.C (b t : ℂ) * X)).comp
          (Polynomial.C (r : ℂ) * X) : ℂ[X]) : PowerSeries ℂ))
    (h' : Φ' * ((((∏ t ∈ Finset.range k, (1 - Polynomial.C (b t : ℂ) * X)).comp
        (Polynomial.C ((r⁻¹ : ℂˣ) : ℂ) * X)).reverse : ℂ[X]) : PowerSeries ℂ) =
      ((Polynomial.C (((r⁻¹ : ℂˣ) : ℂ) ^
          (∏ t ∈ Finset.range k, (1 - Polynomial.C (b t : ℂ) * X)).natDegree) *
        ((∏ t ∈ Finset.range k, (1 - Polynomial.C (b t : ℂ) * X)).comp
          (Polynomial.C (r : ℂ) * X)).reverse : ℂ[X]) : PowerSeries ℂ)) :
    Φ' * (((∏ t ∈ Finset.range k, (1 - Polynomial.C (((b t)⁻¹ : ℂˣ) : ℂ) * X)).comp
        (Polynomial.C (r : ℂ) * X) : ℂ[X]) : PowerSeries ℂ) =
      ((Polynomial.C ((r : ℂ) ^
          (∏ t ∈ Finset.range k, (1 - Polynomial.C (((b t)⁻¹ : ℂˣ) : ℂ) * X)).natDegree) *
        (∏ t ∈ Finset.range k, (1 - Polynomial.C (((b t)⁻¹ : ℂˣ) : ℂ) * X)).comp
          (Polynomial.C ((r⁻¹ : ℂˣ) : ℂ) * X) : ℂ[X]) : PowerSeries ℂ) ∧
    Φ * ((((∏ t ∈ Finset.range k, (1 - Polynomial.C (((b t)⁻¹ : ℂˣ) : ℂ) * X)).comp
        (Polynomial.C (r : ℂ) * X)).reverse : ℂ[X]) : PowerSeries ℂ) =
      ((Polynomial.C ((r : ℂ) ^
          (∏ t ∈ Finset.range k, (1 - Polynomial.C (((b t)⁻¹ : ℂˣ) : ℂ) * X)).natDegree) *
        ((∏ t ∈ Finset.range k, (1 - Polynomial.C (((b t)⁻¹ : ℂˣ) : ℂ) * X)).comp
          (Polynomial.C ((r⁻¹ : ℂˣ) : ℂ) * X)).reverse : ℂ[X]) : PowerSeries ℂ) := by
  have hrev : ∀ (β : ℕ → ℂˣ) (c : ℂˣ),
      (∏ t ∈ Finset.range k, (1 - Polynomial.C ((β t * c : ℂˣ) : ℂ) * X)).reverse =
        Polynomial.C ((∏ t ∈ Finset.range k, -(β t : ℂ)) * (c : ℂ) ^ k) *
          ∏ t ∈ Finset.range k, (1 - Polynomial.C (((β t)⁻¹ * c⁻¹ : ℂˣ) : ℂ) * X) := fun β c => by
    rw [reverse_prod_linear (fun t => β t * c)]
    simp only [Units.val_mul, ← neg_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, mul_inv]
  have hb : (∏ t ∈ Finset.range k, -(b t : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun t _ => neg_ne_zero.2 (b t).ne_zero
  simp only [prod_linear_comp, natDegree_prod_linear, hrev, inv_inv, Polynomial.coe_mul,
    Polynomial.coe_C, map_mul] at h h' ⊢
  constructor
  · refine mul_left_cancel₀ (a := PowerSeries.C (∏ t ∈ Finset.range k, -(b t : ℂ)) *
      PowerSeries.C (((r⁻¹ : ℂˣ) : ℂ) ^ k)) (mul_ne_zero ?_ ?_) ?_
    · exact fun h0 => hb (by simpa using congrArg PowerSeries.constantCoeff h0)
    · exact fun h0 => pow_ne_zero k (r⁻¹ : ℂˣ).ne_zero
        (by simpa using congrArg PowerSeries.constantCoeff h0)
    linear_combination h'
  · linear_combination (PowerSeries.C (∏ t ∈ Finset.range k, -(((b t)⁻¹ : ℂˣ) : ℂ)) *
      PowerSeries.C ((r : ℂ) ^ k)) * h

end Polynomials

section Modules

/-- Pulling back along the map that negates the modes turns the Kirillov–Reshetikhin module at
`q' = q⁻¹` with left end `b` into the one at `q` with left end `b⁻¹`, keeping the weight spaces. -/
theorem exists_isKirillovReshetikhin_inv (hqq : q * q' = 1) {i : I} {k : ℕ} {b : ℂˣ}
    {W : TypeOneModule C q'} (hW : IsKirillovReshetikhin C q' W i k b) :
    ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i k b⁻¹ ∧
      ∀ y, Module.finrank ℂ (QuantumAffine.weightSpace C q V y) =
        Module.finrank ℂ (QuantumAffine.weightSpace C q' W y) := by
  classical
  have hp := qPow_eq_inv C hqq
  let ρ : QuantumAffine C q →ₐ[ℂ] Module.End ℂ W := W.loopEnd.comp (negModes hqq)
  let inst : Module (QuantumAffine C q) W.carrier := Module.compHom W.carrier ρ.toRingHom
  have hact : ∀ (a : QuantumAffine C q) (v : W) (u : QuantumAffine C q'),
      negModes hqq a = toLoop C q' u → a • v = u • v := fun a v u h => by
    change W.loopEnd (negModes hqq a) v = u • v
    rw [h]
    exact congrArg (fun f : Module.End ℂ W => f v)
      (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ u)
  have tower : IsScalarTower ℂ (QuantumAffine C q) W.carrier := ⟨fun c a v => by
    change ρ (c • a) v = c • ρ a v
    rw [map_smul, LinearMap.smul_apply]⟩
  have hwt : ∀ y, QuantumAffine.weightSpace C q W.carrier y =
      QuantumAffine.weightSpace C q' W.carrier y := fun y => by
    refine Submodule.ext fun v => forall_congr' fun j => ?_
    rw [hact _ v _ (negModes_k hqq 1 j), hp, inv_zpow]
    generalize qPow C q j ^ y j = c
    constructor <;> intro hv
    · have h2 := congrArg (QuantumAffine.k C q' 1 j • ·) hv
      simp only [← mul_smul, k_mul_k_neg, one_smul,
        smul_comm (QuantumAffine.k C q' 1 j) (c : ℂ)] at h2
      conv_rhs => rw [h2]
      rw [smul_smul, Units.inv_mul, one_smul]
    · have h2 := congrArg (QuantumAffine.k C q' (-1) j • ·) hv
      simp only [← mul_smul, smul_comm (QuantumAffine.k C q' (-1) j) ((c⁻¹ : ℂˣ) : ℂ)] at h2
      rw [show QuantumAffine.k C q' (-1) j * QuantumAffine.k C q' 1 j = 1 by
        simpa using k_mul_k_neg (C := C) (q := q') (-1) j, one_smul] at h2
      conv_rhs => rw [h2]
      rw [smul_smul, Units.mul_inv, one_smul]
  have h1 : IsTypeOne C q W.carrier := by
    refine ⟨fun v => ?_, ?_⟩
    · rw [hact _ v 1 (by rw [negModes_cHalf, map_one]), one_smul]
    · rw [← W.typeOne.2]
      exact iSup_congr hwt
  refine ⟨@TypeOneModule.mk I C q W.carrier _ _ inst tower _ h1, ⟨W.finite, h1, ?_, ?_⟩,
    fun y => LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (hwt y))⟩
  · have := hW.2.2.1
    have : Nontrivial W := IsSimpleModule.nontrivial (QuantumAffine C q') W
    refine isSimpleModule_iff_toSpanSingleton_surjective.2
      ⟨this, fun v hv w => ?_⟩
    obtain ⟨u, hu⟩ := IsSimpleModule.toSpanSingleton_surjective (QuantumAffine C q') hv w
    obtain ⟨a, ha⟩ := negModes_surjective hqq (toLoop C q' u)
    exact ⟨a, (hact a v u ha).trans hu⟩
  · obtain ⟨v, hv0, -, hvx, hvP⟩ := hW.2.2.2
    refine ⟨v, hv0, h1.1 v, fun j r => ?_, fun j => ?_⟩
    · rw [hact _ v _ (negModes_x hqq 1 j r)]
      exact hvx j (-r)
    · obtain ⟨-, Ψ, hΨ, h2, h3⟩ := hvP j
      have hΨ' : ∀ (s : ℤˣ) (n : ℕ),
          phi C q s j ((s : ℤ) * n) • v = PowerSeries.coeff n (Ψ (-s)) • v := fun s n => by
        rw [hact _ v _ (negModes_phi hqq s j ((s : ℤ) * n)), ← neg_mul, ← Units.val_neg]
        exact hΨ (-s) n
      by_cases hji : j = i
      · subst hji
        simp only [krPolynomial, if_pos, hp, inv_inv] at h2 h3 ⊢
        obtain ⟨h4, h5⟩ := series_of_inverted_points
          (fun t => b * (qPow C q j)⁻¹ ^ (2 * t)) (qPow C q j) k h2 h3
        simp only [mul_inv, inv_pow, inv_inv] at h4 h5
        refine ⟨?_, fun s => Ψ (-s), hΨ', h4, by simpa using h5⟩
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simp [Polynomial.eval_prod]
      · simp only [if_neg hji] at h2 h3 ⊢
        refine ⟨by simp, fun s => Ψ (-s), hΨ', ?_, ?_⟩
        · simpa using h3
        · simpa using h2

end Modules

end Borel

end GarsideBaxter
