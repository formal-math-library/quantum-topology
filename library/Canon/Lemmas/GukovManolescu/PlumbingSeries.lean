/-
The two-variable series of a vertex of a unimodular negative definite plumbing graph.
-/
import Canon.GukovManolescu.Expansion
import Canon.GukovManolescu.QSeries
import Canon.GukovManolescu.Zhat
import Canon.Lemmas.GukovManolescu.AttachChain
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# The series of a vertex of a plumbing graph

For a negative definite unimodular plumbing graph `Γ` and a vertex `v`, the series has at
`x^{k/2}` the sum, over the labels `ℓ` of `Γ` with one more edge at `v` that have
`(M⁻¹ ℓ)_v = k`, of the products of the vertex coefficients times `q` to the exponent
`-(ℓ, M⁻¹ ℓ)/4`.

* `Plumbing.vertexCoeff_neg`, `Plumbing.exists_int_two_mul_vertexCoeff`: the vertex coefficients.
* `Plumbing.Graph.exists_plumbingSeries`: the series exists; it is odd and its coefficients are
  in `2^{-c} q^d ℤ((q))`.
-/

open Matrix
open scoped LaurentPolynomial

namespace Plumbing

open LaurentPolynomial

/-- Inverting the variable negates `T - T⁻¹`. -/
theorem invert_T_sub_T : invert (T 1 - T (-1) : ℚ[T;T⁻¹]) = -(T 1 - T (-1)) := by
  simp [map_sub]

/-- The vertex coefficients have the parity of the degree. -/
theorem vertexCoeff_neg (d : ℕ) (l : ℤ) :
    vertexCoeff d (-l) = (-1) ^ d * vertexCoeff d l := by
  have h1 : ∀ j : ℕ, expansionAtOrigin (invert ((T 1 - T (-1) : ℚ[T;T⁻¹]) ^ j)) =
      HahnSeries.C ((-1 : ℚ) ^ j) * expansionAtOrigin ((T 1 - T (-1)) ^ j) := fun j => by
    rw [map_pow, invert_T_sub_T, map_pow, map_neg, map_pow, map_pow, map_neg, map_one, ← mul_pow,
      neg_one_mul]
  have h2 : (-1 : ℚ) ^ (2 - d) / (-1) ^ (d - 2) = (-1) ^ d := by
    rcases Nat.lt_or_ge d 2 with h | h
    · interval_cases d <;> norm_num
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      simp [pow_add, ← inv_pow]
  have key : ∀ m : ℤ,
      (expansionAtOrigin (invert ((T 1 - T (-1) : ℚ[T;T⁻¹]) ^ (2 - d))) /
        expansionAtOrigin (invert ((T 1 - T (-1)) ^ (d - 2)))).coeff m =
      (-1) ^ d * (expansionAtOrigin ((T 1 - T (-1)) ^ (2 - d)) /
        expansionAtOrigin ((T 1 - T (-1)) ^ (d - 2))).coeff m := fun m => by
    rw [h1, h1, mul_div_mul_comm, ← map_div₀, h2, HahnSeries.C_apply,
      HahnSeries.coeff_single_zero_mul]
  have h3 : ((-1 : ℚ) ^ d) * (-1) ^ d = 1 := by rw [← mul_pow]; norm_num
  simp only [vertexCoeff, balancedExpansion, key, neg_neg]
  linear_combination ((expansionAtOrigin ((T 1 - T (-1) : ℚ[T;T⁻¹]) ^ (2 - d)) /
    expansionAtOrigin ((T 1 - T (-1)) ^ (d - 2))).coeff (-l) / 2) * (-h3)

/-- The series with integer coefficients, as a subring. -/
private def integerSeries : Subring (LaurentSeries ℚ) where
  carrier := {f | ∀ m, f.coeff m ∈ (Int.castRingHom ℚ).range}
  mul_mem' {f g} hf hg m := by
    rw [HahnSeries.coeff_mul]
    exact Subring.sum_mem _ fun ij _ => Subring.mul_mem _ (hf ij.1) (hg ij.2)
  one_mem' m := by
    rw [HahnSeries.coeff_one]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  add_mem' {f g} hf hg m := Subring.add_mem _ (hf m) (hg m)
  zero_mem' m := Subring.zero_mem _
  neg_mem' {f} hf m := Subring.neg_mem _ (hf m)

/-- The expansion at `0` of `1 / (T - T⁻¹)` is `-(T + T³ + ⋯)`. -/
theorem coeff_inv_expansionAtOrigin_T_sub_T (m : ℤ) :
    (expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹]))⁻¹.coeff m =
      if 0 ≤ m ∧ m % 2 = 1 then (-1 : ℚ) else 0 := by
  set U : LaurentSeries ℚ := HahnSeries.ofPowerSeries ℤ ℚ
    (PowerSeries.mk fun j => if j % 2 = 1 then (-1 : ℚ) else 0) with hU
  have hE : ∀ i : ℤ, expansionAtOrigin (T i : ℚ[T;T⁻¹]) = HahnSeries.single i (1 : ℚ) := by
    intro i
    rw [expansionAtOrigin, eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      ← RatFunc.single_zpow]
  have hcoeff : ∀ m : ℤ, U.coeff m = if 0 ≤ m ∧ m % 2 = 1 then (-1 : ℚ) else 0 := by
    intro m
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [hU, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
      exact if_congr (by omega) rfl rfl
    · rw [hU, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range, if_neg]
      · omega
      · rintro ⟨j, hj⟩
        simp at hj
        omega
  have hUb : expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹]) * U = 1 := by
    ext m
    rw [map_sub, hE, hE, sub_mul, HahnSeries.coeff_sub, HahnSeries.coeff_one]
    have hc : ∀ i m : ℤ, (HahnSeries.single i (1 : ℚ) * U).coeff m = U.coeff (m - i) :=
      fun i m => by
      conv_lhs => rw [show m = (m - i) + i by ring, HahnSeries.coeff_single_mul_add, one_mul]
    rw [hc, hc, sub_neg_eq_add, hcoeff, hcoeff]
    rcases eq_or_ne m 0 with rfl | hm
    · norm_num
    · rw [if_neg hm]
      split_ifs <;> first | (exfalso; omega) | ring
  rw [inv_eq_of_mul_eq_one_right hUb]
  exact hcoeff m

/-- Twice a vertex coefficient is an integer. -/
theorem exists_int_two_mul_vertexCoeff (d : ℕ) (l : ℤ) :
    ∃ b : ℤ, 2 * vertexCoeff d l = b := by
  have hUmem : (expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹]))⁻¹ ∈ integerSeries := by
    intro m
    rw [coeff_inv_expansionAtOrigin_T_sub_T]
    split_ifs
    · exact Subring.neg_mem _ (Subring.one_mem _)
    · exact Subring.zero_mem _
  have hb : expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹]) ∈ integerSeries := by
    intro m
    rw [map_sub, HahnSeries.coeff_sub, expansionAtOrigin, eval₂_T, eval₂_T,
      Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_mk0, ← RatFunc.single_zpow,
      ← RatFunc.single_zpow, HahnSeries.coeff_single, HahnSeries.coeff_single]
    refine Subring.sub_mem _ ?_ ?_ <;> split_ifs <;>
      first | exact Subring.one_mem _ | exact Subring.zero_mem _
  have hR : ∀ m : ℤ, (expansionAtOrigin ((T 1 - T (-1) : ℚ[T;T⁻¹]) ^ (2 - d)) /
      expansionAtOrigin ((T 1 - T (-1)) ^ (d - 2))).coeff m ∈ (Int.castRingHom ℚ).range := by
    intro m
    rw [div_eq_mul_inv, map_pow, map_pow, ← inv_pow]
    exact Subring.mul_mem _ (Subring.pow_mem _ hb _) (Subring.pow_mem _ hUmem _) m
  have hN : ((-1 : ℚ) ^ d) ∈ (Int.castRingHom ℚ).range :=
    Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) d
  have h1 : ∀ j : ℕ, expansionAtOrigin (invert ((T 1 - T (-1) : ℚ[T;T⁻¹]) ^ j)) =
      HahnSeries.C ((-1 : ℚ) ^ j) * expansionAtOrigin ((T 1 - T (-1)) ^ j) := fun j => by
    rw [map_pow, invert_T_sub_T, map_pow, map_neg, map_pow, map_pow, map_neg, map_one, ← mul_pow,
      neg_one_mul]
  have hmem : 2 * vertexCoeff d l ∈ (Int.castRingHom ℚ).range := by
    rw [vertexCoeff, balancedExpansion, mul_div_cancel₀ _ (two_ne_zero : (2 : ℚ) ≠ 0), h1, h1,
      mul_div_mul_comm, ← map_div₀ (HahnSeries.C : ℚ →+* LaurentSeries ℚ), HahnSeries.C_apply,
      HahnSeries.coeff_single_zero_mul]
    refine Subring.add_mem _ (hR l) (Subring.mul_mem _ ?_ (hR (-l)))
    rcases neg_one_pow_eq_or ℚ (2 - d) with h | h <;>
      rcases neg_one_pow_eq_or ℚ (d - 2) with h' | h' <;> rw [h, h'] <;> norm_num
  obtain ⟨b, hb'⟩ := hmem
  exact ⟨b, hb'.symm⟩

/-- The coefficients of a vertex with one edge. -/
theorem vertexCoeff_one (l : ℤ) :
    vertexCoeff 1 l = (if l = 1 then 1 else 0) - (if l = -1 then 1 else 0) := by
  rw [vertexCoeff, show 1 - 2 = 0 from rfl, pow_zero, show 2 - 1 = 1 from rfl, pow_one,
    balancedExpansion, map_one, map_one, map_one, div_one, div_one, invert_T_sub_T, map_neg]
  simp only [HahnSeries.coeff_neg, map_sub, HahnSeries.coeff_sub, expansionAtOrigin, eval₂_T,
    Units.val_zpow_eq_zpow_val, Units.val_mk0, ← RatFunc.single_zpow, HahnSeries.coeff_single]
  by_cases h1 : l = 1
  · subst h1; norm_num
  · by_cases h2 : l = -1
    · subst h2; norm_num
    · simp [h1, h2, show -l ≠ 1 from by omega, show -l ≠ -1 from by omega]

/-- The coefficients of a vertex with two edges. -/
theorem vertexCoeff_two (l : ℤ) : vertexCoeff 2 l = if l = 0 then 1 else 0 := by
  rw [vertexCoeff, Nat.sub_self, pow_zero, balancedExpansion, map_one, map_one, map_one, div_one,
    HahnSeries.coeff_one, HahnSeries.coeff_one]
  rcases eq_or_ne l 0 with h | h <;> simp [h]

namespace Graph

variable {s : ℕ} (Γ : Graph s) (v : Fin s)

/-- The degree of a vertex in `Γ` with one more edge at `v`. -/
noncomputable def knotDegree (i : Fin s) : ℕ := Γ.degree i + if i = v then 1 else 0

/-- The product of the vertex coefficients of `Γ` with one more edge at `v`. -/
noncomputable def knotWeight (l : Fin s → ℤ) : ℚ := ∏ i, vertexCoeff (Γ.knotDegree v i) (l i)

/-- The labels of `Γ` with one more edge at `v`. -/
def IsKnotLabel (l : Fin s → ℤ) : Prop := ∀ i, l i ≡ Γ.knotDegree v i [ZMOD 2]

/-- The power `(M⁻¹ ℓ)_v` of `x^{1/2}` at `ℓ`. -/
noncomputable def knotPower (l : Fin s → ℤ) : ℤ := (Γ.linkingMatrix⁻¹ *ᵥ l) v

/-- The exponent `-(ℓ, M⁻¹ ℓ) / 4` of `q` at `ℓ`. -/
noncomputable def knotExponent (l : Fin s → ℤ) : ℚ :=
  -((l ⬝ᵥ Γ.linkingMatrix⁻¹ *ᵥ l : ℤ) : ℚ) / 4

variable {Γ v}

/-- The rational inverse of a unimodular linking matrix is the image of its integral inverse. -/
theorem map_inv_linkingMatrix (hdet : IsUnit Γ.linkingMatrix.det) :
    (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ = Γ.linkingMatrix⁻¹.map (Int.cast : ℤ → ℚ) := by
  refine Matrix.inv_eq_right_inv ?_
  have h : (Γ.linkingMatrix * Γ.linkingMatrix⁻¹).map (Int.castRingHom ℚ) =
      Γ.linkingMatrix.map (Int.castRingHom ℚ) * Γ.linkingMatrix⁻¹.map (Int.castRingHom ℚ) :=
    Matrix.map_mul
  rw [Matrix.mul_nonsing_inv _ hdet, Matrix.map_one _ (map_zero _) (map_one _)] at h
  exact h.symm

/-- A coordinate is bounded by the exponent. -/
theorem sq_le_knotExponent (hneg : Γ.IsNegativeDefinite) (hdet : IsUnit Γ.linkingMatrix.det)
    (l : Fin s → ℤ) (i : Fin s) :
    0 ≤ Γ.knotExponent l ∧ (l i : ℚ) ^ 2 ≤ -(Γ.weight i : ℚ) * (4 * Γ.knotExponent l) := by
  classical
  set A : Matrix (Fin s) (Fin s) ℚ := Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) with hA
  set m : Fin s → ℚ := fun j => ((Γ.linkingMatrix⁻¹ *ᵥ l) j : ℚ) with hm
  set L : Fin s → ℚ := fun j => (l j : ℚ) with hL
  have hAm : A *ᵥ m = L := by
    funext j
    have h : (Γ.linkingMatrix *ᵥ (Γ.linkingMatrix⁻¹ *ᵥ l)) j = l j := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
    simpa [hA, hm, hL, mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) h
  have hq : m ⬝ᵥ L = -(4 * Γ.knotExponent l) := by
    rw [knotExponent, hm, hL]
    simp only [dotProduct, Int.cast_sum, Int.cast_mul]
    rw [show ∀ a : ℚ, -(4 * (-a / 4)) = a from fun a => by ring]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hquad : ∀ z : Fin s → ℚ, z ⬝ᵥ A *ᵥ z ≤ 0 := fun z => by
    have h := (Matrix.PosDef.posSemidef hneg).dotProduct_mulVec_nonneg z
    simp [neg_mulVec, ← hA] at h
    exact h
  have hE : (Pi.single i 1 : Fin s → ℚ) ⬝ᵥ A *ᵥ Pi.single i 1 = (Γ.weight i : ℚ) := by
    rw [mulVec_single_one, single_dotProduct, one_mul]
    simp [hA, linkingMatrix]
  have hsymm : ∀ a b : Fin s → ℚ, a ⬝ᵥ A *ᵥ b = b ⬝ᵥ A *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
      show Aᵀ = A from by rw [hA, ← transpose_map, (linkingMatrix_isSymm Γ).eq]]
  have h0 : 0 ≤ Γ.knotExponent l := by
    have := hquad m
    rw [hAm, hq] at this
    linarith
  have hw : (Γ.weight i : ℚ) < 0 := by
    have h := hneg.diag_pos (i := i)
    simp [linkingMatrix] at h
    exact_mod_cast h
  have h := hquad ((Γ.weight i : ℚ) • m - (l i : ℚ) • Pi.single i 1)
  rw [mulVec_sub, mulVec_smul, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub] at h
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
  rw [hsymm m (Pi.single i 1), hE, hAm, hq, single_dotProduct, one_mul] at h
  refine ⟨h0, ?_⟩
  have hprod : (Γ.weight i : ℚ) *
      ((Γ.weight i : ℚ) * -(4 * Γ.knotExponent l) - (l i : ℚ) ^ 2) ≤ 0 := by
    simp only [hL] at h
    nlinarith [h]
  by_contra hlt
  nlinarith [mul_pos (neg_pos.2 hw) (sub_pos.2 (not_le.1 hlt))]

/-- There are finitely many vectors below a bound on the exponent. -/
theorem finite_knotExponent_le (hneg : Γ.IsNegativeDefinite) (hdet : IsUnit Γ.linkingMatrix.det)
    (B : ℚ) : {l : Fin s → ℤ | Γ.knotExponent l ≤ B}.Finite := by
  have hfin : ∀ i, {z : ℤ | (z : ℚ) ^ 2 ≤ -(Γ.weight i : ℚ) * (4 * B)}.Finite := fun i => by
    obtain ⟨N, hN⟩ := exists_nat_gt |(-(Γ.weight i : ℚ) * (4 * B))|
    refine (Set.finite_Icc (-(N : ℤ)) N).subset fun z hz => ?_
    have h1 : ((z ^ 2 : ℤ) : ℚ) ≤ ((N : ℤ) : ℚ) := by
      push_cast
      linarith [le_abs_self (-(Γ.weight i : ℚ) * (4 * B)),
        (show (z : ℚ) ^ 2 ≤ -(Γ.weight i : ℚ) * (4 * B) from hz)]
    have h2 : z ^ 2 ≤ (N : ℤ) := Int.cast_le.1 h1
    exact ⟨by nlinarith, by nlinarith⟩
  refine (Set.Finite.pi hfin).subset fun l hl i _ => ?_
  obtain ⟨h0, h⟩ := sq_le_knotExponent hneg hdet l i
  refine h.trans ?_
  have hw : (Γ.weight i : ℚ) ≤ 0 := by
    have h := hneg.diag_pos (i := i)
    simp [linkingMatrix] at h
    exact_mod_cast h.le
  have hlB : Γ.knotExponent l ≤ B := hl
  exact mul_le_mul_of_nonneg_left (by linarith) (neg_nonneg.2 hw)

/-- The degrees with the extra edge have an odd sum. -/
theorem sum_knotDegree_odd (Γ : Graph s) (v : Fin s) :
    Odd (∑ i, Γ.knotDegree v i) := by
  classical
  have h : ∀ i, Γ.degree i = Γ.graph.degree i := fun i => by
    rw [degree, Set.ncard_eq_toFinset_card' (Γ.graph.neighborSet i)]
    rfl
  simp only [knotDegree, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, h,
    SimpleGraph.sum_degrees_eq_twice_card_edges]
  exact odd_two_mul_add_one _

/-- The negative of a label is a label. -/
theorem IsKnotLabel.neg {l : Fin s → ℤ} (h : Γ.IsKnotLabel v l) : Γ.IsKnotLabel v (-l) := by
  intro i
  have := h i
  simp only [Int.ModEq, Pi.neg_apply] at this ⊢
  omega

/-- The power of `x^{1/2}` is odd in the label. -/
theorem knotPower_neg (l : Fin s → ℤ) : Γ.knotPower v (-l) = -Γ.knotPower v l := by
  simp [knotPower, mulVec_neg]

/-- The exponent of `q` is even in the label. -/
theorem knotExponent_neg (l : Fin s → ℤ) : Γ.knotExponent (-l) = Γ.knotExponent l := by
  simp [knotExponent, mulVec_neg]

/-- The weight is odd in the label. -/
theorem knotWeight_neg (l : Fin s → ℤ) : Γ.knotWeight v (-l) = -Γ.knotWeight v l := by
  simp only [knotWeight, Pi.neg_apply, vertexCoeff_neg, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, (sum_knotDegree_odd Γ v).neg_one_pow, neg_one_mul]

/-- Over two elements a symmetric quadratic form sees only the diagonal. -/
theorem sum_mul_self_eq_diag {N : Matrix (Fin s) (Fin s) (ZMod 2)} (hN : Nᵀ = N)
    (w : Fin s → ZMod 2) : ∑ i, ∑ j, w i * N i j * w j = ∑ i, w i * N i i := by
  classical
  have hsq : ∀ a b : ZMod 2, a * b * a = a * b := by decide
  have hoff : ∑ p : Fin s × Fin s,
      (if p.1 = p.2 then 0 else w p.1 * N p.1 p.2 * w p.2) = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp => ?_)
      (fun p _ => Finset.mem_univ _) (fun p _ => Prod.swap_swap p)
    · rw [Prod.fst_swap, Prod.snd_swap]
      split_ifs with h h'
      · exact add_zero 0
      · exact absurd h.symm h'
      · exact absurd (Eq.symm ‹_›) h
      · rw [show N p.2 p.1 = N p.1 p.2 from congrFun (congrFun hN p.1) p.2]
        exact (congrArg _ (by ring)).trans (CharTwo.add_self_eq_zero _)
    · intro h
      apply hp
      have h' : p.1 = p.2 := congrArg Prod.snd h
      exact if_pos h' 
  rw [← Fintype.sum_prod_type' (f := fun i j => w i * N i j * w j)]
  calc ∑ p : Fin s × Fin s, w p.1 * N p.1 p.2 * w p.2
      = ∑ p : Fin s × Fin s, ((if p.1 = p.2 then 0 else w p.1 * N p.1 p.2 * w p.2) +
          if p.1 = p.2 then w p.1 * N p.1 p.1 else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h : p.1 = p.2
        · rw [if_pos h, if_pos h, zero_add, ← h, hsq]
        · rw [if_neg h, if_neg h, add_zero]
    _ = ∑ i, w i * N i i := by
        rw [Finset.sum_add_distrib, hoff, zero_add, Fintype.sum_prod_type]
        simp

/-- If the linking matrix sends `y` to an odd multiple of a unit vector, then `l · y + yᵀ M y` is
odd for every label `l` of a spinᶜ structure. -/
theorem odd_dotProduct_add {l y : Fin s → ℤ} {d : ℤ} (hl : Γ.IsSpinCLabel l) (hd : Odd d)
    (hy : Γ.linkingMatrix *ᵥ y = Pi.single v d) :
    Odd (l ⬝ᵥ y + y ⬝ᵥ Γ.linkingMatrix *ᵥ y) := by
  classical
  set u : Fin s → ZMod 2 := fun j => (y j : ZMod 2) with hu'
  set M : Matrix (Fin s) (Fin s) (ZMod 2) := Γ.linkingMatrix.map (Int.cast : ℤ → ZMod 2) with hM
  have hMt : Mᵀ = M := by rw [hM, ← transpose_map, (linkingMatrix_isSymm Γ).eq]
  have hu (i : Fin s) : ∑ j, M i j * u j = if i = v then 1 else 0 := by
    have h := congrArg (Int.cast : ℤ → ZMod 2) (congrFun hy i)
    rw [Pi.single_apply, apply_ite (Int.cast : ℤ → ZMod 2), ZMod.intCast_eq_one_iff_odd.2 hd,
      Int.cast_zero] at h
    simpa [mulVec, dotProduct, hu', hM] using h
  have hdeg : ∀ i, (Γ.degree i : ZMod 2) = (∑ j, M i j) + M i i := fun i => by
    rw [← Finset.sum_ite_eq' Finset.univ i (fun _ => M i i) |>.trans (if_pos (Finset.mem_univ _)),
      ← Finset.sum_add_distrib, degree,
      show (Γ.graph.neighborSet i) = ↑(Finset.univ.filter (Γ.graph.Adj i)) by ext; simp,
      Set.ncard_coe_finset, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j i with h | h
    · subst h; simp [CharTwo.add_self_eq_zero]
    · simp [hM, linkingMatrix, h, Ne.symm h]
  refine (ZMod.intCast_eq_one_iff_odd).1 ?_
  calc ((l ⬝ᵥ y + y ⬝ᵥ Γ.linkingMatrix *ᵥ y : ℤ) : ZMod 2)
      = ∑ i, (Γ.degree i : ZMod 2) * u i + ∑ i, ∑ j, u i * M i j * u j := by
        simp only [dotProduct, mulVec, Int.cast_add, Int.cast_sum, Int.cast_mul, hu', hM,
          Finset.mul_sum, mul_assoc, map_apply]
        congr 1
        refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
        simpa using (ZMod.intCast_eq_intCast_iff (l i) (Γ.degree i) 2).2 (hl i)
    _ = ∑ i, ∑ j, M i j * u i := by
        rw [sum_mul_self_eq_diag hMt, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdeg, add_mul, mul_comm (u i), add_assoc, CharTwo.add_self_eq_zero, add_zero,
          Finset.sum_mul]
    _ = 1 := by
        rw [Finset.sum_comm]
        have h (i j : Fin s) : M j i = M i j := congrFun (congrFun hMt i) j
        simp only [h, hu, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The power of `x^{1/2}` at a label is odd. -/
theorem odd_knotPower (hdet : IsUnit Γ.linkingMatrix.det) {l : Fin s → ℤ}
    (hl : Γ.IsKnotLabel v l) : Odd (Γ.knotPower v l) := by
  have h : Γ.linkingMatrix *ᵥ (Γ.linkingMatrix⁻¹ *ᵥ Pi.single v 1) = Pi.single v 1 := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have h1 := odd_dotProduct_add (l := l - Pi.single v 1) (fun i => by
    have h1 := hl i
    rw [knotDegree] at h1
    obtain rfl | h2 := eq_or_ne i v
    · simpa using h1.sub_right 1
    · simpa [h2] using h1) odd_one h
  rwa [h, sub_dotProduct, single_dotProduct, dotProduct_single, one_mul, mul_one, sub_add_cancel,
    dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, (linkingMatrix_isSymm Γ).eq,
    dotProduct_single, mul_one] at h1

variable (Γ v)

/-- **The series of a vertex.**  There is a family with, at `x^{k/2}` and `q^e`, the sum of the
weights of the labels of that power and exponent, times `σ` and shifted by `d₀`. -/
theorem exists_plumbingSeries (hneg : Γ.IsNegativeDefinite) (hdet : IsUnit Γ.linkingMatrix.det)
    (σ d₀ : ℚ) :
    ∃ φ : ℤ → HahnSeries ℚ ℚ, ∀ k e, (φ k).coeff e = σ *
      ∑ᶠ l ∈ {l : Fin s → ℤ | Γ.IsKnotLabel v l ∧ Γ.knotPower v l = k ∧
        Γ.knotExponent l + d₀ = e}, Γ.knotWeight v l := by
  have hwf : ∀ k : ℤ, (Function.support fun e => σ *
      ∑ᶠ l ∈ {l : Fin s → ℤ | Γ.IsKnotLabel v l ∧ Γ.knotPower v l = k ∧
        Γ.knotExponent l + d₀ = e}, Γ.knotWeight v l).IsPWO := by
    intro k
    refine Set.IsWF.isPWO (Set.isWF_iff_no_descending_seq.2 fun g hg hmem => ?_)
    have hfin : ((fun l => Γ.knotExponent l + d₀) ''
        {l | Γ.knotExponent l ≤ g 0 - d₀}).Finite :=
      (finite_knotExponent_le hneg hdet _).image _
    refine (Set.infinite_range_of_injective hg.injective) (hfin.subset ?_)
    rintro _ ⟨j, rfl⟩
    obtain ⟨l, hl, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero (right_ne_zero_of_mul (hmem j))
    refine ⟨l, ?_, hl.2.2⟩
    have := hg.antitone (Nat.zero_le j)
    show Γ.knotExponent l ≤ g 0 - d₀
    linarith [hl.2.2]
  exact ⟨fun k => ⟨_, hwf k⟩, fun k e => rfl⟩

end Graph

end Plumbing
