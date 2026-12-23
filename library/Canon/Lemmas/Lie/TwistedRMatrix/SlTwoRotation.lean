import Canon.Algebra.Lie.BelavinDrinfeld.Triple
import Canon.Lemmas.Lie.NormalisedCasimir
import Canon.Lemmas.Lie.Sl2Roots
import Mathlib.Algebra.Lie.Matrix
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Automorphisms of finite order of `sl₂`

The conjugation of `sl₂` by a diagonal matrix which multiplies `e` by `exp (2 π i / n)`, with the
components of the Casimir tensor for its eigenvalues, and two nilpotent maps: `e ↦ f` and
`e ↦ f ↦ h`.

## Main definitions

* `FurtherNotions.InnerExample.rotation`: the conjugation.
* `FurtherNotions.InnerExample.shift`, `FurtherNotions.InnerExample.chain`: the maps.
-/

noncomputable section

open Module TensorProduct LieAlgebra SpecialLinear Sl2Chevalley

namespace FurtherNotions.InnerExample

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Means over the powers of an automorphism -/

/-- A power of an automorphism on an eigenvector. -/
theorem pow_apply_of_eq_smul {g : Type*} [LieRing g] [LieAlgebra ℂ g] {C : g ≃ₗ⁅ℂ⁆ g} {x : g}
    {ω : ℂ} (hx : C x = ω • x) (k : ℕ) : ((C : g →ₗ[ℂ] g) ^ k) x = ω ^ k • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', End.mul_apply, ih, map_smul, pow_succ, mul_smul]
    exact congrArg _ hx

/-- The mean of the powers of a root of unity. -/
theorem mean_exp {h : ℕ} (hh : h ≠ 0) (m j : ℤ) :
    (h : ℂ)⁻¹ * ∑ k ∈ Finset.range h, Complex.exp (-(2 * Real.pi * Complex.I * j * k / h)) *
      Complex.exp (2 * Real.pi * Complex.I * m / h) ^ k = if (h : ℤ) ∣ m - j then 1 else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp h hh
  set ζ := Complex.exp (2 * Real.pi * Complex.I / h) with hζdef
  have hterm : ∀ k : ℕ, Complex.exp (-(2 * Real.pi * Complex.I * j * k / h)) *
      Complex.exp (2 * Real.pi * Complex.I * m / h) ^ k = (ζ ^ (m - j)) ^ k := fun k ↦ by
    rw [hζdef, ← Complex.exp_int_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [hterm]
  split_ifs with hd
  · rw [(hζ.zpow_eq_one_iff_dvd _).2 hd]
    simp [hh]
  · have h1 : ζ ^ (m - j) ≠ 1 := fun e ↦ hd ((hζ.zpow_eq_one_iff_dvd _).1 e)
    have h2 : (ζ ^ (m - j)) ^ h = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    have h3 := geom_sum_mul (ζ ^ (m - j)) h
    rw [h2, sub_self, mul_eq_zero] at h3
    rw [h3.resolve_right (sub_ne_zero.2 h1), mul_zero]

/-- The mean of a sum of tensors of eigenvectors is the sum of the terms of one degree. -/
theorem mean_rTensor {g : Type*} [LieRing g] [LieAlgebra ℂ g] {C : g ≃ₗ⁅ℂ⁆ g} {h : ℕ} (hh : h ≠ 0)
    {ι : Type*} (s : Finset ι) (x y : ι → g) (m : ι → ℤ)
    (hx : ∀ i ∈ s, C (x i) = Complex.exp (2 * Real.pi * Complex.I * m i / h) • x i) (j : ℤ) :
    (h : ℂ)⁻¹ • ∑ k ∈ Finset.range h, Complex.exp (-(2 * Real.pi * Complex.I * j * k / h)) •
      ((C : g →ₗ[ℂ] g) ^ k).rTensor g (∑ i ∈ s, x i ⊗ₜ[ℂ] y i) =
      ∑ i ∈ s, if (h : ℤ) ∣ m i - j then x i ⊗ₜ[ℂ] y i else 0 := by
  simp only [map_sum, LinearMap.rTensor_tmul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [pow_apply_of_eq_smul (hx i hi), ← TensorProduct.smul_tmul', smul_smul]
  rw [← Finset.sum_smul, ← Finset.mul_sum, mean_exp hh, ite_smul, one_smul, zero_smul]

/-! ### The conjugation -/

/-- A diagonal matrix of order `n`. -/
def turn (n : ℕ) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := !![Complex.exp (2 * Real.pi * Complex.I / n), 0; 0, 1]
  inv := !![(Complex.exp (2 * Real.pi * Complex.I / n))⁻¹, 0; 0, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- The conjugation by a diagonal matrix of order `n`. -/
def rotation (n : ℕ) : sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ sl (Fin 2) ℂ :=
  LieEquiv.ofSubalgebras _ _ (Matrix.lieConj (turn n).val (turn n).invertible) <| by
    have htr : ∀ x, Matrix.lieConj (turn n).val (turn n).invertible x ∈ sl (Fin 2) ℂ ↔
        x ∈ sl (Fin 2) ℂ := fun x ↦ by
      rw [Matrix.lieConj_apply, ← Matrix.coe_units_inv]
      exact Eq.congr_left (Matrix.trace_units_conj (turn n) x)
    refine LieSubalgebra.ext _ _ fun x ↦ (LieSubalgebra.mem_map _ _ _).trans ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact (htr y).2 hy
    · obtain ⟨y, rfl⟩ := (Matrix.lieConj (turn n).val (turn n).invertible).surjective x
      exact ⟨y, (htr y).1 hx, rfl⟩

/-- The entries of an image. -/
theorem rotation_val (n : ℕ) (x : sl (Fin 2) ℂ) : (rotation n x).1 =
    !![x.1 0 0, Complex.exp (2 * Real.pi * Complex.I / n) * x.1 0 1;
      (Complex.exp (2 * Real.pi * Complex.I / n))⁻¹ * x.1 1 0, x.1 1 1] := by
  obtain ⟨y, hy⟩ := x
  refine (Matrix.lieConj_apply _ y _).trans ?_
  rw [← Matrix.coe_units_inv]
  dsimp only
  clear hy
  rw [Matrix.eta_fin_two y]
  simp [turn, mul_right_comm, mul_comm (y 1 0)]

/-- The values on `e`, `f` and `h`. -/
theorem rotation_values (n : ℕ) :
    rotation n (e ℂ) = Complex.exp (2 * Real.pi * Complex.I / n) • e ℂ ∧
      rotation n (f ℂ) = Complex.exp (-(2 * Real.pi * Complex.I / n)) • f ℂ ∧
      rotation n (h ℂ) = h ℂ := by
  refine ⟨?_, ?_, ?_⟩ <;> refine Subtype.ext ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rotation_val, e, f, h, val_single, val_singleSubSingle, Complex.exp_neg]

/-- The root of unity of order two. -/
theorem exp_two : Complex.exp (2 * Real.pi * Complex.I / (2 : ℕ)) = -1 := by
  rw [Nat.cast_ofNat, mul_assoc, mul_div_cancel_left₀ _ two_ne_zero, Complex.exp_pi_mul_I]

/-- The fixed points of the conjugation of order two are the diagonal matrices. -/
theorem rotation_two_eq_self_iff (x : sl (Fin 2) ℂ) : rotation 2 x = x ↔ x ∈ cartan ℂ := by
  rw [mem_cartan_iff, Subtype.ext_iff, rotation_val, exp_two]
  constructor
  · intro h
    have e1 := congrFun (congrFun h 0) 1
    have e2 := congrFun (congrFun h 1) 0
    norm_num at e1 e2
    exact ⟨self_eq_neg.1 e1.symm, self_eq_neg.1 e2.symm⟩
  · rintro ⟨h1, h2⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2]

/-- The vectors `e` and `f` of degree one generate. -/
theorem lieSpan_rotation_two : LieSubalgebra.lieSpan ℂ (sl (Fin 2) ℂ)
    {x | rotation 2 x = Complex.exp (2 * Real.pi * Complex.I / (2 : ℕ)) • x} = ⊤ := by
  obtain ⟨he, hf, -⟩ := rotation_values 2
  refine eq_top_of_mem ℂ (LieSubalgebra.subset_lieSpan he) (LieSubalgebra.subset_lieSpan ?_)
  rw [Complex.exp_neg, exp_two, inv_neg, inv_one] at hf
  rwa [Set.mem_ofPred_eq, exp_two]

/-- The components of the Casimir tensor. -/
theorem mean_rotation {n : ℕ} (hn : n ≠ 0) (j : ℤ) :
    (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, Complex.exp (-(2 * Real.pi * Complex.I * j * k / n)) •
      ((rotation n : sl (Fin 2) ℂ →ₗ[ℂ] sl (Fin 2) ℂ) ^ k).rTensor (sl (Fin 2) ℂ)
        (casimirTensor (traceForm ℂ)) =
      (if (n : ℤ) ∣ 1 - j then e ℂ ⊗ₜ[ℂ] f ℂ else 0) +
        (if (n : ℤ) ∣ -1 - j then f ℂ ⊗ₜ[ℂ] e ℂ else 0) +
        if (n : ℤ) ∣ 0 - j then (2⁻¹ : ℂ) • (h ℂ ⊗ₜ[ℂ] h ℂ) else 0 := by
  obtain ⟨h1, h2, h3⟩ := rotation_values n
  have ht : casimirTensor (traceForm ℂ) =
      ∑ i, ![e ℂ, f ℂ, (2⁻¹ : ℂ) • h ℂ] i ⊗ₜ[ℂ] ![f ℂ, e ℂ, h ℂ] i := by
    rw [casimirTensor_traceForm, Fin.sum_univ_three]
    simp [TensorProduct.smul_tmul']
  rw [ht, mean_rTensor (C := rotation n) hn _ _ _ ![1, -1, 0] (fun i _ ↦ by
    fin_cases i
    · simpa using h1
    · simpa [neg_div] using h2
    · simp [h3]), Fin.sum_univ_three]
  simp [TensorProduct.smul_tmul']
  rfl

/-! ### Two nilpotent maps -/

/-- The map that sends `e` to `f` and is zero on `f` and `h`. -/
def shift : End ℂ (sl (Fin 2) ℂ) :=
  (Matrix.entryLinearMap ℂ ℂ 0 1 ∘ₗ (sl (Fin 2) ℂ).incl.toLinearMap).smulRight (f ℂ)

/-- The values on `e`, `f` and `h`. -/
theorem shift_values : shift (e ℂ) = f ℂ ∧ shift (f ℂ) = 0 ∧ shift (h ℂ) = 0 := by
  simp [shift, e, f, h, val_single, val_singleSubSingle]

/-- The map has square zero. -/
theorem shift_sq : shift ^ 2 = 0 := LinearMap.ext fun x ↦ by
  change shift (x.1 0 1 • f ℂ) = 0
  rw [map_smul, shift_values.2.1, smul_zero]

/-- The sum of the positive powers of the map is the map. -/
theorem finsum_shift_pow : ∑ᶠ k : ℕ, shift ^ (k + 1) = shift := by
  rw [finsum_eq_single _ 0 fun k hk ↦ ?_, zero_add, pow_one]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.succ_eq_add_one, add_assoc, pow_add, shift_sq, mul_zero]

/-- The map that sends `e` to `f`, `f` to `h` and `h` to zero. -/
def chain : End ℂ (sl (Fin 2) ℂ) :=
  shift + (Matrix.entryLinearMap ℂ ℂ 1 0 ∘ₗ (sl (Fin 2) ℂ).incl.toLinearMap).smulRight (h ℂ)

/-- The values on `e`, `f` and `h`. -/
theorem chain_values : chain (e ℂ) = f ℂ ∧ chain (f ℂ) = h ℂ ∧ chain (h ℂ) = 0 := by
  obtain ⟨h1, h2, h3⟩ := shift_values
  simp [chain, h1, h2, h3, e_val, f_val, h_val]

/-- The sum of the positive powers of the map is its sum with its square. -/
theorem finsum_chain_pow : ∑ᶠ k : ℕ, chain ^ (k + 1) = chain + chain ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := chain_values
  have h0 : chain ^ 3 = 0 := LinearMap.ext fun x ↦ by
    change chain (chain (chain x)) = 0
    rw [decomp ℂ x]
    simp [h1, h2, h3]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 2) _ fun k hk ↦ ?_, Finset.sum_range_succ,
    Finset.sum_range_one, zero_add, pow_one]
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hk2
  exact hk (pow_eq_zero_of_le (by omega) h0)

/-! ### Weights and coefficients -/

/-- The weight of `e`: the linear form on the diagonal matrices with the value two at `h`. -/
def weight : Dual ℂ (cartan ℂ) :=
  (2 : ℂ) • Matrix.entryLinearMap ℂ ℂ 0 0 ∘ₗ (sl (Fin 2) ℂ).incl.toLinearMap ∘ₗ
    (cartan ℂ).incl.toLinearMap

/-- The vectors `e` and `f` have degree one for the conjugation of order two. -/
theorem mem_weight :
    e ℂ ∈ End.eigenspace (rotation 2 : sl (Fin 2) ℂ →ₗ[ℂ] sl (Fin 2) ℂ)
        (Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) / (2 : ℕ))) ⊓
          ⨅ a : cartan ℂ, End.eigenspace (ad ℂ (sl (Fin 2) ℂ) a) (weight a) ∧
      f ℂ ∈ End.eigenspace (rotation 2 : sl (Fin 2) ℂ →ₗ[ℂ] sl (Fin 2) ℂ)
        (Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) / (2 : ℕ))) ⊓
          ⨅ a : cartan ℂ, End.eigenspace (ad ℂ (sl (Fin 2) ℂ) a) ((-weight) a) := by
  obtain ⟨he, hf, -⟩ := rotation_values 2
  have hw : ∀ a : cartan ℂ, weight a = 2 * a.1.1 0 0 := fun _ ↦ rfl
  have ha : ∀ a : cartan ℂ, (a : sl (Fin 2) ℂ) = a.1.1 0 0 • h ℂ := fun a ↦
    congrArg Subtype.val (eq_smul_hCartan ℂ a)
  simp only [Submodule.mem_inf, Submodule.mem_iInf, End.mem_eigenspace_iff, Int.cast_one, mul_one,
    exp_two]
  refine ⟨⟨he.trans (by rw [exp_two]), fun a ↦ ?_⟩, hf.trans ?_, fun a ↦ ?_⟩
  · rw [ad_apply, ha, smul_lie, lie_h_e, hw, smul_smul, mul_comm]
  · rw [Complex.exp_neg, exp_two, inv_neg, inv_one]
  · rw [ad_apply, ha, smul_lie, lie_h_f, LinearMap.neg_apply, hw, smul_neg, smul_smul, mul_comm,
      neg_smul]

/-- The vectors `e` and `f` are not zero. -/
theorem e_ne_zero : e ℂ ≠ 0 ∧ f ℂ ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [h] using (e_val ℂ).2.1
  · simpa [h] using (f_val ℂ).2.2

/-- The weights of `e` and `f` differ. -/
theorem neg_weight_ne : -weight ≠ weight := fun h ↦ by
  have h1 : -(2 * (hCartan ℂ).1.1 0 0) = 2 * (hCartan ℂ).1.1 0 0 :=
    LinearMap.congr_fun h (hCartan ℂ)
  rw [hCartan_val] at h1
  norm_num at h1

/-- There is a triple that sends a given label to another of the same length. -/
theorem exists_triple {V ι : Type*} [AddCommGroup V] [Module ℂ V] {B : LinearMap.BilinForm ℂ V}
    {φ : ι → V} {a b : ι} (hne : b ≠ a) (h : B (φ b) (φ b) = B (φ a) (φ a)) :
    ∃ T : BelavinDrinfeldTriple B φ, T.source = {a} ∧ T.target = {b} := by
  refine ⟨⟨{a}, {b}, Equiv.ofUnique _ _, ?_, fun γ ↦ ⟨0, fun _ ↦ γ, rfl, fun j ↦ j.elim0, ?_⟩⟩,
    rfl, rfl⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain rfl := Finset.mem_singleton.1 hx
    obtain rfl := Finset.mem_singleton.1 hy
    exact h
  · exact fun h ↦ hne (Finset.mem_singleton.1 h)

/-- The product of an entry of the first leg and an entry of the second. -/
def entry (i j k l : Fin 2) : sl (Fin 2) ℂ ⊗[ℂ] sl (Fin 2) ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map
    (Matrix.entryLinearMap ℂ ℂ i j ∘ₗ (sl (Fin 2) ℂ).incl.toLinearMap)
    (Matrix.entryLinearMap ℂ ℂ k l ∘ₗ (sl (Fin 2) ℂ).incl.toLinearMap)

/-- The value on a pure tensor. -/
theorem entry_tmul (i j k l : Fin 2) (x y : sl (Fin 2) ℂ) :
    entry i j k l (x ⊗ₜ y) = x.1 i j * y.1 k l :=
  rfl

end FurtherNotions.InnerExample

end
