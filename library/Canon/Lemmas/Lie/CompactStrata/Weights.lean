/-
Weights of the maximal torus of a compact form.
-/
import Canon.Lemmas.Lie.CompactStrata.Normalizer
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Weights of the torus

A weight is given by its values `c : ι → ℤ` at the simple coroots.  Its character is
`z ↦ exp (2 π i ∑ z j c j)`, the characters of distinct weights are independent, and the invariant
form gives the weights a norm with finite balls.  If a weight pairs
nonpositively with a combination of roots, it is shorter than the weight before adding it.

## Main results

* `LieStrata.eq_of_weightCharacter_sum_eq`: independence of the characters.
* `LieStrata.IsCompactFrame.finite_weightNorm_le`: finite balls.
* `LieStrata.IsCompactFrame.weightNorm_add_lt`: the comparison of norms.
-/

open Module LieAlgebra

noncomputable section

namespace LieStrata

variable {ι : Type*} [Fintype ι]

/-- The linear form of a weight on the coordinates of the torus. -/
def weightForm (c : ι → ℤ) : Dual ℝ (ι → ℝ) where
  toFun z := ∑ j, z j * (c j : ℝ)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum, mul_assoc]

/-- The value of the form of a weight. -/
theorem weightForm_apply (c : ι → ℤ) (z : ι → ℝ) : weightForm c z = ∑ j, z j * (c j : ℝ) := rfl

/-- The form of a sum of weights. -/
theorem weightForm_add (c d : ι → ℤ) : weightForm (c + d) = weightForm c + weightForm d := by
  ext z
  simp [weightForm_apply, mul_add, Finset.sum_add_distrib]

/-- The form of the zero weight. -/
theorem weightForm_zero : weightForm (0 : ι → ℤ) = 0 := by
  ext z
  simp [weightForm_apply]

/-- The value at a unit vector is the entry. -/
theorem weightForm_single [DecidableEq ι] (c : ι → ℤ) (j : ι) :
    weightForm c (Pi.single j 1) = c j := by
  simp [weightForm_apply, Pi.single_apply]

/-- A weight is determined by its form. -/
theorem weightForm_injective : Function.Injective (weightForm (ι := ι)) := fun c d h => by
  classical
  funext j
  have h1 := LinearMap.congr_fun h (Pi.single j 1)
  rw [weightForm_single, weightForm_single] at h1
  exact_mod_cast h1

/-- The character of a weight on the coordinates of the torus. -/
def weightCharacter (c : ι → ℤ) (z : ι → ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (weightForm c z : ℂ))

/-- A character is multiplicative. -/
theorem weightCharacter_add_apply (c : ι → ℤ) (z w : ι → ℝ) :
    weightCharacter c (z + w) = weightCharacter c z * weightCharacter c w := by
  rw [weightCharacter, weightCharacter, weightCharacter, ← Complex.exp_add, map_add]
  push_cast
  ring_nf

/-- The character of a sum of weights. -/
theorem weightCharacter_add (c d : ι → ℤ) (z : ι → ℝ) :
    weightCharacter (c + d) z = weightCharacter c z * weightCharacter d z := by
  rw [weightCharacter, weightCharacter, weightCharacter, ← Complex.exp_add, weightForm_add,
    LinearMap.add_apply]
  push_cast
  ring_nf

/-- The character at zero is one. -/
theorem weightCharacter_apply_zero (c : ι → ℤ) : weightCharacter c (0 : ι → ℝ) = 1 := by
  simp [weightCharacter]

/-- A weight is determined by its character. -/
theorem weightCharacter_injective : Function.Injective (weightCharacter (ι := ι)) := by
  classical
  intro c d h
  refine funext fun j => ?_
  by_contra hne
  have hd : (c j : ℝ) - d j ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
  set z : ι → ℝ := (1 / (2 * ((c j : ℝ) - d j))) • Pi.single j 1 with hz
  have h2 : weightForm c z - weightForm d z = 1 / 2 := by
    rw [hz, map_smul, map_smul, smul_eq_mul, smul_eq_mul, weightForm_single, weightForm_single,
      ← mul_sub]
    field_simp
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrFun h z)
  have h3 : (weightForm c z : ℂ) = weightForm d z + k :=
    mul_left_cancel₀ Complex.two_pi_I_ne_zero (by rw [hk]; ring)
  have h4 : (2 : ℝ) * k = 1 := by
    have : weightForm c z = weightForm d z + k := by exact_mod_cast h3
    linarith
  have h5 : 2 * k = 1 := by exact_mod_cast h4
  omega

/-- **The characters of distinct weights are independent.** -/
theorem eq_of_weightCharacter_sum_eq {g g' : (ι → ℤ) →₀ ℤ}
    (h : ∀ z, g.sum (fun c a => (a : ℂ) * weightCharacter c z) =
      g'.sum fun c a => (a : ℂ) * weightCharacter c z) : g = g' := by
  classical
  let ev : (ι → ℤ) → (Multiplicative (ι → ℝ) →* ℂ) := fun c =>
    { toFun := fun z => weightCharacter c z.toAdd
      map_one' := weightCharacter_apply_zero c
      map_mul' := fun z w => by rw [toAdd_mul, weightCharacter_add_apply] }
  have hev : Function.Injective ev := fun c d h =>
    weightCharacter_injective (funext fun z => DFunLike.congr_fun h (Multiplicative.ofAdd z))
  have hind := (linearIndependent_monoidHom (Multiplicative (ι → ℝ)) ℂ).comp ev hev
  set s := g.support ∪ g'.support
  have h0 : ∀ c ∈ s, ((g c : ℂ) - g' c) = 0 := by
    refine linearIndependent_iff'.1 hind s (fun c => (g c : ℂ) - g' c) (funext fun z => ?_)
    have h1 := h z.toAdd
    rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (by simp),
      Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (by simp), ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply]
    refine Eq.trans ?_ h1
    exact Finset.sum_congr rfl fun c _ => sub_mul _ _ _
  ext c
  by_cases hc : c ∈ s
  · exact_mod_cast sub_eq_zero.1 (h0 c hc)
  · simp only [s, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hc
    rw [hc.1, hc.2]

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  {b : LieAlgebra.Basis ι H}

variable (b) in
/-- The values at the simple coroots of an element of the root lattice. -/
def rootWeight (δ : ι → ℤ) : ι → ℤ := fun j => ∑ i, δ i * b.A i j

/-- The form of a root as a weight. -/
theorem weightForm_rootWeight (δ : ι → ℤ) : weightForm (rootWeight b δ) = rootForm b δ :=
  LinearMap.ext fun _ => rfl

/-- The values of a sum. -/
theorem rootWeight_add (δ β : ι → ℤ) : rootWeight b (δ + β) = rootWeight b δ + rootWeight b β := by
  funext j
  simp [rootWeight, add_mul, Finset.sum_add_distrib]

namespace IsCompactFrame

variable [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] {n : Type*} [Fintype n]
  [DecidableEq n] {G : Submonoid (Matrix n n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {τ : L →ₛₗ[starRingEnd ℂ] L} (hF : IsCompactFrame G φ b τ)

/-- The invariant form is nondegenerate. -/
theorem nondegenerate_form : hF.alcoveSystem.form.Nondegenerate := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
  · by_contra h
    exact (hF.alcoveSystem.form_pos x h).ne' (hx x)

/-- The vector of a weight. -/
def weightVec (c : ι → ℤ) : ι → ℝ :=
  (LinearMap.BilinForm.toDual hF.alcoveSystem.form hF.nondegenerate_form).symm (weightForm c)

/-- The defining property of the vector of a weight. -/
theorem form_weightVec (c : ι → ℤ) (z : ι → ℝ) :
    hF.alcoveSystem.form (hF.weightVec c) z = weightForm c z := by
  rw [weightVec, ← LinearMap.BilinForm.toDual_def hF.nondegenerate_form,
    LinearEquiv.apply_symm_apply]

/-- A vector with the property is the vector of the weight. -/
theorem eq_weightVec {c : ι → ℤ} {v : ι → ℝ}
    (h : ∀ z, hF.alcoveSystem.form v z = weightForm c z) : v = hF.weightVec c := by
  rw [weightVec, LinearEquiv.eq_symm_apply]
  exact LinearMap.ext fun z => by rw [LinearMap.BilinForm.toDual_def]; exact h z

/-- The vector of a sum. -/
theorem weightVec_add (c d : ι → ℤ) :
    hF.weightVec (c + d) = hF.weightVec c + hF.weightVec d := by
  simp only [weightVec, weightForm_add, map_add]

/-- The squared norm of a weight. -/
def weightNorm (c : ι → ℤ) : ℝ :=
  hF.alcoveSystem.form (hF.weightVec c) (hF.weightVec c)

/-- The norm of a sum. -/
theorem weightNorm_add (c d : ι → ℤ) :
    hF.weightNorm (c + d) = hF.weightNorm c + 2 * hF.alcoveSystem.form (hF.weightVec c)
      (hF.weightVec d) + hF.weightNorm d := by
  simp only [weightNorm, weightVec_add, map_add, LinearMap.add_apply]
  rw [hF.alcoveSystem.form_comm (hF.weightVec d) (hF.weightVec c)]
  ring

/-- **The balls of the norm contain finitely many weights.** -/
theorem finite_weightNorm_le (r : ℝ) : {c : ι → ℤ | hF.weightNorm c ≤ r}.Finite := by
  obtain ⟨a, ha, hpos⟩ := hF.alcoveSystem.exists_pos_le_form
  let T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    LinearMap.pi fun j => hF.alcoveSystem.form.flip (Pi.single j 1)
  let T' := LinearMap.toContinuousLinearMap T
  set M : ℝ := ‖T'‖ * Real.sqrt (r / a)
  refine ((Set.Finite.pi fun _ : ι => (Set.finite_Icc (-⌈M⌉) ⌈M⌉))).subset fun c hc j _ => ?_
  have h1 : ‖hF.weightVec c‖ ≤ Real.sqrt (r / a) := by
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀ ha).2 ?_)
    have := hpos (hF.weightVec c)
    have : hF.weightNorm c ≤ r := hc
    rw [weightNorm] at this
    nlinarith
  have h2 : |(c j : ℝ)| ≤ M := by
    calc |(c j : ℝ)| = ‖T (hF.weightVec c) j‖ := by
          rw [Real.norm_eq_abs, show T (hF.weightVec c) j =
            hF.alcoveSystem.form (hF.weightVec c) (Pi.single j 1) from rfl, form_weightVec,
            weightForm_single]
      _ ≤ ‖T' (hF.weightVec c)‖ := norm_le_pi_norm (T (hF.weightVec c)) j
      _ ≤ ‖T'‖ * ‖hF.weightVec c‖ := T'.le_opNorm _
      _ ≤ M := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  have := Int.le_ceil M
  exact ⟨by exact_mod_cast (show ((-⌈M⌉ : ℤ) : ℝ) ≤ c j by push_cast; linarith),
    by exact_mod_cast (h4.trans this)⟩

/-- An element of `W` carries a weight to a weight. -/
theorem exists_weight_comp {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} (hA : A ∈ hF.alcoveSystem.weyl)
    (c : ι → ℤ) : ∃ d : ι → ℤ, weightForm d = (weightForm c).comp A.toLinearMap := by
  have hint : ∀ j, ∃ k : ℤ, weightForm c (A (Pi.single j 1)) = k := fun j => by
    choose k hk using hF.alcoveSystem.apply_integral A hA (Pi.single j 1) fun i =>
      ⟨if i = j then 1 else 0, by simp [Pi.single_apply]⟩
    exact ⟨∑ i, k i * c i, by simp [weightForm_apply, hk]⟩
  choose d hd using hint
  refine ⟨d, LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single, LinearEquiv.coe_coe,
    weightForm_single, hd]

/-- Elements of `W` preserve the norm. -/
theorem weightNorm_comp {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} (hA : A ∈ hF.alcoveSystem.weyl)
    {c d : ι → ℤ} (h : weightForm d = (weightForm c).comp A.toLinearMap) :
    hF.weightVec d = A.symm (hF.weightVec c) ∧ hF.weightNorm d = hF.weightNorm c := by
  have hA' : A.symm ∈ hF.alcoveSystem.weyl := inv_mem hA
  have h1 : A.symm (hF.weightVec c) = hF.weightVec d := hF.eq_weightVec fun z => by
    rw [hF.alcoveSystem.form_symm_apply hA', LinearEquiv.symm_symm, form_weightVec, h]
    rfl
  exact ⟨h1.symm, by rw [weightNorm, ← h1, hF.alcoveSystem.form_apply _ hA', weightNorm]⟩

/-- The form of the vector of a root and a weight. -/
theorem form_weightVec_rootWeight {β : ι → ℤ} (hβ : rootForm b β ∈ hF.alcoveSystem.roots)
    (c : ι → ℤ) :
    hF.alcoveSystem.form (hF.weightVec c) (hF.weightVec (rootWeight b β)) =
      2 / hF.alcoveSystem.form (hF.alcoveSystem.coroot (rootForm b β))
        (hF.alcoveSystem.coroot (rootForm b β)) *
      weightForm c (hF.alcoveSystem.coroot (rootForm b β)) := by
  set γ := hF.alcoveSystem.coroot (rootForm b β) with hγ
  have hγ0 : 0 < hF.alcoveSystem.form γ γ := hF.alcoveSystem.form_coroot_pos hβ
  have hv : (2 / hF.alcoveSystem.form γ γ) • γ = hF.weightVec (rootWeight b β) :=
    hF.eq_weightVec fun z => by
      rw [map_smul, LinearMap.smul_apply, hF.alcoveSystem.form_comm γ z,
        hF.alcoveSystem.form_coroot _ hβ z, ← hγ, weightForm_rootWeight, smul_eq_mul]
      field_simp
  rw [← hv, map_smul, smul_eq_mul, form_weightVec]

/-- **The comparison of norms.**  If two weights differ by a combination of roots that pairs
nonpositively with the second, the first is longer. -/
theorem weightNorm_add_lt {c : ι → ℤ} {δ : ι → ℤ} (hδ : δ ≠ 0)
    (h : hF.alcoveSystem.form (hF.weightVec (c + rootWeight b δ))
      (hF.weightVec (rootWeight b δ)) ≤ 0) :
    hF.weightNorm (c + rootWeight b δ) < hF.weightNorm c := by
  rw [weightVec_add, map_add, LinearMap.add_apply] at h
  rw [weightNorm_add]
  have h3 : 0 < hF.weightNorm (rootWeight b δ) := hF.alcoveSystem.form_pos _ fun h => by
    refine hδ (rootForm_injective (b := b) ?_)
    rw [← weightForm_rootWeight, ← weightForm_rootWeight]
    refine LinearMap.ext fun z => ?_
    rw [← hF.form_weightVec, h, map_zero, LinearMap.zero_apply]
    simp [weightForm_apply, rootWeight]
  unfold weightNorm at h3 ⊢
  linarith

end IsCompactFrame

end LieStrata
