import Canon.Lemmas.Lie.TrigonometricRMatrix.AffineCoordinates
import Canon.Lemmas.Lie.TrigonometricRMatrix.TripleOperator

/-!
# The grading by heights modulo the period

The part of degree `n` of the grading by heights modulo `height θ + 1` is the sum of the weight
spaces of the integer combinations of the labels of the extended diagram with coefficient sum `n`.

## Main results

* `LieAlgebra.BelavinDrinfeld.rootSpace_labelSum_le_heightPart`,
  `LieAlgebra.BelavinDrinfeld.heightPart_induction`: the parts through coordinates.
* `LieAlgebra.BelavinDrinfeld.isPeriodicGrading_heightPart`: it is a periodic grading.
-/

noncomputable section

open Module LieModule
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}
  {B : LinearMap.BilinForm ℂ g}

/-- An invariant form pairs two weight spaces only when the weights cancel. -/
theorem form_eq_zero_of_add_ne_zero (hB_inv : B.lieInvariant g) {μ ν : H → ℂ} {x y : g}
    (hx : x ∈ rootSpace H μ) (hy : y ∈ rootSpace H ν) (h : μ + ν ≠ 0) : B x y = 0 := by
  by_cases hμ : x = 0
  · simp [hμ]
  by_cases hν : y = 0
  · simp [hν]
  obtain ⟨t, ht⟩ := Function.ne_iff.mp h
  let χ : Weight ℂ H g := ⟨μ, fun hb ↦ hμ (by rwa [rootSpace, hb, LieSubmodule.mem_bot] at hx)⟩
  let ψ : Weight ℂ H g := ⟨ν, fun hb ↦ hν (by rwa [rootSpace, hb, LieSubmodule.mem_bot] at hy)⟩
  have hx' : ⁅(t : g), x⁆ = μ t • x := lie_eq_smul_of_mem_rootSpace (α := χ) hx t
  have hy' : ⁅(t : g), y⁆ = ν t • y := lie_eq_smul_of_mem_rootSpace (α := ψ) hy t
  have h1 := hB_inv (t : g) x y
  rw [hx', hy', map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at h1
  exact (mul_eq_zero.mp (by linear_combination h1 : (μ t + ν t) * B x y = 0)).resolve_left ht

theorem mem_rootSpace_labelSum_add {c d : Option b.support → ℤ} {x y : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ))
    (hy : y ∈ rootSpace H (labelSum b θ d : H → ℂ)) :
    ⁅x, y⁆ ∈ rootSpace H (labelSum b θ (c + d) : H → ℂ) := by
  rw [labelSum_add]
  exact lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy

/-- Induction over a part of the grading by coordinates. -/
theorem heightPart_induction (hθ : ∀ β : H.root, b.height β ≤ b.height θ) {n : ℤ} {p : g → Prop}
    (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hmem : ∀ (c : Option b.support → ℤ) (x : g), ∑ o, c o = n →
      x ∈ rootSpace H (labelSum b θ c : H → ℂ) → p x)
    {x : g} (hx : x ∈ heightPart b (extendedPeriod b θ) n) : p x := by
  have h1 := one_le_height_highest hθ
  have hN : (extendedPeriod b θ : ℤ) = b.height θ + 1 := by simp [extendedPeriod]; omega
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  clear hx
  refine hadd u v ?_ ?_
  · by_cases hd : (extendedPeriod b θ : ℤ) ∣ n
    · obtain ⟨m, rfl⟩ := hd
      rw [iSup_pos (Dvd.intro m rfl)] at hu
      refine hmem (fun o ↦ o.elim m fun j ↦ m * rootCoef b θ j) u ?_ ?_
      · rw [Fintype.sum_option, hN, height_eq_sum_rootCoef b θ]
        simp [← Finset.mul_sum]
        ring
      · rw [labelSum_eq, root_eq_sum_simpleRoot (b := b) θ]
        simp only [Option.elim_some, Option.elim_none, mul_smul, ← Finset.smul_sum, sub_self]
        change u ∈ rootSpace H (0 : H → ℂ)
        rwa [rootSpace_zero_eq]
    · rw [iSup_neg hd] at hu
      rw [(Submodule.mem_bot ℂ).mp hu]
      exact h0
  · induction hv using Submodule.iSup_induction' with
    | zero => exact h0
    | add y z _ _ hy hz => exact hadd y z hy hz
    | mem β y hy =>
      obtain ⟨⟨β, k, hk⟩, rfl⟩ : ∃ q, q = β := ⟨β, rfl⟩
      obtain ⟨c, -, hc, hsum⟩ := exists_labelCoeff (b := b) (θ := θ) β (-k)
      refine hmem c y ?_ (by rw [hc]; exact hy)
      rw [hsum, ← hN]
      linarith

variable (hθ : ∀ β : H.root, b.height β ≤ b.height θ)
include hθ

theorem extendedPeriod_cast : (extendedPeriod b θ : ℤ) = b.height θ + 1 := by
  have := one_le_height_highest hθ
  simp [extendedPeriod]
  omega

/-- The weight space of coefficients with sum `n` lies in degree `n`. -/
theorem rootSpace_labelSum_le_heightPart {c : Option b.support → ℤ} {n : ℤ}
    (hc : ∑ o, c o = n) {x : g} (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) :
    x ∈ heightPart b (extendedPeriod b θ) n := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact zero_mem _
  by_cases h0 : labelSum b θ c = 0
  · obtain ⟨a, -, ha, hca⟩ := exists_eq_mul_of_labelSum_eq_zero hθ h0
    refine Submodule.mem_sup_left ?_
    rw [iSup_pos ⟨c none, by rw [← hc, Finset.sum_congr rfl fun o _ ↦ hca o, ← Finset.mul_sum, ha,
      extendedPeriod_cast hθ, mul_comm]⟩]
    rw [h0] at hx
    change x ∈ rootSpace H (0 : H → ℂ) at hx
    rwa [rootSpace_zero_eq] at hx
  let χ : Weight ℂ H g := ⟨_, fun hb ↦ hx0 (by rwa [rootSpace, hb, LieSubmodule.mem_bot] at hx)⟩
  have hχ : χ.IsNonZero := fun e ↦ h0 (DFunLike.coe_injective e)
  set β : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
  obtain ⟨c', hnone, hc', hsum⟩ := exists_labelCoeff (b := b) (θ := θ) β (c none)
  obtain rfl : c = c' := labelCoeff_eq_of_none hθ (hc' ▸ DFunLike.coe_injective rfl) hnone.symm
  refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨β, -(c none), ?_⟩ hx)
  rw [← hc, hsum, extendedPeriod_cast hθ]
  ring

/-- The grading by heights modulo the period is periodic and compatible with the form. -/
theorem isPeriodicGrading_heightPart (hB_inv : B.lieInvariant g) :
    IsPeriodicGrading B (extendedPeriod b θ) (heightPart b (extendedPeriod b θ)) where
  ne_zero := Nat.succ_ne_zero _
  add_period n := by
    refine le_antisymm (sup_le_sup ?_ ?_) (sup_le_sup ?_ ?_)
    · exact iSup_le fun h ↦ le_iSup_of_le ((dvd_add_left (dvd_refl _)).mp h) le_rfl
    · exact iSup_le fun β ↦ le_iSup (fun β : {β : H.root //
        (extendedPeriod b θ : ℤ) ∣ b.height β - n} ↦ (rootSpace H β.1.1).toSubmodule)
          ⟨β.1, by simpa [sub_sub, sub_add] using dvd_add β.2 (dvd_refl (extendedPeriod b θ : ℤ))⟩
    · exact iSup_le fun h ↦ le_iSup_of_le (dvd_add h (dvd_refl _)) le_rfl
    · exact iSup_le fun β ↦ le_iSup (fun β : {β : H.root //
        (extendedPeriod b θ : ℤ) ∣ b.height β - (n + extendedPeriod b θ)} ↦
          (rootSpace H β.1.1).toSubmodule)
        ⟨β.1, by rw [← sub_sub]; exact dvd_sub β.2 (dvd_refl _)⟩
  iSup_eq_top := by
    refine eq_top_iff.mpr fun x hxT ↦ ?_
    clear hxT
    have hx : x ∈ ⨆ χ : Weight ℂ H g, (genWeightSpace g (χ : H → ℂ) : Submodule ℂ g) := by
      rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top']; trivial
    induction hx using Submodule.iSup_induction' with
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | mem χ y hy =>
      by_cases hχ : χ.IsZero
      · refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_sup_left ?_)
        rw [iSup_pos (dvd_zero _)]
        rw [hχ.eq] at hy
        change y ∈ rootSpace H 0 at hy
        rwa [rootSpace_zero_eq] at hy
      · let β : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
        exact Submodule.mem_iSup_of_mem (b.height β) (Submodule.mem_sup_right
          (Submodule.mem_iSup_of_mem ⟨β, by simp⟩ hy))
  lie_mem {m n x y} hx hy := by
    refine heightPart_induction hθ (p := fun z ↦ ⁅z, y⁆ ∈ heightPart b (extendedPeriod b θ) (m + n))
      (by simp) (fun u v hu hv ↦ by rw [add_lie]; exact add_mem hu hv) (fun c u hc hu ↦ ?_) hx
    refine heightPart_induction hθ (p := fun z ↦ ⁅u, z⁆ ∈ heightPart b (extendedPeriod b θ) (m + n))
      (by simp) (fun v w hv hw ↦ by rw [lie_add]; exact add_mem hv hw) (fun d v hd hv ↦ ?_) hy
    refine rootSpace_labelSum_le_heightPart hθ ?_ (mem_rootSpace_labelSum_add hu hv)
    simp [Finset.sum_add_distrib, hc, hd]
  form_eq_zero {m n x y} hmn hx hy := by
    refine heightPart_induction hθ (p := fun z ↦ B z y = 0)
      (by simp) (fun u v hu hv ↦ by simp [hu, hv]) (fun c u hc hu ↦ ?_) hx
    refine heightPart_induction hθ (p := fun z ↦ B u z = 0)
      (by simp) (fun v w hv hw ↦ by simp [hv, hw]) (fun d v hd hv ↦ ?_) hy
    refine form_eq_zero_of_add_ne_zero hB_inv hu hv fun h ↦ hmn ?_
    have h0 : labelSum b θ (c + d) = 0 := by
      rw [labelSum_add]
      exact DFunLike.coe_injective h
    obtain ⟨a, -, ha, hcd⟩ := exists_eq_mul_of_labelSum_eq_zero hθ h0
    refine ⟨(c + d) none, ?_⟩
    rw [← hc, ← hd, ← Finset.sum_add_distrib, show ∑ o, (c o + d o) = ∑ o, (c + d) none * a o from
      Finset.sum_congr rfl fun o _ ↦ hcd o, ← Finset.mul_sum, ha, extendedPeriod_cast hθ, mul_comm]

/-- The part of degree zero is the Cartan subalgebra. -/
theorem heightPart_zero : heightPart b (extendedPeriod b θ) 0 = H.toSubmodule := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · refine heightPart_induction hθ (p := fun z ↦ z ∈ H) (zero_mem _) (fun _ _ ↦ add_mem)
      (fun c z hc hz ↦ ?_) hx
    by_cases hz0 : z = 0
    · rw [hz0]; exact zero_mem _
    rw [labelCoeff_eq_zero_of_sum_eq_zero hθ hz hz0 hc, labelSum_zero] at hz
    change z ∈ rootSpace H (0 : H → ℂ) at hz
    rwa [rootSpace_zero_eq] at hz
  · exact le_sup_of_le_left (le_iSup_of_le (dvd_zero _) le_rfl)

end LieAlgebra.BelavinDrinfeld

end
