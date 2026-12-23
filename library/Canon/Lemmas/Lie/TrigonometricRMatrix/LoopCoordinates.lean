import Canon.Lemmas.Lie.HighestWeightMaximalSubmodule
import Canon.Lemmas.Lie.SimpleInvariantForm
import Canon.Lemmas.Lie.TrigonometricRMatrix.HeightGrading
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopLabels
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopThreshold

/-!
# Coordinates in a framed family with standard levels

A weight vector with integer coordinates on the labels lies in the degree of the coordinates. The
family has the generalised eigenvalue zero on it when the sum of the coordinates is negative. An
element of the Cartan subalgebra measures the difference of the two degrees of coordinates.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsLevelFrame.mem_coord`,
  `LieAlgebra.BelavinDrinfeld.IsLevelFrame.mem_zero_of_sum_neg`: coordinates and the family.
* `LieAlgebra.BelavinDrinfeld.IsLevelFrame.exists_regrading_element`: the regrading element.
-/

noncomputable section

open Module Module.End LieModule
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}
  {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
  {N : ℕ} {V : ℤ → Submodule ℂ g} {F : ℤ → Module.End ℂ g} {deg : H.root → ℤ}
  {B : LinearMap.BilinForm ℂ g}

/-- A nonzero weight vector of coordinates is zero weight or a root vector. -/
theorem exists_root_of_mem {c : Option b.support → ℤ} {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) (hx0 : x ≠ 0) (h0 : labelSum b θ c ≠ 0) :
    ∃ β : H.root, labelSum b θ c = (rootSystem H).root β ∧ x ∈ rootSpace H β.1 := by
  let χ : Weight ℂ H g := ⟨_, fun hb ↦ hx0 (by rwa [rootSpace, hb, LieSubmodule.mem_bot] at hx)⟩
  have hχ : χ.IsNonZero := fun e ↦ h0 (DFunLike.coe_injective e)
  exact ⟨⟨χ, by simpa [LieSubalgebra.root] using hχ⟩, DFunLike.coe_injective rfl, hx⟩

theorem mem_cartan_of_labelSum_eq_zero {c : Option b.support → ℤ} {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) (h0 : labelSum b θ c = 0) : x ∈ H := by
  rw [h0] at hx
  change x ∈ rootSpace H (0 : H → ℂ) at hx
  rwa [rootSpace_zero_eq] at hx

namespace IsLevelFrame

variable (hθ)
  (hL : IsLevelFrame H N V F deg (startLevel b)) (hF : IsLoopCayley (killingForm ℂ g) N V F)
include hθ hL hF

/-- A weight vector of coordinates lies in their degree. -/
theorem mem_coord {c : Option b.support → ℤ} {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) : x ∈ V (coordDegree b θ N deg c) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_mem _
  by_cases h0 : labelSum b θ c = 0
  · rw [(coord_zero hθ h0).2 hL.exists_eq, hF.grading.eq_of_dvd (n := 0) (by simp)]
    exact hL.framed.le_zero (mem_cartan_of_labelSum_eq_zero hx h0)
  · obtain ⟨β, hβ, hxβ⟩ := exists_root_of_mem hx hx0 h0
    rw [(coord_root hθ hβ).2 hL.exists_eq]
    exact hL.mem_add hF β _ hxβ

/-- Coordinates of negative sum give the generalised eigenvalue zero. -/
theorem mem_zero_of_sum_neg {c : Option b.support → ℤ} {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) (hc : ∑ o, c o < 0) :
    x ∈ loopEigen V F 0 (coordDegree b θ N deg c) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_mem _
  have hxV := hL.mem_coord hθ hF hx
  have h1 := one_le_height_highest hθ
  by_cases h0 : labelSum b θ c = 0
  · obtain ⟨hsum, hdeg⟩ := coord_zero (deg := deg) (N := N) hθ h0
    rw [hdeg hL.exists_eq] at hxV ⊢
    have hneg : c none < 0 := by
      by_contra hn
      have : 0 ≤ c none * (b.height θ + 1) := mul_nonneg (by omega) (by omega)
      omega
    have hN : 0 < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hF.grading.ne_zero
    have hpos : 0 < -((N : ℤ) * c none) := by
      have : 0 < (N : ℤ) * -c none := mul_pos hN (by omega)
      linarith
    have hmap := (hL.dual hF).map_cartan_of_pos hF.dual (by simp) hpos
      ⟨x, mem_cartan_of_labelSum_eq_zero hx h0⟩
    simp only [neg_neg, LinearMap.sub_apply, Module.End.one_apply, sub_eq_self] at hmap
    exact ⟨hxV, (mem_maxGenEigenspace _ _ _).mpr ⟨1, by simpa using hmap⟩⟩
  · obtain ⟨β, hβ, hxβ⟩ := exists_root_of_mem hx hx0 h0
    obtain ⟨hiff, -⟩ := startLevel_le_iff hθ hβ
    rw [(coord_root hθ hβ).2 hL.exists_eq]
    refine (hL.zero_iff hF β _).mpr ?_ hxβ
    by_contra h
    have := hiff.mp (not_lt.mp h)
    omega

/-- Weight vectors of coordinates pair only when both the sums and the degrees cancel. -/
theorem form_coord_eq_zero (hB_inv : B.lieInvariant g) {c d : Option b.support → ℤ} {x y : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ))
    (hy : y ∈ rootSpace H (labelSum b θ d : H → ℂ))
    (hdeg : coordDegree b θ N deg c + coordDegree b θ N deg d = 0)
    (hsum : ∑ o, c o + ∑ o, d o ≠ 0) : B x y = 0 := by
  refine form_eq_zero_of_add_ne_zero hB_inv hx hy fun h ↦ hsum ?_
  have h0 : labelSum b θ (c + d) = 0 := by
    rw [labelSum_add]; exact DFunLike.coe_injective h
  obtain ⟨hs, hd⟩ := coord_zero (deg := deg) (N := N) hθ h0
  rw [← coordDegree_add, hd hL.exists_eq] at hdeg
  have : (c + d) none = 0 :=
    (mul_eq_zero.mp hdeg).resolve_left (by exact_mod_cast hF.grading.ne_zero)
  rw [← Finset.sum_add_distrib]
  simpa [this] using hs

/-- A vector of a degree that is orthogonal to the weight vectors of coordinates of the opposite
degree is zero. -/
theorem eq_zero_of_forall_coord (hB : B.Nondegenerate) (hB_inv : B.lieInvariant g) {n : ℤ} {w : g}
    (hw : w ∈ V n) (h : ∀ d : Option b.support → ℤ, coordDegree b θ N deg d = -n →
      ∀ z ∈ rootSpace H (labelSum b θ d : H → ℂ), B w z = 0) : w = 0 := by
  obtain ⟨a, -, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
  refine hB.1 w fun z ↦ ?_
  have hz : z ∈ ⨆ χ : Weight ℂ H g, (rootSpace H χ).toSubmodule := by
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top']; trivial
  induction hz using Submodule.iSup_induction' with
  | zero => exact map_zero _
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | mem χ z hz =>
    by_cases hχ : χ.IsZero
    · rw [hχ.eq] at hz
      by_cases hd : (N : ℤ) ∣ n
      · obtain ⟨k, hk⟩ := hd
        let d : Option b.support → ℤ := fun o ↦ o.elim (-k) fun j ↦ -k * rootCoef b θ j
        have h0 : labelSum b θ d = 0 := by
          rw [labelSum_eq, root_eq_sum_simpleRoot (b := b) θ]
          simp [d, mul_smul, ← Finset.smul_sum]
        refine h d ?_ z ?_
        · rw [(coord_zero hθ h0).2 hL.exists_eq, hk]
          simp [d]
        · rw [h0]; exact hz
      · have hzH : z ∈ H.toLieSubmodule := by rwa [← rootSpace_zero_eq]
        rw [hBκ, hF.grading.form_eq_zero (by rwa [add_zero]) hw (hL.framed.le_zero hzH), mul_zero]
    · obtain ⟨β, rfl⟩ : ∃ β : H.root, β.1 = χ :=
        ⟨⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩, rfl⟩
      by_cases hd : (N : ℤ) ∣ n + deg β
      · obtain ⟨k, hk⟩ := hd
        obtain ⟨d, hnone, hls, -⟩ := exists_labelCoeff (b := b) (θ := θ) β (-k)
        refine h d ?_ z (by rw [hls]; exact hz)
        rw [(coord_root hθ hls).2 hL.exists_eq, hnone]
        linarith
      · rw [hBκ, hF.grading.form_eq_zero hd hw (hL.mem β hz), mul_zero]

omit hF in
/-- The element that measures the difference of the normalised degrees of coordinates. -/
theorem exists_regrading_element (hN : N ≠ 0) :
    ∃ a : H, ∀ c : Option b.support → ℤ, labelSum b θ c a =
      ((∑ o, c o : ℤ) : ℂ) / extendedPeriod b θ - (coordDegree b θ N deg c : ℂ) / N := by
  classical
  obtain ⟨hh, hhe⟩ := exists_apply_root_eq_height H b
  obtain ⟨a, ha⟩ := hL.exists_eq
  have hM : (extendedPeriod b θ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  refine ⟨(extendedPeriod b θ : ℂ)⁻¹ • hh - (N : ℂ)⁻¹ • a, fun c ↦ ?_⟩
  have hlabel : ∀ o : Option b.support, extendedSimpleRoot b θ hθ o
      ((extendedPeriod b θ : ℂ)⁻¹ • hh - (N : ℂ)⁻¹ • a) =
        (extendedPeriod b θ : ℂ)⁻¹ - (labelDegree b θ N deg o : ℂ) / N := by
    intro o
    obtain ⟨hq, hlab⟩ := startLevel_labelIndex (N := N) (deg := deg) hθ o
    have hl : labelSum b θ (Pi.single o 1) = (rootSystem H).root (labelIndex b θ o) := by
      rw [root_labelIndex (hθ := hθ)]; simp [labelSum_def (hθ := hθ), Pi.single_apply]
    have hs := (coord_root (N := N) (deg := deg) hθ hl).1
    rw [← hq, ← extendedPeriod_cast hθ] at hs
    have hh' : (b.height (labelIndex b θ o) : ℂ) +
        (startLevel b (labelIndex b θ o) : ℂ) * extendedPeriod b θ = 1 := by
      have := congrArg (Int.cast : ℤ → ℂ) hs
      simpa [Pi.single_apply] using this.symm
    rw [← root_labelIndex, hlab hL.exists_eq, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change _ * (labelIndex b θ o).1 hh - _ * (labelIndex b θ o).1 a = _
    rw [hhe, ← ha]
    push_cast
    field_simp
    linear_combination (N : ℂ) * hh'
  simp only [labelSum_def (hθ := hθ), LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, hlabel,
    coordDegree, zsmul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  push_cast
  simp only [Finset.sum_mul, div_eq_mul_inv, mul_assoc]

end IsLevelFrame

end LieAlgebra.BelavinDrinfeld

end
