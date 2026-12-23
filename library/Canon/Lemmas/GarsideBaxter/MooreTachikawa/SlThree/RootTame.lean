/-
The SL₃ pants are tame at the points of the root cell over a root vector.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CurveTangent
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.RootCell
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.RootKernel
import Mathlib.Algebra.DualNumber

/-!
# Tameness at a root vector

Where the third moment is a multiple of the root vector at `(0, 2)` a tangent vector killing all
moments is a point of the trinion over the dual numbers with constant moments, so it kills the
differentials of the products and determinants of the two slices of the root cell.  The pairs of
slices with the same products and determinants give points with the same moments, so the vector
kills every function vanishing on the fibre.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.eq_zero_of_rootVector`: tameness at these points.
-/

noncomputable section

open MvPolynomial Matrix TrivSqZeroExt

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The derivative of a product of matrices over the dual numbers. -/
theorem map_snd_mul (M N : Matrix (Fin 3) (Fin 3) (DualNumber ℂ)) :
    (M * N).map snd = M.map fst * N.map snd + M.map snd * N.map fst := by
  ext i j
  simp [Matrix.mul_apply, snd_sum, Finset.sum_add_distrib, mul_comm]

/-- The derivative of a determinant over the dual numbers. -/
theorem snd_det (M : Matrix (Fin 3) (Fin 3) (DualNumber ℂ)) :
    snd M.det = (adjugate (M.map fst) * M.map snd).trace := by
  simp [det_fin_three, adjugate_fin_three, trace_fin_three, vecMul, dotProduct,
    Fin.sum_univ_three]
  ring

/-- A traceless matrix whose square is traceless and whose determinant is zero is nilpotent. -/
theorem isNilpotent_of_trace_det {M : Mat₃} (h₁ : M.trace = 0) (h₂ : (M * M).trace = 0)
    (h₃ : M.det = 0) : IsNilpotent M := by
  refine ⟨3, ?_⟩
  rw [trace_fin_three] at h₁ h₂
  rw [det_fin_three] at h₃
  simp only [Matrix.mul_apply, Fin.sum_univ_three] at h₂
  rw [pow_succ, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> grind

open Triple

/-- **Tameness at a root vector.**  Where the third moment has `(0, 2)` as its only non-zero entry
a tangent vector killing all moments kills the functions that vanish on the fibre of the
moments. -/
theorem eq_zero_of_rootVector {P : PoissonAlgebra ℂ PantsFunctions}
    (hP : ∀ x y, P.bracket (coord x) (coord y) = Ideal.Quotient.mk pantsIdeal (bracketTable x y))
    {χ : PantsFunctions →ₐ[ℂ] ℂ} {v : PantsFunctions →ₗ[ℂ] ℂ} (hv : IsTangentAt χ v)
    (hμ : ∀ l i j, v (coord (.moment l i j)) = 0) (ht : χ (coord (.moment 2 0 2)) ≠ 0)
    (h0 : ∀ i j, (i, j) ≠ (0, 2) → χ (coord (.moment 2 i j)) = 0) {f : PantsFunctions}
    (hf : ∀ χ' : PantsFunctions →ₐ[ℂ] ℂ,
      (∀ l i j, χ' (coord (.moment l i j)) = χ (coord (.moment l i j))) → χ' f = 0) :
    v f = 0 := by
  obtain ⟨G, N, hG⟩ := exists_rootPolynomial f
  obtain ⟨hx, -, hx''⟩ := relations_ofCoord χ
  obtain ⟨hy, -, hy''⟩ := relations_ofCoord (dualPoint χ v hv)
  set X₀ := ofCoord (χ ∘ coord)
  set Y₀ := ofCoord (dualPoint χ v hv ∘ coord)
  have hX : ∀ l i j, X₀.moment l i j = χ (coord (.moment l i j)) := fun l i j ↦ rfl
  have hY : ∀ l i j, Y₀.moment l i j = inl (X₀.moment l i j) := fun l i j ↦ by
    show dualPoint χ v hv (coord (.moment l i j)) = _
    rw [dualPoint_apply, hμ, inr_zero, add_zero]
    rfl
  set t := χ (coord (.moment 2 0 2))
  set x : Mat₃ := X₀.rootSlice
  set y : Mat₃ := X₀.rootCosliceᵀ
  set a : Mat₃ := Y₀.rootSlice.map snd
  set b : Mat₃ := (Y₀.rootCoslice.map snd)ᵀ
  have hYx : Y₀.rootSlice.map fst = x := by
    ext i j; simp [Y₀, x, X₀, rootSlice, ofCoord, dualPoint_apply]
  have hYy : (Y₀.rootCoslice.map fst)ᵀ = y := by
    ext i j; simp [Y₀, y, X₀, rootCoslice, ofCoord, dualPoint_apply]
  have e : ∀ i j, (i, j) ≠ (0, 2) → X₀.moment 2 i j = 0 := h0
  have hsq : X₀.rootSquare = 0 := by simp [rootSquare, e]
  have hsqY : snd Y₀.rootSquare = 0 := by simp [rootSquare, hY]
  have hxy : x * y = -(t • X₀.moment 0) := by
    rw [hx.rootSlice_mul_transpose, hsq, zero_smul, zero_add]
    rfl
  have hdx : x.det = 0 := by
    rw [hx.det_rootSlice, hsq]; simp [e]
  have hdy : y.det = 0 := by
    rw [det_transpose, hx.det_rootCoslice, hsq]; simp [e]
  have hnil : IsNilpotent (x * y) := by
    have h2 : (X₀.moment 0 * X₀.moment 0).trace = 0 := by
      rw [← hx.trace_sq_moment 2, trace_fin_three]
      simp [Matrix.mul_apply, e]
    have h3 : (X₀.moment 0).det = 0 := by
      rw [← hx.det_moment 2, det_fin_three]
      simp [e]
    rw [hxy, ← neg_smul]
    exact (isNilpotent_of_trace_det (hx.trace_moment 0) h2 h3).smul _
  have h₁ : a * y + x * b = 0 := by
    have h := congrArg (fun M ↦ M.map snd) hy.rootSlice_mul_transpose
    simp only [map_snd_mul, transpose_map, hYx, hYy] at h
    rw [show a * y + x * b = x * b + a * y from add_comm _ _]
    refine h.trans ?_
    ext i j
    simp [hY, hsqY, one_apply, apply_ite snd]
  have h₂ : b * x + y * a = 0 := by
    have h := congrArg (fun M ↦ (M.map snd)ᵀ) (Relations.transpose_rootSlice_mul hy'')
    simp only [map_snd_mul, ← transpose_map, hYx, transpose_add, transpose_mul,
      transpose_transpose, hYy] at h
    refine h.trans ?_
    ext i j
    simp [hY, hsqY, one_apply, apply_ite snd]
  have ha : (adjugate x * a).trace = 0 := by
    rw [← hYx, ← snd_det, hy.det_rootSlice]
    simp [hY, hsqY, pow_two]
  have hb : (adjugate y * b).trace = 0 := by
    rw [← hYy, ← adjugate_transpose, ← transpose_mul, trace_transpose, trace_mul_comm, ← snd_det,
      hy.det_rootCoslice]
    simp [hY, hsqY, pow_two]
  have hχ : ∀ u, χ (rootFunction u) = rootPoint t x y u := fun u ↦ by
    rw [rootFunction_eq, map_add, map_smul]
    cases u <;>
      simp [rootTerm, rootPoint, x, y, t, rootSlice, rootCoslice, X₀, ofCoord, h0]
  have hvu : ∀ u, v (rootFunction u) = rootPoint 0 a b u := fun u ↦ by
    rw [rootFunction_eq, map_add, map_smul]
    cases u <;>
      simp [rootTerm, rootPoint, a, b, rootSlice, rootCoslice, Y₀, ofCoord, dualPoint_apply, hμ]
  have hF : ∀ x' y' : Mat₃, x' * y' = x * y → y' * x' = y * x → x'.det = 0 → y'.det = 0 →
      eval (rootPoint t x' y') G = 0 := fun x' y' e₀ e₁ dx dy ↦ by
    obtain ⟨χ', hχ', -⟩ := existsUnique_rootPoint hP (rootPoint t x' y')
      (isUnit_iff_ne_zero.2 ht)
    obtain ⟨hx', -, hx3⟩ := relations_ofCoord χ'
    set X' := ofCoord (χ' ∘ coord)
    have hc : ∀ u, χ' (coord (rootTerm u).1) + (rootTerm u).2.2 * χ' (coord (rootTerm u).2.1) =
        rootPoint t x' y' u := fun u ↦ by
      rw [← hχ', rootFunction_eq, map_add, map_smul, smul_eq_mul]
    have hA : X'.rootSlice = x' := by
      ext i j; simpa [rootTerm, rootPoint, rootSlice, X', ofCoord] using hc (.a i j)
    have hB : X'.rootCoslice = y'ᵀ := by
      ext i j; simpa [rootTerm, rootPoint, rootCoslice, X', ofCoord] using hc (.b i j)
    have hT : X'.moment 2 0 2 = X₀.moment 2 0 2 := by
      simpa [rootTerm, rootPoint, X', X₀, t, ofCoord] using hc .t
    have hm : X'.moment 2 0 1 = X₀.moment 2 0 1 := by
      simpa [rootTerm, rootPoint, X', ofCoord, e] using hc .m
    have hn : X'.moment 2 1 2 = X₀.moment 2 1 2 := by
      simpa [rootTerm, rootPoint, X', ofCoord, e] using hc .n
    have hh : X'.moment 2 0 0 - X'.moment 2 2 2 = X₀.moment 2 0 0 - X₀.moment 2 2 2 := by
      simpa [rootTerm, rootPoint, X', ofCoord, e, sub_eq_add_neg] using hc .h
    have hmom := hx'.moment_eq_of_root hx hx3 hx''
      (isUnit_iff_ne_zero.2 (by rw [hT]; exact ht)) hT hm hn hh
      (by rw [hA, hB, transpose_transpose]; exact e₀)
      (transpose_injective (by
        rw [hA, hB, transpose_mul, transpose_transpose, transpose_mul, transpose_transpose]
        exact e₁))
      (by rw [hA, dx]; exact hdx.symm)
      (by rw [hB, det_transpose, dy, ← det_transpose]; exact hdy.symm)
    have hG' := congrArg χ' hG
    rw [map_mul, hf χ' fun l i j ↦ congrFun (congrFun (congrFun hmom l) i) j, mul_zero,
      ← AlgHom.comp_apply, comp_aeval, funext hχ', aeval_eq_eval] at hG'
    exact hG'.symm
  have key := sum_mul_pderiv_eq_zero_of_rootPair (t := t) (F := G) hnil hdx hdy h₁ h₂ ha hb hF
  have hv' : IsTangentAt (χ.comp (aeval rootFunction))
      (v ∘ₗ (aeval rootFunction : MvPolynomial RootVar ℂ →ₐ[ℂ] _).toLinearMap) := fun p q ↦ by
    simp [hv _ _]
  have hvG : v (aeval rootFunction G) = 0 := by
    rw [← key]
    refine (hv'.eq_sum_mul_pderiv G).trans (Finset.sum_congr rfl fun u _ ↦ ?_)
    simp [hvu, comp_aeval, funext hχ, aeval_eq_eval]
  rw [← hG, hv, hf χ fun _ _ _ ↦ rfl, mul_zero, add_zero, map_pow] at hvG
  exact (mul_eq_zero.1 hvG).resolve_left (pow_ne_zero N ht)

end GarsideBaxter.MooreTachikawa.SlThree
