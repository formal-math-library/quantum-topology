/-
The points of the trinion of SL₃ with a regular semisimple moment.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CoordRelations
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Density.OrbitBound
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PantsPoints
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.SliceChart

/-!
# Points with a regular semisimple moment

Let the moment of one leg at a closed point of the trinion of `SL₃` have three distinct
eigenvalues, that is, a non-zero discriminant.  It has a cyclic vector, so a move of that leg
brings it to the slice; there the chart gives the point from two matrices, the second of which has
the same characteristic polynomial, hence an eigenbasis.  So the point is a translate of a point
of the plane with three distinct eigenvalues.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.Density.exists_slice_conjugate`: a matrix with non-zero
  discriminant is conjugate to a slice matrix.
* `GarsideBaxter.MooreTachikawa.SlThree.exists_orbitPoint_of_discriminant`: the points.
-/

noncomputable section

open Matrix MvPolynomial Function

namespace GarsideBaxter.MooreTachikawa.SlThree

namespace Density

/-- A matrix with non-zero discriminant has a cyclic vector. -/
theorem exists_cyclicFrame_ne_zero {ν : Matrix (Fin 3) (Fin 3) ℂ} (htr : ν.trace = 0)
    (hd : (ν * ν).trace ^ 3 ≠ 54 * ν.det ^ 2) : ∃ v, (cyclicFrame ν v).det ≠ 0 := by
  by_contra! h
  obtain ⟨c, p, q, rfl⟩ := exists_eq_add_vecMulVec htr h
  refine hd ?_
  simp at htr
  have h2 : ((c • 1 + vecMulVec p q) * (c • 1 + vecMulVec p q)).trace = 6 * c ^ 2 :=
    trace_sq_of_eq_add_vecMulVec rfl (by
      simp [dotProduct, Fin.sum_univ_three] at htr ⊢
      linear_combination htr)
  have h3 : (c • 1 + vecMulVec p q).det = -2 * c ^ 3 := by
    simp [det_fin_three, vecMulVec_apply, one_apply]
    simp [dotProduct, Fin.sum_univ_three] at htr
    linear_combination c ^ 2 * htr
  rw [h2, h3]
  ring

/-- **A matrix with non-zero discriminant is conjugate to a slice matrix.** -/
theorem exists_slice_conjugate {ν : Matrix (Fin 3) (Fin 3) ℂ} (htr : ν.trace = 0)
    (hd : (ν * ν).trace ^ 3 ≠ 54 * ν.det ^ 2) :
    ∃ k : Matrix (Fin 3) (Fin 3) ℂ, k.det = 1 ∧
      ν * k = k * sliceMatrix (sliceParam ν) ν.det := by
  obtain ⟨v, hv⟩ := exists_cyclicFrame_ne_zero htr hd
  exact exists_cyclicConjugate htr hv

/-- An eigenbasis of determinant one of a matrix with non-zero discriminant. -/
theorem exists_diagonalisation {ν : Matrix (Fin 3) (Fin 3) ℂ} (htr : ν.trace = 0)
    (hd : (ν * ν).trace ^ 3 ≠ 54 * ν.det ^ 2) :
    ∃ s h, ∑ m, s m = 0 ∧ (s 0 - s 1) * (s 1 - s 2) * (s 0 - s 2) ≠ 0 ∧ h.det = 1 ∧
      ν = h * diagonal s * h.adjugate := by
  obtain ⟨k, hk, hνk⟩ := exists_slice_conjugate htr hd
  obtain ⟨s, hs, hs2, hs3, hne⟩ := exists_roots (sliceParam ν) ν.det fun h ↦ hd (by
    simp [sliceParam] at h
    linear_combination (2 : ℂ) * h)
  obtain ⟨c, hc'⟩ := IsAlgClosed.exists_pow_nat_eq
    ((s 0 - s 1) * (s 1 - s 2) * (s 0 - s 2))⁻¹ (n := 3) (by norm_num)
  have hc : c ^ 3 * ((s 0 - s 1) * (s 1 - s 2) * (s 0 - s 2)) = 1 := by
    rw [hc', inv_mul_cancel₀ hne]
  have hS : sliceMatrix (sliceParam ν) ν.det * rootFrame s c = rootFrame s c * diagonal s := by
    rw [← sliceMatrix_mul_rootFrame hs, hs2, hs3]
    ring_nf
  have hh : (k * rootFrame s c).det = 1 := by rw [det_mul, hk, det_rootFrame hc, mul_one]
  refine ⟨s, k * rootFrame s c, hs, hne, hh, ?_⟩
  rw [Matrix.mul_assoc k, ← hS, ← Matrix.mul_assoc k, ← hνk, Matrix.mul_assoc ν,
    Matrix.mul_assoc, mul_adjugate, hh, one_smul, Matrix.mul_one]

end Density

open Density

/-- A point of the trinion is a homomorphism on its functions. -/
theorem exists_algHom_of_mem_zeroLocus {x : Var → ℂ} (h : x ∈ zeroLocus ℂ pantsIdeal) :
    ∃ φ : PantsFunctions →ₐ[ℂ] ℂ, φ ∘ coord = x :=
  ⟨Ideal.Quotient.liftₐ pantsIdeal (aeval x) h, funext fun i ↦ aeval_X x i⟩

/-- A homomorphism on the functions is a point of the trinion. -/
theorem comp_coord_mem_zeroLocus (φ : PantsFunctions →ₐ[ℂ] ℂ) :
    φ ∘ coord ∈ zeroLocus ℂ pantsIdeal := fun p hp ↦ by
  rw [show aeval (φ ∘ coord) = φ.comp (Ideal.Quotient.mkₐ ℂ pantsIdeal) from
      MvPolynomial.algHom_ext fun i ↦ by simp [coord],
    AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero]

/-- The points with third moment on the slice and non-zero discriminant. -/
private theorem exists_orbitPoint_of_slice (φ : PantsFunctions →ₐ[ℂ] ℂ) {p q : ℂ}
    (hμ : momentMatrix (φ ∘ coord) 2 = sliceMatrix p q) (hd : 32 * p ^ 3 ≠ 27 * q ^ 2) :
    ∃ g s, ∑ m, s m = 0 ∧ Injective s ∧ φ ∘ coord = orbitPoint g s := by
  set f := φ ∘ coord with hf
  set x := Triple.ofCoord f with hx'
  have hx : x.Relations := (relations_ofCoord φ).1
  let Q : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun k ↦ .of fun i j ↦ f (.tensor ![i, j, k])
  let D : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun k ↦ .of fun i j ↦ f (.cotensor ![i, j, k])
  have hμ' : x.moment 2 = sliceMatrix p q := hμ
  have hQe : ∀ α, slice x.tensor α = ∑ k, α k • Q k := fun α ↦ by
    ext i j
    simp [x, Triple.ofCoord, slice, Q, dotProduct, Fin.sum_univ_three, mul_comm]
  have hDe : ∀ v, slice x.cotensor v = ∑ k, v k • D k := fun v ↦ by
    ext i j
    simp [x, Triple.ofCoord, slice, D, dotProduct, Fin.sum_univ_three, mul_comm]
  have hQs : ∀ k, slice x.tensor (Pi.single k 1) = Q k := fun k ↦ by
    rw [hQe]; simp [Pi.single_apply]
  have hDs : ∀ k, slice x.cotensor (Pi.single k 1) = D k := fun k ↦ by
    rw [hDe]; simp [Pi.single_apply]
  obtain ⟨γ, N, hγ, hN, hμN, hQN, hDN, hp, hq⟩ := exists_sliceValue (μ := x.moment) (Q := Q)
    (D := D) hμ' (hx.trace_moment 1)
    (fun k ↦ by
      rw [← hQs k, hx.moment_mul_slice, hQe, mulVec_single_one]
      rfl)
    (by rw [← hQs 2, hx.moment_mul_slice, hx.slice_mul_moment])
    (fun k ↦ by
      rw [← hDs k, hx.moment_mul_coslice, hDe, mulVec_single_one]
      rfl)
    (by
      rw [← hQs 2, hx.adjugate_slice, hDe, hμ']
      simp [cross_apply, sliceMatrix, Fin.sum_univ_three])
    (by
      rw [← hQs 2, hx.det_slice, hμ']
      simp [cross_apply, sliceMatrix, dotProduct, mulVec, Fin.sum_univ_three, -mulVec_mulVec])
    (hx.trace_sq_moment 2).symm (hx.det_moment 2).symm
  have hval : f = sliceVar γ N := by
    funext z
    rcases z with ⟨l, i, j⟩ | u | u
    · exact congrFun (congrFun (congrFun hμN l) i) j
    · obtain ⟨a, b, c, rfl⟩ := eq_legs u
      exact congrFun (congrFun (congrFun hQN c) a) b
    · obtain ⟨a, b, c, rfl⟩ := eq_legs u
      exact congrFun (congrFun (congrFun hDN c) a) b
  obtain ⟨s, h, hs, hne, hh, rfl⟩ := exists_diagonalisation hN fun he ↦ hd (by
    rw [← hp, ← hq]
    simp [sliceParam]
    linear_combination (1 / 2 : ℂ) * he)
  obtain ⟨g, hg⟩ := exists_orbitPoint_eq_sliceVar hγ hh hs hne
  refine ⟨g, s, hs, fun a b hab ↦ ?_, hval.trans hg.symm⟩
  simp only [mul_ne_zero_iff, sub_ne_zero] at hne
  obtain ⟨⟨h01, h12⟩, h02⟩ := hne
  fin_cases a <;> fin_cases b <;> simp_all

/-- **A point with a regular semisimple moment is a translate of the plane.** -/
theorem exists_orbitPoint_of_discriminant (φ : PantsFunctions →ₐ[ℂ] ℂ) (r : Fin 3)
    (hd : (momentMatrix (φ ∘ coord) r * momentMatrix (φ ∘ coord) r).trace ^ 3 ≠
      54 * (momentMatrix (φ ∘ coord) r).det ^ 2) :
    ∃ g s, ∑ m, s m = 0 ∧ Injective s ∧ φ ∘ coord = orbitPoint g s := by
  set ν := momentMatrix (φ ∘ coord) r with hν
  have htr : ν.trace = 0 := (relations_ofCoord φ).1.trace_moment r
  obtain ⟨k, hk, hνk⟩ := exists_slice_conjugate htr hd
  set σ := Equiv.swap (2 : Fin 3) r with hσ
  let K : SpecialLinearGroup (Fin 3) ℂ := ⟨k, hk⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : PantsFunctions →ₐ[ℂ] ℂ,
      ψ ∘ coord = legVar 2 k ((φ ∘ coord) ∘ legPerm σ) :=
    exists_algHom_of_mem_zeroLocus <|
      legVar_mem_zeroLocus (comp_legPerm_mem_zeroLocus (comp_coord_mem_zeroLocus φ) σ) 2 K
  have hμ : momentMatrix (ψ ∘ coord) 2 = sliceMatrix (sliceParam ν) ν.det := by
    rw [hψ, show momentMatrix (legVar 2 k ((φ ∘ coord) ∘ legPerm σ)) 2 =
      k.adjugate * momentMatrix ((φ ∘ coord) ∘ legPerm σ) 2 * k from
        Matrix.ext fun a b ↦ by simp [momentMatrix, legVar],
      show momentMatrix ((φ ∘ coord) ∘ legPerm σ) 2 = ν by
        ext a b; simp [ν, momentMatrix, legPerm, σ, Equiv.swap_apply_left],
      Matrix.mul_assoc, hνk, ← Matrix.mul_assoc, adjugate_mul, hk, one_smul, Matrix.one_mul]
  obtain ⟨g, s, hs, hinj, hg⟩ := exists_orbitPoint_of_slice ψ hμ fun he ↦ hd (by
    simp [sliceParam] at he
    linear_combination (2 : ℂ) * he)
  refine ⟨update g 2 (K * g 2) ∘ σ, s, hs, hinj, ?_⟩
  have h2 : (φ ∘ coord) ∘ legPerm σ = orbitPoint (update g 2 (K * g 2)) s := by
    have := legVar_orbitPoint 2 K⁻¹ g s
    rw [inv_inv, ← hg, hψ, legVar_legVar, SpecialLinearGroup.coe_inv,
      show K.1 * K.1.adjugate = 1 by rw [mul_adjugate, K.2, one_smul], legVar_one] at this
    exact this
  rw [← orbitPoint_comp_legPerm, ← h2, Function.comp_assoc]
  funext z
  rcases z with ⟨l, i, j⟩ | u | u <;>
    simp [legPerm, σ, Equiv.symm_swap, comp_def, Equiv.swap_apply_self]

end GarsideBaxter.MooreTachikawa.SlThree

end
