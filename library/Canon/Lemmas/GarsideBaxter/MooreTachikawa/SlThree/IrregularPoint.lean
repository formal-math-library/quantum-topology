/-
The points of the SL₃ trinion without regular moment.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CoordRelations
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Density.OrbitBound
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.NilpotentTangent
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PantsTamePoint
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.RegularTame
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.RootTame

/-!
# Points without regular moment

Where no moment is regular each is a scalar `c` plus a matrix of rank at most one, and either all
scalars vanish or the tensor does not.  A non-zero square zero moment is a multiple of a root
vector in a basis.  Otherwise the moments are semisimple, left eigenvectors span on each leg, and
translations move a non-zero tensor to one with non-zero corner where the first rows of the
moments are eigen.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.isTamePoint_of_leaves`: all points are tame as soon as
  those of the cell with eigen first rows and the origin are.
-/

noncomputable section

open Matrix Function

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- A non-zero row is the first row of a matrix of determinant one. -/
theorem exists_specialLinear_row {a : Fin 3 → ℂ} (ha : a ≠ 0) :
    ∃ g : SpecialLinearGroup (Fin 3) ℂ, g.1 0 = a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  refine ⟨⟨Matrix.of ![a, Pi.single (i + 1) 1, Pi.single (i + 2) (a i)⁻¹], ?_⟩, rfl⟩
  rw [det_fin_three]
  fin_cases i <;> simp at hi ⊢ <;> field_simp

/-- Left eigenvectors of a semisimple scalar plus rank one span: none is orthogonal to all. -/
theorem exists_left_eigenvector {M : Matrix (Fin 3) (Fin 3) ℂ} {c : ℂ} {p q w : Fin 3 → ℂ}
    (hM : M = c • 1 + vecMulVec p q) (hpq : q ⬝ᵥ p = -(3 * c)) (hc : c ≠ 0 ∨ M = 0)
    (hw : w ≠ 0) : ∃ (a : Fin 3 → ℂ) (μ : ℂ), a ⬝ᵥ w ≠ 0 ∧ a ᵥ* M = μ • a := by
  by_cases hM0 : M = 0
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hw
    exact ⟨Pi.single k 1, 0, by simpa using hk, by simp [hM0]⟩
  have hc := hc.resolve_right hM0
  have hv : ∀ a, a ᵥ* M = c • a + (a ⬝ᵥ p) • q := fun a ↦ by
    rw [hM, vecMul_add, vecMul_smul, vecMul_one, vecMul_vecMulVec]
  by_cases hqw : q ⬝ᵥ w = 0
  · have hne : w ⨯₃ p ≠ 0 := fun h ↦ by
      have e : (q ⬝ᵥ p) • w = 0 := by
        funext i
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        have h2 := congrFun h 2
        simp [cross_apply] at h0 h1 h2
        simp [dotProduct, Fin.sum_univ_three] at hqw
        fin_cases i <;>
          simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three,
            Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · linear_combination (p 0) * hqw + q 1 * h2 - q 2 * h1
        · linear_combination (p 1) * hqw - q 0 * h2 + q 2 * h0
        · linear_combination (p 2) * hqw + q 0 * h1 - q 1 * h0
      rw [hpq] at e
      exact hw ((smul_eq_zero.1 e).resolve_left (neg_ne_zero.2 (mul_ne_zero three_ne_zero hc)))
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    refine ⟨p ⨯₃ Pi.single k 1, c, ?_, ?_⟩
    · rw [dotProduct_comm, triple_product_permutation, triple_product_permutation,
        single_dotProduct, one_mul]
      exact hk
    · rw [hv, dotProduct_comm, dot_self_cross, zero_smul, add_zero]
  · refine ⟨q, -(2 * c), hqw, ?_⟩
    rw [hv, hpq, ← add_smul]
    congr 1
    ring

/-- Without invertible slice at the last leg its moment is a scalar plus rank one. -/
theorem exists_eq_add_vecMulVec_of_slice {χ : PantsFunctions →ₐ[ℂ] ℂ}
    (h : ∀ α, (slice (fun i j k ↦ χ (coord (.tensor ![i, j, k]))) α).det = 0) :
    ∃ (c : ℂ) (p q : Fin 3 → ℂ), momentMatrix (χ ∘ coord) 2 = c • 1 + vecMulVec p q ∧
      q ⬝ᵥ p = -(3 * c) := by
  obtain ⟨hx, -, -⟩ := relations_ofCoord χ
  set M := momentMatrix (χ ∘ coord) 2
  have htr : M.trace = 0 := hx.trace_moment 2
  have hc : ∀ α, (cyclicFrame Mᵀ α).det = 0 := fun α ↦ by
    have e : (Mᵀ *ᵥ Mᵀ *ᵥ α) ⬝ᵥ (α ⨯₃ (Mᵀ *ᵥ α)) = 0 :=
      neg_eq_zero.1 ((hx.det_slice α).symm.trans (h α))
    rw [← e]
    simp [cyclicFrame, det_fin_three, cross_apply, dotProduct, Fin.sum_univ_three,
      -mulVec_mulVec]
    ring
  obtain ⟨c, p, q, hM⟩ := Density.exists_eq_add_vecMulVec (by rwa [trace_transpose]) hc
  have hM' : M = c • 1 + vecMulVec q p := by
    rw [← transpose_transpose M, hM, transpose_add, transpose_smul, transpose_one,
      transpose_vecMulVec]
  refine ⟨c, q, p, hM', ?_⟩
  rw [hM', trace_add, trace_smul, trace_one, trace_vecMulVec, Fintype.card_fin] at htr
  rw [dotProduct_comm]
  simp only [smul_eq_mul, Nat.cast_ofNat] at htr
  linear_combination htr

/-- A zero tensor leaves all moments with trace of the square zero. -/
theorem trace_sq_moment_eq_zero {χ : PantsFunctions →ₐ[ℂ] ℂ}
    (h : ∀ u, χ (coord (.tensor u)) = 0) :
    (momentMatrix (χ ∘ coord) 0 * momentMatrix (χ ∘ coord) 0).trace = 0 := by
  obtain ⟨hx, -, -⟩ := relations_ofCoord χ
  set X₀ := Triple.ofCoord (χ ∘ coord)
  change (X₀.moment 0 * X₀.moment 0).trace = 0
  have hQ : ∀ i j k, X₀.tensor i j k = 0 := fun i j k ↦ h _
  have e : ∀ i k, 0 = (X₀.moment 0 * X₀.moment 0).trace - 2 * ((X₀.moment 0 * X₀.moment 0) i i +
      X₀.moment 2 k k * X₀.moment 0 i i + (X₀.moment 2 * X₀.moment 2) k k) := fun i k ↦ by
    simpa [hQ] using hx.sum_tensor_mul_cotensor i i k k
  have hT := hx.trace_sq_moment 2
  have h0 := hx.trace_moment 0
  have h2 := hx.trace_moment 2
  simp only [trace_fin_three] at e hT h0 h2 ⊢
  linear_combination (1 / 3 : ℂ) * (e 0 0 + e 0 1 + e 0 2 + e 1 0 + e 1 1 + e 1 2 + e 2 0 +
    e 2 1 + e 2 2) - 2 * hT - (2 / 3 : ℂ) * (X₀.moment 2 0 0 + X₀.moment 2 1 1 + X₀.moment 2 2 2) *
    h0

/-- A translation on the leg `r` moves a non-zero entry of the tensor to the index `0` of that
leg where the first row of the moment is eigen. -/
theorem IsTamePoint.of_eigenRow {χ : PantsFunctions →ₐ[ℂ] ℂ} (r : Fin 3) {u : Fin 3 → Fin 3}
    (hu : χ (coord (.tensor u)) ≠ 0)
    (hM : ∀ w : Fin 3 → ℂ, w ≠ 0 → ∃ (a : Fin 3 → ℂ) (μ : ℂ), a ⬝ᵥ w ≠ 0 ∧
      a ᵥ* momentMatrix (χ ∘ coord) r = μ • a)
    (h : ∀ χ' : PantsFunctions →ₐ[ℂ] ℂ, χ' (coord (.tensor (update u r 0))) ≠ 0 →
      (∀ i : Fin 2, χ' (coord (.moment r 0 i.succ)) = 0) →
      (∀ l, l ≠ r → momentMatrix (χ' ∘ coord) l = momentMatrix (χ ∘ coord) l) → IsTamePoint χ') :
    IsTamePoint χ := by
  obtain ⟨a, μ, haw, haM⟩ := hM (fun k ↦ χ (coord (.tensor (update u r k))))
    (Function.ne_iff.2 ⟨u r, by simpa using hu⟩)
  obtain ⟨g, hg⟩ := exists_specialLinear_row (a := a) fun e ↦ haw (by simp [e])
  have hadj : (g⁻¹).1.adjugate = g.1 := by
    rw [← SpecialLinearGroup.coe_inv, inv_inv]
  refine .of_legAct r g⁻¹ fun χ' hχ' ↦ h χ' ?_ (fun i ↦ ?_) fun l hl ↦ ?_
  · rw [hχ']
    simp only [legVar, update_self, update_idem, hadj, Function.comp_apply, hg]
    exact haw
  · rw [hχ']
    simp only [legVar, if_true, hadj]
    have e : ∀ j, (g.1 * momentMatrix (χ ∘ coord) r) 0 j = μ * g.1 0 j := fun j ↦ by
      have e := congrFun haM j
      rw [hg]
      rw [← hg] at e
      simpa [vecMul, Matrix.mul_apply, dotProduct, hg] using e
    rw [Matrix.mul_apply]
    simp only [e, mul_assoc, ← Finset.mul_sum]
    rw [show ∑ x, g.1 0 x * (g⁻¹).1 x i.succ = (g * g⁻¹).1 0 i.succ from rfl, mul_inv_cancel,
      SpecialLinearGroup.coe_one, one_apply_ne (Fin.succ_ne_zero i).symm, mul_zero]
  · ext i j
    simp [momentMatrix, hχ', legVar, hl]

open Triple

/-- **All points of the trinion are tame** as soon as the points of the cell with eigen first
rows and the origin are. -/
theorem isTamePoint_of_leaves {P : PoissonAlgebra ℂ PantsFunctions}
    (hP : ∀ x y, P.bracket (coord x) (coord y) = Ideal.Quotient.mk pantsIdeal (bracketTable x y))
    (hcell : ∀ χ : PantsFunctions →ₐ[ℂ] ℂ, χ (coord (.tensor 0)) ≠ 0 →
      (∀ l, ∀ i : Fin 2, χ (coord (.moment l 0 i.succ)) = 0) → IsTamePoint χ)
    (horigin : ∀ χ : PantsFunctions →ₐ[ℂ] ℂ, (∀ x, χ (coord x) = 0) → IsTamePoint χ)
    (χ : PantsFunctions →ₐ[ℂ] ℂ) : IsTamePoint χ := by
  let perm (l : Fin 3) : PantsFunctions →ₐ[ℂ] ℂ :=
    χ.comp (pantsPerm (Equiv.swap l 2))
  have hperm : ∀ l x, perm l (coord x) = χ (coord (legPerm (Equiv.swap l 2) x)) := fun l x ↦
    congrArg χ (congrArg (Ideal.Quotient.mk pantsIdeal) (MvPolynomial.rename_X _ x))
  by_cases hreg : ∃ (l : Fin 3) (α : Fin 3 → ℂ),
      (slice (fun i j k ↦ perm l (coord (.tensor ![i, j, k]))) α).det ≠ 0
  · obtain ⟨l, α, hα⟩ := hreg
    refine .of_legPerm (Equiv.swap l 2) fun χ' hχ' ↦ ?_
    exact fun v hv hμ f hf ↦ eq_zero_of_regular hv hμ (α := α)
      (by simpa only [hχ', hperm] using hα) hf
  push Not at hreg
  have hform : ∀ l, ∃ (c : ℂ) (p q : Fin 3 → ℂ),
      momentMatrix (χ ∘ coord) l = c • 1 + vecMulVec p q ∧ q ⬝ᵥ p = -(3 * c) := fun l ↦ by
    obtain ⟨c, p, q, hM, hpq⟩ := exists_eq_add_vecMulVec_of_slice (hreg l)
    refine ⟨c, p, q, ?_, hpq⟩
    rw [← hM]
    ext i j
    simp [momentMatrix, hperm, legPerm]
  choose c p q hM hpq using hform
  obtain ⟨hx, -, -⟩ := relations_ofCoord χ
  have hc : ∀ l, 6 * c l ^ 2 = 6 * c 0 ^ 2 := fun l ↦ by
    rw [← Density.trace_sq_of_eq_add_vecMulVec (hM l) (hpq l),
      ← Density.trace_sq_of_eq_add_vecMulVec (hM 0) (hpq 0)]
    exact hx.trace_sq_moment l
  by_cases hroot : c 0 = 0 ∧ ∃ l, momentMatrix (χ ∘ coord) l ≠ 0
  · obtain ⟨h0, l, hl⟩ := hroot
    have hcl : c l = 0 := by simpa [h0] using hc l
    have hMl := hM l
    rw [hcl, zero_smul, zero_add] at hMl
    obtain ⟨g, hdet, -, hg⟩ := exists_conjugate_rootVector
      (by rw [hMl, vecMulVec_mul_vecMulVec, hpq l, hcl]; simp) hl
    refine .of_legPerm (Equiv.swap l 2) fun χ₁ hχ₁ ↦ .of_legAct 2 ⟨g, hdet⟩ fun χ₂ hχ₂ ↦ ?_
    have hm : ∀ i j, χ₂ (coord (.moment 2 i j)) =
        (!![0, 0, 1; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) i j := fun i j ↦ by
      rw [hχ₂]
      simp only [legVar, if_true]
      rw [show momentMatrix (χ₁ ∘ coord) 2 = momentMatrix (χ ∘ coord) l from Matrix.ext fun i j ↦
        by simp [momentMatrix, hχ₁, legPerm]]
      have hMg : momentMatrix (χ ∘ coord) l * g = g * !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
        have hadj : ∀ j, ∑ k, g.adjugate 2 k * g k j = (1 : Matrix (Fin 3) (Fin 3) ℂ) 2 j :=
          fun j ↦ by rw [← Matrix.mul_apply, adjugate_mul, hdet, one_smul]
        ext a b
        rw [Matrix.mul_apply]
        simp only [hg, mul_assoc, ← Finset.mul_sum, hadj]
        fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three, one_apply]
      rw [Matrix.mul_assoc, hMg, ← Matrix.mul_assoc, adjugate_mul, hdet, one_smul, Matrix.one_mul]
    refine fun v hv hμ f hf ↦ eq_zero_of_rootVector hP hv hμ ?_ (fun i j hij ↦ ?_) hf
    · simp [hm]
    · rw [hm]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hss : ∀ l, c l ≠ 0 ∨ momentMatrix (χ ∘ coord) l = 0 := fun l ↦ by
    rcases eq_or_ne (c 0) 0 with h0 | h0
    · exact .inr (by simpa [h0] using fun h ↦ hroot ⟨h0, l, h⟩)
    · exact .inl fun h ↦ h0 (by simpa [h] using (hc l).symm)
  have hcellCase : ∀ χ₀ : PantsFunctions →ₐ[ℂ] ℂ,
      (∀ l w, w ≠ 0 → ∃ (a : Fin 3 → ℂ) (μ : ℂ), a ⬝ᵥ w ≠ 0 ∧
        a ᵥ* momentMatrix (χ₀ ∘ coord) l = μ • a) →
      (∃ u, χ₀ (coord (.tensor u)) ≠ 0) → IsTamePoint χ₀ := fun χ₀ heig ⟨u, hu⟩ ↦ by
    refine .of_eigenRow 0 hu (heig 0) fun χ₁ hu₁ hr₀ he₁ ↦ .of_eigenRow 1 hu₁
      (by rw [he₁ 1 (by decide)]; exact heig 1) fun χ₂ hu₂ hr₁ he₂ ↦ .of_eigenRow 2 hu₂
      (by rw [he₂ 2 (by decide), he₁ 2 (by decide)]; exact heig 2) fun χ₃ hu₃ hr₂ he₃ ↦
      hcell χ₃ ?_ fun l i ↦ ?_
    · have e : update (update (update u 0 0) 1 0) 2 0 = (0 : Fin 3 → Fin 3) := by
        funext l; fin_cases l <;> simp
      rwa [e] at hu₃
    · have e3 := congrFun (congrFun (he₃ 0 (by decide)) 0) i.succ
      have e3' := congrFun (congrFun (he₃ 1 (by decide)) 0) i.succ
      have e2 := congrFun (congrFun (he₂ 0 (by decide)) 0) i.succ
      simp only [momentMatrix, of_apply, Function.comp_apply] at e3 e3' e2
      fin_cases l
      · exact e3.trans (e2.trans (hr₀ i))
      · exact e3'.trans (hr₁ i)
      · exact hr₂ i
  by_cases hQ : ∃ u, χ (coord (.tensor u)) ≠ 0
  · exact hcellCase χ (fun l w hw ↦ exists_left_eigenvector (hM l) (hpq l) (hss l) hw) hQ
  push Not at hQ
  have h0 : c 0 = 0 := by
    simpa [Density.trace_sq_of_eq_add_vecMulVec (hM 0) (hpq 0)] using trace_sq_moment_eq_zero hQ
  have hzero : ∀ l, momentMatrix (χ ∘ coord) l = 0 := fun l ↦ by
    by_contra h
    exact hroot ⟨h0, l, h⟩
  by_cases hP' : ∃ u, χ (coord (.cotensor u)) ≠ 0
  · obtain ⟨u, hu⟩ := hP'
    refine .of_dualVar fun χ₁ hχ₁ ↦ hcellCase χ₁ (fun l w hw ↦ ?_) ⟨u, ?_⟩
    · have e : momentMatrix (χ₁ ∘ coord) l = 0 := Matrix.ext fun i j ↦ by
        have := congrFun (congrFun (hzero l) j) i
        simpa [momentMatrix, hχ₁, dualVar] using this
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hw
      exact ⟨Pi.single k 1, 0, by simpa using hk, by simp [e]⟩
    · simpa [hχ₁, dualVar] using hu
  push Not at hP'
  refine horigin χ fun x ↦ ?_
  cases x with
  | moment l i j => exact congrFun (congrFun (hzero l) i) j
  | tensor u => exact hQ u
  | cotensor u => exact hP' u

end GarsideBaxter.MooreTachikawa.SlThree
