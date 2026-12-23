import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Existence
import Canon.Lemmas.Lie.TrigonometricRMatrix.TripleCayley
import Canon.Lemmas.Lie.TwistedRMatrix.Formula
import Canon.Lemmas.Lie.TwistedRMatrix.IdentityDiagram

/-!
# The r-matrices of the Coxeter automorphism of the identity of the Dynkin diagram

For the Coxeter automorphism of the identity of the Dynkin diagram the components of the Casimir
tensor are those of the grading by heights, and the trigonometric r-matrix of a triple of the
extended diagram is the r-matrix of the same triple of simple weights.

## Main definitions

* `FurtherNotions.tripleShift`: the isomorphism of a triple, extended by zero.
* `FurtherNotions.weightTriple`: the triple of simple weights.

## Main results

* `FurtherNotions.coxeterComponent_eq_coxeterCasimir`: the components of the Casimir tensor.
* `FurtherNotions.exists_coxeterRMatrix_eq_trigonometricRMatrix`: the r-matrix.
-/

noncomputable section

open Module LieModule TensorProduct
open LieAlgebra LieAlgebra.IsKilling LieAlgebra.BelavinDrinfeld

namespace FurtherNotions

section Components

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}
  (hθ : ∀ β : H.root, b.height β ≤ b.height θ) {B : LinearMap.BilinForm ℂ g}
  {C : g ≃ₗ⁅ℂ⁆ g} (hC : ∀ (n : ℤ) (x : g), x ∈ heightPart b (extendedPeriod b θ) n →
    C x = Complex.exp (2 * Real.pi * Complex.I * n / extendedPeriod b θ) • x)
include hθ hC

/-- The degrees of the automorphism are the parts of the grading by heights. -/
theorem coxeterDegree_eq_heightPart :
    coxeterDegree C (extendedPeriod b θ) = heightPart b (extendedPeriod b θ) := by
  funext n
  ext x
  rw [mem_heightPart_iff hθ hC, coxeterDegree, End.mem_eigenspace_iff, ← Complex.exp_int_mul]
  rw [show (n : ℂ) * (2 * Real.pi * Complex.I / extendedPeriod b θ) =
    2 * Real.pi * Complex.I * n / extendedPeriod b θ by ring]
  rfl

/-- The components of the Casimir tensor are those of the grading by heights. -/
theorem coxeterComponent_eq_coxeterCasimir (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
    (hB_inv : B.lieInvariant g) {e : Dual ℂ H → g} (he : IsNormalisedRootVectors B H e) (j : ℕ) :
    coxeterComponent B C (extendedPeriod b θ) j =
      coxeterCasimir B b e (extendedPeriod b θ) (j : ZMod (extendedPeriod b θ)) := by
  have hV := isPeriodicGrading_heightPart hθ hB_inv (b := b)
  obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
  have hbij : Function.Bijective B := (LinearMap.BilinForm.toDual B hB).bijective
  refine (TensorProduct.comm ℂ g g).injective
    ((LinearMap.BilinForm.tensorOperator_bijective hbij).injective ?_)
  have h1 := tensorOperator_comm_coxeterComponent (B := B) (C := C) (h := extendedPeriod b θ)
    (by rw [coxeterDegree_eq_heightPart hθ hC]; exact hV) hB hB_symm j
  rw [coxeterDegree_eq_heightPart hθ hC] at h1
  exact h1.trans (tensorOperator_comm_coxeterCasimir hc hBκ he hV j).symm

end Components

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}
  {hθ : ∀ β : H.root, b.height β ≤ b.height θ} {B : LinearMap.BilinForm ℂ g}
  {C : g ≃ₗ⁅ℂ⁆ g}

section Shift

variable (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))
  (e : Dual ℂ H → g)
  (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
    rootSubalgebra (extendedSimpleRoot b θ hθ) T.target)

/-- The isomorphism of a triple on the roots of `Δ₁`, extended by zero. -/
def tripleShift : End ℂ g :=
  ∑ n ∈ Finset.Ico (1 : ℤ) (extendedPeriod b θ), tripleStep T e ϑ n

/-- Its transpose. -/
def tripleBackShift : End ℂ g :=
  ∑ n ∈ Finset.Ico (1 : ℤ) (extendedPeriod b θ), tripleBackStep T e ϑ (-n)

theorem form_tripleBackShift (hB_symm : B.IsSymm) (x y : g) :
    B (tripleBackShift T e ϑ x) y = B x (tripleShift T e ϑ y) := by
  simp only [tripleShift, tripleBackShift, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hB_symm.eq x, form_tripleStep T e ϑ hB_symm, hB_symm.eq]

variable {T e ϑ} {E F : Option b.support → g}
  (he : IsNormalisedRootVectors B H e)
  (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
    F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1)
  (hϑ : IsTripleIsomorphism T E F ϑ) (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
  (hB_inv : B.lieInvariant g)

include he hB_inv in
/-- The step of a degree kills the other degrees. -/
theorem tripleStep_eq_zero_of_mem {m n : ℤ} {x : g}
    (hx : x ∈ heightPart b (extendedPeriod b θ) m) (hmn : ¬(extendedPeriod b θ : ℤ) ∣ m - n) :
    tripleStep T e ϑ n x = 0 := by
  rw [tripleStep, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  obtain ⟨c, -, -, hsum, hls, -⟩ := exists_coeff_of_mem_sourceRootsOfDegree hθ hβ
  have hmem : e (-(rootSystem H).root β) ∈ heightPart b (extendedPeriod b θ) (-n) := by
    refine rootSpace_labelSum_le_heightPart hθ (c := -c) (by simp [hsum]) ?_
    rw [labelSum_neg, hls]
    exact mem_rootSpace_neg_normalised he β
  rw [LinearMap.smulRight_apply, (isPeriodicGrading_heightPart hθ hB_inv).form_eq_zero
    (by rwa [neg_add_eq_sub]) hmem hx, zero_smul]

include he hEF hϑ hB_inv in
/-- The back step of a degree kills the other degrees. -/
theorem tripleBackStep_eq_zero_of_mem {m n : ℤ} {x : g}
    (hx : x ∈ heightPart b (extendedPeriod b θ) m) (hmn : ¬(extendedPeriod b θ : ℤ) ∣ m - n) :
    tripleBackStep T e ϑ n x = 0 := by
  rw [tripleBackStep, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  obtain ⟨c, -, hc, hsum, hls, hn, -⟩ := exists_coeff_of_mem_sourceRootsOfDegree hθ hβ
  obtain ⟨h, hm⟩ := map_mem_of_sourced hθ hEF hϑ hc (hsum ▸ hn)
    (x := e ((rootSystem H).root β)) (by rw [hls]; exact (he β).1)
  have hmem : iterateOn ϑ 1 (e ((rootSystem H).root β)) ∈
      heightPart b (extendedPeriod b θ) (-n) := by
    rw [show iterateOn ϑ 1 (e ((rootSystem H).root β)) = (ϑ ⟨_, h⟩ : g) from dif_pos h]
    exact rootSpace_labelSum_le_heightPart hθ ((T.sum_pushCoeff_eq hc).trans hsum) hm
  rw [LinearMap.smulRight_apply, (isPeriodicGrading_heightPart hθ hB_inv).form_eq_zero
    (by rwa [neg_add_eq_sub]) hmem hx, zero_smul]

include he hB_inv in
/-- The shift is the step on each degree. -/
theorem tripleShift_apply {n : ℤ} (h1 : 0 < n) (h2 : n < extendedPeriod b θ) {x : g}
    (hx : x ∈ heightPart b (extendedPeriod b θ) n) :
    tripleShift T e ϑ x = tripleStep T e ϑ n x := by
  rw [tripleShift, LinearMap.sum_apply,
    Finset.sum_eq_single_of_mem n (Finset.mem_Ico.2 ⟨by omega, h2⟩)]
  intro m hm hne
  rw [Finset.mem_Ico] at hm
  refine tripleStep_eq_zero_of_mem he hB_inv hx fun hd ↦ hne ?_
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
  omega

include he hEF hϑ hB_inv in
/-- The back shift is the back step on each degree. -/
theorem tripleBackShift_apply {n : ℤ} (h1 : n < 0) (h2 : -(extendedPeriod b θ : ℤ) < n) {x : g}
    (hx : x ∈ heightPart b (extendedPeriod b θ) n) :
    tripleBackShift T e ϑ x = tripleBackStep T e ϑ n x := by
  rw [tripleBackShift, LinearMap.sum_apply,
    Finset.sum_eq_single_of_mem (-n) (Finset.mem_Ico.2 ⟨by omega, by omega⟩), neg_neg]
  intro m hm hne
  rw [Finset.mem_Ico] at hm
  refine tripleBackStep_eq_zero_of_mem he hEF hϑ hB_inv hx fun hd ↦ hne ?_
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
  omega

include he hEF hϑ hB_inv in
/-- The powers of the shift on each degree. -/
theorem tripleShift_pow_apply {n : ℤ} (h1 : 0 < n) (h2 : n < extendedPeriod b θ) {x : g}
    (hx : x ∈ heightPart b (extendedPeriod b θ) n) (k : ℕ) :
    (tripleShift T e ϑ ^ k) x = (tripleStep T e ϑ n ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, tripleShift_apply he hB_inv h1 h2 hx]
    exact ih (tripleStep_mem_heightPart hθ he hEF hϑ n x)

include he in
/-- The back step preserves the degrees. -/
theorem tripleBackStep_mem_heightPart (n : ℤ) (x : g) :
    tripleBackStep T e ϑ n x ∈ heightPart b (extendedPeriod b θ) n := by
  rw [tripleBackStep, LinearMap.coe_sum, Finset.sum_apply]
  refine sum_mem fun β hβ ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨c, -, -, hsum, hls, -⟩ := exists_coeff_of_mem_sourceRootsOfDegree hθ hβ
  refine rootSpace_labelSum_le_heightPart hθ (c := -c) (by simp [hsum]) ?_
  rw [labelSum_neg, hls]
  exact mem_rootSpace_neg_normalised he β

include he hEF hϑ hB_inv in
/-- The powers of the back shift on each degree. -/
theorem tripleBackShift_pow_apply {n : ℤ} (h1 : n < 0) (h2 : -(extendedPeriod b θ : ℤ) < n) {x : g}
    (hx : x ∈ heightPart b (extendedPeriod b θ) n) (k : ℕ) :
    (tripleBackShift T e ϑ ^ k) x = (tripleBackStep T e ϑ n ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply,
      tripleBackShift_apply he hEF hϑ hB_inv h1 h2 hx]
    exact ih (tripleBackStep_mem_heightPart he n x)

include he hB_inv in
/-- The shift is zero on the Cartan subalgebra. -/
theorem tripleShift_apply_zero {x : g} (hx : x ∈ heightPart b (extendedPeriod b θ) 0) :
    tripleShift T e ϑ x = 0 := by
  rw [tripleShift, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun m hm ↦ tripleStep_eq_zero_of_mem he hB_inv hx fun hd ↦ ?_
  rw [Finset.mem_Ico] at hm
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
  omega

include he hEF hϑ hB_inv in
/-- The shift preserves the degrees. -/
theorem tripleShift_mem_heightPart {n : ℤ} {x : g}
    (hx : x ∈ heightPart b (extendedPeriod b θ) n) :
    tripleShift T e ϑ x ∈ heightPart b (extendedPeriod b θ) n := by
  rw [tripleShift, LinearMap.sum_apply]
  refine sum_mem fun m _ ↦ ?_
  by_cases hd : (extendedPeriod b θ : ℤ) ∣ n - m
  · rw [(isPeriodicGrading_heightPart hθ hB_inv).eq_of_dvd hd]
    exact tripleStep_mem_heightPart hθ he hEF hϑ m x
  · rw [tripleStep_eq_zero_of_mem he hB_inv hx hd]
    exact zero_mem _

include he hEF hϑ hB_symm hB_inv in
/-- The shift is nilpotent. -/
theorem tripleShift_pow_finrank : tripleShift T e ϑ ^ (finrank ℂ g + 1) = 0 := by
  have hV := isPeriodicGrading_heightPart hθ hB_inv (b := b)
  refine hV.hom_ext fun n x hx ↦ ?_
  rw [LinearMap.zero_apply]
  have hN : (0 : ℤ) < extendedPeriod b θ := by exact_mod_cast Nat.pos_of_ne_zero hV.ne_zero
  have hx' : x ∈ heightPart b (extendedPeriod b θ) (n % extendedPeriod b θ) := by
    rwa [hV.eq_of_dvd (n := n) ⟨-(n / extendedPeriod b θ), by rw [Int.emod_def]; ring⟩]
  rcases (Int.emod_nonneg n hN.ne').lt_or_eq with h1 | h1
  · rw [tripleShift_pow_apply he hEF hϑ hB_inv h1 (Int.emod_lt_of_pos n hN) hx', pow_succ',
      tripleStep_pow_finrank hθ he hEF hϑ hB_symm hB_inv, mul_zero, LinearMap.zero_apply]
  · rw [← h1] at hx'
    rw [pow_succ, End.mul_apply, tripleShift_apply_zero he hB_inv hx', map_zero]

variable (hC : ∀ (n : ℤ) (x : g), x ∈ heightPart b (extendedPeriod b θ) n →
    C x = Complex.exp (2 * Real.pi * Complex.I * n / extendedPeriod b θ) • x)

include he hEF hϑ hB hB_symm hB_inv hC in
/-- The r-matrix of the shift is the trigonometric r-matrix of the triple. -/
theorem coxeterRMatrix_tripleShift {r₀ : H ⊗[ℂ] H} (hr₀ : IsCompatibleCartanPart T r₀) :
    coxeterRMatrix B C (extendedPeriod b θ) (tripleShift T e ϑ) r₀ =
      trigonometricRMatrix T e ϑ r₀ := by
  funext u
  have hF := isLoopCayley_tripleOperator hθ he hEF hϑ hB hB_symm hB_inv hr₀
  have hV := hF.grading
  obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
  have hbij : Function.Bijective B := (LinearMap.BilinForm.toDual B hB).bijective
  refine (TensorProduct.comm ℂ g g).injective
    ((LinearMap.BilinForm.tensorOperator_bijective hbij).injective ?_)
  have hdeg := coxeterDegree_eq_heightPart hθ hC
  have h1 := tensorOperator_comm_coxeterRMatrix (B := B) (C := C) (h := extendedPeriod b θ)
    (by rw [hdeg]; exact hV) hB hB_symm (H := H)
    (fun x hx ↦ ((isCoxeterAutomorphism_of_heightPart hθ hC).mem_iff x).1 hx)
    (form_tripleBackShift T e ϑ hB_symm)
    (by rw [hdeg]; exact fun n x hx ↦ tripleShift_mem_heightPart he hEF hϑ hB_inv hx)
    (Nat.succ_ne_zero _) (tripleShift_pow_finrank he hEF hϑ hB_symm hB_inv) r₀ u
  have h2 := tensorOperator_comm_trigonometricRMatrix T ϑ hc hBκ he r₀ hF
      (fun n β hβ k ↦ tripleStep_pow_apply_root hθ he hEF hϑ hB_symm hB_inv hβ k)
      (le_finrank_of_isSourceChain hθ he hEF hϑ hB_symm hB_inv) u
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [hdeg]
  have hN : (0 : ℤ) < extendedPeriod b θ := by exact_mod_cast Nat.pos_of_ne_zero hV.ne_zero
  have key : ∀ (n : ℤ) (x : g), x ∈ heightPart b (extendedPeriod b θ) n →
      coxeterFamily (extendedPeriod b θ) (finrank ℂ g + 1) (tripleShift T e ϑ)
        (tripleBackShift T e ϑ) (B.tensorOperator (TensorProduct.comm ℂ g g
          (TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) r₀))) n x =
        tripleOperator T e ϑ r₀ n x := fun n x hx ↦ by
    rw [coxeterFamily, stepFamily, tripleOperator]
    split_ifs with h3 h4 h5 h6
    · simp only [LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ tripleShift_pow_apply he hEF hϑ hB_inv h3 h4 hx k
    · rw [tripleStep_eq_zero hθ (Finset.eq_empty_of_forall_notMem fun β hβ ↦ h4 ?_)]
      obtain ⟨-, -, -, -, -, -, h⟩ := exists_coeff_of_mem_sourceRootsOfDegree hθ hβ
      exact h
    · simp only [LinearMap.neg_apply, LinearMap.sum_apply]
      rw [Finset.sum_range_succ, tripleBackShift_pow_apply he hEF hϑ hB_inv h5 h6 hx,
        pow_succ (tripleBackStep T e ϑ n),
        tripleBackStep_pow_finrank hθ he hEF hϑ hB hB_symm hB_inv, zero_mul, LinearMap.zero_apply,
        add_zero]
      exact congrArg _ (Finset.sum_congr rfl fun k _ ↦
        tripleBackShift_pow_apply he hEF hϑ hB_inv h5 h6 hx _)
    · have h0 : tripleBackStep T e ϑ n = 0 := by
        refine Finset.sum_eq_zero fun β hβ ↦ absurd ?_ h6
        obtain ⟨-, -, -, -, -, -, h⟩ := exists_coeff_of_mem_sourceRootsOfDegree hθ hβ
        omega
      simp [h0]
    · rfl
  simp only [loopKernel, loopTail]
  congr 1
  refine finsum_congr fun n ↦ congrArg _ (LinearMap.ext fun x ↦ ?_)
  simp only [loopCorrection, End.mul_apply, LinearMap.sub_apply]
  rw [key n _ (gradingProj_mem _ _ n x)]

end Shift

section Relabel

variable {K V ι κ : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V} {α : ι → V} {α' : κ → V}

/-- A triple with other names for the labels. -/
def relabel (T : BelavinDrinfeldTriple B α) (φ : ι ↪ κ) (hφ : ∀ i, α' (φ i) = α i) :
    BelavinDrinfeldTriple B α' where
  source := T.source.map φ
  target := T.target.map φ
  map := (Finset.equivMap φ T.source).symm.trans (T.map.trans (Finset.equivMap φ T.target))
  form_map γ δ := by
    obtain ⟨γ, rfl⟩ := (Finset.equivMap φ T.source).surjective γ
    obtain ⟨δ, rfl⟩ := (Finset.equivMap φ T.source).surjective δ
    simpa [hφ] using T.form_map γ δ
  nilpotent γ := by
    obtain ⟨γ, rfl⟩ := (Finset.equivMap φ T.source).surjective γ
    obtain ⟨k, c, h0, hs, hl⟩ := T.nilpotent γ
    exact ⟨k, fun j ↦ Finset.equivMap φ T.source (c j), congrArg _ h0, fun j ↦ by simp [hs],
      by simpa using hl⟩

theorem relabel_map (T : BelavinDrinfeldTriple B α) (φ : ι ↪ κ) (hφ : ∀ i, α' (φ i) = α i)
    (γ : T.source) :
    ((relabel T φ hφ).map (Finset.equivMap φ T.source γ) : κ) = φ (T.map γ) := by
  change (Finset.equivMap φ T.target (T.map ((Finset.equivMap φ T.source).symm
    (Finset.equivMap φ T.source γ))) : κ) = _
  rw [Equiv.symm_apply_apply]
  rfl

end Relabel

section Extension

variable (hC : ∀ (n : ℤ) (x : g), x ∈ heightPart b (extendedPeriod b θ) n →
    C x = Complex.exp (2 * Real.pi * Complex.I * n / extendedPeriod b θ) • x)

/-- The labels of the extended diagram as simple weights. -/
def labelEmbedding (hθ : ∀ β : H.root, b.height β ≤ b.height θ) :
    Option b.support ↪ simpleWeights (isCoxeterAutomorphism_of_heightPart hθ hC) where
  toFun o := ⟨extendedSimpleRoot b θ hθ o, by rw [simpleWeights_eq_range hθ hC]; exact ⟨o, rfl⟩⟩
  inj' _ _ h := extendedSimpleRoot_injective hθ (congrArg Subtype.val h)

/-- The vectors of degree one and the weight of a label. -/
theorem mem_coxeterWeightSpace_label (o : Option b.support) (x : g) :
    x ∈ coxeterWeightSpace C (extendedPeriod b θ) H 1 (labelEmbedding hC hθ o) ↔
      x ∈ rootSpace H (extendedSimpleRoot b θ hθ o) := by
  refine (mem_coxeterWeightSpace_iff hθ hC 1 _ x).trans ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  refine rootSpace_labelIndex_le hθ o ?_
  rw [← root_labelIndex (hθ := hθ)] at h
  exact h

variable (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))

/-- The triple on the simple weights. -/
abbrev weightTriple :
    BelavinDrinfeldTriple (H.dualForm B)
      ((↑) : simpleWeights (isCoxeterAutomorphism_of_heightPart hθ hC) → Dual ℂ H) :=
  relabel T (labelEmbedding hC hθ) fun _ ↦ rfl

/-- The root spaces of `Δ₁` lie in the subalgebra of the triple. -/
theorem rootSpace_le_simpleSubalgebra {n : ℤ} {β : H.root} (hβ : β ∈ sourceRootsOfDegree T n)
    {x : g} (hx : x ∈ rootSpace H β.1) : x ∈ simpleSubalgebra (weightTriple hC T).source := by
  obtain ⟨c, hc, -⟩ := (mem_sourceRootsOfDegree_iff T).1 hβ
  have hv := fun γ : T.source ↦ (labelIndex b θ γ).1.exists_ne_zero
  choose v hv hv0 using hv
  refine (map_rootSpace_of_generators (LieEquiv.refl (R := ℂ)
    (L₁ := simpleSubalgebra (weightTriple hC T).source)) (fun γ : T.source ↦ labelIndex b θ γ)
    (fun γ ↦ (rootSystem H).root (labelIndex b θ γ)) ?_ v hv hv0 (fun γ ↦ ?_) β c ?_ hx).1
  · simpa only [root_labelIndex (hθ := hθ)] using
      linearIndependent_extendedSimpleRoot hθ T.exists_notMem_source
  · refine ⟨LieSubalgebra.subset_lieSpan (Set.mem_iUnion₂.2
      ⟨labelEmbedding hC hθ γ, Finset.mem_map_of_mem _ γ.2, ?_⟩), hv γ⟩
    refine (mem_coxeterWeightSpace_label hC γ _).2 ?_
    rw [← root_labelIndex (hθ := hθ)]
    exact hv γ
  · simpa only [root_labelIndex (hθ := hθ), sourceSum] using hc

/-- The sum of the root spaces of the combinations of labels of `Γ₁` of positive degree. -/
def sourceSpan : LieSubalgebra ℂ g where
  toSubmodule := ⨆ c : {c : Option b.support → ℤ // (∀ o ∉ T.source, c o = 0) ∧ 0 < ∑ o, c o},
    (rootSpace H (labelSum b θ c.1 : H → ℂ)).toSubmodule
  lie_mem' {x y} hx hy := by
    rw [AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup,
      Submodule.mem_toAddSubmonoid] at *
    induction hx using Submodule.iSup_induction' with
    | zero => rw [zero_lie]; exact zero_mem _
    | add u v _ _ hu hv => rw [add_lie]; exact add_mem hu hv
    | mem c u hu =>
      induction hy using Submodule.iSup_induction' with
      | zero => rw [lie_zero]; exact zero_mem _
      | add v w _ _ hv hw => rw [lie_add]; exact add_mem hv hw
      | mem d v hv =>
        refine Submodule.mem_iSup_of_mem
          ⟨c.1 + d.1, fun o ho ↦ by simp [c.2.1 o ho, d.2.1 o ho], ?_⟩ ?_
        · simpa [Finset.sum_add_distrib] using add_pos c.2.2 d.2.2
        · rw [labelSum_add]
          exact lie_mem_genWeightSpace_of_mem_genWeightSpace hu hv

theorem mem_sourceSpan {x : g} : x ∈ sourceSpan T ↔
    x ∈ ⨆ c : {c : Option b.support → ℤ // (∀ o ∉ T.source, c o = 0) ∧ 0 < ∑ o, c o},
      (rootSpace H (labelSum b θ c.1 : H → ℂ)).toSubmodule := Iff.rfl

/-- The subalgebra of the triple lies in the sum of root spaces. -/
theorem simpleSubalgebra_le_sourceSpan :
    simpleSubalgebra (weightTriple hC T).source ≤ sourceSpan T := by
  classical
  refine LieSubalgebra.lieSpan_le.2 fun x hx ↦ ?_
  obtain ⟨γ, hγ, hx⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨o, ho, rfl⟩ := Finset.mem_map.1 hγ
  refine Submodule.mem_iSup_of_mem ⟨Pi.single o 1, fun p hp ↦ ?_, by simp⟩ ?_
  · exact Pi.single_eq_of_ne (fun h : p = o ↦ hp (h ▸ ho)) _
  · rw [show labelSum b θ (Pi.single o 1) = extendedSimpleRoot b θ hθ o by
      rw [labelSum_def (hθ := hθ)]; simp [Pi.single_apply]]
    exact (mem_coxeterWeightSpace_label hC o x).1 hx

variable {T} {e : Dual ℂ H → g}
  {ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
    rootSubalgebra (extendedSimpleRoot b θ hθ) T.target} {E F : Option b.support → g}
  (he : IsNormalisedRootVectors B H e)
  (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
    F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1)
  (hϑ : IsTripleIsomorphism T E F ϑ) (hB_symm : B.IsSymm) (hB_inv : B.lieInvariant g)
include he hEF hϑ hB_symm hB_inv

/-- The shift is the isomorphism on the sum of root spaces. -/
theorem tripleShift_apply_of_mem {x : g} (hx : x ∈ sourceSpan T) :
    ∃ h : x ∈ rootSubalgebra (extendedSimpleRoot b θ hθ) T.source,
      tripleShift T e ϑ x = (ϑ ⟨x, h⟩ : g) := by
  rw [mem_sourceSpan] at hx
  induction hx using Submodule.iSup_induction' with
  | zero => exact ⟨zero_mem _, by
      rw [map_zero, show (⟨0, zero_mem _⟩ :
        rootSubalgebra (extendedSimpleRoot b θ hθ) T.source) = 0 from rfl, map_zero]; rfl⟩
  | add u v _ _ hu hv =>
    obtain ⟨hu, hu'⟩ := hu
    obtain ⟨hv, hv'⟩ := hv
    refine ⟨add_mem hu hv, ?_⟩
    rw [map_add, hu', hv', ← AddMemClass.coe_add, ← map_add]
    rfl
  | mem c u hu =>
    obtain ⟨h, hstep, -⟩ := tripleStep_apply_sourced hθ he hEF hϑ hB_symm hB_inv c.2.1 rfl c.2.2 hu
    refine ⟨h, ?_⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [map_zero, ← hstep, map_zero]
    · rw [← hstep]
      exact tripleShift_apply he hB_inv c.2.2 (sum_lt_period hθ T.exists_notMem_source c.2.1 hu hu0)
        (rootSpace_labelSum_le_heightPart hθ rfl hu)

/-- The shift is the isomorphism of the triple, extended by zero. -/
theorem isTripleExtension_tripleShift :
    IsTripleExtension (weightTriple hC T) (tripleShift T e ϑ) where
  map_simple γ := by
    classical
    obtain ⟨γ, rfl⟩ := (Finset.equivMap (labelEmbedding hC hθ) T.source).surjective γ
    have hmap := relabel_map T (labelEmbedding hC hθ) (α' := Subtype.val) (fun _ ↦ rfl) γ
    have hN : (1 : ℤ) < extendedPeriod b θ := by
      rw [extendedPeriod_cast hθ]
      have := one_le_height_highest hθ
      omega
    have hlabel : ∀ x ∈ rootSpace H (extendedSimpleRoot b θ hθ γ),
        (∃ h : x ∈ rootSubalgebra (extendedSimpleRoot b θ hθ) T.source,
          tripleShift T e ϑ x = (ϑ ⟨x, h⟩ : g)) ∧
          tripleShift T e ϑ x ∈ rootSpace H (extendedSimpleRoot b θ hθ (T.map γ)) := fun x hx ↦ by
      have hs : labelSum b θ (Pi.single γ.1 1) = extendedSimpleRoot b θ hθ γ := by
        rw [labelSum_def (hθ := hθ)]; simp [Pi.single_apply]
      have hc : ∀ o ∉ T.source, (Pi.single γ.1 1 : Option b.support → ℤ) o = 0 := fun o ho ↦
        Pi.single_eq_of_ne (fun h : o = γ ↦ ho (h ▸ γ.2)) _
      rw [← hs] at hx
      obtain ⟨h', h'', h⟩ := tripleStep_apply_sourced hθ he hEF hϑ hB_symm hB_inv hc (by simp)
        one_pos hx
      refine ⟨⟨h', (tripleShift_apply he hB_inv one_pos hN
        (rootSpace_labelSum_le_heightPart hθ (by simp) hx)).trans h''⟩, ?_⟩
      rw [tripleShift_apply he hB_inv one_pos hN
        (rootSpace_labelSum_le_heightPart hθ (by simp) hx)]
      rw [labelSum_pushCoeff, Finset.sum_eq_single_of_mem γ (Finset.mem_univ _) fun δ _ hδ ↦ by
        rw [Pi.single_eq_of_ne (fun h ↦ hδ (Subtype.ext h)), zero_smul], Pi.single_eq_same,
        one_smul] at h
      exact h
    rw [hmap]
    ext y
    rw [mem_coxeterWeightSpace_label, Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hlabel x ((mem_coxeterWeightSpace_label hC γ x).1 hx)).2
    · intro hy
      obtain ⟨⟨h, hE⟩, -⟩ := hlabel (E γ) (hEF γ).1
      obtain ⟨⟨_, hϑE⟩, -⟩ := hϑ.2.2.2 γ
      obtain ⟨a, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root _)
        (mem_rootSpace_idx (labelIndex b θ) root_labelIndex (hEF (T.map γ)).1)
        (fun h0 ↦ by simpa [h0] using (hEF (T.map γ)).2.2)
        (mem_rootSpace_idx (labelIndex b θ) root_labelIndex hy)
      refine ⟨a • E γ, Submodule.smul_mem _ a
        ((mem_coxeterWeightSpace_label hC γ _).2 (hEF γ).1), ?_⟩
      rw [map_smul, hE, hϑE]
  map_lie x hx y hy := by
    obtain ⟨hx', ex⟩ := tripleShift_apply_of_mem he hEF hϑ hB_symm hB_inv
      (simpleSubalgebra_le_sourceSpan hC T hx)
    obtain ⟨hy', ey⟩ := tripleShift_apply_of_mem he hEF hϑ hB_symm hB_inv
      (simpleSubalgebra_le_sourceSpan hC T hy)
    obtain ⟨h, e⟩ := tripleShift_apply_of_mem he hEF hϑ hB_symm hB_inv
      (simpleSubalgebra_le_sourceSpan hC T (LieSubalgebra.lie_mem _ hx hy))
    rw [e, ex, ey, ← LieSubalgebra.coe_bracket, ← LieEquiv.map_lie]
    rfl
  map_eq_zero j γ hd x hx := by
    by_cases hxS : x ∈ simpleSubalgebra (weightTriple hC T).source
    · rw [Submodule.disjoint_def.1 (disjoint_iff.2 hd) x hx hxS, map_zero]
    rw [tripleShift, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [tripleStep, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    have hxγ := ((mem_coxeterWeightSpace_iff hθ hC j γ x).1 hx).2
    rw [LinearMap.smulRight_apply, form_eq_zero_of_add_ne_zero hB_inv
      (mem_rootSpace_neg_normalised he β) hxγ fun h0 ↦ hxS ?_, zero_smul]
    refine rootSpace_le_simpleSubalgebra hC T hβ ?_
    rw [show (β.1 : H → ℂ) = γ by rwa [neg_add_eq_zero] at h0]
    exact hxγ

omit hEF hϑ he hB_symm hB_inv in
/-- The Cartan parts compatible with the two triples are the same. -/
theorem isCompatibleCartanPart_weightTriple {r₀ : H ⊗[ℂ] H} :
    IsCompatibleCartanPart (weightTriple hC T) r₀ ↔ IsCompatibleCartanPart T r₀ := by
  have hmap := relabel_map T (labelEmbedding hC hθ) (α' := Subtype.val) fun _ ↦ rfl
  refine and_congr Iff.rfl ⟨fun h γ ↦ ?_, fun h γ ↦ ?_⟩
  · have := h (Finset.equivMap (labelEmbedding hC hθ) T.source γ)
    rwa [hmap] at this
  · obtain ⟨γ, rfl⟩ := (Finset.equivMap (labelEmbedding hC hθ) T.source).surjective γ
    rw [hmap]
    exact h γ

/-- The trigonometric r-matrix of a triple of the extended diagram is an r-matrix of the Coxeter
automorphism. -/
theorem exists_coxeterRMatrix_eq_trigonometricRMatrix (hB : B.Nondegenerate) {r₀ : H ⊗[ℂ] H}
    (hr₀ : IsCompatibleCartanPart T r₀) :
    ∃ θ' : End ℂ g, IsTripleExtension (weightTriple hC T) θ' ∧
      IsCompatibleCartanPart (weightTriple hC T) r₀ ∧
      coxeterRMatrix B C (extendedPeriod b θ) θ' r₀ = trigonometricRMatrix T e ϑ r₀ :=
  ⟨_, isTripleExtension_tripleShift hC he hEF hϑ hB_symm hB_inv,
    (isCompatibleCartanPart_weightTriple hC).2 hr₀,
    coxeterRMatrix_tripleShift he hEF hϑ hB hB_symm hB_inv hC hr₀⟩

end Extension

end FurtherNotions
