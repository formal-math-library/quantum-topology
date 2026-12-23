import Canon.Lemmas.Lie.TrigonometricRMatrix.TripleCayley
import Canon.Lemmas.Links.Lie.SlTwoTriple
import Canon.Lemmas.Links.Lie.TripleDegree
import Canon.Published.Lie.PrincipalGradation

/-!
# The pieces of a simple Lie algebra for heights modulo the Coxeter number

The components of the principal gradation whose degrees are congruent modulo the Coxeter number form
a piece of a simple Lie algebra. On the piece of its degree an operator of a trigonometric r-matrix
is an operator of the triple, so that the equations of those operators hold for it.

## Main results

* `Published.Lie.mem_heightPart_of_mem_principalGradation`: the components that make up a piece.
* `Published.Lie.trigonometricOperator_apply_of_mem`: the operators on the pieces of their degrees.
* `Published.Lie.SlTwo.iterateTensor_triple`: the terms with iterates for a triple of `sl₂`.
* `Published.Lie.SlTwo.tensorOperator_coxeterCasimir`: the projections onto the pieces of `sl₂`.
-/

noncomputable section

open Module LieAlgebra LieAlgebra.BelavinDrinfeld LieAlgebra.IsKilling TensorProduct
open Published.Links.TrigonometricOperator (trigonometricOperator_eq_mul_gradingProj)

namespace Published.Lie

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {B : LinearMap.BilinForm ℂ g} {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
  {b : (rootSystem H).Base} {θ : H.root} {hθ : ∀ β : H.root, b.height β ≤ b.height θ}

/-- A component of the principal gradation lies in the piece of its degree modulo the Coxeter
number, which is one more than the height of the highest root. -/
theorem mem_heightPart_of_mem_principalGradation (hθ : ∀ β : H.root, b.height β ≤ b.height θ)
    {i n : ℤ} (hi : b.height θ + 1 ∣ i - n) {x : g} (hx : x ∈ principalGradation b i) :
    x ∈ heightPart b (extendedPeriod b θ) n := by
  rw [← extendedPeriod_cast hθ] at hi
  refine (sup_le (iSup_le fun h y hy ↦ ?_) (iSup₂_le fun β hβ y hy ↦ ?_) :
    principalGradation b i ≤ _) hx
  · subst h
    exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (by simpa using hi) hy)
  · exact mem_heightPart_of_mem_rootSpace _ β (hβ ▸ hi) hy

section Triple

variable {T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)} {e : Dual ℂ H → g}
  {E F : Option b.support → g}
  {ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
    rootSubalgebra (extendedSimpleRoot b θ hθ) T.target} {r₀ : H ⊗[ℂ] H}
  (he : IsNormalisedRootVectors B H e) (hϑ : IsTripleIsomorphism T E F ϑ)
  (hr₀ : IsCompatibleCartanPart T r₀)
include he hϑ

open Classical in
/-- On the root space of a root of `Δ₁` of degree `n` the powers of the step of the triple are the
iterates of `ϑ`, as long as these stay on the root spaces of `Δ₁`. -/
theorem tripleStep_pow_apply_of_mem_rootSpace {n : ℤ} {β : H.root}
    (hβ : β ∈ sourceRootsOfDegree T n) {x : g} (hx : x ∈ rootSpace H β.1) (k : ℕ) :
    (tripleStep T e ϑ n ^ k) x =
      if IsSourceChain T k ((rootSystem H).root β) then iterateOn ϑ k x else 0 := by
  obtain ⟨a, -, ha⟩ := IsSimple.exists_eq_mul_killingForm hϑ.1 hϑ.2.1
  have hs : B.IsSymm := ⟨fun x y ↦ by simp [ha, LieModule.traceForm_comm ℂ g g x y]⟩
  obtain ⟨r, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root β) (he β).1
    (he.mem_and_ne_zero β).2 hx
  rw [map_smul, iterateOn_smul, ← smul_ite_zero,
    tripleStep_pow_apply_root hθ he hϑ.2.2.1 hϑ hs hϑ.2.1 hβ]

/-- On the Cartan subalgebra the step of the triple is zero. -/
theorem tripleStep_apply_of_mem (n : ℤ) {x : g} (hx : x ∈ H) : tripleStep T e ϑ n x = 0 := by
  obtain ⟨a, -, ha⟩ := IsSimple.exists_eq_mul_killingForm hϑ.1 hϑ.2.1
  let := (rootSystem H).indexNeg
  rw [tripleStep, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  rw [LinearMap.smulRight_apply, ← BelavinDrinfeldTriple.root_neg, (he.form_cartan ha (-β) hx).1,
    zero_smul]

include hr₀

/-- The form of a triple isomorphism is symmetric, and the operators of the triple satisfy the
equations on the pieces. -/
theorem isSymm_and_isLoopCayley : B.IsSymm ∧ IsLoopCayley B (extendedPeriod b θ)
    (heightPart b (extendedPeriod b θ)) (tripleOperator T e ϑ r₀) := by
  obtain ⟨a, -, ha⟩ := IsSimple.exists_eq_mul_killingForm hϑ.1 hϑ.2.1
  have hs : B.IsSymm := ⟨fun x y ↦ by simp [ha, LieModule.traceForm_comm ℂ g g x y]⟩
  exact ⟨hs, isLoopCayley_tripleOperator hθ he hϑ.2.2.1 hϑ hϑ.1 hs hϑ.2.1 hr₀⟩

/-- On the piece of its degree an operator of a trigonometric r-matrix is the operator of the
triple. -/
theorem trigonometricOperator_apply_of_mem {n : ℤ} {x : g}
    (hx : x ∈ heightPart b (extendedPeriod b θ) n) :
    trigonometricOperator T e ϑ r₀ n x = tripleOperator T e ϑ r₀ n x := by
  rw [trigonometricOperator_eq_mul_gradingProj he hϑ hr₀, Module.End.mul_apply,
    (isPeriodicGrading_heightPart hθ hϑ.2.1).gradingProj_apply_self hϑ.1 hx]

end Triple

namespace SlTwo

open SpecialLinear Sl2Chevalley

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The terms with iterates for the triple `α ↦ -α`: there is one, in degree `1`. -/
theorem iterateTensor_triple (v : Dual ℂ (cartan ℂ) → sl (Fin 2) ℂ) (n : ℕ) :
    iterateTensor triple v isom n =
      if n = 1 then v (-root) ⊗ₜ[ℂ] iterateOn isom 1 (v root) else 0 :=
  finsum_iterates (fun k φ ↦ v (-φ) ⊗ₜ[ℂ] iterateOn isom k (v φ)) n

/-- The piece of degree `n` of `sl₂` is spanned by `e` and `f` for odd `n` and by `h` for even `n`,
and the operator of the component `t_{-n}` of the Casimir tensor is the projection onto it. -/
theorem tensorOperator_coxeterCasimir (n : ℤ) :
    let P := tensorOperator (traceForm ℂ) (coxeterCasimir (traceForm ℂ) base rootVector
      ((base.height label.1).toNat + 1) (-n : ℤ))
    P (e ℂ) = (if 2 ∣ n then 0 else e ℂ) ∧ P (f ℂ) = (if 2 ∣ n then 0 else f ℂ) ∧
      P (h ℂ) = if 2 ∣ n then h ℂ else 0 := by
  intro P
  have hV := isPeriodicGrading_heightPart height_le (lieInvariant_traceForm ℂ)
  have hP : P = _ := Links.TrigonometricOperator.tensorOperator_coxeterCasimir
    isNormalisedRootVectors isTripleIsomorphism_isom n
  have hl : base.height label.1 = 1 := RootPairing.Base.height_one_of_mem_support label.2
  have he : e ℂ ∈ heightPart base (extendedPeriod base label.1) 1 :=
    mem_heightPart_of_mem_rootSpace _ label.1 (by rw [hl]; simp) mem_rootSpace.1
  have hf : f ℂ ∈ heightPart base (extendedPeriod base label.1) (-1) := by
    refine mem_heightPart_of_mem_rootSpace _
      ((rootSystem (cartan ℂ)).reflectionPerm label.1 label.1) ?_ ?_
    · let := (rootSystem (cartan ℂ)).indexNeg
      change _ ∣ base.height (-label.1) - -1
      rw [RootPairing.Base.height_reflectionPerm_self, hl]
      simp
    · have := mem_rootSpace.2
      rwa [← root_reflectionPerm_label] at this
  have hh : h ℂ ∈ heightPart base (extendedPeriod base label.1) 0 :=
    mem_heightPart_zero _ (hCartan ℂ).2
  have h2 : (extendedPeriod base label.1 : ℤ) = 2 := by rw [extendedPeriod_cast height_le, hl]; rfl
  rw [hP, hV.gradingProj_apply (nondegenerate_traceForm ℂ) he,
    hV.gradingProj_apply (nondegenerate_traceForm ℂ) hf,
    hV.gradingProj_apply (nondegenerate_traceForm ℂ) hh, h2]
  simp only [show (2 : ℤ) ∣ 1 - n ↔ ¬2 ∣ n by omega, show (2 : ℤ) ∣ -1 - n ↔ ¬2 ∣ n by omega,
    show (2 : ℤ) ∣ 0 - n ↔ 2 ∣ n by omega, ite_not, and_self]

end SlTwo

end Published.Lie

end
