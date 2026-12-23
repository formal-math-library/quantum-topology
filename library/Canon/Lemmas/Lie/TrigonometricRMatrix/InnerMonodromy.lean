import Canon.Lemmas.Lie.HighestWeightMaximalSubmodule
import Canon.Lemmas.Lie.SpectralYangBaxter.Trigonometric
import Canon.Lemmas.Lie.TrigonometricRMatrix.Classification
import Canon.Lemmas.Lie.TrigonometricRMatrix.Gauge
import Canon.Lemmas.Lie.TrigonometricRMatrix.PoleMonodromy
import Canon.Lemmas.Lie.TrigonometricRMatrix.Reduction

/-!
# The monodromy of the solutions equivalent to those of triples

Along a zero `v` of `exp u - 1` the solution of a triple changes by the automorphism
`exp (v ad a)` in the first leg, where `a` is the element of the Cartan subalgebra on which each
simple root is the inverse of the Coxeter number.  A holomorphic equivalence changes such an
automorphism within the entire families through the identity.  So the monodromy of a solution
equivalent to one of a triple lies on such a family.

## Main results

* `FurtherTheorems.TwistedTrigonometric.exists_path_of_isHolomorphicallyEquivalent`: the monodromy of
  a solution equivalent to one of a triple.
-/

noncomputable section

open TensorProduct Module Filter Topology Set Complex
open LieAlgebra LieAlgebra.IsKilling LieAlgebra.BelavinDrinfeld

namespace FurtherTheorems.TwistedTrigonometric

section Kernel

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {B : LinearMap.BilinForm ℂ g} {N : ℕ} {V : ℤ → Submodule ℂ g} {F : ℤ → Module.End ℂ g}

/-- Along a zero of `exp u - 1` the kernel of a family changes by the operator that scales the
degrees. -/
theorem loopKernel_add (hF : IsLoopCayley B N V F) {A : Module.End ℂ g} {v : ℂ} (hv : exp v = 1)
    (hA : ∀ (n : ℤ) (x : g), x ∈ V n → A x = loopExp N n v • x) (u : ℂ) :
    loopKernel N V F (u + v) = A ∘ₗ loopKernel N V F u := by
  obtain ⟨D, hD⟩ := hF.eventually
  refine LinearMap.ext fun x ↦ ?_
  have hP : ∀ n : ℤ, loopExp N n (u + v) • gradingProj N V n x =
      A (loopExp N n u • gradingProj N V n x) := fun n ↦ by
    rw [map_smul, hA n _ (gradingProj_mem N V n x), smul_smul, loopExp_add_arg]
  have hC : ∀ n : ℤ, loopExp N n (u + v) • loopCorrection N V F n x =
      A (loopExp N n u • loopCorrection N V F n x) := fun n ↦ by
    rw [map_smul, hA n (loopCorrection N V F n x) ?_, smul_smul, loopExp_add_arg]
    have hx := gradingProj_mem N V n x
    rw [loopCorrection, Module.End.mul_apply, LinearMap.sub_apply]
    refine sub_mem (hF.map_mem hx) ?_
    split_ifs
    exacts [hx, zero_mem _]
  simp only [loopKernel, loopPrincipal, loopTail_eq_sum hD, exp_add, hv, mul_one,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sub,
    map_smul A (exp u - 1)⁻¹, map_sum, hP, hC]

/-- The operator of the second leg after a map of the first leg. -/
theorem tensorOperator_comm_rTensor (f : Module.End ℂ g) (t : g ⊗[ℂ] g) :
    B.tensorOperator (TensorProduct.comm ℂ g g (LinearMap.rTensor g f t)) =
      f ∘ₗ B.tensorOperator (TensorProduct.comm ℂ g g t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht, LinearMap.comp_add]
  | tmul x y => exact LinearMap.ext fun η ↦ by simp

variable [FiniteDimensional ℂ g] {r : ℂ → g ⊗[ℂ] g}

/-- A tensor valued function with the kernel of a family changes along a zero `v` of `exp u - 1` by
the operator that scales the degrees, and its poles are such zeros. -/
theorem add_eq_rTensor (hF : IsLoopCayley B N V F) (hB : B.Nondegenerate)
    (hr : ∀ u, B.tensorOperator (TensorProduct.comm ℂ g g (r u)) = loopKernel N V F u) :
    (∀ (A : Module.End ℂ g) (v : ℂ), exp v = 1 →
        (∀ (n : ℤ) (x : g), x ∈ V n → A x = loopExp N n v • x) →
        ∀ u, r (u + v) = LinearMap.rTensor g A (r u)) ∧
      ∀ p ∈ poleSet r, exp p = 1 := by
  have hbij : Function.Bijective B.tensorOperator :=
    LinearMap.BilinForm.tensorOperator_bijective (LinearMap.BilinForm.toDual B hB).bijective
  refine ⟨fun A v hv hA u ↦ (TensorProduct.comm ℂ g g).injective (hbij.injective ?_),
    fun p ⟨ψ, hψ⟩ ↦ ?_⟩
  · rw [hr, tensorOperator_comm_rTensor, hr, loopKernel_add hF hv hA]
  · by_contra hp
    obtain ⟨D, hD⟩ := hF.eventually
    let e : g ⊗[ℂ] g ≃ₗ[ℂ] Module.End ℂ g :=
      TensorProduct.comm ℂ g g ≪≫ₗ LinearEquiv.ofBijective B.tensorOperator hbij
    have he : (fun u ↦ ψ (r u)) = fun u ↦ (ψ ∘ₗ e.symm.toLinearMap) (loopKernel N V F u) :=
      funext fun u ↦ congrArg ψ (e.eq_symm_apply.2 (hr u))
    rw [he] at hψ
    exact hψ.not_ge ((analyticAt_loopKernel hD _ p).2 hp).meromorphicOrderAt_nonneg

end Kernel

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]

/-- A translation that acts on a map through an automorphism in the first leg acts so on every
holomorphically equivalent map, after the change of scale. -/
theorem eventuallyEq_translate {r r' : ℂ → g ⊗[ℂ] g} (hr : IsMeromorphicMapOn r univ)
    (hr' : IsMeromorphicMapOn r' univ) {c μ : ℂ} (hμ : μ ≠ 0) {φ : ℂ → g ≃ₗ⁅ℂ⁆ g}
    (h : ∀ u v : ℂ, IsRegularAt r' (u - v) → IsRegularAt r (μ * (u - v)) →
      r' (u - v) = c • TensorProduct.map (φ u : g →ₗ[ℂ] g) (φ v : g →ₗ[ℂ] g) (r (μ * (u - v))))
    {p : ℂ} {A : g ≃ₗ⁅ℂ⁆ g}
    (hA : (fun u => r (u + p)) =ᶠ[codiscrete ℂ]
      fun u => LinearMap.rTensor g (A : g →ₗ[ℂ] g) (r u)) :
    (fun u => r' (u + p / μ)) =ᶠ[codiscrete ℂ] fun u => LinearMap.rTensor g
      ((φ 0).symm.trans (A.trans (φ (p / μ))) : g →ₗ[ℂ] g) (r' u) := by
  refine mem_codiscrete.2 fun z => disjoint_principal_right.2 ?_
  rw [compl_compl]
  have hmul := tendsto_affine_nhdsNE hμ 0 z
  have hmul' := tendsto_affine_nhdsNE hμ p z
  have hadd := tendsto_affine_nhdsNE one_ne_zero (p / μ) z
  have hA' := disjoint_principal_right.1 (mem_codiscrete.1 hA (μ * z + 0))
  rw [compl_compl] at hA'
  filter_upwards [(eventually_isRegularAt z).2 hr',
    hadd.eventually ((eventually_isRegularAt _).2 hr'),
    hmul.eventually ((eventually_isRegularAt _).2 hr),
    hmul'.eventually ((eventually_isRegularAt _).2 hr), hmul.eventually hA'] with w h1 h2 h3 h4 h5
  have e1 : p / μ - -w = w + p / μ := by ring
  have e2 : μ * (w + p / μ) = μ * w + p := by field_simp
  have h6 := h (p / μ) (-w) (by rwa [e1, ← one_mul w]) (by rwa [e1, e2])
  have h7 := h 0 (-w) (by simpa using h1) (by simpa using h3)
  simp only [add_zero] at h5
  rw [e1, e2, h5] at h6
  rw [zero_sub, neg_neg] at h7
  change r' (w + p / μ) = LinearMap.rTensor g _ (r' w)
  rw [h6, h7, map_smul]
  congr 1
  rw [LinearMap.rTensor, LinearMap.rTensor, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp, ← TensorProduct.map_comp]
  congr 2
  exact LinearMap.ext fun x ↦ by simp

variable [IsSimple ℂ g]

/-- The automorphism through which a translation acts on a nondegenerate solution is unique. -/
theorem eq_of_rTensor_eventuallyEq {r : ℂ → g ⊗[ℂ] g} (hr : IsDifferenceYangBaxterSolution r univ)
    (hnd : IsNondegenerateOn r univ) {A A' : g ≃ₗ⁅ℂ⁆ g}
    (h : ∀ᶠ u in 𝓝[≠] (0 : ℂ), LinearMap.rTensor g (A : g →ₗ[ℂ] g) (r u) =
      LinearMap.rTensor g (A' : g →ₗ[ℂ] g) (r u)) : A = A' := by
  obtain ⟨u, hu, hb⟩ := (h.and (isSolutionOn_contractCLM isOpen_univ isPreconnected_univ
    (mem_univ 0) hr hnd).nondegenerate).exists
  refine LieEquiv.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := hb.2 x
  have h1 := congrArg (fun t ↦ killingContract ℂ g t y) hu
  simp only [killingContract_rTensor] at h1
  exact h1

variable {B : LinearMap.BilinForm ℂ g} {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
  {b : (rootSystem H).Base} {θ : H.root} {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
  {E F : Option b.support → g}

/-- The element of the Cartan subalgebra on which the roots are their heights over the period
scales the parts of the grading by heights. -/
theorem exists_expAdjoint_heightPart (b : (rootSystem H).Base) (θ : H.root) :
    ∃ a : g, ∀ v : ℂ, exp v = 1 → ∀ (n : ℤ) (x : g), x ∈ heightPart b (extendedPeriod b θ) n →
      expAdjoint a v x = loopExp (extendedPeriod b θ) n v • x := by
  obtain ⟨h, hh⟩ := exists_apply_root_eq_height H b
  set N := extendedPeriod b θ
  have hN : N ≠ 0 := Nat.succ_ne_zero _
  refine ⟨(N : ℂ)⁻¹ • (h : g), fun v hv n x hx ↦ ?_⟩
  have hdvd : ∀ m : ℤ, (N : ℤ) ∣ m - n → loopExp N m v = loopExp N n v := fun m ⟨k, hk⟩ ↦ by
    rw [show m = n + N * k by linarith, loopExp_mul_period hN, hv, one_zpow, mul_one]
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, smul_add]
  congr 1
  · by_cases hd : (N : ℤ) ∣ n
    · rw [iSup_pos hd] at hy
      have h0 : ⁅(N : ℂ)⁻¹ • (h : g), y⁆ = (0 : ℂ) • y := by
        have h1 : ⁅(h : g), y⁆ = 0 := congrArg Subtype.val (trivial_lie_zero H H h ⟨y, hy⟩)
        rw [smul_lie, h1, smul_zero, zero_smul]
      rw [expAdjoint_apply_of_lie_eq_smul h0, zero_mul, exp_zero, one_smul, ← hdvd 0 (by simpa),
        loopExp]
      simp
    · rw [iSup_neg hd, Submodule.mem_bot] at hy
      simp [hy]
  · clear hx
    induction hz using Submodule.iSup_induction' with
    | zero => simp
    | add u w _ _ hu hw => rw [map_add, smul_add, hu, hw]
    | mem β w hw =>
      have h1 : ⁅(N : ℂ)⁻¹ • (h : g), w⁆ = ((b.height β.1 : ℂ) / N) • w := by
        have h2 : ⁅(h : g), w⁆ = β.1.1 h • w := lie_eq_smul_of_mem_rootSpace hw h
        rw [smul_lie, h2, hh, smul_smul, div_eq_inv_mul]
      rw [expAdjoint_apply_of_lie_eq_smul h1, ← hdvd _ β.2, loopExp]
      congr 2
      ring

/-- **The monodromy of a solution equivalent to one of a triple.**  If a translation acts on such a
solution through an automorphism in the first leg, then this automorphism lies on an entire family
of automorphisms through the identity. -/
theorem exists_path_of_isHolomorphicallyEquivalent (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
    (hB_inv : B.lieInvariant g)
    (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
      F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1)
    {T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)} {e : Dual ℂ H → g}
    {ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
      rootSubalgebra (extendedSimpleRoot b θ hθ) T.target} {r₀ : H ⊗[ℂ] H}
    (he : IsNormalisedRootVectors B H e) (hϑ : IsTripleIsomorphism T E F ϑ)
    (hr₀ : IsCompatibleCartanPart T r₀) {r : ℂ → g ⊗[ℂ] g} (hr : IsMeromorphicMapOn r univ)
    (heq : IsHolomorphicallyEquivalent r (trigonometricRMatrix T e ϑ r₀)) {p : ℂ}
    {A : g ≃ₗ⁅ℂ⁆ g} (hA : (fun u => r (u + p)) =ᶠ[codiscrete ℂ]
      fun u => LinearMap.rTensor g (A : g →ₗ[ℂ] g) (r u)) :
    ∃ φ : ℂ → g ≃ₗ⁅ℂ⁆ g, (∀ x, φ 0 x = x) ∧
      (∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u => ξ (φ u x)) ∧ φ 1 = A := by
  obtain ⟨k, hk, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
  have hF := isLoopCayley_tripleOperator hθ he hEF hϑ hB hB_symm hB_inv hr₀
  have hT := add_eq_rTensor hF hB fun u ↦
    tensorOperator_comm_trigonometricRMatrix T ϑ hk hBκ he r₀ hF
      (fun n β hβ k ↦ tripleStep_pow_apply_root hθ he hEF hϑ hB_symm hB_inv hβ k)
      (le_finrank_of_isSourceChain hθ he hEF hϑ hB_symm hB_inv) u
  obtain ⟨hsol, hnd, htrig⟩ :=
    trigonometricRMatrix_isSolution hB hB_symm hB_inv hθ hEF T e ϑ r₀ he hϑ hr₀
  obtain ⟨c, μ, φ, -, hμ, hφ, h⟩ := heq
  have hA' := eventuallyEq_translate hr hsol.1 hμ h hA
  -- the translation is along a zero of `exp u - 1`
  have hv : exp (p / μ) = 1 :=
    hT.2 _ ((mem_poleSet_iff_exists_translate hsol hnd).2 ⟨_, hA'⟩)
  obtain ⟨a, ha⟩ := exists_expAdjoint_heightPart b θ
  obtain ⟨P, hP, hP0, hPd⟩ := exists_expAdjoint_path a
  have hAP : (φ 0).symm.trans (A.trans (φ (p / μ))) = P (p / μ) :=
    eq_of_rTensor_eventuallyEq hsol hnd <|
      (eventually_nhdsNE_of_codiscrete hA' 0).mono fun u hu ↦
        hu.symm.trans (by rw [hP]; exact hT.1 _ _ hv (ha _ hv) u)
  refine ⟨fun t ↦ (φ 0).trans ((P (t * (p / μ))).trans (φ (t * (p / μ))).symm), fun x ↦ ?_,
    fun x ξ ↦ ?_, LieEquiv.ext fun x ↦ ?_⟩
  · simp [hP0]
  · exact differentiable_comp_path (fun t ↦ (φ (t * (p / μ))).symm) (fun t ↦ P (t * (p / μ)))
      (fun y η ↦ differentiable_comp_affine (fun u ↦ (φ u).symm) (differentiable_symm_path φ hφ) _ y
        η) (differentiable_comp_affine P hPd _) (φ 0 x) ξ
  · simp [← hAP]

end FurtherTheorems.TwistedTrigonometric

end
