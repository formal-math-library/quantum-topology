import Canon.Lemmas.Lie.TrigonometricRMatrix.Extraction
import Canon.Lemmas.Lie.TrigonometricRMatrix.HighestRootUnique
import Canon.Lemmas.Lie.TrigonometricRMatrix.InnerMonodromy

/-!
# Solutions with a given monodromy

An automorphism of finite order whose fixed vectors commute is the monodromy of a nondegenerate
trigonometric solution: the components `t_j` of the Casimir tensor along its eigenspaces give
`t₀ / 2 + (exp u - 1)⁻¹ ∑ exp (j u / N) t_j`.  If it lies on an entire family of automorphisms
through the identity, then it fixes a Cartan subalgebra.

## Main results

* `FurtherTheorems.TwistedTrigonometric.exists_solution`: the standard solution of an automorphism.
* `FurtherTheorems.TwistedTrigonometric.exists_forall_mem_map_eq`: the Cartan subalgebra it fixes when
  it lies on an entire family through the identity.
* `FurtherTheorems.TwistedTrigonometric.exists_twisted_solution`,
  `FurtherTheorems.TwistedTrigonometric.not_forall_exists_triple`: otherwise its standard solution is
  not equivalent to the solution of any triple.
-/

noncomputable section

open TensorProduct Module Module.End Set Complex
open LieAlgebra LieAlgebra.BelavinDrinfeld

namespace FurtherTheorems.TwistedTrigonometric

/-- The scalars of the standard solution in positive, zero and negative degrees. -/
def standardScalar (K : Type*) [Field K] (n : ℤ) : K :=
  if 0 < n then 1 else if n = 0 then 2⁻¹ else 0

/-- On a periodic grading with commuting part of degree zero the scalars `1`, `1 / 2` and `0` in
positive, zero and negative degrees satisfy the loop equations. -/
theorem isLoopCayley_standardScalar {K L : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] {B : LinearMap.BilinForm K L} {N : ℕ} {V : ℤ → Submodule K L}
    (hV : IsPeriodicGrading B N V) (h0 : ∀ x ∈ V 0, ∀ y ∈ V 0, ⁅x, y⁆ = 0) :
    IsLoopCayley B N V fun n ↦ standardScalar K n • 1 where
  grading := hV
  map_mem hx := Submodule.smul_mem _ _ hx
  lie_map {m n x y} hx hy := by
    have h : (standardScalar K m * standardScalar K n) • ⁅x, y⁆ = (standardScalar K (m + n) *
        (standardScalar K m + standardScalar K n - 1)) • ⁅x, y⁆ := by
      by_cases hmn : m = 0 ∧ n = 0
      · rw [h0 x (hmn.1 ▸ hx) y (hmn.2 ▸ hy), smul_zero, smul_zero]
      congr 1
      rcases lt_trichotomy m 0 with hm | rfl | hm <;> rcases lt_trichotomy n 0 with hn | rfl | hn
      all_goals
        simp_all [standardScalar, add_pos, add_neg, not_lt_of_gt, ne_of_lt, ne_of_gt]
    simp only [LinearMap.smul_apply, Module.End.one_apply]
    rw [smul_lie, lie_smul, smul_smul, h, smul_lie]
    module
  form_map {n x y} hx hy := by
    have h : standardScalar K n + standardScalar K (-n) = 1 := by
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · simp [standardScalar, hn, not_lt_of_gt hn, ne_of_lt hn]
      · simp [standardScalar]
        norm_num
      · simp [standardScalar, hn, not_lt_of_gt hn, ne_of_gt hn]
    simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_eq_mul, ← add_mul, h,
      one_mul]
  eventually := ⟨0, fun n x _ ↦ ⟨fun h ↦ by simp at h; simp [standardScalar, h], fun h ↦ by
    simp at h; simp [standardScalar, h.not_gt, h.ne]⟩⟩

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  (A : g ≃ₗ⁅ℂ⁆ g) {N : ℕ} (hN : N ≠ 0) (hA : (A : g →ₗ[ℂ] g) ^ N = 1)
  (h0 : ∀ x y, A x = x → A y = y → ⁅x, y⁆ = 0)
include hN hA h0

omit [IsSimple ℂ g] in
/-- The loop equations on the eigenspaces of an automorphism. -/
theorem isLoopCayley_eigenspace : IsLoopCayley (killingForm ℂ g) N
    (fun n : ℤ ↦ eigenspace (A : g →ₗ[ℂ] g) (exp (2 * Real.pi * I / N) ^ n))
    fun n ↦ standardScalar ℂ n • 1 :=
  isLoopCayley_standardScalar (isPeriodicGrading_eigenspace A hN hA) fun x hx y hy ↦
    h0 x y (by simpa using mem_eigenspace_iff.1 hx) (by simpa using mem_eigenspace_iff.1 hy)

/-- **The standard solution of an automorphism.**  An automorphism of finite order whose fixed
vectors commute is the monodromy along `2 π i` of a nondegenerate trigonometric solution. -/
theorem exists_solution : ∃ r : ℂ → g ⊗[ℂ] g, IsDifferenceYangBaxterSolution r univ ∧
    IsNondegenerateOn r univ ∧ IsTrigonometric r ∧
    ∀ u, r (u + 2 * Real.pi * I) = LinearMap.rTensor g (A : g →ₗ[ℂ] g) (r u) := by
  have hF := isLoopCayley_eigenspace A hN hA h0
  have hB := IsKilling.killingForm_nondegenerate ℂ g
  have : Nontrivial g := IsSimple.nontrivial ℂ g
  have hsurj : ∀ f, ∃ t : g ⊗[ℂ] g,
      (killingForm ℂ g).tensorOperator (TensorProduct.comm ℂ g g t) = f :=
    (LinearMap.BilinForm.tensorOperator_bijective
      (LinearMap.BilinForm.toDual _ hB).bijective).2.comp (TensorProduct.comm ℂ g g).surjective
  choose t ht using hsurj
  obtain ⟨h1, h2, h3⟩ := hF.isTrigonometric_solution hB ⟨LieModule.traceForm_comm ℂ g g⟩
    (LieModule.traceForm_lieInvariant ℂ g g) fun u ↦ ht _
  refine ⟨_, h1, h2, h3, (add_eq_rTensor hF hB fun u ↦ ht _).1 _ _ exp_two_pi_mul_I fun n x hx ↦ ?_⟩
  rw [mem_eigenspace_iff.1 hx, ← exp_int_mul, loopExp]
  ring_nf

/-- Such an automorphism on an entire family through the identity fixes an image of every Cartan
subalgebra. -/
theorem exists_forall_mem_map_eq (P : ℂ → g ≃ₗ⁅ℂ⁆ g) (hP0 : ∀ x, P 0 x = x)
    (hP : ∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u => ξ (P u x)) (hP1 : P 1 = A)
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra] :
    ∃ φ : g ≃ₗ⁅ℂ⁆ g, ∀ x ∈ H, A (φ x) = φ x := by
  have hF := isLoopCayley_eigenspace A hN hA h0
  have hfix : ∀ x, A x = x ↔
      x ∈ eigenspace (A : g →ₗ[ℂ] g) (exp (2 * Real.pi * I / N) ^ (0 : ℤ)) := fun x ↦ by
    rw [mem_eigenspace_iff, zpow_zero, one_smul]
    rfl
  subst hP1
  obtain ⟨φ, hφ⟩ := hF.exists_framed P hP0 hP hN hA hfix H
  exact ⟨φ.symm, fun x hx ↦ (hfix _).2 (mem_mapGrading.1 (hφ.le_zero hx))⟩

/-- **Twisted solutions.**  If such an automorphism fixes no image of some Cartan subalgebra, then
it is the monodromy of a nondegenerate trigonometric solution that is not holomorphically equivalent
to the solution of any triple. -/
theorem exists_twisted_solution {H' : LieSubalgebra ℂ g} [H'.IsCartanSubalgebra]
    (hH' : ∀ φ : g ≃ₗ⁅ℂ⁆ g, ∃ x ∈ H', A (φ x) ≠ φ x) :
    ∃ r : ℂ → g ⊗[ℂ] g, IsDifferenceYangBaxterSolution r univ ∧ IsNondegenerateOn r univ ∧
      IsTrigonometric r ∧
      ∀ (B : LinearMap.BilinForm ℂ g), B.Nondegenerate → B.IsSymm → B.lieInvariant g →
      ∀ (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra] (b : (IsKilling.rootSystem H).Base)
        (θ : H.root) (hθ : ∀ β : H.root, b.height β ≤ b.height θ) (E F : Option b.support → g),
        (∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
          F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1) →
      ∀ (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)) (e : Dual ℂ H → g)
        (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
          rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) (r₀ : H ⊗[ℂ] H),
        IsNormalisedRootVectors B H e → IsTripleIsomorphism T E F ϑ → IsCompatibleCartanPart T r₀ →
        ¬ IsHolomorphicallyEquivalent r (trigonometricRMatrix T e ϑ r₀) := by
  obtain ⟨r, h1, h2, h3, hr⟩ := exists_solution A hN hA h0
  refine ⟨r, h1, h2, h3, fun B hB hs hi H _ b θ hθ E F hEF T e ϑ r₀ he hϑ hr₀ heq ↦ ?_⟩
  obtain ⟨P, hP0, hP, hP1⟩ := exists_path_of_isHolomorphicallyEquivalent hB hs hi hEF he hϑ hr₀ h1.1
    heq (.of_forall hr)
  obtain ⟨φ, hφ⟩ := exists_forall_mem_map_eq A hN hA h0 P hP0 hP hP1 H'
  obtain ⟨x, hx, hne⟩ := hH' φ
  exact hne (hφ x hx)

omit hN hA h0 A in
/-- Every base has a highest root and normalised generators of the labels. -/
theorem exists_generators {B : LinearMap.BilinForm ℂ g} (hB : B.Nondegenerate)
    (hi : B.lieInvariant g) {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    (b : (IsKilling.rootSystem H).Base) :
    ∃ (θ : H.root) (hθ : ∀ β : H.root, b.height β ≤ b.height θ) (E F : Option b.support → g),
      ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
        F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1 := by
  obtain ⟨θ, hθ, -⟩ := IsKilling.existsUnique_forall_height_le b
  obtain ⟨e, he⟩ := exists_isNormalisedRootVectors hB hi b
  refine ⟨θ, hθ, fun o ↦ e (extendedSimpleRoot b θ hθ o), fun o ↦ e (-extendedSimpleRoot b θ hθ o),
    fun o ↦ ?_⟩
  let := (IsKilling.rootSystem H).indexNeg
  have h1 := he (labelIndex b θ o)
  have h2 := he (-labelIndex b θ o)
  rw [BelavinDrinfeldTriple.root_neg, root_labelIndex (hθ := hθ)] at h2
  rw [root_labelIndex (hθ := hθ)] at h1
  exact ⟨h1.1, h2.1, h1.2⟩

/-- For such an automorphism the exhaustion by the solutions of triples fails. -/
theorem not_forall_exists_triple {H' : LieSubalgebra ℂ g} [H'.IsCartanSubalgebra]
    (b' : (IsKilling.rootSystem H').Base) (hH' : ∀ φ : g ≃ₗ⁅ℂ⁆ g, ∃ x ∈ H', A (φ x) ≠ φ x) :
    ¬ ∀ (B : LinearMap.BilinForm ℂ g), B.Nondegenerate → B.IsSymm → B.lieInvariant g →
      ∀ (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra] (b : (IsKilling.rootSystem H).Base)
        (θ : H.root) (hθ : ∀ β : H.root, b.height β ≤ b.height θ) (E F : Option b.support → g),
        (∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
          F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1) →
      ∀ r : ℂ → g ⊗[ℂ] g, IsDifferenceYangBaxterSolution r univ → IsNondegenerateOn r univ →
        IsTrigonometric r →
        ∃ (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))
          (e : Dual ℂ H → g) (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
            rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) (r₀ : H ⊗[ℂ] H),
          IsNormalisedRootVectors B H e ∧ IsTripleIsomorphism T E F ϑ ∧
            IsCompatibleCartanPart T r₀ ∧
            IsHolomorphicallyEquivalent r (trigonometricRMatrix T e ϑ r₀) := by
  intro h
  have hB := IsKilling.killingForm_nondegenerate ℂ g
  have hs : (killingForm ℂ g).IsSymm := ⟨LieModule.traceForm_comm ℂ g g⟩
  have hi := LieModule.traceForm_lieInvariant ℂ g g
  obtain ⟨r, h1, h2, h3, hr⟩ := exists_twisted_solution A hN hA h0 hH'
  obtain ⟨θ, hθ, E, F, hEF⟩ := exists_generators hB hi b'
  obtain ⟨T, e, ϑ, r₀, he, hϑ, hr₀, heq⟩ := h _ hB hs hi H' b' θ hθ E F hEF r h1 h2 h3
  exact hr _ hB hs hi H' b' θ hθ E F hEF T e ϑ r₀ he hϑ hr₀ heq

end FurtherTheorems.TwistedTrigonometric

end
