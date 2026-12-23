/-
Meromorphy of the canonical solutions of the abelian qKZ equations.
-/
import Canon.AlgebraicGeometry.Analytic.Moishezon
import Canon.Lemmas.FurtherNotions.AbelianQKZ.PermSolution

/-!
# Meromorphy of the canonical solutions

The inverse of a meromorphic function with values in a finite-dimensional commutative algebra is
meromorphic, so the canonical solutions on two modules are.  Meromorphic functions of several
variables form an algebra, which contains the meromorphic functions of `s i - s j`.  So the
canonical solutions on several modules are meromorphic as well.

## Main results

* `AbelianQKZ.meromorphicAt_pairSol`: the solutions on two modules.
* `AbelianQKZ.isMeromorphic_permSolution`: the solutions on several modules.
-/

noncomputable section

open Filter Manifold Module TensorProduct
open QuantumGroup QuantumGroup.GTL
open scoped Matrix.Norms.Operator

namespace FurtherNotions.AbelianQKZ

universe u v w

section OneVariable

/-- The inverse in a finite-dimensional commutative algebra, in coordinates. -/
theorem ringInverse_eq_sum {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K A) (a : A) :
    Ring.inverse a = ∑ i, ((Algebra.leftMulMatrix b a)⁻¹.mulVec (b.repr 1)) i • b i := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have h : (Algebra.leftMulMatrix b (u : A))⁻¹ = Algebra.leftMulMatrix b ((u⁻¹ : Aˣ) : A) :=
      Matrix.inv_eq_right_inv (by rw [← map_mul, Units.mul_inv, map_one])
    rw [h, Algebra.leftMulMatrix_mulVec_repr, mul_one, b.sum_repr, Ring.inverse_unit]
  · have h : ¬IsUnit (Algebra.leftMulMatrix b a).det := fun h => ha <| by
      have h1 := Matrix.mul_nonsing_inv _ h
      set v := (Algebra.leftMulMatrix b a)⁻¹.mulVec (b.repr 1)
      refine IsUnit.of_mul_eq_one (b.equivFun.symm v) (b.repr.injective (DFunLike.coe_injective ?_))
      rw [← Algebra.leftMulMatrix_mulVec_repr]
      change (Algebra.leftMulMatrix b a).mulVec (b.equivFun (b.equivFun.symm v)) = _
      rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    rw [Ring.inverse_non_unit _ ha, Matrix.nonsing_inv_apply_not_isUnit _ h]
    simp

/-- **Inverses of meromorphic functions are meromorphic**, for values in a finite-dimensional
commutative algebra. -/
theorem meromorphicAt_ringInverse {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [FiniteDimensional ℂ A] {f : ℂ → A} {x : ℂ} (hf : MeromorphicAt f x) :
    MeromorphicAt (fun s => Ring.inverse (f s)) x := by
  classical
  set b := finBasis ℂ A
  have hlin : ∀ L : A →ₗ[ℂ] ℂ, MeromorphicAt (fun s => L (f s)) x := fun L => by
    obtain ⟨n, hn⟩ := hf
    exact ⟨n, ((LinearMap.toContinuousLinearMap L).analyticAt _ |>.comp hn).congr
      (Eventually.of_forall fun z => by simp)⟩
  have hM : ∀ i j, MeromorphicAt (fun s => Algebra.leftMulMatrix b (f s) i j) x := fun i j => by
    simpa [Algebra.leftMulMatrix_eq_repr_mul] using
      hlin (b.coord i ∘ₗ LinearMap.mulRight ℂ (b j))
  have hdet : ∀ M : ℂ → Matrix (Fin (finrank ℂ A)) (Fin (finrank ℂ A)) ℂ,
      (∀ i j, MeromorphicAt (fun s => M s i j) x) → MeromorphicAt (fun s => (M s).det) x := by
    intro M hM
    simp only [Matrix.det_apply]
    exact MeromorphicAt.fun_sum fun σ _ => by
      simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
      exact (MeromorphicAt.fun_prod fun i _ => hM _ _).fun_const_smul _
  have hinv : ∀ i j, MeromorphicAt (fun s => (Algebra.leftMulMatrix b (f s))⁻¹ i j) x := by
    intro i j
    simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
      Matrix.adjugate_apply]
    refine (hdet _ hM).fun_inv.fun_mul (hdet _ fun i' j' => ?_)
    by_cases h : i' = j
    · subst h
      simp
    · simpa [h] using hM i' j'
  simp only [ringInverse_eq_sum b, Matrix.mulVec, dotProduct]
  exact MeromorphicAt.fun_sum fun i _ => MeromorphicAt.fun_smul
    (MeromorphicAt.fun_sum fun j _ => (hinv i j).fun_mul (MeromorphicAt.const _ _))
    (MeromorphicAt.const _ _)

section Pair

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ} {R : Type*} [NormedRing R]
  [NormedAlgebra ℂ R] [FiniteDimensional ℂ R] {π : RepPair C ħ R} {l : ℕ}
  {c : I → I → LaurentPolynomial ℤ} {P : Bool → I → Finset ℂ} {K : ℕ} {σ : Bool}

/-- The right canonical solution is meromorphic. -/
theorem meromorphicAt_rightSol (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) (x : ℂ) :
    MeromorphicAt (rightSol π l c σ) x := by
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (l := l) (c := c) h σ
  have h1 := hF.meromorphicAt_regStepSolution hω (x - 1)
  rw [RepPair.neg_inv_smul_stepLog] at h1
  exact meromorphicAt_ringInverse (h1.comp_analyticAt (g := fun v : ℂ => v - 1) (by fun_prop))

/-- The left canonical solution is meromorphic. -/
theorem meromorphicAt_leftSol (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (hω : ∀ t : ℝ, t ≤ 0 → -stepShift ħ l σ ≠ t) (x : ℂ) :
    MeromorphicAt (leftSol π l c σ) x := by
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (π := π.swap) (l := l) (c := c)
    (P := fun b => P (!b)) (fun b => h (!b)) (!σ)
  rw [← stepShift_not] at hω
  have h1 := hF.meromorphicAt_regStepSolution hω (-x)
  rw [RepPair.neg_inv_smul_stepLog] at h1
  obtain ⟨n, hn⟩ := h1.comp_analyticAt (g := fun v : ℂ => -v) (by fun_prop)
  refine meromorphicAt_ringInverse ⟨n, ?_⟩
  set Φ : π.swap.cartan →L[ℂ] π.cartan :=
    ⟨π.swapHom.toLinearMap, RepPair.continuous_algHom (π := π.swap) π.swapHom⟩
  exact ((Φ.analyticAt _).comp hn).congr (Eventually.of_forall fun z => map_smul Φ _ _)

omit [Fintype I] in
/-- Meromorphic functions give operators with meromorphic coefficients. -/
theorem meromorphicAt_map_apply {M : Type*} [AddCommGroup M] [Module ℂ M]
    (τ : π.cartan →ₐ[ℂ] Module.End ℂ M) {g : ℂ → π.cartan} {x : ℂ} (hg : MeromorphicAt g x)
    (φ : Module.Dual ℂ M) (t : M) : MeromorphicAt (fun z => φ (τ (g z) t)) x := by
  obtain ⟨n, hn⟩ := hg
  exact ⟨n, ((LinearMap.toContinuousLinearMap ((φ ∘ₗ LinearMap.applyₗ t) ∘ₗ
    τ.toLinearMap)).analyticAt _ |>.comp hn).congr (Eventually.of_forall fun z => by simp)⟩

end Pair

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ}
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]
  {W : Type w} [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W] [FiniteDimensional ℂ W]
  {l : ℕ} {c : I → I → LaurentPolynomial ℤ} {σ : Bool}

/-- **The canonical solutions on two modules are meromorphic.** -/
theorem meromorphicAt_pairSol (hω : (stepShift ħ l σ).im ≠ 0) (d : Bool)
    (φ : Module.Dual ℂ (V ⊗[ℂ] W)) (t : V ⊗[ℂ] W) (x : ℂ) :
    MeromorphicAt (fun z => φ (pairSol C ħ V W l c σ d z t)) x := by
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  cases d
  · exact meromorphicAt_map_apply (pairHom C ħ V W) (meromorphicAt_leftSol h
      (ne_ofReal_of_im_ne_zero (ω := -stepShift ħ l σ) (by simpa using hω)) x) φ t
  · exact meromorphicAt_map_apply (pairHom C ħ V W)
      (meromorphicAt_rightSol h (ne_ofReal_of_im_ne_zero hω) x) φ t

end OneVariable

section SeveralVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
/-- The product of two functions that vanish on no open set vanishes on none. -/
theorem subset_closure_mul_ne_zero {V₁ V₂ : Set E} {h₁ h₂ : E → ℂ} (hV₁ : IsOpen V₁)
    (hV₂ : IsOpen V₂) (hc : ContinuousOn h₁ V₁) (d₁ : V₁ ⊆ closure {x | x ∈ V₁ ∧ h₁ x ≠ 0})
    (d₂ : V₂ ⊆ closure {x | x ∈ V₂ ∧ h₂ x ≠ 0}) :
    V₁ ∩ V₂ ⊆ closure {x | x ∈ V₁ ∩ V₂ ∧ h₁ x * h₂ x ≠ 0} := by
  rintro x ⟨hx₁, hx₂⟩
  refine mem_closure_iff.2 fun U hU hxU => ?_
  obtain ⟨y, ⟨hyU, hy₂⟩, hy₁, hy⟩ := mem_closure_iff.1 (d₁ hx₁) (U ∩ V₂) (hU.inter hV₂) ⟨hxU, hx₂⟩
  have hO : IsOpen (V₁ ∩ h₁ ⁻¹' {0}ᶜ) := hc.isOpen_inter_preimage hV₁ isOpen_compl_singleton
  obtain ⟨z, ⟨hzU, hz₁, hz⟩, hz₂, hz'⟩ := mem_closure_iff.1 (d₂ hy₂) (U ∩ (V₁ ∩ h₁ ⁻¹' {0}ᶜ))
    (hU.inter hO) ⟨hyU, hy₁, hy⟩
  exact ⟨z, hzU, ⟨hz₁, hz₂⟩, mul_ne_zero hz hz'⟩

variable (E) in
/-- The meromorphic functions on a complex vector space. -/
def meromorphicFunctions : Subalgebra ℂ (E → ℂ) where
  carrier := {f | IsMeromorphic E f}
  mul_mem' := by
    intro f₁ f₂ hf₁ hf₂ p
    obtain ⟨V₁, hV₁, hp₁, g₁, h₁, hg₁, hh₁, d₁, e₁⟩ := hf₁ p
    obtain ⟨V₂, hV₂, hp₂, g₂, h₂, hg₂, hh₂, d₂, e₂⟩ := hf₂ p
    rw [mdifferentiableOn_iff_differentiableOn] at hg₁ hh₁ hg₂ hh₂
    refine ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hp₁, hp₂⟩, fun x => g₁ x * g₂ x, fun x => h₁ x * h₂ x,
      mdifferentiableOn_iff_differentiableOn.2 ((hg₁.mono Set.inter_subset_left).fun_mul
        (hg₂.mono Set.inter_subset_right)),
      mdifferentiableOn_iff_differentiableOn.2 ((hh₁.mono Set.inter_subset_left).fun_mul
        (hh₂.mono Set.inter_subset_right)),
      subset_closure_mul_ne_zero hV₁ hV₂ hh₁.continuousOn d₁ d₂, fun x hx hne => ?_⟩
    obtain ⟨hne₁, hne₂⟩ := mul_ne_zero_iff.1 hne
    rw [Pi.mul_apply, e₁ x hx.1 hne₁, e₂ x hx.2 hne₂, div_mul_div_comm]
  add_mem' := by
    intro f₁ f₂ hf₁ hf₂ p
    obtain ⟨V₁, hV₁, hp₁, g₁, h₁, hg₁, hh₁, d₁, e₁⟩ := hf₁ p
    obtain ⟨V₂, hV₂, hp₂, g₂, h₂, hg₂, hh₂, d₂, e₂⟩ := hf₂ p
    rw [mdifferentiableOn_iff_differentiableOn] at hg₁ hh₁ hg₂ hh₂
    refine ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hp₁, hp₂⟩, fun x => g₁ x * h₂ x + h₁ x * g₂ x,
      fun x => h₁ x * h₂ x,
      mdifferentiableOn_iff_differentiableOn.2 (((hg₁.mono Set.inter_subset_left).fun_mul
        (hh₂.mono Set.inter_subset_right)).fun_add ((hh₁.mono Set.inter_subset_left).fun_mul
        (hg₂.mono Set.inter_subset_right))),
      mdifferentiableOn_iff_differentiableOn.2 ((hh₁.mono Set.inter_subset_left).fun_mul
        (hh₂.mono Set.inter_subset_right)),
      subset_closure_mul_ne_zero hV₁ hV₂ hh₁.continuousOn d₁ d₂, fun x hx hne => ?_⟩
    obtain ⟨hne₁, hne₂⟩ := mul_ne_zero_iff.1 hne
    rw [Pi.add_apply, e₁ x hx.1 hne₁, e₂ x hx.2 hne₂, div_add_div _ _ hne₁ hne₂]
  algebraMap_mem' a p := by
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ p, fun _ => a, fun _ => 1,
      mdifferentiableOn_iff_differentiableOn.2 (differentiableOn_const _),
      mdifferentiableOn_iff_differentiableOn.2 (differentiableOn_const _), ?_, fun x _ _ => ?_⟩
    · simp
    · simp

/-- A meromorphic function of one variable gives one of several variables along a nonzero linear
functional. -/
theorem isMeromorphic_comp {f : ℂ → ℂ} (hf : ∀ x, MeromorphicAt f x) {L : E →L[ℂ] ℂ} (hL : L ≠ 0) :
    IsMeromorphic E fun x => f (L x) := by
  intro p
  obtain ⟨n, hn⟩ := hf (L p)
  set g : ℂ → ℂ := fun z => (z - L p) ^ n • f z
  have hU : IsOpen (L ⁻¹' {z | AnalyticAt ℂ g z}) :=
    (isOpen_analyticAt ℂ g).preimage L.continuous
  refine ⟨_, hU, hn, fun x => g (L x), fun x => (L x - L p) ^ n, ?_, ?_, ?_, fun x _ hx => ?_⟩
  · refine mdifferentiableOn_iff_differentiableOn.2 fun x hx => ?_
    exact (DifferentiableAt.comp x (AnalyticAt.differentiableAt hx)
      L.differentiableAt).differentiableWithinAt
  · exact mdifferentiableOn_iff_differentiableOn.2 (by fun_prop)
  · have hd : Dense (L ⁻¹' {L p}ᶜ) :=
      (dense_compl_singleton (L p)).preimage (L.isOpenMap_of_ne_zero hL)
    exact (hd.open_subset_closure_inter hU).trans (closure_mono fun x hx =>
      ⟨hx.1, pow_ne_zero _ (sub_ne_zero.2 hx.2)⟩)
  · exact (mul_div_cancel_left₀ _ hx).symm

end SeveralVariables

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ} {n : ℕ} {V : Fin n → Type v}
  [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)] [∀ k, Module (Yangian C ħ) (V k)]
  [∀ k, IsScalarTower ℂ (Yangian C ħ) (V k)] [∀ k, FiniteDimensional ℂ (V k)] {l : ℕ}
  {c : I → I → LaurentPolynomial ℤ} {ε : Bool} {σ : Equiv.Perm (Fin n)}

/-- **The canonical solutions on several modules are meromorphic.** -/
theorem isMeromorphic_permSolution (hω : (stepShift ħ l ε).im ≠ 0) (φ : Dual ℂ (⨂[ℂ] k, V k))
    (x : ⨂[ℂ] k, V k) :
    IsMeromorphic (Fin n → ℂ) fun s => φ (permSolution C ħ V l c ε σ s x) := by
  refine coeff_productSolution_mem (S := xiOps C ħ V) (meromorphicFunctions (Fin n → ℂ))
    (fun i j _ z => pairHom_mem_pairAlgebra i j _) (fun i j hij φ x => ?_) φ x
  refine isMeromorphic_comp (meromorphicAt_pairSol hω _ φ x)
    (L := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i -
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j) fun h => ?_
  have := DFunLike.congr_fun h (Pi.single i 1)
  simp [hij.ne'] at this

end FurtherNotions.AbelianQKZ
