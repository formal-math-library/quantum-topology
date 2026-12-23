/-
The canonical solutions of the abelian qKZ equation as operators on a tensor product.
-/
import Canon.Lemmas.FurtherNotions.AbelianQKZ.Factors
import Canon.Lemmas.FurtherNotions.AbelianQKZ.PairSolution
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopRMatrix

/-!
# The canonical solutions on a tensor product of two modules

The right and the left canonical solution of the abelian qKZ equation on two modules `V` and `W`
over a Yangian, as operators on `V ⊗ W`.  They are built from the currents `ξ_i` on the factors.
On a pair of common eigenvectors of the `ξ_{i,0}` their asymptotics are a power of `± s`, and
their quotient is the R-matrix of the quantum loop algebra at `exp (2πis)`.

## Main definitions

* `AbelianQKZ.pairSol`: the canonical solutions.

## Main results

* `AbelianQKZ.eventually_pairSol_add_one`: they solve the equation.
* `AbelianQKZ.tendsto_pairSol`: they are holomorphic and invertible in their zones, with the
  asymptotics that define them.
* `AbelianQKZ.eventually_pairSol_mul_loop`: their quotient.
-/

noncomputable section

open Filter Topology Finset QuantumGroup QuantumGroup.GTL QuantumGroup.Yangian
open scoped Matrix.Norms.Operator TensorProduct

namespace FurtherNotions.AbelianQKZ

universe u v w

section Pair

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  {π : RepPair C ħ R} {l : ℕ} {c : I → I → LaurentPolynomial ℤ}

/-- **The exponent of the asymptotics on common eigenvectors** of the `ξ_{i,0}`. -/
theorem map_stepResidue_apply [Fintype I] (hħ : ħ ≠ 0) {M : Type*} [AddCommGroup M] [Module ℂ M]
    (τ : π.cartan →ₐ[ℂ] Module.End ℂ M) {a b : I → ℂ} {x : M}
    (ha : ∀ i, τ (π.xi true i 0) x = a i • x) (hb : ∀ i, τ (π.xi false i 0) x = b i • x) :
    τ (π.stepResidue l c) x = (ħ * ∑ i, ∑ j,
      (∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ)) / l * a i * b j) • x := by
  have hs := RepPair.map_stepLog_two (l := l) (c := c) (AlgHom.id ℂ π.cartan)
  simp only [AlgHom.coe_id, id] at hs
  rw [RepPair.stepResidue, hs]
  simp only [RepPair.log_zero, map_smul, map_sum, map_mul,
    LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply, hb, ha, smul_smul, smul_neg,
    ← neg_smul, ← sum_smul]
  congr 1
  simp only [mul_sum, sum_mul, sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_
  field_simp

/-- The asymptotics of an element of the algebra give scalar asymptotics on eigenvectors of the
exponent. -/
theorem tendsto_map_apply [FiniteDimensional ℂ R] {M : Type*} [AddCommGroup M] [Module ℂ M]
    (τ : π.cartan →ₐ[ℂ] Module.End ℂ M) {α : Type*} {f : Filter α} {g : α → π.cartan} {z : α → ℂ}
    {κ : π.cartan} (hg : Tendsto (fun x => g x * NormedSpace.exp (-(z x • κ))) f (𝓝 1)) {t : M}
    {k : ℂ} (ht : τ κ t = k • t) (φ : Module.Dual ℂ M) :
    Tendsto (fun x => Complex.exp (-(z x * k)) * φ (τ (g x) t)) f (𝓝 (φ t)) := by
  set L : π.cartan →ₗ[ℂ] ℂ := (φ ∘ₗ LinearMap.applyₗ t) ∘ₗ τ.toLinearMap
  have h := (L.continuous_of_finiteDimensional.tendsto 1).comp hg
  have h1 : L 1 = φ t := by simp [L]
  rw [h1] at h
  refine h.congr fun x => ?_
  have hx : τ (-(z x • κ)) t = (-(z x * k)) • t := by
    rw [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, ht, smul_smul, neg_smul]
  have := apply_exp_of_eigen (π' := τ) _ hx (φ ∘ₗ τ (g x))
  simpa [L] using this

/-- Analytic functions with invertible values give such functions of operators. -/
theorem eventually_analyticAt_map [FiniteDimensional ℂ R] {M : Type*} [AddCommGroup M] [Module ℂ M]
    (τ : π.cartan →ₐ[ℂ] Module.End ℂ M) {α : Type*} {f : Filter α} {g : ℂ → π.cartan} {s : α → ℂ}
    (hg : ∀ᶠ x in f, AnalyticAt ℂ g (s x) ∧ IsUnit (g (s x))) :
    ∀ᶠ x in f, (∀ (φ : Module.Dual ℂ M) t, AnalyticAt ℂ (fun z => φ (τ (g z) t)) (s x)) ∧
      IsUnit (τ (g (s x))) :=
  hg.mono fun _ hx => ⟨fun φ t => ((LinearMap.toContinuousLinearMap ((φ ∘ₗ LinearMap.applyₗ t) ∘ₗ
    τ.toLinearMap)).analyticAt _).comp hx.1, hx.2.map τ⟩

end Pair

section Modules

variable {I : Type u} (C : CartanDatum I) (ħ : ℂ)
  (V : Type v) [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]
  (W : Type w) [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W] [FiniteDimensional ℂ W]
  (l : ℕ) (c : I → I → LaurentPolynomial ℤ)

/-- The operators on `V ⊗ W` of the elements of the Cartan subalgebra of the two modules. -/
def pairHom : (RepPair.ofModules C ħ V W).cartan →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] W) :=
  (tensorMatrix V W).symm.toAlgHom.comp (RepPair.ofModules C ħ V W).cartan.val

variable {C ħ V W l c}

/-- The elements `ξ_{i,r}` of the first module act on the first factor. -/
theorem pairHom_xi_true (i : I) (r : ℕ) :
    pairHom C ħ V W ((RepPair.ofModules C ħ V W).xi true i r) =
      TensorProduct.map (xiOp C ħ V i r) LinearMap.id := by
  change (tensorMatrix V W).symm (tensorMatrix V W _) = _
  exact (tensorMatrix V W).symm_apply_apply _

/-- The elements `ξ_{i,r}` of the second module act on the second factor. -/
theorem pairHom_xi_false (i : I) (r : ℕ) :
    pairHom C ħ V W ((RepPair.ofModules C ħ V W).xi false i r) =
      TensorProduct.map LinearMap.id (xiOp C ħ W i r) := by
  change (tensorMatrix V W).symm (tensorMatrix V W _) = _
  exact (tensorMatrix V W).symm_apply_apply _

/-- The operators of the Cartan subalgebra are built from the currents `ξ_i` on the factors. -/
theorem pairHom_mem_pairAlgebra {ι : Type*} {V : ι → Type v} [∀ k, AddCommGroup (V k)]
    [∀ k, Module ℂ (V k)] [∀ k, Module (Yangian C ħ) (V k)]
    [∀ k, IsScalarTower ℂ (Yangian C ħ) (V k)] [∀ k, FiniteDimensional ℂ (V k)] (i j : ι)
    (a : (RepPair.ofModules C ħ (V i) (V j)).cartan) :
    pairHom C ħ (V i) (V j) a ∈
      pairAlgebra (fun k => Set.range fun p : I × ℕ => xiOp C ħ (V k) p.1 p.2) i j := by
  have h : (RepPair.ofModules C ħ (V i) (V j)).cartan.map
      (tensorMatrix (V i) (V j)).symm.toAlgHom ≤
        pairAlgebra (fun k => Set.range fun p : I × ℕ => xiOp C ħ (V k) p.1 p.2) i j := by
    rw [RepPair.cartan, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨⟨b, k, r⟩, rfl⟩, rfl⟩
    cases b
    · exact Algebra.subset_adjoin (Or.inr ⟨_, ⟨(k, r), rfl⟩,
        (pairHom_xi_false (V := V i) (W := V j) k r).symm⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨_, ⟨(k, r), rfl⟩,
        (pairHom_xi_true (V := V i) (W := V j) k r).symm⟩)
  exact h ⟨a, a.2, rfl⟩

variable [Fintype I]

variable (C ħ V W l c) in
/-- The canonical solution on `V ⊗ W`: the right one for `d = true`, the left one for
`d = false`. -/
def pairSol (σ d : Bool) (s : ℂ) : Module.End ℂ (V ⊗[ℂ] W) :=
  pairHom C ħ V W (if d then rightSol _ l c σ s else leftSol _ l c σ s)

variable {σ : Bool}

/-- **The canonical solutions solve the equation.** -/
theorem eventually_pairSol_add_one [DecidableEq I] (hc : C.IsTCartanInverse l c)
    (hω : (stepShift ħ l σ).im ≠ 0) (d : Bool) :
    ∀ᶠ s in codiscrete ℂ, pairSol C ħ V W l c σ d (s + 1) =
      rMatrixOp C ħ V W l c σ s * pairSol C ħ V W l c σ d s := by
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  cases d
  · filter_upwards [eventually_leftSol_add_one (l := l) (c := c) h hc hω] with s hs
    simp only [pairSol, Bool.false_eq_true, if_false, hs, map_mul]
    rfl
  · filter_upwards [eventually_rightSol_add_one (l := l) (c := c) h
      (ne_ofReal_of_im_ne_zero hω)] with s hs
    simp only [pairSol, if_true, hs.2, map_mul]
    rfl

/-- The quotient of the canonical solutions is the limit of the windows of the R-matrix. -/
theorem eventually_pairSol_mul_windowOp (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) :
    ∀ᶠ s in codiscrete ℂ, pairSol C ħ V W l c σ true s * windowOp C ħ V W l c σ s =
      pairSol C ħ V W l c σ false s := by
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  filter_upwards [eventually_rightSol_mul_windowLim (l := l) (c := c) h hω] with s hs
  simp only [pairSol, if_true, Bool.false_eq_true, if_false, ← hs, map_mul]
  rfl

variable [DecidableEq I]

/-- **The canonical solutions in their zones** are holomorphic, invertible and asymptotic to
`(± s) ^ ħΩ`. -/
theorem tendsto_pairSol (hc : C.IsTCartanInverse l c) (d : Bool)
    (hω : ∀ t : ℝ, t ≤ 0 → sgn d * stepShift ħ l σ ≠ t) {α : Type*} {f : Filter α} {s : α → ℂ}
    (hs : Tendsto (fun x => (sgn d * s x).re) f atTop)
    (hz : 0 ≤ (sgn d * stepShift ħ l σ).re ∨ ∃ n : ℂ, (stepShift ħ l σ / n).re = 0 ∧
      0 < (n⁻¹).re ∧ Tendsto (fun x => (sgn d * s x / n).re) f atTop) :
    (∀ᶠ x in f, (∀ (φ : Module.Dual ℂ (V ⊗[ℂ] W)) t,
      AnalyticAt ℂ (fun z => φ (pairSol C ħ V W l c σ d z t)) (s x)) ∧
        IsUnit (pairSol C ħ V W l c σ d (s x))) ∧
      ∀ (a b : I → ℂ) (v : V) (w : W), (∀ i, xiOp C ħ V i 0 v = a i • v) →
        (∀ i, xiOp C ħ W i 0 w = b i • w) → ∀ φ : Module.Dual ℂ (V ⊗[ℂ] W),
          Tendsto (fun x => Complex.exp (-(Complex.log (sgn d * s x) * (ħ * ∑ i, ∑ j,
            (∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ)) / l * a i * b j))) *
              φ (pairSol C ħ V W l c σ d (s x) (v ⊗ₜ w))) f (𝓝 (φ (v ⊗ₜ w))) := by
  have hħ : ħ ≠ 0 := fun h => hω 0 le_rfl (by simp [stepShift, h])
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  have hκ : ∀ (a b : I → ℂ) (v : V) (w : W), (∀ i, xiOp C ħ V i 0 v = a i • v) →
      (∀ i, xiOp C ħ W i 0 w = b i • w) →
      pairHom C ħ V W ((RepPair.ofModules C ħ V W).stepResidue l c) (v ⊗ₜ w) = (ħ * ∑ i, ∑ j,
        (∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ)) / l * a i * b j) • (v ⊗ₜ w) :=
    fun a b v w hv hw => map_stepResidue_apply hħ _
      (fun i => by
        rw [pairHom_xi_true, TensorProduct.map_tmul, hv, ← TensorProduct.smul_tmul']
        rfl)
      (fun i => by
        rw [pairHom_xi_false, TensorProduct.map_tmul, hw, TensorProduct.tmul_smul]
        rfl)
  cases d
  · have := tendsto_leftSol (l := l) (c := c) h hc (by simpa [sgn] using hω) (f := f) (s := s)
      (by simpa [sgn] using hs) (by simpa [sgn] using hz)
    refine ⟨eventually_analyticAt_map (pairHom C ħ V W) this.1, fun a b v w hv hw φ => ?_⟩
    simpa [sgn, pairSol] using tendsto_map_apply (pairHom C ħ V W) this.2 (hκ a b v w hv hw) φ
  · have := tendsto_rightSol (l := l) (c := c) h (by simpa [sgn] using hω) (f := f) (s := s)
      (by simpa [sgn] using hs) (by simpa [sgn] using hz)
    refine ⟨eventually_analyticAt_map (pairHom C ħ V W) this.1, fun a b v w hv hw φ => ?_⟩
    simpa [sgn, pairSol] using tendsto_map_apply (pairHom C ħ V W) this.2 (hκ a b v w hv hw) φ

omit [DecidableEq I] in
/-- The R-matrix is invertible off a discrete set. -/
theorem eventually_isUnit_rMatrixOp (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) :
    ∀ᶠ s in codiscrete ℂ, IsUnit (rMatrixOp C ħ V W l c σ s) := by
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (l := l) (c := c) h σ
  filter_upwards [stepSet_mem_codiscrete hω F] with s hs
  exact (hF.isUnit_stepSolution hω hs).map (pairHom C ħ V W)

omit [DecidableEq I] in
/-- The canonical solutions are invertible off a discrete set. -/
theorem eventually_isUnit_pairSol (hω : (stepShift ħ l σ).im ≠ 0) (d : Bool) :
    ∀ᶠ s in codiscrete ℂ, IsUnit (pairSol C ħ V W l c σ d s) := by
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  cases d
  · exact (eventually_isUnit_leftSol (l := l) (c := c) h (ne_ofReal_of_im_ne_zero
      (ω := -stepShift ħ l σ) (by simpa using hω))).mono fun s hs => hs.map (pairHom C ħ V W)
  · exact (eventually_rightSol_add_one (l := l) (c := c) h (ne_ofReal_of_im_ne_zero hω)).mono
      fun s hs => hs.1.map (pairHom C ħ V W)

/-- **The monodromy on two modules.** The quotient of the left and the right canonical solution is
the R-matrix of the loop algebra. -/
theorem eventually_pairSol_mul_loop {q : ℂˣ}
    {GV : Type*} [AddCommGroup GV] [Module ℂ GV] [Module (QuantumAffine C q) GV]
    [IsScalarTower ℂ (QuantumAffine C q) GV]
    {GW : Type*} [AddCommGroup GW] [Module ℂ GW] [Module (QuantumAffine C q) GW]
    [IsScalarTower ℂ (QuantumAffine C q) GW]
    {P : Bool → I → Finset ℂ} {K : ℕ} {g : Bool → I → ℂ} {gV : V ≃ₗ[ℂ] GV} {gW : W ≃ₗ[ℂ] GW}
    (hħ : ∀ r : ℚ, ħ ≠ r)
    (hbV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) (P true) K)
    (hbW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] Module.End ℂ W) (P false) K)
    (hP : ∀ b i, Complex.IsNonCongruent (P b i : Set ℂ))
    (hgV : IsGTLAction (q := q) C ħ g gV) (hgW : IsGTLAction (q := q) C ħ g gW)
    (hc : C.IsTCartanInverse l c) (hω : 0 < (stepShift ħ l σ).im)
    {RU : ℂ → Module.End ℂ (GV ⊗[ℂ] GW)}
    (hRU : QuantumAffine.IsCommutativeRMatrix (V := GV) (W := GW) C q ħ l c RU) :
    ∀ᶠ s in codiscrete ℂ, pairSol C ħ V W l c σ true s *
      (TensorProduct.congr gV gW).symm.conj (RU (cycExp s)) = pairSol C ħ V W l c σ false s := by
  obtain ⟨R₀, hR₀, hs₀⟩ := exists_loopRMatrix hħ hbV hbW hP hgV hgW hc hω
  filter_upwards [hs₀, tendsto_cycExp_codiscrete.eventually
    (isCommutativeRMatrix_loop_unique hħ hbV hbW hP hgV hgW hRU hR₀),
    eventually_pairSol_mul_windowOp (C := C) (V := V) (W := W) (c := c)
      (ne_ofReal_of_im_ne_zero hω.ne')] with s h₁ h₂ h₃
  rw [← h₃]
  congr 1
  refine LinearMap.ext fun x => ?_
  rw [h₁, h₂]
  rfl

end Modules

end FurtherNotions.AbelianQKZ

end
