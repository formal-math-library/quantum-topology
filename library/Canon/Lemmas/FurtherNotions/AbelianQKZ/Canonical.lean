/-
The canonical solutions of the abelian qKZ equations of the Yangian.
-/
import Canon.Lemmas.FurtherNotions.AbelianQKZ.Coefficients
import Canon.Lemmas.FurtherNotions.AbelianQKZ.Meromorphic

/-!
# The canonical solutions of the abelian qKZ equations

The products `permSolution` of the canonical solutions on pairs of modules are the canonical
solutions of the abelian qKZ equations.  A canonical solution commutes with the Cartan subalgebra on
each factor, so its inverse has the inverse asymptotics, and it is unique.

## Main results

* `AbelianQKZ.isCanonicalQKZSolution_permSolution`
* `AbelianQKZ.tendsto_inverse_of_isCanonicalQKZSolution`
* `AbelianQKZ.ae_eq_of_isCanonicalQKZSolution`
-/

noncomputable section

open Filter Finset Module PiTensorProduct Topology TensorProduct
open QuantumGroup QuantumGroup.GTL QuantumGroup.Yangian

namespace FurtherNotions.AbelianQKZ

section Zone

variable {ħ : ℂ} {ε : Bool} {n : ℕ} {σ : Equiv.Perm (Fin n)}

/-- In the zone the real part of `s i - s j` tends to infinity if `i` precedes `j`. -/
theorem tendsto_re_qkzZone {i j : Fin n} (h : σ.symm i < σ.symm j) :
    Tendsto (fun s : Fin n → ℂ => (s i - s j).re) (qkzZone ħ ε σ) atTop :=
  (tendsto_qkzZone_iff.1 tendsto_id i j h).1

/-- The second condition of the zone. -/
theorem tendsto_re_div_qkzZone {i j : Fin n} (h : σ.symm i < σ.symm j)
    (hε : (if i < j then 1 else -1) * (if ε then 1 else -1) * ħ.re < 0) :
    Tendsto (fun s : Fin n → ℂ => ((s i - s j) / (-Complex.I * ħ.im * ħ)).re) (qkzZone ħ ε σ)
      atTop :=
  (tendsto_qkzZone_iff.1 tendsto_id i j h).2 hε

/-- The vector of the second condition is perpendicular to the step. -/
theorem stepShift_div_re (hħ : ħ.im ≠ 0) (l : ℕ) :
    (stepShift ħ l ε / (-Complex.I * ħ.im * ħ)).re = 0 := by
  have h0 : ħ ≠ 0 := fun h => hħ (by simp [h])
  have h1 : (ħ.im : ℂ) ≠ 0 := by exact_mod_cast hħ
  have e : stepShift ħ l ε / (-Complex.I * ħ.im * ħ) =
      (((if ε then 1 else -1) * (l / ħ.im) : ℝ) : ℂ) * Complex.I := by
    rw [stepShift]
    cases ε <;> simp only [sgn, Bool.false_eq_true, if_false, if_true] <;> push_cast <;> field_simp
      <;> simp
  rw [e, Complex.re_ofReal_mul, Complex.I_re, mul_zero]

/-- The first condition of the zone, in terms of the direction of a pair `i < j`. -/
theorem tendsto_sgn_qkzZone {i j : Fin n} (hij : i < j) :
    Tendsto (fun s : Fin n → ℂ => (sgn (decide (σ⁻¹ i < σ⁻¹ j)) * (s i - s j)).re)
      (qkzZone ħ ε σ) atTop := by
  by_cases h : σ.symm i < σ.symm j
  · simpa [Equiv.Perm.inv_def, h, sgn] using tendsto_re_qkzZone (ħ := ħ) (ε := ε) h
  · have h' : σ.symm j < σ.symm i :=
      lt_of_le_of_ne (not_lt.1 h) fun e => hij.ne' (σ.symm.injective e)
    simpa [Equiv.Perm.inv_def, h, sgn] using tendsto_re_qkzZone (ħ := ħ) (ε := ε) h'

/-- The second condition of the zone, in terms of the direction of a pair `i < j`. -/
theorem sgn_mul_stepShift_or (hħ : ħ.im ≠ 0) (l : ℕ) {i j : Fin n} (hij : i < j) :
    0 ≤ (sgn (decide (σ⁻¹ i < σ⁻¹ j)) * stepShift ħ l ε).re ∨
      ∃ ν : ℂ, (stepShift ħ l ε / ν).re = 0 ∧ 0 < (ν⁻¹).re ∧
        Tendsto (fun s : Fin n → ℂ => (sgn (decide (σ⁻¹ i < σ⁻¹ j)) * (s i - s j) / ν).re)
          (qkzZone ħ ε σ) atTop := by
  have key : ∀ r : ℝ, ¬r * ħ.re < 0 → 0 ≤ ((r : ℂ) * (l * ħ)).re := fun r hr => by
    have : ((r : ℂ) * (l * ħ)).re = l * (r * ħ.re) := by
      simp
      ring
    rw [this]
    exact mul_nonneg (Nat.cast_nonneg l) (not_lt.1 hr)
  by_cases h : σ.symm i < σ.symm j
  · by_cases hε : (if i < j then 1 else -1) * (if ε then 1 else -1) * ħ.re < 0
    · refine Or.inr ⟨_, stepShift_div_re hħ l, inv_perpendicular_re_pos hħ, ?_⟩
      simpa [Equiv.Perm.inv_def, h, sgn] using tendsto_re_div_qkzZone h hε
    · refine Or.inl ?_
      have := key _ hε
      cases ε <;> simpa [Equiv.Perm.inv_def, h, sgn, stepShift, hij] using this
  · have h' : σ.symm j < σ.symm i :=
      lt_of_le_of_ne (not_lt.1 h) fun e => hij.ne' (σ.symm.injective e)
    by_cases hε : (if j < i then 1 else -1) * (if ε then 1 else -1) * ħ.re < 0
    · refine Or.inr ⟨_, stepShift_div_re hħ l, inv_perpendicular_re_pos hħ, ?_⟩
      simpa [Equiv.Perm.inv_def, h, sgn] using tendsto_re_div_qkzZone h' hε
    · refine Or.inl ?_
      have := key _ hε
      cases ε <;> simpa [Equiv.Perm.inv_def, h, sgn, stepShift, hij.asymm] using this

end Zone

/-- On an invariant subspace the inverses of operators have the inverse scalar asymptotics. -/
theorem tendsto_inverse_apply {E α : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {l : Filter α} {W : Submodule ℂ E} {T : α → End ℂ E} {c : α → ℂ}
    (hTW : ∀ᶠ a in l, ∀ w ∈ W, T a w ∈ W) (hu : ∀ᶠ a in l, IsUnit (T a))
    (hT : ∀ w ∈ W, ∀ φ : Dual ℂ E, Tendsto (fun a => c a * φ (T a w)) l (𝓝 (φ w)))
    {w : E} (hw : w ∈ W) (φ : Dual ℂ E) :
    Tendsto (fun a => (c a)⁻¹ * φ (Ring.inverse (T a) w)) l (𝓝 (φ w)) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simpa using tendsto_const_nhds
  let b := finBasis ℂ W
  obtain ⟨π, hπ⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  have hπ' : ∀ y : W, π y = y := LinearMap.congr_fun hπ
  let M := fun a => LinearMap.toMatrix b b (c a • π ∘ₗ T a ∘ₗ W.subtype)
  have hM : Tendsto M l (𝓝 1) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
    have h := hT (b j) (b j).2 (b.coord i ∘ₗ π)
    rw [LinearMap.comp_apply, hπ', b.coord_apply, b.repr_self, Finsupp.single_apply] at h
    rw [Matrix.one_apply, ← ite_cond_congr (propext eq_comm)]
    exact h.congr fun a => by simp [M, LinearMap.toMatrix_apply]
  -- the adjugate matrices give the inverses up to the determinants
  have hdet : Tendsto (fun a => (M a).det) l (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_id.matrix_det.tendsto 1).comp hM
  let L : Matrix _ _ ℂ →ₗ[ℂ] ℂ :=
    φ ∘ₗ W.subtype ∘ₗ LinearMap.applyₗ ⟨w, hw⟩ ∘ₗ (Matrix.toLin b b).toLinearMap
  have hL : Tendsto (fun a => L (M a).adjugate) l (𝓝 (φ w)) := by
    simpa [L, Function.comp_def] using ((L.continuous_of_finiteDimensional.comp
      continuous_id.matrix_adjugate).tendsto 1).comp hM
  refine (div_one (φ w) ▸ hL.div hdet one_ne_zero).congr' ?_
  filter_upwards [hTW, hu, hdet.eventually_ne one_ne_zero] with a hTW hu hd
  have key : c a • T a (Matrix.toLin b b (M a).adjugate ⟨w, hw⟩ : W) = (M a).det • w := by
    have := congrArg (fun N => (Matrix.toLin b b N ⟨w, hw⟩ : E)) (Matrix.mul_adjugate (M a))
    have h' : ∀ y : W, (π (T a y) : E) = T a y := fun y =>
      congrArg Subtype.val (hπ' ⟨T a y, hTW y y.2⟩)
    simpa [M, Matrix.toLin_mul b b b, h'] using this
  have hc : c a ≠ 0 := fun h => smul_ne_zero hd hw0 (key.symm.trans (by rw [h, zero_smul]))
  have e := congrArg (fun x => φ (Ring.inverse (T a) x)) key
  simp only [map_smul, smul_eq_mul, ← End.mul_apply, Ring.inverse_mul_cancel _ hu] at e
  refine (div_eq_iff hd).2 ?_
  rw [mul_assoc, mul_comm _ (M a).det, ← e, inv_mul_cancel_left₀ hc]
  rfl

/-- A product over all ordered pairs as a product over the pairs in increasing order. -/
theorem prod_prod_eq_prod_pairs {ι M : Type*} [Fintype ι] [LinearOrder ι] [CommMonoid M]
    {f : ι → ι → M} (hf : ∀ i, f i i = 1) :
    ∏ i, ∏ j, f i j = ∏ p ∈ pairs ι, f p.1 p.2 * f p.2 p.1 := by
  rw [← Fintype.prod_prod_type', ← prod_filter_mul_prod_filter_not univ fun p : ι × ι => p.1 < p.2,
    prod_mul_distrib]
  congr 1
  rw [← prod_filter_mul_prod_filter_not _ fun p : ι × ι => p.2 < p.1]
  have h1 : ∏ p ∈ (univ.filter fun p : ι × ι => ¬p.1 < p.2).filter (fun p => ¬p.2 < p.1),
      f p.1 p.2 = 1 := prod_eq_one fun p hp => by
    simp only [mem_filter, mem_univ, true_and, not_lt] at hp
    rw [le_antisymm hp.2 hp.1, hf]
  rw [h1, mul_one]
  refine prod_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simpa [pairs] using (mem_filter.1 hp).2
  · intro p hp
    have : p.1 < p.2 := by simpa [pairs] using hp
    simpa using ⟨this.le, this⟩
  · simp
  · simp
  · simp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {l : ℕ}
  {c : I → I → LaurentPolynomial ℤ}

/-- The inverse of the symmetrised Cartan matrix `(d_i a_ij)` is `c(1) / l`. -/
theorem inverse_mul_pairing (hc : C.IsTCartanInverse l c) :
    (Matrix.of fun i j => (∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ)) / l) *
      (Matrix.of fun i j => (C.pairing i j : ℂ)) = 1 := by
  refine Matrix.ext fun i k => ?_
  have h := hc.sum_sub (fun n : ℤ => (n : ℂ)) i k
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_natCast] at h
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, div_mul_eq_mul_div,
    ← Finset.sum_div, div_eq_iff (Nat.cast_ne_zero.2 hc.1.ne' : (l : ℂ) ≠ 0)]
  refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_
  split_ifs at h ⊢ <;>
  · simp only [Finset.mul_sum, Finset.sum_mul]
    refine (sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_).trans (h.trans ?_) <;> ring

omit [DecidableEq I] in
/-- The pairings of a combination of simple roots with the simple coroots. -/
theorem pairing_mulVec (x : I → ℂ) : (Matrix.of fun i j => (C.pairing i j : ℂ)).mulVec x =
    fun i => C.d i * ∑ j, C.cartan i j * x j :=
  funext fun i => by simp [Matrix.mulVec, dotProduct, CartanDatum.pairing, Finset.mul_sum, mul_assoc]

/-- Every weight is a combination of the simple roots. -/
theorem exists_eq_sum_cartan_mul (hc : C.IsTCartanInverse l c) (μ : I → ℂ) :
    ∃ x : I → ℂ, (fun i => ∑ j, C.cartan i j * x j) = μ := by
  refine ⟨(Matrix.of fun i j => (∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ)) / l).mulVec
    fun i => C.d i * μ i, funext fun i => ?_⟩
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (C.d_pos i).ne' : (C.d i : ℂ) ≠ 0) ?_
  refine (congrFun (pairing_mulVec _) i).symm.trans ?_
  rw [Matrix.mulVec_mulVec, mul_eq_one_comm.1 (inverse_mul_pairing hc), Matrix.one_mulVec]

/-- The invariant form in terms of an inverse of the `T`-Cartan matrix. -/
theorem rootForm_eq (hc : C.IsTCartanInverse l c) (x y : I → ℂ) : rootForm C x y =
    ∑ i, ∑ j, (∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ)) / l *
      (C.d i * ∑ k, C.cartan i k * x k) * (C.d j * ∑ k, C.cartan j k * y k) := by
  have h := congrArg (Matrix.mulVec · y) (inverse_mul_pairing hc)
  simp only [← Matrix.mulVec_mulVec, pairing_mulVec, Matrix.one_mulVec] at h
  have hx := fun i => congrFun (pairing_mulVec (C := C) x) i
  refine Eq.trans ?_ (sum_congr rfl fun i _ => (congrArg (C.d i * (∑ k, C.cartan i k * x k) * ·)
    (congrFun h i).symm).trans ?_)
  · simp only [← hx, Matrix.mulVec, dotProduct, Matrix.of_apply, sum_mul, rootForm]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [show C.pairing i j = C.pairing j i from C.symm i j]
    ring
  · rw [Matrix.mulVec, dotProduct, mul_sum]
    exact sum_congr rfl fun j _ => by rw [Matrix.of_apply]; ring

omit [DecidableEq I] in
/-- The invariant form is symmetric. -/
theorem rootForm_comm (x y : I → ℂ) : rootForm C x y = rootForm C y x := by
  rw [rootForm, rootForm, sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [show C.pairing i j = C.pairing j i from C.symm i j]
  ring

variable {ħ : ℂ}

omit [Fintype I] [DecidableEq I] in
/-- The vectors of a complex weight. -/
theorem mem_weightSpace_iff_forall {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module (Yangian C ħ) M] [IsScalarTower ℂ (Yangian C ħ) M] {μ : I → ℂ} {v : M} :
    v ∈ Yangian.weightSpace C ħ M μ ↔ ∀ i, xiOp C ħ M i 0 v = ((C.d i : ℂ) * μ i) • v := by
  simp [Yangian.weightSpace, sub_eq_zero]

variable {n : ℕ} {V : Fin n → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
  [∀ k, Module (Yangian C ħ) (V k)] [∀ k, IsScalarTower ℂ (Yangian C ħ) (V k)] {ε : Bool}
  {σ : Equiv.Perm (Fin n)}

section Canonical

variable {F G : (Fin n → ℂ) → End ℂ (⨂[ℂ] k, V k)}

/-- In the zone a canonical solution is holomorphic and invertible. -/
theorem _root_.FurtherNotions.IsCanonicalQKZSolution.eventually_analyticAt_isUnit
    (hF : IsCanonicalQKZSolution C ħ l c ε σ F) : ∀ᶠ s in qkzZone ħ ε σ, IsUnit (F s) ∧
      ∀ (φ : Dual ℂ (⨂[ℂ] k, V k)) (t : ⨂[ℂ] k, V k), AnalyticAt ℂ (fun s => φ (F s t)) s :=
  eventually_qkzZone.2 hF.analyticAt_isUnit

/-- In the zone the values of a canonical solution commute with the Cartan subalgebra on each
factor. -/
theorem eventually_commute_of_isCanonicalQKZSolution (hF : IsCanonicalQKZSolution C ħ l c ε σ F) :
    ∀ᶠ s in qkzZone ħ ε σ, ∀ k i, Commute (F s) (slot k (xiOp C ħ (V k) i 0)) := by
  filter_upwards [hF.eventually_analyticAt_isUnit] with s hs k i
  refine LinearMap.ext fun t => sub_eq_zero.1 <| (forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  rw [map_sub, sub_eq_zero]
  exact tendsto_nhds_unique_of_frequently_eq
    (hs.2 φ (slot k (xiOp C ħ (V k) i 0) t)).continuousAt
    (hs.2 (φ ∘ₗ slot k (xiOp C ħ (V k) i 0)) t).continuousAt
    ((mem_closure_iff_frequently.1 (MeasureTheory.Measure.dense_of_ae (hF.commute k i) s)).mono
      fun s hs => congrArg φ (LinearMap.congr_fun hs t))

/-- The inverse of a canonical solution has the inverse asymptotics. -/
theorem tendsto_inverse_of_isCanonicalQKZSolution (hF : IsCanonicalQKZSolution C ħ l c ε σ F)
    (x : Fin n → I → ℂ) (v : ∀ k, V k)
    (hv : ∀ k, v k ∈ Yangian.weightSpace C ħ (V k) fun i => ∑ j, C.cartan i j * x k j)
    (φ : Dual ℂ (⨂[ℂ] k, V k)) :
    Tendsto (fun s => (∏ i, ∏ j, if σ.symm i < σ.symm j then
        (s i - s j) ^ (ħ * rootForm C (x i) (x j)) else 1) *
      φ (Ring.inverse (F s) (tprod ℂ v))) (qkzZone ħ ε σ) (𝓝 (φ (tprod ℂ v))) := by
  have := hF.finiteDimensional
  have := tendsto_inverse_apply
    (W := weightTensors (fun k i => xiOp C ħ (V k) i 0) fun k i =>
      (C.d i : ℂ) * ∑ j, C.cartan i j * x k j)
    ((eventually_commute_of_isCanonicalQKZSolution hF).mono fun s hs _ hx =>
      apply_mem_weightTensors (fun k _ _ => xiSeq_commute (Algebra.lsmul ℂ ℂ (V k)) _ _ _ _)
        (fun k => iSup_eigenspace_xiOp C ħ V k) hs hx)
    (hF.eventually_analyticAt_isUnit.mono fun _ h => h.1)
    (fun _ hx φ => tendsto_apply_of_mem_weightTensors (fun v hv =>
      hF.tendsto x v fun k => mem_weightSpace_iff_forall.2 (hv k)) hx φ)
    (Submodule.subset_span ⟨v, fun k => mem_weightSpace_iff_forall.1 (hv k), rfl⟩) φ
  refine this.congr fun s => congrArg (· * _) ?_
  simp only [← prod_inv_distrib, apply_ite (·⁻¹), neg_mul, Complex.cpow_neg, inv_inv, inv_one]

/-- **Canonical solutions are unique.** -/
theorem ae_eq_of_isCanonicalQKZSolution (hc : C.IsTCartanInverse l c)
    (hF : IsCanonicalQKZSolution C ħ l c ε σ F) (hG : IsCanonicalQKZSolution C ħ l c ε σ G) :
    F =ᵐ[MeasureTheory.volume] G := by
  choose x hx using exists_eq_sum_cartan_mul hc
  exact ae_eq_of_tendsto_inverse hF.im_ne_zero hF.1 hG.1
    (hF.eventually_analyticAt_isUnit.mono fun _ h => h.1)
    (hG.eventually_analyticAt_isUnit.mono fun _ h => h.1) _
    (fun μ v hv => tendsto_inverse_of_isCanonicalQKZSolution hF (fun k => x fun i => μ k i) v
      fun k => by rw [hx]; exact hv k)
    fun μ v hv => tendsto_inverse_of_isCanonicalQKZSolution hG (fun k => x fun i => μ k i) v
      fun k => by rw [hx]; exact hv k

end Canonical

variable [∀ k, FiniteDimensional ℂ (V k)]

omit [DecidableEq I] [∀ k, FiniteDimensional ℂ (V k)] in
/-- The factors of the asymptotics, in terms of the pairs `i < j`. -/
theorem eventually_prod_cpow_eq (x : Fin n → I → ℂ) :
    ∀ᶠ s : Fin n → ℂ in qkzZone ħ ε σ,
      (∏ p ∈ pairs (Fin n), Complex.exp
        (-(Complex.log (sgn (decide (σ⁻¹ p.1 < σ⁻¹ p.2)) * (s p.1 - s p.2)) *
          (ħ * rootForm C (x p.1) (x p.2))))) =
      ∏ i, ∏ j, if σ.symm i < σ.symm j then
        (s i - s j) ^ (-ħ * rootForm C (x i) (x j)) else 1 := by
  have h : ∀ᶠ s : Fin n → ℂ in qkzZone ħ ε σ, ∀ i j, σ.symm i < σ.symm j → s i - s j ≠ 0 :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hij =>
      ((tendsto_re_qkzZone hij).eventually_gt_atTop 0).mono fun s hs h => by simp [h] at hs
  filter_upwards [h] with s hs
  rw [prod_prod_eq_prod_pairs fun i => if_neg (lt_irrefl _)]
  refine prod_congr rfl fun p hp => ?_
  have hp : p.1 < p.2 := by simpa [pairs] using hp
  by_cases h : σ.symm p.1 < σ.symm p.2
  · rw [if_pos h, if_neg h.asymm, mul_one, Complex.cpow_def_of_ne_zero (hs _ _ h)]
    simp [Equiv.Perm.inv_def, h, sgn]
  · have h' : σ.symm p.2 < σ.symm p.1 :=
      lt_of_le_of_ne (not_lt.1 h) fun e => hp.ne' (σ.symm.injective e)
    rw [if_neg h, if_pos h', one_mul, Complex.cpow_def_of_ne_zero (hs _ _ h'),
      rootForm_comm (x p.2)]
    simp [Equiv.Perm.inv_def, h, sgn]

/-- **The solutions are holomorphic and invertible in the zone**, with the asymptotics of the
canonical ones. -/
theorem tendsto_permSolution_qkzZone (hc : C.IsTCartanInverse l c) (hħ : ħ.im ≠ 0) :
    (∀ᶠ s in qkzZone ħ ε σ, IsUnit (permSolution C ħ V l c ε σ s) ∧
      ∀ (φ : Dual ℂ (⨂[ℂ] k, V k)) x,
        AnalyticAt ℂ (fun s => φ (permSolution C ħ V l c ε σ s x)) s) ∧
    ∀ (x : Fin n → I → ℂ) (v : ∀ k, V k),
      (∀ k, v k ∈ Yangian.weightSpace C ħ (V k) fun i => ∑ j, C.cartan i j * x k j) →
        ∀ φ : Dual ℂ (⨂[ℂ] k, V k), Tendsto (fun s => (∏ i, ∏ j, if σ.symm i < σ.symm j then
            (s i - s j) ^ (-ħ * rootForm C (x i) (x j)) else 1) *
          φ (permSolution C ħ V l c ε σ s (tprod ℂ v))) (qkzZone ħ ε σ) (𝓝 (φ (tprod ℂ v))) := by
  have hω := stepShift_im_ne_zero hc.1 hħ ε
  have := tendsto_permSolution (V := V) hc
    (fun i j _ => ne_ofReal_of_im_ne_zero
      (by cases decide (σ⁻¹ i < σ⁻¹ j) <;> simpa [sgn] using hω))
    (fun i j => tendsto_sgn_qkzZone) fun i j => sgn_mul_stepShift_or hħ l
  refine ⟨this.1.mono fun _ hs => hs.symm, fun x v hv φ => ?_⟩
  refine (this.2 (fun k i => (C.d i : ℂ) * ∑ j, C.cartan i j * x k j) v
    (fun k => mem_weightSpace_iff_forall.1 (hv k)) φ).congr' ?_
  filter_upwards [eventually_prod_cpow_eq x] with s hs
  exact congrArg (· * _) ((prod_congr rfl fun p _ => by rw [rootForm_eq hc]).trans hs)

omit [DecidableEq I] in
/-- The values of the solutions commute with the Cartan subalgebra on each factor. -/
theorem commute_permSolution (s : Fin n → ℂ) (k : Fin n) (i : I) :
    Commute (permSolution C ħ V l c ε σ s) (slot k (xiOp C ħ (V k) i 0)) :=
  commute_of_mem_slotAlgebra commute_xiOps (SetLike.coe_mem _) (slot_mem_slotAlgebra ⟨(i, 0), rfl⟩)

/-- **The products of the canonical solutions on pairs of modules are the canonical solutions.** -/
theorem isCanonicalQKZSolution_permSolution (hc : C.IsTCartanInverse l c) (hħ : ħ.im ≠ 0)
    (ε : Bool) (σ : Equiv.Perm (Fin n)) :
    IsCanonicalQKZSolution C ħ l c ε σ (permSolution C ħ V l c ε σ) :=
  have hω := stepShift_im_ne_zero hc.1 hħ ε
  have hR := fun i j => isCommutativeRMatrix_rMatrixOp (V := V i) (W := V j) (σ := ε) hc
    (ne_ofReal_of_im_ne_zero hω)
  { finiteDimensional _ := inferInstance
    meromorphic := isMeromorphic_permSolution hω
    equation := ⟨_, fun i j _ => hR i j,
      ae_permSolution_eq_qkzCoeff_mul hc hω (fun i j _ => hR i j) σ⟩
    im_ne_zero := hħ
    commute k i := MeasureTheory.ae_of_all _ fun s => commute_permSolution s k i
    analyticAt_isUnit := eventually_qkzZone.1 (tendsto_permSolution_qkzZone hc hħ).1
    tendsto := (tendsto_permSolution_qkzZone hc hħ).2 }

end FurtherNotions.AbelianQKZ

end
