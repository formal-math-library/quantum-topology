import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.KZ.FlatTransport
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Transport for a complex parameter as the sum of the formal transport

Along a twice continuously differentiable path of distinct points the transport of the
Knizhnik–Zamolodchikov equations for a complex number `ħ` exists and is the sum of the formal
transport evaluated at `ħ`, and this sum respects products.

## Main results

* `KZ.exists_transport`: the transport, with its expansion in powers of `ħ`.
* `KZ.transport_square`: round a square of configurations the transports agree.
-/

namespace KZ

open scoped TensorProduct Matrix.Norms.Operator
open Finset Function

variable {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]
  [FiniteDimensional ℂ V]

/-- The matrices of endomorphisms of the tensor power in a basis. -/
noncomputable def endMatrix :
    Module.End ℂ (⨂[ℂ]^n V) ≃ₐ[ℂ] Matrix (Fin (Module.finrank ℂ (⨂[ℂ]^n V)))
      (Fin (Module.finrank ℂ (⨂[ℂ]^n V))) ℂ :=
  LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ (⨂[ℂ]^n V))

/-- A value of an endomorphism, read through a functional, as a function of the matrix. -/
noncomputable def entryMap (v : ⨂[ℂ]^n V) (φ : Module.Dual ℂ (⨂[ℂ]^n V)) :
    Matrix (Fin (Module.finrank ℂ (⨂[ℂ]^n V))) (Fin (Module.finrank ℂ (⨂[ℂ]^n V))) ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    (φ ∘ₗ LinearMap.applyₗ v ∘ₗ (endMatrix (V := V) (n := n)).symm.toLinearMap)

/-- The value read from the matrix is the value. -/
theorem entryMap_apply (v : ⨂[ℂ]^n V) (φ : Module.Dual ℂ (⨂[ℂ]^n V))
    (A : Module.End ℂ (⨂[ℂ]^n V)) : entryMap v φ (endMatrix A) = φ (A v) := by
  simp [entryMap]

/-- The derivative of a curve of matrices gives those of all values read through functionals. -/
theorem hasDerivAt_dual_of_endMatrix {F : ℝ → Module.End ℂ (⨂[ℂ]^n V)}
    {D : Module.End ℂ (⨂[ℂ]^n V)} {s : ℝ}
    (h : HasDerivAt (fun u => endMatrix (F u)) (endMatrix D) s) (v : ⨂[ℂ]^n V)
    (φ : Module.Dual ℂ (⨂[ℂ]^n V)) : HasDerivAt (fun u => φ (F u v)) (φ (D v)) s := by
  have e := ((entryMap v φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h
  simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', entryMap_apply] at e
  exact e.congr_deriv (entryMap_apply v φ D)

/-- Along a twice continuously differentiable path of distinct points the operator of the
equations is continuous. -/
theorem continuous_endMatrix_pathOperator {t : 𝔤 ⊗[ℂ] 𝔤}
    (ht : LieAlgebra.IsSymmInvariantTensor ℂ t) {γ : ℝ → Fin n → ℂ}
    (hγ : ∀ a, ContDiff ℝ 2 fun s => γ s a) (hinj : ∀ s, Injective (γ s)) :
    Continuous fun s => endMatrix (pathOperator V t γ s) := by
  simp only [pathOperator_eq_connectionForm ht, connectionForm, map_sum, map_smul]
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  have hc : Continuous fun s => formCoeff (γ s) (fun c => deriv (fun u => γ u c) s) a b := by
    simp only [formCoeff]
    by_cases hab : a = b
    · subst hab
      simp only [sub_self, mul_zero]
      exact continuous_const
    · exact continuous_const.mul ((((hγ a).continuous.sub (hγ b).continuous).inv₀
        fun s h => hab (hinj s (sub_eq_zero.1 h))).mul
        (((hγ a).continuous_deriv (by norm_num)).sub ((hγ b).continuous_deriv (by norm_num))))
  exact hc.smul continuous_const

/-- `P` is the transport along `γ` from time `0` to time `1` for the complex parameter `ħ`. -/
def IsTransport (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤) (γ : ℝ → Fin n → ℂ)
    (P : Module.End ℂ (⨂[ℂ]^n V)) : Prop :=
  (∀ v, ∃ G, IsHorizontal V ħ t γ G ∧ G 0 = v) ∧ ∀ G, IsHorizontal V ħ t γ G → G 1 = P (G 0)

/-- The transport for a complex parameter exists along a twice continuously differentiable path of
distinct points; the formal transport has a summable series of norms at the parameter, whose sum
it is. -/
theorem exists_transport {t : 𝔤 ⊗[ℂ] 𝔤} (ht : LieAlgebra.IsSymmInvariantTensor ℂ t) (ħ : ℂ)
    {γ : ℝ → Fin n → ℂ} (hγ : ∀ a, ContDiff ℝ 2 fun s => γ s a) (hinj : ∀ s, Injective (γ s)) :
    ∃ P : Module.End ℂ (⨂[ℂ]^n V), IsTransport ħ t γ P ∧
      ∀ A, IsFormalTransportSeries t γ A →
        Summable (fun m => ‖endMatrix (ħ ^ m • PowerSeries.coeff m A)‖) ∧
          HasSum (fun m => endMatrix (ħ ^ m • PowerSeries.coeff m A)) (endMatrix P) := by
  have hω := continuous_endMatrix_pathOperator (V := V) ht hγ hinj
  obtain ⟨F, h0, hz, hd⟩ := LinearEquationLine.exists_expansion hω
  have hd' : ∀ m s, HasDerivAt (fun u => ħ ^ (m + 1) • F (m + 1) u)
      ((ħ • endMatrix (pathOperator V t γ s)) * (ħ ^ m • F m s)) s := fun m s => by
    rw [smul_mul_smul_comm, ← pow_succ']
    exact (hd m s).const_smul (ħ ^ (m + 1))
  have hz' : ∀ m, ħ ^ (m + 1) • F (m + 1) 0 = 0 := fun m => by rw [hz, smul_zero]
  have h0' : ∀ s, ħ ^ 0 • F 0 s = 1 := fun s => by rw [h0, pow_zero, one_smul]
  obtain ⟨G, hsum, hG0, hGd⟩ := LinearEquationLine.exists_hasSum_expansion (hω.const_smul ħ)
    (F := fun m s => ħ ^ m • F m s) h0' hz' hd'
  have hline : ∀ v, IsHorizontal V ħ t γ fun s => endMatrix.symm (G s) v := fun v φ s => by
    refine hasDerivAt_dual_of_endMatrix (F := fun u => endMatrix.symm (G u))
      (D := ħ • (pathOperator V t γ s * endMatrix.symm (G s))) ?_ v φ
    simp only [AlgEquiv.apply_symm_apply, map_smul, map_mul]
    exact (hGd s).congr_deriv (by rw [Pi.smul_apply, smul_mul_assoc])
  have hv0 : ∀ v, endMatrix.symm (G 0) v = v := fun v => by rw [hG0, map_one, Module.End.one_apply]
  refine ⟨endMatrix.symm (G 1), ⟨fun v => ⟨_, hline v, hv0 v⟩, fun H hH => ?_⟩, fun A hA => ?_⟩
  · let B := Module.finBasis ℂ (⨂[ℂ]^n V)
    let M := fun s => ħ • endMatrix (pathOperator V t γ s)
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
      (hω.const_smul ħ).continuousOn
    have coord : ∀ K : ℝ → ⨂[ℂ]^n V, IsHorizontal V ħ t γ K → ∀ s,
        HasDerivAt (fun u => B.equivFun (K u)) ((M s).mulVec (B.equivFun (K s))) s := by
      intro K hK s
      refine hasDerivAt_pi.2 fun k => ?_
      refine (hK (B.coord k) s).congr_deriv ?_
      simp only [M, endMatrix, Module.Basis.equivFun_apply,
        ← map_smul (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ (⨂[ℂ]^n V)))]
      exact (congrFun (LinearMap.toMatrix_mulVec_repr B B (ħ • pathOperator V t γ s) (K s)) k).symm
    have hlip : ∀ s ∈ Set.Ico (0 : ℝ) 1, LipschitzOnWith K.toNNReal (M s).mulVec Set.univ :=
      fun s hs => LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, ← Matrix.mulVec_sub]
        exact (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right
          ((hK s (Set.Ico_subset_Icc_self hs)).trans (Real.le_coe_toNNReal K)) (norm_nonneg _)))
    refine B.equivFun.injective ?_
    exact ODE_solution_unique_of_mem_Icc_right (v := fun s => (M s).mulVec) (s := fun _ => Set.univ)
      hlip (fun s _ => (coord H hH s).continuousAt.continuousWithinAt)
      (fun s _ => (coord H hH s).hasDerivWithinAt) (fun _ _ => trivial)
      (fun s _ => (coord _ (hline (H 0)) s).continuousAt.continuousWithinAt)
      (fun s _ => (coord _ (hline (H 0)) s).hasDerivWithinAt) (fun _ _ => trivial)
      (congrArg B.equivFun (hv0 (H 0)).symm) ⟨zero_le_one, le_rfl⟩
  · have hA' : ∀ m, endMatrix (ħ ^ m • PowerSeries.coeff m A) = ħ ^ m • F m 1 := by
      intro m
      rw [map_smul]
      congr 1
      refine endMatrix.symm.injective (LinearMap.ext fun v => ?_)
      rw [AlgEquiv.symm_apply_apply]
      have hh : IsFormalHorizontal V t γ fun k s => endMatrix.symm (F k s) v := fun φ s =>
        ⟨by simpa [h0] using hasDerivAt_const s (φ v), fun k =>
          hasDerivAt_dual_of_endMatrix (F := fun u => endMatrix.symm (F (k + 1) u))
            (D := pathOperator V t γ s * endMatrix.symm (F k s)) (by simp only [AlgEquiv.apply_symm_apply, map_mul]; exact hd k s) v φ⟩
      refine Eq.trans ?_ (hA.2 _ hh m).symm
      rw [Finset.sum_eq_single (m, 0)]
      · simp [h0]
      · rintro ⟨a, b⟩ hab hne
        cases b with
        | zero => simp only [mem_antidiagonal] at hab; simp_all
        | succ b => simp [hz b]
      · simp
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-1 : ℝ) 1)
      hω.continuousOn
    have hF := fun m => LinearEquationLine.norm_expansion_le hω h0 hz hd hK m 1 (by simp)
    simp only [hA', AlgEquiv.apply_symm_apply]
    refine ⟨Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
      ((Real.summable_pow_div_factorial (‖ħ‖ * K)).mul_left ‖(1 : Matrix
        (Fin (Module.finrank ℂ (⨂[ℂ]^n V))) (Fin (Module.finrank ℂ (⨂[ℂ]^n V))) ℂ)‖), hsum 1⟩
    rw [norm_smul, norm_pow]
    refine (mul_le_mul_of_nonneg_left (hF m) (pow_nonneg (norm_nonneg ħ) m)).trans (le_of_eq ?_)
    rw [abs_one, mul_one, mul_pow]
    ring

/-- Round a square of configurations the transports for a complex parameter agree. -/
theorem transport_square {t : 𝔤 ⊗[ℂ] 𝔤} (ht : LieAlgebra.IsSymmInvariantTensor ℂ t) {ħ : ℂ}
    {H : ℝ × ℝ → Fin n → ℂ} (hH : IsConfigSquare H) {L R B T : Module.End ℂ (⨂[ℂ]^n V)}
    (hL : IsTransport ħ t (fun s => H (0, s)) L) (hR : IsTransport ħ t (fun s => H (1, s)) R)
    (hB : IsTransport ħ t (fun u => H (u, 0)) B) (hT : IsTransport ħ t (fun u => H (u, 1)) T) :
    R * B = T * L := by
  have one : ∀ {γ : ℝ → Fin n → ℂ} (_ : ∀ a, ContDiff ℝ 2 fun s => γ s a)
      (_ : ∀ s, Injective (γ s)) {P : Module.End ℂ (⨂[ℂ]^n V)} (_ : IsTransport ħ t γ P),
      ∃ A, IsFormalTransportSeries t γ A ∧
        Summable (fun m => ‖endMatrix (ħ ^ m • PowerSeries.coeff m A)‖) ∧
        HasSum (fun m => endMatrix (ħ ^ m • PowerSeries.coeff m A)) (endMatrix P) := by
    intro γ hγ hinj P hP
    obtain ⟨A, hA, -⟩ := exists_formalTransport (V := V) ht hγ hinj
    obtain ⟨P', hP', h⟩ := exists_transport (V := V) ht ħ hγ hinj
    have : P = P' := LinearMap.ext fun v => by
      obtain ⟨G, hG, rfl⟩ := hP.1 v
      rw [← hP.2 G hG, ← hP'.2 G hG]
    exact ⟨A.val, hA, this ▸ h A.val hA⟩
  obtain ⟨l, hl, sl, el⟩ := one (fun a => (hH.1 a).comp (contDiff_const.prodMk contDiff_id))
    (fun s => hH.2 (0, s)) hL
  obtain ⟨r, hr, sr, er⟩ := one (fun a => (hH.1 a).comp (contDiff_const.prodMk contDiff_id))
    (fun s => hH.2 (1, s)) hR
  obtain ⟨b, hb, sb, eb⟩ := one (fun a => (hH.1 a).comp (contDiff_id.prodMk contDiff_const))
    (fun u => hH.2 (u, 0)) hB
  obtain ⟨w, hw, sw, ew⟩ := one (fun a => (hH.1 a).comp (contDiff_id.prodMk contDiff_const))
    (fun u => hH.2 (u, 1)) hT
  refine endMatrix.injective ?_
  rw [map_mul, map_mul, ← er.tsum_eq, ← eb.tsum_eq, ← ew.tsum_eq, ← el.tsum_eq]
  refine (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm sr sb).trans ((tsum_congr
    fun m => ?_).trans (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm sw sl).symm)
  have e : ∀ (x y : PowerSeries (Module.End ℂ (⨂[ℂ]^n V))),
      ∑ p ∈ antidiagonal m, endMatrix (ħ ^ p.1 • PowerSeries.coeff p.1 x) *
          endMatrix (ħ ^ p.2 • PowerSeries.coeff p.2 y) =
        endMatrix (ħ ^ m • PowerSeries.coeff m (x * y)) := fun x y => by
    rw [PowerSeries.coeff_mul, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← map_mul, smul_mul_smul_comm, ← pow_add, mem_antidiagonal.1 hp]
  rw [e, e, formalTransport_square ht hH hl hr hb hw]

end KZ
