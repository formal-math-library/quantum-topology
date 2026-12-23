/-
Automorphisms on an entire path from the identity.
-/
import Canon.Lemmas.Lie.AutomorphismFixedVector
import Canon.Lemmas.Lie.TrigonometricRMatrix.GradedMap
import Mathlib.Algebra.Lie.Rank
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ

/-!
# Automorphisms on an entire path from the identity

For an entire family `A` of automorphisms with `A 0 = 1` the value `1` has multiplicity at least
the rank in every `A t`: near `0` the principal logarithms of the eigenvalues add along the
bracket, so they give an inner derivation whose nil space consists of fixed generalised vectors,
and the coefficients of the characteristic polynomial of `A t - 1` are entire in `t`.

## Main results

* `LieAlgebra.differentiable_comp_path`, `LieAlgebra.differentiable_symm_path`: operations on
  entire families.
* `LieAlgebra.rank_le_finrank_maxGenEigenspace_one`: the bound on the multiplicity.
-/

noncomputable section

open Module Module.End Filter Topology

namespace LieAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

/-- The composite of two entire families is entire. -/
theorem differentiable_comp_path (A B : ℂ → L ≃ₗ⁅ℂ⁆ L)
    (hA : ∀ (x : L) (ξ : Dual ℂ L), Differentiable ℂ fun u => ξ (A u x))
    (hB : ∀ (x : L) (ξ : Dual ℂ L), Differentiable ℂ fun u => ξ (B u x)) (x : L)
    (ξ : Dual ℂ L) : Differentiable ℂ fun u => ξ (A u (B u x)) := by
  let b := Module.finBasis ℂ L
  have h : (fun u => ξ (A u (B u x))) =
      fun u => ∑ i, b.coord i (B u x) * ξ (A u (b i)) := by
    funext u
    change ξ ((A u : L →ₗ[ℂ] L) (B u x)) = _
    conv_lhs => rw [← b.sum_repr (B u x)]
    simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply, LinearEquiv.coe_coe,
      LieEquiv.coe_toLinearEquiv]
  rw [h]
  exact Differentiable.fun_sum fun i _ => (hB x _).mul (hA (b i) ξ)

omit [FiniteDimensional ℂ L] in
/-- A family of vectors is entire when its family of images under an entire change of scale is. -/
theorem differentiable_comp_affine (A : ℂ → L ≃ₗ⁅ℂ⁆ L)
    (hA : ∀ (x : L) (ξ : Dual ℂ L), Differentiable ℂ fun u => ξ (A u x)) (c : ℂ) (x : L)
    (ξ : Dual ℂ L) : Differentiable ℂ fun u => ξ (A (u * c) x) :=
  (hA x ξ).comp (differentiable_id.mul_const c)

/-- The determinant of a matrix of entire functions is entire. -/
theorem differentiable_det {n : Type*} [Fintype n] [DecidableEq n] (M : ℂ → Matrix n n ℂ)
    (hM : ∀ i j, Differentiable ℂ fun u => M u i j) : Differentiable ℂ fun u => (M u).det := by
  simp only [Matrix.det_apply']
  exact Differentiable.fun_sum fun σ _ =>
    (Differentiable.fun_finsetProd fun i _ => hM (σ i) i).const_mul _

/-- The inverse of an entire family is entire. -/
theorem differentiable_symm_path (A : ℂ → L ≃ₗ⁅ℂ⁆ L)
    (hA : ∀ (x : L) (ξ : Dual ℂ L), Differentiable ℂ fun u => ξ (A u x)) (x : L)
    (ξ : Dual ℂ L) : Differentiable ℂ fun u => ξ ((A u).symm x) := by
  classical
  let b := Module.finBasis ℂ L
  let M : ℂ → Matrix _ _ ℂ := fun u => LinearMap.toMatrix b b (A u : L →ₗ[ℂ] L)
  let M' : ℂ → Matrix _ _ ℂ := fun u => LinearMap.toMatrix b b ((A u).symm : L →ₗ[ℂ] L)
  have hMM : ∀ u, M u * M' u = 1 := fun u => by
    rw [← LinearMap.toMatrix_comp b b b, ← LinearMap.toMatrix_id b]
    congr 1
    ext y
    simp
  have hM : ∀ i j, Differentiable ℂ fun u => M u i j := fun i j => by
    simpa [M, LinearMap.toMatrix_apply] using hA (b j) (b.coord i)
  have hdet : ∀ u, (M u).det ≠ 0 := fun u h => by
    have := congrArg Matrix.det (hMM u)
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact one_ne_zero this.symm
  have hM' : ∀ i j, Differentiable ℂ fun u => M' u i j := fun i j => by
    have h : (fun u => M' u i j) = fun u => ((M u).det)⁻¹ * (M u).adjugate i j := by
      funext u
      rw [← Matrix.inv_eq_right_inv (hMM u), Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
        Ring.inverse_eq_inv']
    rw [h]
    refine ((differentiable_det M hM).inv hdet).mul ?_
    simp only [Matrix.adjugate_apply]
    refine differentiable_det _ fun p q => ?_
    rcases eq_or_ne p j with rfl | hp
    · simp [differentiable_const]
    · simpa [Matrix.updateRow_ne hp] using hM p q
  have h : (fun u => ξ ((A u).symm x)) = fun u => ∑ i, (∑ j, M' u i j * b.repr x j) * ξ (b i) := by
    funext u
    conv_lhs => rw [← b.sum_repr ((A u).symm x)]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact congrFun (LinearMap.toMatrix_mulVec_repr b b ((A u).symm : L →ₗ[ℂ] L) x).symm i
  rw [h]
  exact Differentiable.fun_sum fun i _ =>
    (Differentiable.fun_sum fun j _ => (hM' i j).mul_const _).mul_const _

/-- A coefficient of the characteristic polynomial of a matrix of entire functions is entire. -/
theorem differentiable_charpoly_coeff {n : Type*} [Fintype n] [DecidableEq n]
    (M : ℂ → Matrix n n ℂ) (hM : ∀ i j, Differentiable ℂ fun u => M u i j) (k : ℕ) :
    Differentiable ℂ fun u => (M u).charpoly.coeff k := by
  suffices ∀ p : MvPolynomial (n × n) ℤ, Differentiable ℂ fun u =>
      MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun q : n × n => M u q.1 q.2) p by
    convert this ((Matrix.charpoly.univ ℤ n).coeff k) using 1
    funext u
    rw [Matrix.charpoly.univ_coeff_eval₂Hom]
    rfl
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => simp [differentiable_const]
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p q hp => simpa using hp.fun_mul (hM q.1 q.2)

variable [IsKilling ℂ L]

/-- An automorphism whose eigenvalues are near `1` has the value `1` with multiplicity at least
the rank. -/
theorem rank_le_finrank_maxGenEigenspace_one_of_near (A : L ≃ₗ⁅ℂ⁆ L)
    (h : ∀ a : ℂ, HasEigenvalue (A : L →ₗ[ℂ] L) a → ‖a - 1‖ < 1) :
    rank ℂ L ≤ finrank ℂ (maxGenEigenspace (A : L →ₗ[ℂ] L) 1) := by
  set E : ℂ → Submodule ℂ L := fun a => maxGenEigenspace (A : L →ₗ[ℂ] L) a
  have ht : ⨆ a, E a = ⊤ := iSup_maxGenEigenspace_eq_top _
  have hev : ∀ a, E a ≠ ⊥ → ‖a - 1‖ < 1 := fun a ha =>
    h a (HasUnifEigenvalue.lt zero_lt_one (k := ⊤) ha)
  have harg : ∀ a : ℂ, ‖a - 1‖ < 1 → a ≠ 0 ∧ |a.arg| < Real.pi / 2 := by
    intro a ha
    have hre : 0 < a.re := by
      have h1 := Complex.abs_re_le_norm (a - 1)
      rw [Complex.sub_re, Complex.one_re] at h1
      have := (abs_lt.1 (h1.trans_lt ha)).1
      linarith
    exact ⟨fun e => by simp [e] at hre, Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)⟩
  obtain ⟨s, hs⟩ := exists_ad_eq_smul E (independent_maxGenEigenspace _) ht Complex.log
    fun a b u hu v hv h0 => by
      refine ⟨a * b, LieHom.lie_mem_maxGenEigenspace A.toLieHom hu hv, ?_⟩
      have ha := harg a (hev a fun e => h0 (by
        rw [e, Submodule.mem_bot] at hu; rw [hu, zero_lie]))
      have hb := harg b (hev b fun e => h0 (by
        rw [e, Submodule.mem_bot] at hv; rw [hv, lie_zero]))
      have h1 := abs_lt.1 ha.2
      have h2 := abs_lt.1 hb.2
      exact Complex.log_mul ha.1 hb.1 ⟨by linarith, by linarith⟩
  have hle : (ad ℂ L s).maxGenEigenspace 0 ≤ E 1 := by
    refine Module.End.maxGenEigenspace_le_of_eq_smul _ E ht Complex.log hs 1 0
      (fun a ha hb he => ?_) fun y hy => by simpa using hs 1 y hy
    refine ha ?_
    rw [← Complex.exp_log (harg a (hev a hb)).1, he, Complex.exp_zero]
  exact (rank_le_finrank_engel ℂ s).trans (Submodule.finrank_mono hle)

/-- **The multiplicity of `1`** in a member of an entire family of automorphisms through the
identity is at least the rank. -/
theorem rank_le_finrank_maxGenEigenspace_one (A : ℂ → L ≃ₗ⁅ℂ⁆ L) (h0 : ∀ x, A 0 x = x)
    (hA : ∀ (x : L) (ξ : Dual ℂ L), Differentiable ℂ fun u => ξ (A u x)) (t : ℂ) :
    rank ℂ L ≤ finrank ℂ (maxGenEigenspace (A t : L →ₗ[ℂ] L) 1) := by
  classical
  let b := Module.finBasis ℂ L
  let N : ℂ → Matrix _ _ ℂ := fun u =>
    LinearMap.toMatrix b b ((A u : L →ₗ[ℂ] L) - (1 : ℂ) • 1)
  have hN : ∀ i j, Differentiable ℂ fun u => N u i j := fun i j => by
    simpa [N, LinearMap.toMatrix_apply] using (hA (b j) (b.coord i)).sub_const (b.repr (b j) i)
  have hiff : ∀ u, finrank ℂ (maxGenEigenspace (A u : L →ₗ[ℂ] L) 1) =
      (N u).charpoly.natTrailingDegree := fun u => by
    rw [maxGenEigenspace_eq_maxGenEigenspace_zero, LinearMap.finrank_maxGenEigenspace_zero_eq,
      LinearMap.charpoly_toMatrix]
  -- near the origin every eigenvalue is near `1`
  have hsmall : ∀ᶠ u in 𝓝 (0 : ℂ), ∑ i, ∑ j, ‖N u i j‖ < 1 := by
    have hc : Continuous fun u => ∑ i, ∑ j, ‖N u i j‖ :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hN i j).continuous.norm
    refine (hc.tendsto 0).eventually (gt_mem_nhds ?_)
    have : N 0 = 0 := by
      have h1 : (A 0 : L →ₗ[ℂ] L) = (1 : Module.End ℂ L) := LinearMap.ext h0
      simp [N, h1]
    simp [this]
  have hnear : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ k < rank ℂ L, (N u).charpoly.coeff k = 0 := by
    filter_upwards [hsmall] with u hu k hk
    refine Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk.trans_le ?_)
    rw [← hiff]
    refine rank_le_finrank_maxGenEigenspace_one_of_near _ fun a ha => ?_
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    have hv' : (N u).mulVec (b.repr v) = fun i => (a - 1) * b.repr v i := by
      rw [LinearMap.toMatrix_mulVec_repr]
      funext i
      simp [sub_mul, hv.apply_eq_smul]
    set c : _ → ℂ := fun i => b.repr v i
    have hc0 : 0 < ‖c‖ := norm_pos_iff.2 fun e => hv.2 <| b.repr.injective <| by
      ext i
      simpa using congrFun e i
    have hbound : ‖(a - 1) • c‖ ≤ (∑ i, ∑ j, ‖N u i j‖) * ‖c‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [Pi.smul_apply, smul_eq_mul, ← congrFun hv' i]
      simp only [Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_univ i))
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm c j) (norm_nonneg _)
    rw [norm_smul] at hbound
    exact (le_of_mul_le_mul_right hbound hc0).trans_lt hu
  rw [hiff]
  refine Polynomial.le_natTrailingDegree (Matrix.charpoly_monic _).ne_zero fun k hk => ?_
  have hd := differentiable_charpoly_coeff N hN k
  exact congrFun ((hd.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    analyticOnNhd_const (hnear.mono fun u hu => hu k hk)) t

end LieAlgebra
