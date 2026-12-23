/-
Quasi-periodic operator functions with the poles of a kernel are kernels.
-/
import Canon.Lemmas.Lie.TrigonometricRMatrix.FixedEngel
import Canon.Lemmas.Lie.TrigonometricRMatrix.LaurentPolynomial
import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Equation
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Periodic operator functions as kernels

An automorphism of finite order `N` grades the algebra by the powers of `exp (2 π i / N)`. An
operator valued function with the residue `1` at the origin and poles only at the zeros of
`exp u - 1`, which the automorphism carries along the period `2 π i` and commutes with, and which
is rational in `exp (± u / N)`, is the kernel of a family on this grading.

## Main results

* `LieAlgebra.BelavinDrinfeld.isPeriodicGrading_eigenspace`: the grading.
* `LieAlgebra.BelavinDrinfeld.exists_loopKernel_eq`: the family of operators.
-/

noncomputable section

open Module Module.End Complex Filter Topology Set Polynomial

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]

/-- The eigenspaces of an automorphism of order dividing `N` form a periodic grading. -/
theorem isPeriodicGrading_eigenspace (A : g ≃ₗ⁅ℂ⁆ g) {N : ℕ} (hN : N ≠ 0)
    (hA : (A : g →ₗ[ℂ] g) ^ N = 1) :
    IsPeriodicGrading (killingForm ℂ g) N fun n : ℤ =>
      eigenspace (A : g →ₗ[ℂ] g) (exp (2 * Real.pi * I / N) ^ n) := by
  have hζ := Complex.isPrimitiveRoot_exp N hN
  set ζ := exp (2 * Real.pi * I / N)
  have hζ0 : ζ ≠ 0 := exp_ne_zero _
  refine ⟨hN, fun n => ?_, ?_, fun {m n x y} hx hy => ?_, fun {m n x y} hd hx hy => ?_⟩
  · rw [zpow_add₀ hζ0, zpow_natCast, hζ.pow_eq_one, mul_one]
  · rw [eq_top_iff, ← iSup_maxGenEigenspace_eq_top (A : g →ₗ[ℂ] g)]
    refine iSup_le fun a y hy => ?_
    rcases eq_or_ne (maxGenEigenspace (A : g →ₗ[ℂ] g) a) ⊥ with hb | hb
    · rw [hb, Submodule.mem_bot] at hy
      simp [hy]
    have hev : HasEigenvalue (A : g →ₗ[ℂ] g) a := HasUnifEigenvalue.lt zero_lt_one (k := ⊤) hb
    obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
    have haN : a ^ N = 1 := by
      have hpow := hv.pow_apply N
      rw [hA, Module.End.one_apply] at hpow
      exact smul_left_injective ℂ hv.2 (hpow.symm.trans (one_smul ℂ v).symm)
    have : NeZero N := ⟨hN⟩
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one haN
    refine Submodule.mem_iSup_of_mem (i : ℤ) ?_
    rw [mem_eigenspace_iff, zpow_natCast]
    obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 hy
    set T : Module.End ℂ g := (ζ ^ i)⁻¹ • (A : g →ₗ[ℂ] g) with hT
    have hTN : T ^ N = 1 := by
      rw [hT, smul_pow, hA, inv_pow, haN, inv_one, one_smul]
    have hTk : y ∈ T.maxGenEigenspace 1 := by
      refine (mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩
      rw [show T - (1 : ℂ) • 1 = (ζ ^ i)⁻¹ • ((A : g →ₗ[ℂ] g) - ζ ^ i • 1) by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hζ0)],
        smul_pow, LinearMap.smul_apply, hk, smul_zero]
    have h1 : T y = y := Module.End.apply_eq_self_of_pow_eq_one T hN hTN hTk
    rw [hT, LinearMap.smul_apply, inv_smul_eq_iff₀ (pow_ne_zero _ hζ0)] at h1
    exact h1
  · simp only [mem_eigenspace_iff, LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv] at hx hy ⊢
    rw [LieEquiv.map_lie, hx, hy, smul_lie, lie_smul, smul_smul, zpow_add₀ hζ0]
  · simp only [mem_eigenspace_iff, LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv] at hx hy
    have h := killingForm_of_equiv_apply A x y
    rw [hx, hy, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← zpow_add₀ hζ0, add_comm] at h
    by_contra h0
    exact hd ((hζ.zpow_eq_one_iff_dvd _).1 (mul_right_cancel₀ h0 (h.trans (one_mul _).symm)))

/-- A polynomial in `w⁻¹` times a power of `w` is the reverse in `w`. -/
theorem eval_inv_mul_pow (p : ℂ[X]) {w : ℂ} (hw : w ≠ 0) :
    p.eval w⁻¹ * w ^ p.natDegree = p.reverse.eval w := by
  let : Invertible w⁻¹ := invertibleOfNonzero (inv_ne_zero hw)
  have h := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) w⁻¹ p
  rw [invOf_eq_inv, inv_inv] at h
  change p.reverse.eval w * _ = p.eval w⁻¹ at h
  rw [← h, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hw), mul_one]

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

variable [IsSimple ℂ g]

/-- A quasi-periodic operator function with residue `1` at the origin, no other poles up to the
period and rational in an exponential is the kernel of a family. -/
theorem exists_loopKernel_eq (A : g ≃ₗ⁅ℂ⁆ g) {N : ℕ} (hN : N ≠ 0)
    (hA : (A : g →ₗ[ℂ] g) ^ N = 1) {G : ℂ → g →L[ℂ] g} (hmer : ∀ z, MeromorphicAt G z)
    (hres : ∃ H, AnalyticAt ℂ H 0 ∧ H 0 = ContinuousLinearMap.id ℂ g ∧
      ∀ᶠ y in 𝓝[≠] (0 : ℂ), G y = y⁻¹ • H y)
    (hoff : ∀ z, exp z ≠ 1 → 0 ≤ meromorphicOrderAt G z)
    (hquasi : ∀ z, ∀ᶠ s in 𝓝[≠] z, ∀ η, G (s + 2 * Real.pi * I) η = A (G s η))
    (hcomm : ∀ z, ∀ᶠ s in 𝓝[≠] z, ∀ η, G s (A η) = A (G s η))
    (e : ℤ) (he : e = 1 ∨ e = -1)
    (hrat : ∀ ψ : (g →L[ℂ] g) →ₗ[ℂ] ℂ, ∃ q p : ℂ[X], q ≠ 0 ∧ ∀ z, ∀ᶠ s in 𝓝[≠] z,
      q.eval (loopExp N e s) * ψ (G s) = p.eval (loopExp N e s)) :
    ∃ F : ℤ → Module.End ℂ g,
      (∀ {n : ℤ} {x : g}, x ∈ eigenspace (A : g →ₗ[ℂ] g) (exp (2 * Real.pi * I / N) ^ n) →
        F n x ∈ eigenspace (A : g →ₗ[ℂ] g) (exp (2 * Real.pi * I / N) ^ n)) ∧
      (∃ D : ℕ, ∀ (n : ℤ) (x : g), ((D : ℤ) < n → F n x = x) ∧ (n < -(D : ℤ) → F n x = 0)) ∧
      ∀ z, ∀ᶠ s in 𝓝[≠] z, LinearMap.toContinuousLinearMap (loopKernel N
        (fun n : ℤ => eigenspace (A : g →ₗ[ℂ] g) (exp (2 * Real.pi * I / N) ^ n)) F s) = G s := by
  classical
  -- reduce to polynomials in `exp (s / N)`
  replace hrat : ∀ ψ : (g →L[ℂ] g) →ₗ[ℂ] ℂ, ∃ q p : ℂ[X], q ≠ 0 ∧ ∀ z, ∀ᶠ s in 𝓝[≠] z,
      q.eval (loopExp N 1 s) * ψ (G s) = p.eval (loopExp N 1 s) := by
    rcases he with rfl | rfl
    · exact hrat
    intro ψ
    obtain ⟨q, p, hq, hp⟩ := hrat ψ
    refine ⟨q.reverse * X ^ p.natDegree, p.reverse * X ^ q.natDegree,
      mul_ne_zero (by simpa using hq) (pow_ne_zero _ X_ne_zero),
      fun z => (hp z).mono fun s hs => ?_⟩
    have hw : loopExp N 1 s ≠ 0 := exp_ne_zero _
    have hinv : loopExp N (-1) s = (loopExp N 1 s)⁻¹ := by
      rw [loopExp_neg, loopExp, loopExp, mul_neg, neg_div, exp_neg]
    rw [hinv] at hs
    rw [eval_mul, eval_mul, eval_pow, eval_pow, eval_X, ← eval_inv_mul_pow q hw,
      ← eval_inv_mul_pow p hw, ← hs]
    ring
  set ζ := exp (2 * Real.pi * I / N) with hζdef
  have hζ0 : ζ ≠ 0 := exp_ne_zero _
  set V : ℤ → Submodule ℂ g := fun n => eigenspace (A : g →ₗ[ℂ] g) (ζ ^ n)
  have hV : IsPeriodicGrading (killingForm ℂ g) N V := isPeriodicGrading_eigenspace A hN hA
  have hB := IsKilling.killingForm_nondegenerate ℂ g
  have hAV : ∀ {n : ℤ} {x : g}, x ∈ V n → A x = ζ ^ n • x := fun hx => mem_eigenspace_iff.1 hx
  set τ : ℂ := 2 * Real.pi * I with hτ
  have hexpτ : ∀ (j : ℤ) (s : ℂ), loopExp N j (s + τ) = loopExp N j s * ζ ^ j := fun j s => by
    rw [loopExp_add_arg, hζdef, ← exp_int_mul, loopExp, loopExp]
    congr 2
    ring
  let toC : Module.End ℂ g →ₗ[ℂ] g →L[ℂ] g :=
    (LinearMap.toContinuousLinearMap : (g →ₗ[ℂ] g) ≃ₗ[ℂ] (g →L[ℂ] g)).toLinearMap
  let Λ : (g →L[ℂ] g) →L[ℂ] (g →L[ℂ] g) :=
    ContinuousLinearMap.compL ℂ g g g (toC (A : g →ₗ[ℂ] g))
  let Ρ : (g →L[ℂ] g) →L[ℂ] (g →L[ℂ] g) :=
    (ContinuousLinearMap.compL ℂ g g g).flip (toC (A : g →ₗ[ℂ] g))
  set P : ℂ → g →L[ℂ] g := fun s => toC (loopPrincipal N V s)
  have hPq : ∀ s, P (s + τ) = Λ (P s) ∧ Ρ (P s) = Λ (P s) := by
    intro s
    have hx : ∀ m : ℤ, ∀ x ∈ V m, loopPrincipal N V (s + τ) x = A (loopPrincipal N V s x) ∧
        loopPrincipal N V s (A x) = A (loopPrincipal N V s x) := by
      intro m x hx
      simp only [loopPrincipal, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
        hAV hx, Finset.smul_sum]
      refine ⟨Finset.sum_congr rfl fun j _ => ?_, Finset.sum_congr rfl fun j _ => ?_⟩
      all_goals rw [hV.gradingProj_apply hB hx]; split_ifs with hd
      · rw [hAV hx, smul_smul, hexpτ]
        congr 2
        obtain ⟨k, hk⟩ := hd
        rw [show m = j + N * k by linarith, zpow_add₀ hζ0, zpow_mul, zpow_natCast ζ N,
          (Complex.isPrimitiveRoot_exp N hN).pow_eq_one, one_zpow, mul_one]
      · simp
      · rw [hAV hx, smul_comm]
      · simp
    refine ⟨ContinuousLinearMap.coe_injective (hV.hom_ext fun m x hm => ?_),
      ContinuousLinearMap.coe_injective (hV.hom_ext fun m x hm => ?_)⟩
    · exact (hx m x hm).1
    · exact (hx m x hm).2
  have hPd : Differentiable ℂ P := by
    simp only [P, loopPrincipal, map_sum, map_smul]
    exact Differentiable.fun_sum fun (j : ℕ) _ => (differentiable_loopExp (j : ℤ)).smul_const _
  have hP0 : P 0 = ContinuousLinearMap.id ℂ g := by
    simp only [P, loopPrincipal, loopExp, mul_zero, zero_div, exp_zero, one_smul,
      hV.sum_gradingProj hB]
    rfl
  -- the difference of the function and the principal part
  set D₀ : ℂ → g →L[ℂ] g := fun s => G s - (exp s - 1)⁻¹ • P s with hD₀
  have hD₀mer : MeromorphicOn D₀ univ := fun z _ =>
    (hmer z).fun_sub (((differentiable_exp.sub_const 1).analyticAt z).meromorphicAt.fun_inv.smul
      (hPd.analyticAt z).meromorphicAt)
  set D := toMeromorphicNFOn D₀ univ
  have hDeq : ∀ z, D =ᶠ[𝓝[≠] z] D₀ := fun z =>
    hD₀mer.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
  have hana : ∀ {z : ℂ}, 0 ≤ meromorphicOrderAt D₀ z → AnalyticAt ℂ D z := fun {z} h => by
    refine (meromorphicNFOn_toMeromorphicNFOn D₀ univ (mem_univ z)
      ).meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_
    rwa [meromorphicOrderAt_congr (hDeq z)]
  have hDoff : ∀ z, exp z ≠ 1 → AnalyticAt ℂ D z := fun z hz => hana <| by
    have h2 : AnalyticAt ℂ (fun s => (exp s - 1)⁻¹ • P s) z :=
      (((differentiable_exp.sub_const 1).analyticAt z).fun_inv (sub_ne_zero.2 hz)).smul
        (hPd.analyticAt z)
    exact (le_min (hoff z hz) (h2.fun_neg.meromorphicOrderAt_nonneg)).trans (by
      have := meromorphicOrderAt_add (hmer z) h2.fun_neg.meromorphicAt
      simpa [hD₀, sub_eq_add_neg, Pi.add_def] using this)
  have hD0 : AnalyticAt ℂ D 0 := hana <| by
    obtain ⟨H, hH, hH0, hev⟩ := hres
    set h := dslope (fun y : ℂ => exp y - 1) 0
    have hh : AnalyticAt ℂ h 0 := DifferentiableOn.analyticAt
      ((Complex.differentiableOn_dslope (by simp : (univ : Set ℂ) ∈ 𝓝 0)).2
        (differentiable_exp.sub_const 1).differentiableOn) (by simp)
    have hh0 : h 0 = 1 := by simp [h, dslope_same]
    set K : ℂ → g →L[ℂ] g := fun y => H y - (h y)⁻¹ • P y
    have hK : AnalyticAt ℂ K 0 :=
      hH.fun_sub ((hh.fun_inv (by simp [hh0])).smul (hPd.analyticAt 0))
    have hK0 : K 0 = 0 := by simp [K, hH0, hh0, hP0]
    obtain ⟨U, hU, hUan⟩ := hK.exists_mem_nhds_analyticOnNhd
    have hL : AnalyticAt ℂ (dslope K 0) 0 := DifferentiableOn.analyticAt
      ((Complex.differentiableOn_dslope hU).2 hUan.differentiableOn) hU
    rw [meromorphicOrderAt_congr (f₂ := dslope K 0)]
    · exact hL.meromorphicOrderAt_nonneg
    filter_upwards [hev, self_mem_nhdsWithin] with y hy hy0
    have hy' : y ≠ 0 := hy0
    have he : exp y - 1 = y * h y := by
      have := sub_smul_dslope (fun y : ℂ => exp y - 1) 0 y
      simpa using this.symm
    have hk : K y = y • dslope K 0 y := by
      have := sub_smul_dslope K 0 y
      rw [sub_zero, hK0, sub_zero] at this
      exact this.symm
    rw [hD₀]
    simp only []
    rw [hy, he, mul_inv, mul_smul, ← smul_sub, show H y - (h y)⁻¹ • P y = K y from rfl, hk,
      smul_smul, inv_mul_cancel₀ hy', one_smul]
  have hstep : ∀ z, ∀ᶠ s in 𝓝[≠] z, D₀ (s + τ) = Λ (D₀ s) ∧ Ρ (D₀ s) = Λ (D₀ s) := fun z => by
    filter_upwards [hquasi z, hcomm z] with s hs hs'
    have h1 : G (s + τ) = Λ (G s) := ContinuousLinearMap.ext hs
    have h2 : Ρ (G s) = Λ (G s) := ContinuousLinearMap.ext hs'
    simp only [hD₀, map_sub, map_smul, h1, h2, (hPq s).1, (hPq s).2,
      show exp (s + τ) = exp s by rw [hτ, exp_add, exp_two_pi_mul_I, mul_one], and_self]
  have hshift : ∀ (v z : ℂ), Tendsto (fun s => s + v) (𝓝[≠] z) (𝓝[≠] (z + v)) := fun v z => by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_add_const v).tendsto z).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa using hs
  have hDq : ∀ z, (fun s => D (s + τ)) =ᶠ[𝓝[≠] z] fun s => Λ (D s) := fun z => by
    filter_upwards [(hshift τ z).eventually (hDeq (z + τ)), hDeq z, hstep z] with s h1 h2 h3
    rw [h1, h2, h3.1]
  have hup : ∀ z, AnalyticAt ℂ D z → AnalyticAt ℂ D (z + τ) := fun z hz => hana <| by
    have han : AnalyticAt ℂ (fun s => Λ (D (s - τ))) (z + τ) :=
      (Λ.analyticAt _).comp (hz.comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp))
    rw [meromorphicOrderAt_congr (f₂ := fun s => Λ (D (s - τ)))]
    · exact han.meromorphicOrderAt_nonneg
    have ht : Tendsto (fun s => s - τ) (𝓝[≠] (z + τ)) (𝓝[≠] z) := by
      simpa [← sub_eq_add_neg] using hshift (-τ) (z + τ)
    filter_upwards [hDeq (z + τ), ht.eventually (hDq z)] with s h1 h2
    rw [← h1, ← h2]
    simp
  have hdown : ∀ z, AnalyticAt ℂ D (z + τ) → AnalyticAt ℂ D z := fun z hz => hana <| by
    let Λ' : (g →L[ℂ] g) →L[ℂ] (g →L[ℂ] g) :=
      ContinuousLinearMap.compL ℂ g g g (toC (A.symm : g →ₗ[ℂ] g))
    have han : AnalyticAt ℂ (fun s => Λ' (D (s + τ))) z :=
      (Λ'.analyticAt _).comp (hz.comp_of_eq (analyticAt_id.add analyticAt_const) rfl)
    rw [meromorphicOrderAt_congr (f₂ := fun s => Λ' (D (s + τ)))]
    · exact han.meromorphicOrderAt_nonneg
    filter_upwards [hDeq z, hDq z] with s h1 h2
    rw [← h1, h2]
    exact ContinuousLinearMap.ext fun x => (A.symm_apply_apply _).symm
  have hDall : ∀ z, AnalyticAt ℂ D z := by
    intro z
    by_cases hz : exp z = 1
    swap
    · exact hDoff z hz
    obtain ⟨n, rfl⟩ := exp_eq_one_iff.1 hz
    induction n using Int.induction_on with
    | zero => simpa using hD0
    | succ i hi =>
      have := hup _ (hi (exp_eq_one_iff.2 ⟨_, rfl⟩))
      convert this using 1
      push_cast
      ring
    | pred i hi =>
      refine hdown _ ?_
      convert hi (exp_eq_one_iff.2 ⟨_, rfl⟩) using 1
      push_cast
      ring
  have hDd : Differentiable ℂ D := fun z => (hDall z).differentiableAt
  have heq : ∀ {f f' : ℂ → g →L[ℂ] g}, Continuous f → Continuous f' →
      (∀ z, f =ᶠ[𝓝[≠] z] f') → ∀ z, f z = f' z := fun hf hf' h z =>
    tendsto_nhds_unique ((hf.tendsto z).mono_left nhdsWithin_le_nhds)
      (((hf'.tendsto z).mono_left nhdsWithin_le_nhds).congr' (h z).symm)
  have hDτ : ∀ s, D (s + τ) = Λ (D s) :=
    heq (hDd.continuous.comp (continuous_add_const τ)) (Λ.continuous.comp hDd.continuous) hDq
  have hDA : ∀ s, Ρ (D s) = Λ (D s) :=
    heq (Ρ.continuous.comp hDd.continuous) (Λ.continuous.comp hDd.continuous) fun z => by
      filter_upwards [hDeq z, hstep z] with s h1 h2
      rw [h1, h2.2]
  -- Laurent coefficients
  let b := Module.finBasis ℂ (g →L[ℂ] g)
  have hlaur : ∀ i, ∃ c : ℤ →₀ ℂ, ∀ s, b.coord i (D s) = c.sum fun n v => v * loopExp N n s := by
    intro i
    obtain ⟨q, p, hq, hp⟩ := hrat (b.coord i)
    have hw : ∀ s, loopExp N 1 s = exp ((N : ℂ)⁻¹ * s) := fun s => by
      rw [loopExp]; push_cast; ring_nf
    have hwn : ∀ (n : ℤ) s, loopExp N n s = exp (n * ((N : ℂ)⁻¹ * s)) := fun n s => by
      rw [loopExp]; ring_nf
    let S : ℂ[X] := ∑ j ∈ Finset.range N,
      Polynomial.C (b.coord i (toC (gradingProj N V j))) * X ^ j
    have hS : ∀ s, S.eval (loopExp N 1 s) = b.coord i (P s) := fun s => by
      simp only [S, P, loopPrincipal, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_sum,
        map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, hw, hwn, ← exp_nat_mul]
      norm_cast
    have hN1 : ((X : ℂ[X]) ^ N - 1) ≠ 0 := (monic_X_pow_sub_C (1 : ℂ) hN).ne_zero
    have hexpN : ∀ s, loopExp N 1 s ^ N = exp s := fun s => by
      rw [hw, ← exp_nat_mul, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN), one_mul]
    obtain ⟨c, hc⟩ := Complex.exists_laurent_of_eval_mul_eq
      (κ := (N : ℂ)⁻¹) (inv_ne_zero (Nat.cast_ne_zero.2 hN)) (mul_ne_zero hq hN1)
      (p * (X ^ N - 1) - q * S) (d := fun s => b.coord i (D s))
      ((LinearMap.toContinuousLinearMap (b.coord i)).differentiable.comp hDd) fun s => by
        rw [← hw]
        have hcont : ∀ p : ℂ[X], Continuous fun s => p.eval (loopExp N 1 s) := fun p =>
          p.continuous.comp (differentiable_loopExp 1).continuous
        refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] s)
          ((((hcont _).mul ((LinearMap.toContinuousLinearMap (b.coord i)).continuous.comp
            hDd.continuous)).tendsto s).mono_left nhdsWithin_le_nhds)
          (((hcont _).tendsto s).mono_left nhdsWithin_le_nhds) ?_
        have hne : ∀ᶠ t in 𝓝[≠] s, exp t ≠ 1 := by
          have := ((differentiable_exp.sub_const 1).analyticAt
            s).eventually_eq_zero_or_eventually_ne_zero
          refine (this.resolve_left fun hall => ?_).mono fun t ht => sub_ne_zero.1 ht
          have h0 := congrFun (((differentiable_exp.sub_const 1).differentiableOn.analyticOnNhd
            isOpen_univ).eq_of_eventuallyEq analyticOnNhd_const hall) (Real.log 2 : ℂ)
          rw [← Complex.ofReal_exp, Real.exp_log two_pos] at h0
          norm_num at h0
        filter_upwards [hp s, hDeq s, hne] with t ht hD' ht1
        simp only [Pi.mul_apply, Function.comp_apply, LinearMap.coe_toContinuousLinearMap', hD',
          hD₀, map_sub, map_smul, smul_eq_mul, eval_mul, eval_sub, eval_pow, eval_X, eval_one,
          hexpN, hS]
        rw [← ht]
        field_simp [sub_ne_zero.2 ht1]
    exact ⟨c, fun s => (hc s).trans (Finsupp.sum_congr fun n _ => by rw [hwn])⟩
  choose c hc using hlaur
  let C : ℤ → g →L[ℂ] g := fun n => ∑ i, c i n • b i
  let S : Finset ℤ := Finset.univ.biUnion fun i => (c i).support
  have hCS : ∀ n ∉ S, C n = 0 := fun n hn => Finset.sum_eq_zero fun i _ => by
    rw [Finsupp.notMem_support_iff.1 fun h => hn (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, h⟩),
      zero_smul]
  have hDsum : ∀ s, D s = ∑ n ∈ S, loopExp N n s • C n := fun s => by
    conv_lhs => rw [← b.sum_repr (D s)]
    simp only [C, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Basis.coord_apply, hc i s, Finsupp.sum_of_support_subset (c i)
      (s := S) (fun n hn => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hn⟩) _ (by simp),
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun n _ => by rw [smul_smul, mul_comm]
  have hC : ∀ n, Λ (C n) = ζ ^ n • C n ∧ Ρ (C n) = Λ (C n) := by
    intro n
    by_cases hn : n ∈ S
    swap
    · simp [hCS n hn]
    refine ⟨?_, ?_⟩
    · refine sub_eq_zero.1 (eq_zero_of_sum_loopExp (M := g →L[ℂ] g) hN (s := S)
        (v := fun n => Λ (C n) - ζ ^ n • C n) (fun u _ => ?_) hn)
      have h := hDτ u
      rw [hDsum, hDsum, map_sum] at h
      simp only [hexpτ, map_smul, mul_smul] at h
      simp only [smul_sub, Finset.sum_sub_distrib, ← h, sub_self]
    · refine sub_eq_zero.1 (eq_zero_of_sum_loopExp (M := g →L[ℂ] g) hN (s := S)
        (v := fun n => Ρ (C n) - Λ (C n)) (fun u _ => ?_) hn)
      have h := hDA u
      rw [hDsum, map_sum, map_sum] at h
      simp only [map_smul] at h
      simp only [smul_sub, Finset.sum_sub_distrib, h, sub_self]
  let F : ℤ → Module.End ℂ g := fun n => -(C n : g →ₗ[ℂ] g) + if 0 ≤ n then 1 else 0
  have hCP : ∀ n, (C n : g →ₗ[ℂ] g) * gradingProj N V n = C n := fun n =>
    hV.hom_ext fun m x hx => by
      rw [Module.End.mul_apply, hV.gradingProj_apply hB hx]
      split_ifs with hd
      · rfl
      rw [map_zero]
      have h1 : A (C n x) = ζ ^ n • C n x := congrArg (fun T : g →L[ℂ] g => T x) (hC n).1
      have h2 : C n (A x) = A (C n x) := congrArg (fun T : g →L[ℂ] g => T x) (hC n).2
      rw [hAV hx, map_smul, h1, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h2
      rcases h2 with h2 | h2
      · refine absurd ((Complex.isPrimitiveRoot_exp N hN).zpow_eq_one_iff_dvd _ |>.1 ?_) hd
        rw [← hζdef, zpow_sub₀ hζ0, sub_eq_zero.1 h2, div_self (zpow_ne_zero _ hζ0)]
      · exact h2.symm
  have hcorr : ∀ n, loopCorrection N V F n = -(C n : g →ₗ[ℂ] g) := fun n => by
    rw [loopCorrection, add_sub_cancel_right, neg_mul, hCP]
  obtain ⟨Dn, hDn⟩ : ∃ Dn : ℕ, ∀ n ∈ S, n.natAbs ≤ Dn :=
    ⟨S.sup Int.natAbs, fun n hn => Finset.le_sup hn⟩
  refine ⟨F, fun {n x} hx => ?_, ⟨Dn, fun n x => ⟨fun h => ?_, fun h => ?_⟩⟩, fun z => ?_⟩
  · refine add_mem (neg_mem ?_) ?_
    · exact mem_eigenspace_iff.2 (congrArg (fun T : g →L[ℂ] g => T x) (hC n).1)
    · split_ifs
      · exact hx
      · exact zero_mem _
  · have hn : n ∉ S := fun hn => by have := hDn n hn; omega
    simp [F, hCS n hn, show 0 ≤ n by omega]
  · have hn : n ∉ S := fun hn => by have := hDn n hn; omega
    simp [F, hCS n hn, show ¬0 ≤ n by omega]
  filter_upwards [hDeq z] with s hs
  have htail : loopTail N V F s = -∑ n ∈ S, loopExp N n s • (C n : g →ₗ[ℂ] g) := by
    rw [loopTail, finsum_eq_sum_of_support_subset _ (s := S) fun n hn => ?_,
      ← Finset.sum_neg_distrib]
    · simp only [hcorr, smul_neg]
    · by_contra h
      exact hn (by simp [hcorr, hCS n h])
  have hsum : toC (∑ n ∈ S, loopExp N n s • (C n : g →ₗ[ℂ] g)) = D s := by
    rw [hDsum, map_sum]
    exact Finset.sum_congr rfl fun n _ => ContinuousLinearMap.ext fun x => rfl
  change toC (loopKernel N V F s) = G s
  rw [loopKernel, htail, sub_neg_eq_add, map_add, map_smul, hsum, hs, hD₀, add_sub_cancel]

end LieAlgebra.BelavinDrinfeld
