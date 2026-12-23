import Canon.Geometry.Manifold.Jet.ThomBoardman
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Fold jets of maps between normed spaces

For a smooth map `f : E → E'` between normed spaces of the same finite dimension, read as a map
of manifolds, the `2`-jet of `f` at `a` is compared with the Thom–Boardman strata `S₁,₀` (folds)
and `S₁,₁` of the `2`-jet space.

* `Manifold.jet_two_mem_boardmanStratum_one_zero_of_fold`: if `ker df_a` is the line `ℝ v` and
  `D²f_a(v, v)` is not in the image of `df_a`, then `j²f(a)` is a fold jet.
* `Manifold.jet_two_mem_boardmanStratum_one_zero_real`: the case of a function of one variable
  with `f'(a) = 0` and `f''(a) ≠ 0`.
* `Manifold.notMem_boardmanStratum_one_one_of_mem_one_zero`: a fold jet is not in `S₁,₁`.
* `Manifold.jet_two_notMem_boardmanStratum_one_zero_of_surjective`: at a point where `df_a` is
  onto, `j²f(a)` is not a fold jet.
* `Manifold.jet_two_fst_snd_sq_mem_boardmanStratum`,
  `Manifold.jet_two_snd_sq_fst_sub_mem_boardmanStratum`: the maps `(x, y) ↦ (x, y²)` and
  `(x, y) ↦ (y², x - 1)` of the plane have fold jets at `(0, 0)` and at `(1, 0)`, with the same
  kernel line and different image lines.
* `Manifold.jet_two_fst_sub_snd_sq_mem_boardmanStratum`: the map `(x, y) ↦ (x - 1, y²)` has a
  fold jet at `(1, 0)`, with the image line of `(x, y) ↦ (x, y²)` at the origin.
* `Manifold.jet_two_fst_snd_sq_mem_boardmanStratum_of_snd`: the map `(x, y) ↦ (x, y²)` has a fold
  jet at every point `(t, 0)` of its fold curve.
* `Manifold.jet_zero_real_eq`: a `0`-jet of a function of one variable is its value.
* `Manifold.differential_jet_one_real`, `Manifold.jet_one_real_eq`: a `1`-jet of a function of
  one variable is its value and its derivative.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The differential of the `2`-jet of a map between normed spaces is its Fréchet derivative. -/
theorem differential_jet_two (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E'), E'⟯) (a : E) :
    JetSpace.differential one_le_two (jet 𝓘(ℝ, E) 𝓘(ℝ, E') 2 f a) = fderiv ℝ f a :=
  mfderiv_eq_fderiv

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The second derivative of the `2`-jet of a map between normed spaces is its second Fréchet
derivative. -/
theorem iteratedDerivative_jet_two (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E'), E'⟯) (a : E) :
    JetSpace.iteratedDerivative 2 le_rfl (jet 𝓘(ℝ, E) 𝓘(ℝ, E') 2 f a) =
      iteratedFDeriv ℝ 2 f a := by
  simp [JetSpace.iteratedDerivative, jet, iteratedFDerivWithin_univ, chartAt_self_eq]

/-- A smooth map `f : E → E'` between normed spaces of the same dimension whose differential at
`a` has kernel the line `ℝ v`, with `D²f_a(v, v)` outside the image of `df_a`, has its `2`-jet at
`a` in the fold stratum `S₁,₀`. -/
theorem jet_two_mem_boardmanStratum_one_zero_of_fold
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E') (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E'), E'⟯)
    (a v : E) (hv : v ≠ 0)
    (hker : LinearMap.ker (fderiv ℝ f a : E →ₗ[ℝ] E') = Submodule.span ℝ {v})
    (hfold : iteratedFDeriv ℝ 2 f a ![v, v] ∉ LinearMap.range (fderiv ℝ f a : E →ₗ[ℝ] E')) :
    jet 𝓘(ℝ, E) 𝓘(ℝ, E') 2 f a ∈ JetSpace.boardmanStratum 1 0 := by
  set σ := jet 𝓘(ℝ, E) 𝓘(ℝ, E') 2 f a with hσ
  have hd : JetSpace.differential one_le_two σ = fderiv ℝ f a := differential_jet_two f a
  have hK : JetSpace.kernel one_le_two σ = Submodule.span ℝ {v} := by
    rw [JetSpace.kernel, hd, hker]
  have hKr : Module.finrank ℝ (JetSpace.kernel one_le_two σ) = 1 := by
    rw [hK, finrank_span_singleton hv]
  have hn : Module.finrank ℝ
      (LinearMap.range (JetSpace.differential one_le_two σ : E →ₗ[ℝ] E')) +
      Module.finrank ℝ (JetSpace.kernel one_le_two σ) = Module.finrank ℝ E :=
    LinearMap.finrank_range_add_finrank_ker _
  have hq : Module.finrank ℝ (JetSpace.Cokernel one_le_two σ) + Module.finrank ℝ
      (LinearMap.range (JetSpace.differential one_le_two σ : E →ₗ[ℝ] E')) =
      Module.finrank ℝ E' :=
    Submodule.finrank_quotient_add_finrank _
  have hL : Module.finrank ℝ (JetSpace.Cokernel one_le_two σ) = 1 := by omega
  have hH := Module.finrank_linearMap ℝ ℝ (JetSpace.kernel one_le_two σ)
    (JetSpace.Cokernel one_le_two σ)
  rw [hKr, hL] at hH
  refine ⟨?_, ?_⟩
  · show Module.finrank ℝ (LinearMap.range (JetSpace.differential one_le_two σ : E →ₗ[ℝ] E')) + 1 =
      min (Module.finrank ℝ E) (Module.finrank ℝ E')
    rw [← hdim, min_self]
    omega
  · simp only [LinearMap.corankLocus, Set.mem_ofPred_eq]
    rw [hKr, hH]
    have hle := Submodule.finrank_le (LinearMap.range (JetSpace.intrinsicSecondDerivative le_rfl σ))
    have hne : LinearMap.range (JetSpace.intrinsicSecondDerivative le_rfl σ) ≠ ⊥ := by
      intro h
      have hk : v ∈ JetSpace.kernel one_le_two σ := by
        rw [hK]; exact Submodule.mem_span_singleton_self v
      have h0 := LinearMap.congr_fun
        (LinearMap.congr_fun (LinearMap.range_eq_bot.1 h) ⟨v, hk⟩) ⟨v, hk⟩
      rw [LinearMap.zero_apply, LinearMap.zero_apply] at h0
      have h3 := (Submodule.Quotient.mk_eq_zero _).1 h0
      rw [hd, iteratedDerivative_jet_two] at h3
      exact hfold h3
    have := Submodule.one_le_finrank_iff.2 hne
    omega

/-- A smooth `f : ℝ → ℝ` with `f'(a) = 0` and `f''(a) ≠ 0` has its `2`-jet at `a` in the fold
stratum `S₁,₀`. -/
theorem jet_two_mem_boardmanStratum_one_zero_real (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (a : ℝ)
    (h1 : fderiv ℝ f a = 0) (h2 : iteratedFDeriv ℝ 2 f a ![1, 1] ≠ 0) :
    jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 f a ∈ JetSpace.boardmanStratum 1 0 := by
  refine jet_two_mem_boardmanStratum_one_zero_of_fold rfl f a 1 one_ne_zero ?_ ?_
  · rw [h1, ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero]
    exact Ideal.span_singleton_one.symm
  · rw [h1, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, Submodule.mem_bot]
    exact h2

/-- A fold jet (in `S₁,₀`) is not in the stratum `S₁,₁`: the two ask for different coranks of the
intrinsic second derivative. -/
theorem notMem_boardmanStratum_one_one_of_mem_one_zero {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {σ : JetSpace I I' M N 2} (h : σ ∈ JetSpace.boardmanStratum 1 0) :
    σ ∉ JetSpace.boardmanStratum 1 1 := by
  rintro ⟨-, h1⟩
  have h0 := h.2
  simp only [LinearMap.corankLocus, Set.mem_ofPred_eq] at h0 h1
  omega

/-- At a point where the differential of `f : E → E'` is onto, the `2`-jet of `f` is not in the
fold stratum `S₁,₀`: the point is regular. -/
theorem jet_two_notMem_boardmanStratum_one_zero_of_surjective
    (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E'), E'⟯) (a : E)
    (hle : Module.finrank ℝ E' ≤ Module.finrank ℝ E)
    (h1 : Function.Surjective (fderiv ℝ f a)) :
    jet 𝓘(ℝ, E) 𝓘(ℝ, E') 2 f a ∉ JetSpace.boardmanStratum 1 0 := by
  rintro ⟨h, -⟩
  have hr : LinearMap.range (JetSpace.differential one_le_two
      (jet 𝓘(ℝ, E) 𝓘(ℝ, E') 2 f a) : E →ₗ[ℝ] E') = ⊤ := by
    rw [differential_jet_two]
    exact LinearMap.range_eq_top.2 h1
  change Module.finrank ℝ (LinearMap.range (JetSpace.differential one_le_two
      (jet 𝓘(ℝ, E) 𝓘(ℝ, E') 2 f a) : E →ₗ[ℝ] E')) + 1 =
    min (Module.finrank ℝ E) (Module.finrank ℝ E') at h
  rw [hr, finrank_top, min_eq_right hle] at h
  omega


/-! ### Two folds of the plane -/

/-- The derivative of `(x, y) ↦ (x, y²)` at `p` is `(u, w) ↦ (u, 2 y w)`. -/
theorem fderiv_fst_snd_sq (p : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => (p.1, p.2 ^ 2)) p =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ) +
        p.2 • (0 : ℝ × ℝ →L[ℝ] ℝ).prod ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  rw [DifferentiableAt.fderiv_prodMk (by fun_prop) (by fun_prop), (hasFDerivAt_snd.pow 2).fderiv]
  ext <;> simp [fderiv_fst]
  ring

/-- The second derivative of `(x, y) ↦ (x, y²)` is `((u, w), (u', w')) ↦ (0, 2 w w')`. -/
theorem iteratedFDeriv_two_fst_snd_sq (a v w : ℝ × ℝ) :
    iteratedFDeriv ℝ 2 (fun p : ℝ × ℝ => (p.1, p.2 ^ 2)) a ![v, w] = (0, 2 * v.2 * w.2) := by
  rw [iteratedFDeriv_two_apply]
  have h : fderiv ℝ (fun p : ℝ × ℝ => (p.1, p.2 ^ 2)) = fun p : ℝ × ℝ =>
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ) +
        p.2 • (0 : ℝ × ℝ →L[ℝ] ℝ).prod ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    funext fderiv_fst_snd_sq
  rw [h, ((hasFDerivAt_snd (𝕜 := ℝ) (p := a)).smul_const
    ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))).const_add _ |>.fderiv]
  ext <;> simp
  ring

/-- The kernel of `(u, w) ↦ (u, 0)` is the line spanned by `(0, 1)`. -/
theorem ker_fst_prod_zero :
    LinearMap.ker ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ) :
      ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = Submodule.span ℝ {((0 : ℝ), (1 : ℝ))} := by
  ext ⟨x, y⟩
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', zero_apply, Prod.mk_eq_zero, and_true,
    Submodule.mem_span_singleton, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk.injEq]
  exact ⟨fun h => ⟨y, h.symm, rfl⟩, fun ⟨_, h, _⟩ => h.symm⟩

/-- The differential of the `2`-jet of `(x, y) ↦ (x, y²)` at the origin is `(u, w) ↦ (u, 0)`. -/
theorem differential_jet_two_fst_snd_sq :
    JetSpace.differential one_le_two (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2
      (⟨fun p : ℝ × ℝ => (p.1, p.2 ^ 2), (contDiff_fst.prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) 0) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ) := by
  refine (differential_jet_two _ _).trans ?_
  rw [ContMDiffMap.coeFn_mk, fderiv_fst_snd_sq]
  simp

/-- The `2`-jet of `(x, y) ↦ (x, y²)` at the origin is a fold jet. -/
theorem jet_two_fst_snd_sq_mem_boardmanStratum :
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (⟨fun p : ℝ × ℝ => (p.1, p.2 ^ 2),
      (contDiff_fst.prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) 0 ∈ JetSpace.boardmanStratum 1 0 := by
  refine jet_two_mem_boardmanStratum_one_zero_of_fold rfl _ 0 (0, 1) (by simp) ?_ ?_
  · rw [ContMDiffMap.coeFn_mk, fderiv_fst_snd_sq]
    simpa using ker_fst_prod_zero
  · rw [ContMDiffMap.coeFn_mk, fderiv_fst_snd_sq, iteratedFDeriv_two_fst_snd_sq]
    rintro ⟨u, hu⟩
    have := congrArg Prod.snd hu
    simp at this

/-- The differential of the `2`-jet of `(x, y) ↦ (x, y²)` at a point `(t, 0)` of its fold curve
is `(u, w) ↦ (u, 0)`. -/
theorem differential_jet_two_fst_snd_sq_of_snd (t : ℝ) :
    JetSpace.differential one_le_two (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2
      (⟨fun p : ℝ × ℝ => (p.1, p.2 ^ 2), (contDiff_fst.prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (t, 0)) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ) := by
  refine (differential_jet_two _ _).trans ?_
  rw [ContMDiffMap.coeFn_mk, fderiv_fst_snd_sq]
  simp

/-- The `2`-jet of `(x, y) ↦ (x, y²)` at every point `(t, 0)` of its fold curve is a fold jet. -/
theorem jet_two_fst_snd_sq_mem_boardmanStratum_of_snd (t : ℝ) :
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (⟨fun p : ℝ × ℝ => (p.1, p.2 ^ 2),
      (contDiff_fst.prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (t, 0) ∈ JetSpace.boardmanStratum 1 0 := by
  refine jet_two_mem_boardmanStratum_one_zero_of_fold rfl _ (t, 0) (0, 1) (by simp) ?_ ?_
  · rw [ContMDiffMap.coeFn_mk, fderiv_fst_snd_sq]
    simpa using ker_fst_prod_zero
  · rw [ContMDiffMap.coeFn_mk, fderiv_fst_snd_sq, iteratedFDeriv_two_fst_snd_sq]
    rintro ⟨u, hu⟩
    have := congrArg Prod.snd hu
    simp at this

/-- The derivative of `(x, y) ↦ (y², x - 1)` at `p` is `(u, w) ↦ (2 y w, u)`. -/
theorem fderiv_snd_sq_fst_sub (p : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => (p.2 ^ 2, p.1 - 1)) p =
      (0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        p.2 • ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ) := by
  have h2 : fderiv ℝ (fun p : ℝ × ℝ => p.1 - 1) p = ContinuousLinearMap.fst ℝ ℝ ℝ := by
    rw [fderiv_sub_const]
    exact fderiv_fst
  rw [DifferentiableAt.fderiv_prodMk (by fun_prop) (by fun_prop), (hasFDerivAt_snd.pow 2).fderiv,
    h2]
  ext <;> simp
  ring

/-- The second derivative of `(x, y) ↦ (y², x - 1)` is `((u, w), (u', w')) ↦ (2 w w', 0)`. -/
theorem iteratedFDeriv_two_snd_sq_fst_sub (a v w : ℝ × ℝ) :
    iteratedFDeriv ℝ 2 (fun p : ℝ × ℝ => (p.2 ^ 2, p.1 - 1)) a ![v, w] = (2 * v.2 * w.2, 0) := by
  rw [iteratedFDeriv_two_apply]
  have h : fderiv ℝ (fun p : ℝ × ℝ => (p.2 ^ 2, p.1 - 1)) = fun p : ℝ × ℝ =>
      (0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        p.2 • ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ) :=
    funext fderiv_snd_sq_fst_sub
  rw [h, ((hasFDerivAt_snd (𝕜 := ℝ) (p := a)).smul_const
    (((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ))).const_add _ |>.fderiv]
  ext <;> simp
  ring

/-- The kernel of `(u, w) ↦ (0, u)` is the line spanned by `(0, 1)`. -/
theorem ker_zero_prod_fst :
    LinearMap.ker ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ) :
      ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = Submodule.span ℝ {((0 : ℝ), (1 : ℝ))} := by
  ext ⟨x, y⟩
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', zero_apply, Prod.mk_eq_zero, true_and,
    Submodule.mem_span_singleton, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk.injEq]
  exact ⟨fun h => ⟨y, h.symm, rfl⟩, fun ⟨_, h, _⟩ => h.symm⟩

/-- The differential of the `2`-jet of `(x, y) ↦ (y², x - 1)` at `(1, 0)` is `(u, w) ↦ (0, u)`. -/
theorem differential_jet_two_snd_sq_fst_sub :
    JetSpace.differential one_le_two (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2
      (⟨fun p : ℝ × ℝ => (p.2 ^ 2, p.1 - 1),
        ((contDiff_snd.pow 2).prodMk (contDiff_fst.sub contDiff_const)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (1, 0)) =
      (0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
  refine (differential_jet_two _ _).trans ?_
  rw [ContMDiffMap.coeFn_mk, fderiv_snd_sq_fst_sub]
  simp

/-- The `2`-jet of `(x, y) ↦ (y², x - 1)` at `(1, 0)` is a fold jet. -/
theorem jet_two_snd_sq_fst_sub_mem_boardmanStratum :
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (⟨fun p : ℝ × ℝ => (p.2 ^ 2, p.1 - 1),
      ((contDiff_snd.pow 2).prodMk (contDiff_fst.sub contDiff_const)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (1, 0) ∈ JetSpace.boardmanStratum 1 0 := by
  refine jet_two_mem_boardmanStratum_one_zero_of_fold rfl _ (1, 0) (0, 1) (by simp) ?_ ?_
  · rw [ContMDiffMap.coeFn_mk, fderiv_snd_sq_fst_sub]
    simpa using ker_zero_prod_fst
  · rw [ContMDiffMap.coeFn_mk, fderiv_snd_sq_fst_sub, iteratedFDeriv_two_snd_sq_fst_sub]
    rintro ⟨u, hu⟩
    have := congrArg Prod.fst hu
    simp at this

/-- The derivative of `(x, y) ↦ (x - 1, y²)` is that of `(x, y) ↦ (x, y²)`. -/
theorem fderiv_fst_sub_snd_sq (p : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => (p.1 - 1, p.2 ^ 2)) p =
      fderiv ℝ (fun p : ℝ × ℝ => (p.1, p.2 ^ 2)) p := by
  have h : (fun p : ℝ × ℝ => (p.1 - 1, p.2 ^ 2)) =
      fun p : ℝ × ℝ => (p.1, p.2 ^ 2) - ((1 : ℝ), (0 : ℝ)) := by
    ext p <;> simp
  rw [h, fderiv_sub_const]

/-- The second derivative of `(x, y) ↦ (x - 1, y²)` is `((u, w), (u', w')) ↦ (0, 2 w w')`. -/
theorem iteratedFDeriv_two_fst_sub_snd_sq (a v w : ℝ × ℝ) :
    iteratedFDeriv ℝ 2 (fun p : ℝ × ℝ => (p.1 - 1, p.2 ^ 2)) a ![v, w] = (0, 2 * v.2 * w.2) := by
  rw [← iteratedFDeriv_two_fst_snd_sq a v w, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
    funext fderiv_fst_sub_snd_sq]

/-- The differential of the `2`-jet of `(x, y) ↦ (x - 1, y²)` at `(1, 0)` is `(u, w) ↦ (u, 0)`. -/
theorem differential_jet_two_fst_sub_snd_sq :
    JetSpace.differential one_le_two (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2
      (⟨fun p : ℝ × ℝ => (p.1 - 1, p.2 ^ 2),
        ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (1, 0)) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ) := by
  refine (differential_jet_two _ _).trans ?_
  rw [ContMDiffMap.coeFn_mk, fderiv_fst_sub_snd_sq, fderiv_fst_snd_sq]
  simp

/-- The `2`-jet of `(x, y) ↦ (x - 1, y²)` at `(1, 0)` is a fold jet. -/
theorem jet_two_fst_sub_snd_sq_mem_boardmanStratum :
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (⟨fun p : ℝ × ℝ => (p.1 - 1, p.2 ^ 2),
      ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.pow 2)).contMDiff⟩ :
        C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (1, 0) ∈ JetSpace.boardmanStratum 1 0 := by
  refine jet_two_mem_boardmanStratum_one_zero_of_fold rfl _ (1, 0) (0, 1) (by simp) ?_ ?_
  · rw [ContMDiffMap.coeFn_mk, fderiv_fst_sub_snd_sq, fderiv_fst_snd_sq]
    simpa using ker_fst_prod_zero
  · rw [ContMDiffMap.coeFn_mk, fderiv_fst_sub_snd_sq, fderiv_fst_snd_sq,
      iteratedFDeriv_two_fst_sub_snd_sq]
    rintro ⟨u, hu⟩
    have := congrArg Prod.snd hu
    simp at this

/-! ### `0`-jets of functions of one variable -/

/-- A `0`-jet of a map `ℝ → ℝ` is its value: two maps with the same value at `x` have the same
`0`-jet at `x`. -/
theorem jet_zero_real_eq (f g : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ) (h : f x = g x) :
    jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 0 f x = jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 0 g x := by
  refine Quotient.sound ⟨rfl, h, fun m hm => ?_⟩
  obtain rfl : m = 0 := Nat.le_zero.1 hm
  simp [iteratedFDerivWithin_zero_eq_comp, writtenInExtChartAt, h]

/-- The differential of the `1`-jet of a function of one variable is its Fréchet derivative. -/
theorem differential_jet_one_real (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ) :
    JetSpace.differential le_rfl (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x) = fderiv ℝ f x :=
  mfderiv_eq_fderiv

/-- Two functions of one variable with the same value and the same derivative at `x` have the
same `1`-jet at `x`. -/
theorem jet_one_real_eq (f g : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ) (h : f x = g x)
    (h' : fderiv ℝ f x = fderiv ℝ g x) :
    jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x = jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 g x := by
  refine Quotient.sound ⟨rfl, h, fun m hm => ?_⟩
  interval_cases m
  · simp [iteratedFDerivWithin_zero_eq_comp, writtenInExtChartAt, h]
  · ext
    have hd : deriv f x = deriv g x := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h'
    simpa [writtenInExtChartAt, iteratedFDerivWithin_univ, chartAt_self_eq] using hd

end Manifold
