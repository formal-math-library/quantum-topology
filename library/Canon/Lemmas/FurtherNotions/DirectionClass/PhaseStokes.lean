/-
Integrals of the product of the angular form of a map to the circle and a closed form.
-/
import Canon.Lemmas.Analysis.ContinuousExpLift
import Canon.Lemmas.Analysis.LineSection
import Canon.Lemmas.EulerStructure.DifferenceClass.SphereCocycle
import Canon.Lemmas.Geometry.Manifold.ChainStokesTop
import Canon.Lemmas.Manifold.DifferentialForm.FunctionForm
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.Manifold.PeriodExact

/-!
# Products of an angular form and a closed form over simplices

Let `θ` be a smooth map from a manifold to the unit circle, with angular form `dθ / 2π`, and let `β`
be a closed form.  On a simplex `θ` is `exp (2 π i g)`, and the product of the angular form and `β`
is the differential of `g β`.

## Main results

* `FurtherNotions.DirectionClass.exists_integral_wedgeOne_angularForm`: up to a coboundary, the integral
  of the product over a simplex is the number of turns of `θ` along the first edge times the
  integral of `β` over the opposite face.
-/

universe u

open MeasureTheory Set
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherNotions.DirectionClass

open Manifold AlgebraicTopology SpinorCocycle SingularSimplex

/-- A smooth map of affine space to the unit circle is `exp (2 π i g)` for a smooth real `g`. -/
theorem exists_contDiff_turn {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Y → ℂ}
    (hF : ContDiff ℝ ∞ F) (h1 : ∀ y, ‖F y‖ = 1) :
    ∃ g : Y → ℝ, ContDiff ℝ ∞ g ∧ ∀ y, F y = Complex.exp (2 * π * g y * Complex.I) := by
  have hne : ∀ y, F y ≠ 0 := fun y h => by simpa [h] using h1 y
  obtain ⟨L, hL, hLe, -⟩ := Complex.exists_contDiff_log_of_normedSpace hF hne (y₀ := 0)
    (Complex.exp_log (hne 0))
  refine ⟨fun y => (L y).im / (2 * π), (Complex.imCLM.contDiff.comp hL).div_const _, fun y => ?_⟩
  have hre : (L y).re = 0 := by
    have h := h1 y
    rwa [← hLe, Complex.norm_exp, Real.exp_eq_one_iff] at h
  have h2 : (2 * π * ((L y).im / (2 * π) : ℝ) * Complex.I : ℂ) = L y := by
    refine Eq.trans ?_ (Complex.ext (by simp [hre]) (by simp) : ((L y).im * Complex.I : ℂ) = L y)
    have := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  rw [h2, hLe]

/-- Two turns of one function on the affine simplex which agree at the origin agree on it. -/
theorem eqOn_affineSimplex_of_exp_eq {k : ℕ} {g g' : (Fin k → ℝ) → ℝ} (hg : Continuous g)
    (hg' : Continuous g') (h : ∀ x ∈ affineSimplex k,
      Complex.exp (2 * π * g x * Complex.I) = Complex.exp (2 * π * g' x * Complex.I))
    (h0 : g 0 = g' 0) : EqOn g g' (affineSimplex k) := by
  have hp : PreconnectedSpace (affineSimplex k) :=
    Subtype.preconnectedSpace (AffineSimplex.convex k).isPreconnected
  have h0m : (0 : Fin k → ℝ) ∈ affineSimplex k := ⟨fun _ => le_rfl, by simp⟩
  have hc : ∀ {a : (Fin k → ℝ) → ℝ}, Continuous a →
      Continuous fun x : affineSimplex k => (2 * π * a x * Complex.I : ℂ) := fun _ => by
    fun_prop
  have e := Complex.eq_of_forall_exp_eq_exp (hc hg) (hc hg') (fun x => h x x.2)
    (x₀ := ⟨0, h0m⟩) (by rw [h0])
  intro x hx
  have e1 := congrArg Complex.im (congrFun e ⟨x, hx⟩)
  simpa using e1

/-- The integral over the standard simplex in coordinates. -/
theorem integral_standard {k : ℕ}
    (ζ : (y : Fin k → ℝ) → TangentSpace 𝓘(ℝ, Fin k → ℝ) y [⋀^Fin k]→L[ℝ] ℝ) :
    (SmoothSimplex.standard k).integral 𝓘(ℝ, Fin k → ℝ) ζ =
      ∫ y in affineSimplex k, ζ y fun l => Pi.single l (1 : ℝ) := by
  refine Eq.trans ?_ (chainIntegral_standard ζ)
  exact ((chainIntegral_single ζ _ 1).trans (by rw [Int.cast_one, one_mul])).symm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- The pull-backs of a form by two maps of affine space with one simplex agree on the affine
simplex. -/
theorem pullback_apply_eq_of_map_standard_eq {k : ℕ} {f f' : (Fin k → ℝ) → M}
    (hf : ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞ f) (hf' : ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞ f')
    (h : (SmoothSimplex.standard k).map hf = (SmoothSimplex.standard k).map hf')
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) {x : Fin k → ℝ} (hx : x ∈ affineSimplex k) :
    pullback 𝓘(ℝ, Fin k → ℝ) I f β x (fun l => Pi.single l (1 : ℝ)) =
      pullback 𝓘(ℝ, Fin k → ℝ) I f' β x (fun l => Pi.single l (1 : ℝ)) := by
  have ha : ∀ {f : (Fin k → ℝ) → M} (hf : ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞ f),
      ∀ y ∈ affineSimplex k, ((SmoothSimplex.standard k).map hf).affine I y = f y := fun hf y hy =>
    (SmoothSimplex.affine_map hf _ y).trans (congrArg _ (SmoothSimplex.affine_standard hy))
  rw [← ((SmoothSimplex.standard k).map hf).integrand_eq β isOpen_univ (subset_univ _)
      hf.contMDiffOn (ha hf) hx,
    ← ((SmoothSimplex.standard k).map hf').integrand_eq β isOpen_univ (subset_univ _)
      hf'.contMDiffOn (ha hf') hx]
  rw [h]

/-- **The integral of a form times the turns of a map to the circle.**  On a simplex the map `θ` to
the circle is `exp (2 π i g)`.  For the `g` which is the argument of `θ` at the first vertex the
integral of `g β` only depends on the simplex. -/
theorem exists_turnIntegral [IsManifold I ∞ M] (θ : M → ℂ) {k : ℕ}
    {β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hβ : IsSmoothForm I β) :
    ∃ h : SmoothSimplex I M k → ℝ, ∀ {f : (Fin k → ℝ) → M}
      (hf : ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞ f) {g : (Fin k → ℝ) → ℝ}, ContDiff ℝ ∞ g →
      (∀ x, θ (f x) = Complex.exp (2 * π * g x * Complex.I)) →
      ∀ n : ℤ, g 0 = Complex.arg (θ (f 0)) / (2 * π) + n →
        (SmoothSimplex.standard k).integral 𝓘(ℝ, Fin k → ℝ)
            (fun x => g x • pullback 𝓘(ℝ, Fin k → ℝ) I f β x) =
          h ((SmoothSimplex.standard k).map hf) +
            n * ((SmoothSimplex.standard k).map hf).integral I β := by
  have key : ∀ σ : SmoothSimplex I M k, ∃ r : ℝ, ∀ (f : (Fin k → ℝ) → M)
      (hf : ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞ f) (g : (Fin k → ℝ) → ℝ), ContDiff ℝ ∞ g →
      (∀ x, θ (f x) = Complex.exp (2 * π * g x * Complex.I)) →
      g 0 = Complex.arg (θ (f 0)) / (2 * π) → σ = (SmoothSimplex.standard k).map hf →
        (SmoothSimplex.standard k).integral 𝓘(ℝ, Fin k → ℝ)
          (fun x => g x • pullback 𝓘(ℝ, Fin k → ℝ) I f β x) = r := by
    intro σ
    by_cases hex : ∃ (f : (Fin k → ℝ) → M) (hf : ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞ f)
      (g : (Fin k → ℝ) → ℝ), ContDiff ℝ ∞ g ∧
      (∀ x, θ (f x) = Complex.exp (2 * π * g x * Complex.I)) ∧
      g 0 = Complex.arg (θ (f 0)) / (2 * π) ∧ σ = (SmoothSimplex.standard k).map hf
    · obtain ⟨f, hf, g, hg, hgθ, hg0, hσ⟩ := hex
      refine ⟨(SmoothSimplex.standard k).integral 𝓘(ℝ, Fin k → ℝ)
        (fun x => g x • pullback 𝓘(ℝ, Fin k → ℝ) I f β x), fun f' hf' g' hg' hgθ' hg0' hσ' => ?_⟩
      have hm := hσ'.symm.trans hσ
      have hff : ∀ x ∈ affineSimplex k, f' x = f x := fun x hx => by
        have h := congrArg (fun τ : SmoothSimplex I M k => τ.affine I x) hm
        simp only [SmoothSimplex.affine_map, SmoothSimplex.affine_standard hx] at h
        exact h
      have hgg := eqOn_affineSimplex_of_exp_eq hg'.continuous hg.continuous
        (fun x hx => by rw [← hgθ', ← hgθ, hff x hx]) (by
          rw [hg0, hg0', hff 0 ⟨fun _ => le_rfl, by simp⟩])
      rw [integral_standard, integral_standard]
      refine setIntegral_congr_fun (AffineSimplex.isClosed k).measurableSet fun x hx => ?_
      exact congrArg₂ (· * ·) (hgg hx) (pullback_apply_eq_of_map_standard_eq hf' hf hm β hx)
    · exact ⟨0, fun f hf g hg hgθ hg0 hσ => absurd ⟨f, hf, g, hg, hgθ, hg0, hσ⟩ hex⟩
  choose h hh using key
  refine ⟨h, fun {f} hf {g} hg hgθ n hn => ?_⟩
  have hs := hβ.pullback hf
  have hg' : ContDiff ℝ ∞ fun x => g x - n := hg.sub contDiff_const
  have h1 := hh _ f hf (fun x => g x - n) hg' (fun x => by
    rw [hgθ x]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
    push_cast
    ring) (by rw [hn]; ring) rfl
  have h2 : (SmoothSimplex.standard k).integral 𝓘(ℝ, Fin k → ℝ)
      ((n : ℝ) • pullback 𝓘(ℝ, Fin k → ℝ) I f β) =
        n * ((SmoothSimplex.standard k).map hf).integral I β := by
    rw [SmoothSimplex.integral_map]
    exact MeasureTheory.integral_const_mul _ _
  rw [← h1, ← h2, ← SmoothSimplex.integral_add _ (hs.fun_smul hg'.contMDiff) ?_]
  · congr 1
    funext x
    refine Eq.trans ?_ (add_smul (g x - n) (n : ℝ) (pullback 𝓘(ℝ, Fin k → ℝ) I f β x))
    rw [sub_add_cancel]
  · exact hs.fun_smul contMDiff_const

/-- The pull-back of the angular form of `exp (2 π i g)` is the differential of `g`. -/
theorem pullback_angularForm {k : ℕ} {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ)
    {f : (Fin k → ℝ) → M} (hf : ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞ f) {g : (Fin k → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (h : ∀ x, θ (f x) = Complex.exp (2 * π * g x * Complex.I)) :
    pullback 𝓘(ℝ, Fin k → ℝ) I f (angularForm I θ) = differential 𝓘(ℝ, Fin k → ℝ) g := by
  funext x
  ext v
  have hgx : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, ℝ) g x :=
    hg.contMDiff.mdifferentiable (by simp) x
  have h1 := angularForm_exp_apply 𝓘(ℝ, Fin k → ℝ) hgx v
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  rw [hv, differential_apply hgx, ← hv]
  refine Eq.trans ?_ h1
  rw [show (fun y => Complex.exp (2 * π * g y * Complex.I)) = θ ∘ f from funext fun y => (h y).symm]
  exact congrArg (fun a : ℂ => (2 * π)⁻¹ * ((starRingEnd ℂ) (θ (f x)) * a).im)
    (DFunLike.congr_fun (mfderiv_comp x (hθ.mdifferentiable (by simp) (f x))
      (hf.mdifferentiable (by simp) x)) (v 0)).symm

/-- The value of the integral turns of a map to the circle on an edge of a simplex along which the
map is `exp (2 π i g)`. -/
theorem cast_factorCochain_comap {k : ℕ} {θ : M → ℂ} {f : (Fin (k + 1) → ℝ) → M}
    (hf : ContMDiff 𝓘(ℝ, Fin (k + 1) → ℝ) I ∞ f) {g : (Fin (k + 1) → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (h : ∀ x, θ (f x) = Complex.exp (2 * π * g x * Complex.I)) {e : Fin 2 → Fin (k + 2)}
    (h0 : e 0 = 0) (h1 : e 1 = 1) :
    (factorCochain θ (((SmoothSimplex.standard (k + 1)).map hf).comap e).toSingular : ℝ) =
      (g (Pi.single 0 1) - Complex.arg (θ (f (Pi.single 0 1))) / (2 * π)) -
        (g 0 - Complex.arg (θ (f 0)) / (2 * π)) := by
  have : SimplyConnectedSpace (stdSimplex ℝ (Fin 2)) := simplyConnectedSpace_stdSimplex 1
  set s := (((SmoothSimplex.standard (k + 1)).map hf).comap e).toSingular
  let q : stdSimplex ℝ (Fin 2) → Fin (k + 1) → ℝ := fun t => Fin.tail (stdSimplex.map e t).1
  have hq : Continuous q := by
    refine continuous_pi fun j => ?_
    exact (continuous_apply j.succ).comp (continuous_subtype_val.comp (stdSimplex.continuous_map e))
  have hs : ∀ t, toMap s t = f (q t) := fun t => SmoothSimplex.toSingular_apply _ t
  have hs' : θ ∘ toMap s = fun t => Complex.exp (2 * π * g (q t) * Complex.I) :=
    funext fun t => by rw [Function.comp_apply, hs, h]
  have hl : Continuous fun t => (2 * π * g (q t) * Complex.I : ℂ) := by
    have := hg.continuous.comp hq
    fun_prop
  have hv0 : q (stdSimplex.vertex 0) = 0 := by
    show Fin.tail (stdSimplex.map e (stdSimplex.vertex 0)).1 = 0
    rw [stdSimplex.map_vertex, h0]
    funext j
    simp [Fin.tail]
  have hv1 : q (stdSimplex.vertex 1) = Pi.single 0 1 := by
    show Fin.tail (stdSimplex.map e (stdSimplex.vertex 1)).1 = _
    rw [stdSimplex.map_vertex, h1]
    funext j
    induction j using Fin.cases <;> simp [Fin.tail, Fin.ext_iff]
  rw [cast_factorCochain (hs' ▸ Complex.continuous_exp.comp hl)
    (fun t => by rw [hs, h]; exact Complex.exp_ne_zero _),
    logTurn_eq hl (fun t => (congrFun hs' t).symm), hs, hs, hv0, hv1]
  have := Real.pi_ne_zero
  simp
  field_simp
  ring

/-- **Stokes' formula for the product of an angular form and a closed form.** -/
theorem exists_integral_wedgeOne_angularForm [IsManifold I ∞ M] {θ : M → ℂ}
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ x, ‖θ x‖ = 1) {k : ℕ}
    {β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hβ : IsSmoothForm I β)
    (hd : extDeriv I β = 0) :
    ∃ h : SmoothSimplex I M k → ℝ, ∀ τ : SmoothSimplex I M (k + 1),
      τ.integral I (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ) β) =
        factorCochain θ (τ.comap (frontFace 1 (k + 1)).toOrderHom).toSingular *
            (τ.comap (Fin.succAbove 0)).integral I β +
          ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * h (τ.comap i.succAbove) := by
  obtain ⟨h, hh⟩ := exists_turnIntegral θ hβ
  refine ⟨h, fun τ => ?_⟩
  obtain ⟨f, hf, rfl⟩ := τ.exists_eq_map_standard
  obtain ⟨g, hg, hgθ⟩ := exists_contDiff_turn (contMDiff_iff_contDiff.1 (hθ.comp hf))
    fun x => h1 (f x)
  -- the integers
  have hint : ∀ x, ∃ n : ℤ, g x = Complex.arg (θ (f x)) / (2 * π) + n := fun x => by
    have hx := Complex.norm_mul_exp_arg_mul_I (θ (f x))
    rw [h1, Complex.ofReal_one, one_mul] at hx
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((hgθ x).symm.trans hx.symm)
    refine ⟨n, ?_⟩
    have h2 := congrArg Complex.im hn
    simp at h2
    have := Real.pi_ne_zero
    field_simp
    linarith
  obtain ⟨n₀, hn₀⟩ := hint 0
  obtain ⟨n₁, hn₁⟩ := hint (Pi.single 0 1)
  -- the faces
  have hface : ∀ i : Fin (k + 2),
      ((SmoothSimplex.standard (k + 1)).comap i.succAbove).integral 𝓘(ℝ, Fin (k + 1) → ℝ)
        (fun x => g x • pullback 𝓘(ℝ, Fin (k + 1) → ℝ) I f β x) =
      h (((SmoothSimplex.standard (k + 1)).map hf).comap i.succAbove) +
        (if i = 0 then n₁ else n₀ : ℤ) *
          (((SmoothSimplex.standard (k + 1)).map hf).comap i.succAbove).integral I β := fun i => by
    obtain ⟨p, hp, hip⟩ :=
      ((SmoothSimplex.standard (k + 1)).comap i.succAbove).exists_eq_map_standard
    have h0m : (0 : Fin k → ℝ) ∈ affineSimplex k := ⟨fun _ => le_rfl, by simp⟩
    have hp0 : p 0 = if i = 0 then Pi.single 0 1 else 0 := by
      have e1 := SmoothSimplex.affine_comap_standard i h0m
      rw [hip, SmoothSimplex.affine_map, SmoothSimplex.affine_standard h0m] at e1
      rw [e1]
      induction i using Fin.cases with
      | zero =>
        funext m
        induction m using Fin.cases <;> simp [Fin.succ_ne_zero]
      | succ j =>
        rw [if_neg (Fin.succ_ne_zero j), Fin.cases_succ]
        funext m
        induction m using Fin.succAboveCases j <;> simp
    rw [SmoothSimplex.map_comap, hip, SmoothSimplex.integral_map]
    have e2 := hh (hf.comp hp) (g := g ∘ p) (hg.comp (contMDiff_iff_contDiff.1 hp))
      (fun x => hgθ (p x)) (if i = 0 then n₁ else n₀) (by
        simp only [Function.comp_apply, hp0]
        split_ifs
        · exact hn₁
        · exact hn₀)
    refine Eq.trans
      (congrArg (fun ζ => (SmoothSimplex.standard k).integral 𝓘(ℝ, Fin k → ℝ) ζ) ?_) e2
    funext x
    ext v
    exact congrArg (fun a : (Fin k → ℝ) [⋀^Fin k]→L[ℝ] ℝ => g (p x) * a v)
      (pullback_pullback_apply (hp.mdifferentiable (by simp) x)
        (hf.mdifferentiable (by simp) (p x)) β)
  -- the boundary of the simplex
  have hsmooth : IsSmoothForm 𝓘(ℝ, Fin (k + 1) → ℝ)
      (fun x => g x • pullback 𝓘(ℝ, Fin (k + 1) → ℝ) I f β x) :=
    (hβ.pullback hf).fun_smul hg.contMDiff
  have hstokes := chainIntegral_extDeriv hsmooth
    (Finsupp.single (SmoothSimplex.standard (k + 1)) 1)
  have hzero : pullback 𝓘(ℝ, Fin (k + 1) → ℝ) I f
      (0 : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) = 0 := rfl
  rw [extDeriv_fun_smul hg.contMDiff (hβ.pullback hf), extDeriv_pullback hβ hf, hd, hzero,
    ← pullback_angularForm hθ hf hg hgθ, ← pullback_wedgeOne, chainBoundary_single, map_sum]
    at hstokes
  have hβ0 := chainIntegral_chainBoundary_eq_zero_of_closed hβ hd
    (Finsupp.single ((SmoothSimplex.standard (k + 1)).map hf) 1)
  rw [chainBoundary_single, map_sum] at hβ0
  simp only [map_zsmul, chainIntegral_single, Int.cast_one, one_mul, hface] at hstokes hβ0
  rw [SmoothSimplex.integral_map, cast_factorCochain_comap hf hg hgθ (by rfl) (by rfl), hn₀, hn₁]
  have hadd : (fun x => g x • (0 : (x : Fin (k + 1) → ℝ) →
      TangentSpace 𝓘(ℝ, Fin (k + 1) → ℝ) x [⋀^Fin (k + 1)]→L[ℝ] ℝ) x) = 0 :=
    funext fun x => smul_zero (g x)
  rw [hadd, add_zero] at hstokes
  rw [hstokes]
  set A : Fin (k + 2) → ℝ := fun i =>
    (((SmoothSimplex.standard (k + 1)).map hf).comap i.succAbove).integral I β
  have hsplit : ∀ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) *
      (h (((SmoothSimplex.standard (k + 1)).map hf).comap i.succAbove) +
        ((if i = 0 then n₁ else n₀ : ℤ) : ℝ) * A i) =
      (-1 : ℝ) ^ (i : ℕ) * h (((SmoothSimplex.standard (k + 1)).map hf).comap i.succAbove) +
        (n₀ * ((-1 : ℝ) ^ (i : ℕ) * A i) + if i = 0 then (n₁ - n₀ : ℝ) * A 0 else 0) := fun i => by
    split_ifs with hi
    · subst hi
      simp
      ring
    · ring
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at hβ0 ⊢
  refine (Finset.sum_congr rfl fun i _ => hsplit i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hβ0,
    Finset.sum_ite_eq' Finset.univ (0 : Fin (k + 2)), if_pos (Finset.mem_univ _)]
  ring

end FurtherNotions.DirectionClass
