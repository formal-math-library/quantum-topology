/-
Analytic functions on a Lie algebra that are invariant under the inner automorphisms.
-/
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Invariant analytic functions

* `TraceExp.map_exp_eq_conj`: a linear map intertwining `A` with the commutator by `a` intertwines
  `exp A` with the conjugation by `exp a`.
* `TraceExp.eq_zero_of_eq_zero_on_subspace`: an analytic function invariant under `exp (ad y)`
  that vanishes on a subspace `H` vanishes, if `H + [g, h₀] = g` for some `h₀` in `H`.
* `TraceExp.eq_zero_of_eq_zero_on_real_span`: an analytic function that vanishes on a real
  subspace vanishes on its complex span.
-/

open scoped Matrix.Norms.Operator Topology

namespace TraceExp

/-- **Conjugation by the exponential.** -/
theorem map_exp_eq_conj {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {k : ℕ} (A : V →L[ℂ] V) (Φ : V →L[ℂ] Matrix (Fin k) (Fin k) ℂ)
    (a : Matrix (Fin k) (Fin k) ℂ) (h : ∀ z, Φ (A z) = a * Φ z - Φ z * a) (x : V) :
    Φ (NormedSpace.exp A x) = NormedSpace.exp a * Φ x * NormedSpace.exp (-a) := by
  set g : ℂ → Matrix (Fin k) (Fin k) ℂ := fun t =>
    NormedSpace.exp (t • -a) * Φ (NormedSpace.exp (t • A) x) * NormedSpace.exp (t • a) with hg
  have hd : ∀ t, HasDerivAt g 0 t := by
    intro t
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℂ) (-a) t
    have h2 : HasDerivAt (fun u => Φ (NormedSpace.exp (u • A) x))
        (Φ (A (NormedSpace.exp (t • A) x))) t :=
      (Φ.comp (ContinuousLinearMap.apply ℂ V x)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_exp_smul_const' (𝕂 := ℂ) A t)
    have h3 := hasDerivAt_exp_smul_const' (𝕂 := ℂ) a t
    refine ((h1.mul h2).mul h3).congr_deriv ?_
    rw [h]
    simp only [Pi.mul_apply]
    noncomm_ring
  have hc : g 1 = g 0 :=
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0
  simp only [hg, one_smul, zero_smul, NormedSpace.exp_zero, one_mul, mul_one,
    one_apply_eq_self] at hc
  have e1 : NormedSpace.exp a * NormedSpace.exp (-a) = (1 : Matrix (Fin k) (Fin k) ℂ) := by
    rw [← Matrix.exp_add_of_commute a (-a) (Commute.refl a).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  rw [← hc]
  simp only [mul_assoc, e1, mul_one]
  rw [← mul_assoc (NormedSpace.exp a) (NormedSpace.exp (-a)), e1, one_mul]

/-- The trace of the exponential is invariant under `exp A`, for `A` a commutator. -/
theorem trace_exp_map_exp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {k : ℕ} (A : V →L[ℂ] V) (Φ : V →L[ℂ] Matrix (Fin k) (Fin k) ℂ)
    (a : Matrix (Fin k) (Fin k) ℂ) (h : ∀ z, Φ (A z) = a * Φ z - Φ z * a) (x : V) :
    (NormedSpace.exp (Φ (NormedSpace.exp A x))).trace = (NormedSpace.exp (Φ x)).trace := by
  obtain ⟨U, hU⟩ := Matrix.isUnit_exp a
  have hU' : (↑U⁻¹ : Matrix (Fin k) (Fin k) ℂ) = NormedSpace.exp (-a) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hU, ← Matrix.exp_add_of_commute a (-a) (Commute.refl a).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  rw [map_exp_eq_conj A Φ a h x, ← hU, ← hU', Matrix.exp_units_conj, Matrix.trace_units_conj]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- **Restriction to a transversal subspace.**  An analytic function that is invariant under the
exponentials of `ad y` and vanishes on `H` vanishes, when `H` and `[V, h₀]` span, `h₀ ∈ H`. -/
theorem eq_zero_of_eq_zero_on_subspace (br : V →L[ℂ] V →L[ℂ] V) (f : V → ℂ)
    (hf : AnalyticOnNhd ℂ f Set.univ) (hinv : ∀ y x, f (NormedSpace.exp (br y) x) = f x)
    (H : Submodule ℂ V) {h₀ : V} (hh₀ : h₀ ∈ H)
    (hspan : ∀ v, ∃ y, ∃ h ∈ H, br y h₀ + h = v) (hH : ∀ h ∈ H, f h = 0) : f = 0 := by
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  let F : V × H → V := fun p => NormedSpace.exp (br p.1) (p.2 : V)
  let D : V × H →L[ℂ] V :=
    (br.flip h₀).comp (ContinuousLinearMap.fst ℂ V H) +
      H.subtypeL.comp (ContinuousLinearMap.snd ℂ V H)
  have hD : HasStrictFDerivAt F D (0, ⟨h₀, hh₀⟩) := by
    have h1 : HasStrictFDerivAt (fun p : V × H => br p.1)
        (br.comp (ContinuousLinearMap.fst ℂ V H)) (0, ⟨h₀, hh₀⟩) :=
      (br.comp (ContinuousLinearMap.fst ℂ V H)).hasStrictFDerivAt
    have he : HasStrictFDerivAt (fun B : V →L[ℂ] V => NormedSpace.exp B)
        (1 : (V →L[ℂ] V) →L[ℂ] (V →L[ℂ] V))
        ((fun p : V × H => br p.1) (0, ⟨h₀, hh₀⟩)) := by
      show HasStrictFDerivAt _ _ (br 0)
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero
    have h2 : HasStrictFDerivAt (fun p : V × H => (p.2 : V))
        (H.subtypeL.comp (ContinuousLinearMap.snd ℂ V H)) (0, ⟨h₀, hh₀⟩) :=
      (H.subtypeL.comp (ContinuousLinearMap.snd ℂ V H)).hasStrictFDerivAt
    refine ((HasStrictFDerivAt.comp (f := fun p : V × H => br p.1) (0, ⟨h₀, hh₀⟩) he h1).clm_apply
      h2).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    simp [D, add_comm]
  have hsurj : D.range = ⊤ := LinearMap.range_eq_top.2 fun v => by
    obtain ⟨y, h, hh, hv⟩ := hspan v
    exact ⟨(y, ⟨h, hh⟩), by simpa [D] using hv⟩
  have hmap := hD.map_nhds_eq_of_surj hsurj
  have hev : f =ᶠ[𝓝 (F (0, ⟨h₀, hh₀⟩))] 0 := by
    rw [← hmap, Filter.EventuallyEq, Filter.eventually_map]
    exact Filter.Eventually.of_forall fun p => (hinv p.1 _).trans (hH _ p.2.2)
  exact funext fun x => hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) hev (Set.mem_univ x)

omit [FiniteDimensional ℂ V] in
/-- **Restriction to a real form.**  An analytic function that vanishes on a real subspace
vanishes on the complex span. -/
theorem eq_zero_of_eq_zero_on_real_span (f : V → ℂ) (hf : AnalyticOnNhd ℂ f Set.univ) (K : Set V)
    (h0 : (0 : V) ∈ K) (hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K)
    (hsmul : ∀ (r : ℝ), ∀ x ∈ K, (r : ℂ) • x ∈ K) (hK : Submodule.span ℂ K = ⊤)
    (hf0 : ∀ x ∈ K, f x = 0) : f = 0 := by
  have hstep : ∀ w ∈ Submodule.span ℂ K, ∀ (z : ℂ) (u : V),
      (∀ x ∈ K, f (u + x) = 0) → ∀ x ∈ K, f (u + z • w + x) = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem v hv =>
      intro z u hu x hx
      let g : ℂ → ℂ := fun z => f (u + z • v + x)
      have hg : AnalyticOnNhd ℂ g Set.univ := fun z _ => (hf _ (Set.mem_univ _)).comp
        ((analyticAt_const.add (analyticAt_id.smul analyticAt_const)).add analyticAt_const)
      have hfr : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
        have ht : Filter.Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
              nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with r hr using Complex.ofReal_ne_zero.2 hr
        refine ht.frequently (Filter.Eventually.frequently ?_)
        refine Filter.Eventually.of_forall fun r => ?_
        show f (u + (r : ℂ) • v + x) = 0
        rw [add_assoc]
        exact hu _ (hadd _ (hsmul r v hv) x hx)
      exact hg.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ _)
        hfr (Set.mem_univ z)
    | zero =>
      intro z u hu x hx
      rw [smul_zero, add_zero]
      exact hu x hx
    | add v v' _ _ ih ih' =>
      intro z u hu x hx
      rw [smul_add, ← add_assoc]
      exact ih' z _ (ih z u hu) x hx
    | smul c v _ ih =>
      intro z u hu x hx
      rw [smul_smul]
      exact ih _ u hu x hx
  funext w
  have h := hstep w (hK ▸ Submodule.mem_top) 1 0 (fun x hx => by rw [zero_add]; exact hf0 x hx) 0 h0
  simpa using h

end TraceExp
