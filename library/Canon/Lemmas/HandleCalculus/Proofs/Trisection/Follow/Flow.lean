/-
The isotopy of a field with unit time component on the product of the time with a compact manifold,
and levels to which such a field is tangent.
-/
import Canon.Lemmas.Analysis.DefiningQuotient
import Canon.Lemmas.Knot.IsotopyFlow
import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The isotopy of a field with unit time component

Such a field on the product of the time with a compact manifold has curves over the time interval,
and these form an isotopy.  A curve of a field stays on a regular level to which the field is
tangent near it, since along it the function solves a linear equation.

## Main results

* `HandleCalculus.Trisect.exists_isotopy_of_section`: the isotopy;
* `HandleCalculus.Trisect.eventually_eq_zero_of_tangent`: curves stay on tangent levels.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace HandleCalculus.Trisect

/-- A curve of a field which meets a regular level stays on it for a short time if the field is
tangent to the level near the meeting point. -/
theorem eventually_eq_zero_of_tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    {V : (q : N) → TangentSpace I q} (hV : CMDiff ∞ (fun q ↦ (⟨q, V q⟩ : TangentBundle I N)))
    {f : N → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {γ : ℝ → N} {s : Set ℝ} (hs : IsOpen s)
    (hγ : IsMIntegralCurveOn γ V s) {t₀ : ℝ} (ht₀ : t₀ ∈ s) (h0 : f (γ t₀) = 0)
    (hd : mfderiv I 𝓘(ℝ, ℝ) f (γ t₀) ≠ 0)
    (htan : ∀ᶠ y in 𝓝 (γ t₀), f y = 0 → mfderiv I 𝓘(ℝ, ℝ) f y (V y) = (0 : ℝ)) :
    ∀ᶠ t in 𝓝 t₀, f (γ t) = 0 := by
  set q := γ t₀
  set φ := extChartAt I q
  have hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => (mfderiv I 𝓘(ℝ, ℝ) f y (V y) : ℝ) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp
      ((hf.contMDiff_tangentMap (m := ∞) (by simp)).comp hV)
  set F : N → ℝ := fun y => mfderiv I 𝓘(ℝ, ℝ) f y (V y)
  have htar : IsOpen φ.target := isOpen_extChartAt_target q
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm q
  obtain ⟨T, hT, hTo, hqT⟩ := eventually_nhds_iff.1 htan
  set U : Set E := φ.target ∩ φ.symm ⁻¹' T
  have hU : IsOpen U := hsymm.continuousOn.isOpen_inter_preimage htar hTo
  have hpU : φ q ∈ U := ⟨φ.map_source (mem_extChartAt_source q),
    by rw [mem_preimage, φ.left_inv (mem_extChartAt_source q)]; exact hqT⟩
  have hfd : fderiv ℝ (f ∘ φ.symm) (φ q) ≠ 0 := fun e => hd (by
    rw [((hf q).mdifferentiableAt (by simp)).mfderiv, I.range_eq_univ, fderivWithin_univ]
    exact e)
  obtain ⟨k, hk, hke⟩ := DefiningQuotient.exists_contDiffAt_mul hU hpU
    ((hf.comp_contMDiffOn (hsymm.mono inter_subset_left)).contDiffOn)
    ((hF.comp_contMDiffOn (hsymm.mono inter_subset_left)).contDiffOn)
    (by simp [φ.left_inv (mem_extChartAt_source q), q, h0]) hfd (fun z hz => hT _ hz.2)
  have hγc : ContinuousAt γ t₀ := (hγ.continuousOn).continuousAt (hs.mem_nhds ht₀)
  have hφγ : ContinuousAt (φ ∘ γ) t₀ := (continuousAt_extChartAt q).comp hγc
  have hkc : ContinuousAt (fun t => k (φ (γ t))) t₀ := ContinuousAt.comp (g := k)
    hk.continuousAt hφγ
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1
    ((((hγc.eventually (extChartAt_source_mem_nhds (I := I) q)).and (hφγ.eventually hke)).and
      (hkc.norm.eventually_lt_const (lt_add_one ‖k (φ (γ t₀))‖))).and (hs.eventually_mem ht₀))
  have hder : ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (fun u => f (γ u)) (k (φ (γ t)) * f (γ t)) t := fun t ht => by
    obtain ⟨⟨⟨hsrc, he⟩, -⟩, hts⟩ := hεs ht
    simp only [Function.comp_apply, show φ.symm (φ (γ t)) = γ t from φ.left_inv hsrc] at he
    let A : ℝ →L[ℝ] ℝ := (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) f (γ t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (show E from V (γ t)))
    have h : HasFDerivAt (f ∘ γ) A t := hasMFDerivAt_iff_hasFDerivAt.1
      (((hf (γ t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
        ((hγ t hts).hasMFDerivAt (hs.mem_nhds hts)))
    refine h.hasDerivAt.congr_deriv ?_
    rw [← he]
    exact congrArg (mfderiv I 𝓘(ℝ, ℝ) f (γ t)) (one_smul ℝ (V (γ t)))
  set K : NNReal := ⟨‖k (φ (γ t₀))‖ + 1, by positivity⟩
  rw [Real.ball_eq_Ioo] at hder
  have hLip : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), LipschitzOnWith K (fun y => k (φ (γ t)) * y) univ :=
    fun t ht => by
      refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      have := (hεs (show dist t t₀ < ε by
        rwa [← Real.ball_eq_Ioo, Metric.mem_ball] at ht)).1.2.le
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have key := ODE_solution_unique_of_mem_Ioo (v := fun t y => k (φ (γ t)) * y)
    (s := fun _ => univ) (K := K) (f := fun t => f (γ t)) (g := fun _ => 0) hLip
    ⟨by linarith, by linarith⟩ (fun t ht => ⟨hder t ht, trivial⟩)
    (fun t _ => ⟨by simpa using hasDerivAt_const t (0 : ℝ), trivial⟩) h0
  exact eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) key

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M]

/-- A smooth field with time component one on the product of the time with a compact manifold
gives an isotopy along its curves, run in a smooth reparametrisation of the unit interval. -/
theorem exists_isotopy_of_section {S : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) q}
    (hS : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ).prod 𝓘(ℝ, E)).tangent ∞
      (fun q ↦ (⟨q, S q⟩ : TangentBundle (𝓘(ℝ).prod 𝓘(ℝ, E)) (ℝ × M))))
    (hS1 : ∀ q, (S q).1 = (1 : ℝ)) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
      (∀ x, Φ 0 x = x) ∧ ∀ x, ∃ γ : ℝ → M, γ 0 = x ∧
        IsMIntegralCurveOn (fun u => (u, γ u)) S (Ioo (-1) 2) ∧
        ∀ t, Φ t x = γ (Real.smoothTransition t) := by
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := IsotopyFlow.exists_contDiff_cutoff
  let V : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) q := fun q => χ q.1 • S q
  have hV : CMDiff ∞ (fun q ↦ (⟨q, V q⟩ : TangentBundle (𝓘(ℝ).prod 𝓘(ℝ, E)) (ℝ × M))) :=
    (hχ.contMDiff.comp contMDiff_fst).smul_section hS
  have hK : IsCompact (Icc (-2 : ℝ) 3 ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  have hV0 : ∀ q ∉ Icc (-2 : ℝ) 3 ×ˢ (univ : Set M), V q = 0 := fun q hq => by
    simp [V, hχ0 q.1 fun h => hq ⟨h, trivial⟩]
  have hV1 : ∀ q, (V q).1 = (χ q.1 : ℝ) := fun q => by
    show χ q.1 • (S q).1 = _
    rw [hS1]
    exact mul_one _
  obtain ⟨Θ, hΘ0, hadd, hint, -⟩ := Canon.exists_flow_of_eq_zero hV hK hV0
  have hΘ := Canon.contMDiff_flow_of_eq_zero hV hΘ0 hint hK hV0
  have htime : ∀ p : ℝ × M, p.1 ∈ Ioo (-1 : ℝ) 2 → ∀ r, p.1 + r ∈ Ioo (-1 : ℝ) 2 →
      (Θ r p).1 = p.1 + r := fun p hp r hr => by
    have := IsotopyFlow.eq_add_of_hasDerivAt_cutoff hχ hχ1 hχ0 (g := fun u => (Θ u p).1)
      (fun u => (IsotopyFlow.hasDerivAt_fst_of_isMIntegralCurve (hint p) u).congr_deriv (hV1 _))
      (t := r) (by simpa [hΘ0] using hp) (by simpa [hΘ0] using hr)
    simpa [hΘ0] using this
  have hτ : ∀ t : ℝ, Real.smoothTransition t ∈ Ioo (-1 : ℝ) 2 := fun t =>
    ⟨by linarith [Real.smoothTransition.nonneg t], by linarith [Real.smoothTransition.le_one t]⟩
  have h0I : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have hΘt : ∀ u, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ).prod 𝓘(ℝ, E)) ∞ (Θ u) := fun u =>
    hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  set τ := Real.smoothTransition
  let e : ℝ → (M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) := fun t =>
    { toFun := fun x => (Θ (τ t) (0, x)).2
      invFun := fun y => (Θ (-τ t) (τ t, y)).2
      left_inv := fun x => by
        have h1 : Θ (τ t) (0, x) = (τ t, (Θ (τ t) (0, x)).2) := Prod.ext
          ((htime (0, x) h0I _ (by simpa using hτ t)).trans (zero_add _)) rfl
        simp only
        rw [← h1, ← hadd, neg_add_cancel, hΘ0]
      right_inv := fun y => by
        have h1 : Θ (-τ t) (τ t, y) = (0, (Θ (-τ t) (τ t, y)).2) := Prod.ext
          ((htime (τ t, y) (hτ t) _ (by simp)).trans (add_neg_cancel _)) rfl
        simp only
        rw [← h1, ← hadd, add_neg_cancel, hΘ0]
      contMDiff_toFun := contMDiff_snd.comp ((hΘt _).comp (contMDiff_const.prodMk contMDiff_id))
      contMDiff_invFun := contMDiff_snd.comp
        ((hΘt _).comp (contMDiff_const.prodMk contMDiff_id)) }
  have hτm : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (fun p : ℝ × M => τ p.1) :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  refine ⟨e, contMDiff_snd.comp (hΘ.comp (hτm.prodMk (contMDiff_const.prodMk contMDiff_snd))),
    contMDiff_snd.comp (hΘ.comp ((contDiff_neg.contMDiff.comp hτm).prodMk
      (hτm.prodMk contMDiff_snd))), fun x => ?_,
    fun x => ⟨fun u => (Θ u (0, x)).2, by simp [hΘ0], fun u hu => ?_, fun t => rfl⟩⟩
  · show (Θ (τ 0) (0, x)).2 = x
    simp [τ, hΘ0]
  have heq : ∀ r ∈ Ioo (-1 : ℝ) 2, (r, (Θ r (0, x)).2) = Θ r (0, x) := fun r hr =>
    Prod.ext ((htime (0, x) h0I r (by simpa using hr)).trans (zero_add r)).symm rfl
  refine HasMFDerivAt.hasMFDerivWithinAt ?_
  refine ((hint (0, x) u).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds hu) heq)).congr_mfderiv ?_
  show (1 : ℝ →L[ℝ] ℝ).smulRight (V (Θ u (0, x))) =
    (1 : ℝ →L[ℝ] ℝ).smulRight (S (u, (Θ u (0, x)).2))
  rw [heq u hu]
  congr 1
  show χ (Θ u (0, x)).1 • S (Θ u (0, x)) = _
  rw [htime (0, x) h0I u (by simpa using hu),
    hχ1 _ ⟨by simpa using hu.1.le, by simpa using hu.2.le⟩,
    one_smul]

end HandleCalculus.Trisect

end
