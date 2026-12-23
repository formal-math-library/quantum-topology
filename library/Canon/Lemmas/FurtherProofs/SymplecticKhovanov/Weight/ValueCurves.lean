/-
The values of the discs that are cut out by conditions lie on curves.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.BoundedDiscs
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.RegularDiscs
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SectionInverse

/-!
# Curves of values

Where conditions on a mean are cut out transversally at a disc, and the index of the disc is at most
one more than their number, the discs nearby with the same mean are a curve of sections of class
`C¹`.  The equation bounds all derivatives of the discs, so their values at a point of the strip are
a curve of class `C¹` as well, even if this point moves with the disc.

## Main results

* `SeidelSmith.IsStraightPair.exists_sectionCurve`: the curve of discs.
* `SeidelSmith.IsConfinedPair.exists_valueCurve`: the curve of values near a disc.
* `SeidelSmith.IsConfinedPair.exists_valueCurves`: countably many curves for a set of discs.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Filter Metric MeasureTheory Module HeegaardFloer FloerAnalysis
open FloerAnalysis.Continuation (equation)
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)

noncomputable section

namespace SeidelSmith

/-! ### Curves in normed spaces -/

/-- Near a point where the derivative is onto and its kernel at most a line, a level set is a
curve. -/
private theorem exists_levelCurve {A Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] {f : A → Z} {a : A}
    (hf : ContDiffAt ℝ 1 f a) (hs : Function.Surjective (fderiv ℝ f a))
    [FiniteDimensional ℝ (fderiv ℝ f a).ker] (hk : finrank ℝ (fderiv ℝ f a).ker ≤ 1) :
    ∃ γ : ℝ → A, ContDiffAt ℝ 1 γ 0 ∧ γ 0 = a ∧ (∀ᶠ s in 𝓝 0, f (γ s) = f a) ∧
      ∀ O ∈ 𝓝 (0 : ℝ), ∀ᶠ z in 𝓝 a, f z = f a → ∃ s ∈ O, γ s = z := by
  set L := fderiv ℝ f a with hL
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional L.ker
  set D : A →L[ℝ] Z × L.ker := L.prod P with hD
  have hbD : Function.Bijective D := by
    refine ⟨LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v hv => ?_), fun z => ?_⟩
    · have h1 : L v = 0 := congrArg Prod.fst hv
      have h2 : P v = 0 := congrArg Prod.snd hv
      have h3 := hP ⟨v, h1⟩
      rw [h2] at h3
      exact (congrArg Subtype.val h3).symm
    · obtain ⟨v, hv⟩ := hs z.1
      refine ⟨v - P v + z.2, Prod.ext ?_ ?_⟩
      · change L (v - P v + z.2) = z.1
        have h1 : L (P v : A) = 0 := (P v).2
        have h2 : L (z.2 : A) = 0 := z.2.2
        rw [map_add, map_sub, h1, h2, hv]
        simp
      · change P (v - P v + z.2) = z.2
        rw [map_add, map_sub, hP, hP, sub_self, zero_add]
  let e : A ≃L[ℝ] Z × L.ker := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.2 hbD.1)
    (LinearMap.range_eq_top.2 hbD.2)
  set g : A → Z × L.ker := fun z => (f z, P (z - a)) with hg
  have hgs : ContDiffAt ℝ 1 g a :=
    hf.prodMk (P.contDiff.contDiffAt.comp a (contDiffAt_id.sub contDiffAt_const))
  have hgd : HasFDerivAt g (e : A →L[ℝ] Z × L.ker) a := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (hf.differentiableAt one_ne_zero).hasFDerivAt.prodMk
      (P.hasFDerivAt.comp a ((hasFDerivAt_id a).sub_const a))
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hk
  let ℓ : ℝ →L[ℝ] L.ker := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hℓ : Function.Surjective ℓ := fun w => (hv w).imp fun c hc => by simpa [ℓ] using hc
  have hga : g a = (f a, 0) := by simp [hg]
  have hst := hgs.hasStrictFDerivAt' hgd one_ne_zero
  set φ := hst.localInverse g e a with hφ
  have hφs : ContDiffAt ℝ 1 φ (f a, ℓ 0) := by
    rw [map_zero, ← hga]
    exact hgs.to_localInverse hgd one_ne_zero
  have hφa : φ (f a, ℓ 0) = a := by
    rw [map_zero, ← hga]
    exact hst.localInverse_apply_image
  have hc : Tendsto (fun s : ℝ => (f a, ℓ s)) (𝓝 0) (𝓝 (g a)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by rw [map_zero, hga])
  refine ⟨fun s => φ (f a, ℓ s), hφs.comp (0 : ℝ) (by fun_prop), hφa, ?_, fun O hO => ?_⟩
  · filter_upwards [hc.eventually hst.eventually_right_inverse] with s hs
    exact congrArg Prod.fst hs
  · have h1 : ℓ '' O ∈ 𝓝 (P (a - a)) := by
      rw [sub_self, map_zero, ← map_zero ℓ]
      exact (ℓ.isOpenMap hℓ).image_mem_nhds hO
    have h2 : ContinuousAt (fun z => P (z - a)) a := by fun_prop
    filter_upwards [h2.eventually h1, hst.eventually_left_inverse] with z ⟨s, hs, hsz⟩ hz h0
    refine ⟨s, hs, ?_⟩
    rw [hsz, ← h0]
    exact hz

/-- The values of a family of curves at a moving time are a curve of class `C¹`. -/
private theorem contDiffOn_moving {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F F₁ F₂ : ℝ → ℝ → W} {U : Set ℝ} (hU : IsOpen U) {C : ℝ≥0}
    (h1 : ∀ s ∈ U, ∀ t, HasDerivAt (fun s => F s t) (F₁ s t) s)
    (h1c : ContinuousOn (fun p : ℝ × ℝ => F₁ p.1 p.2) (U ×ˢ univ))
    (h2 : ∀ s ∈ U, ∀ t, HasDerivAt (F s) (F₂ s t) t) (h2C : ∀ s ∈ U, LipschitzWith C (F₂ s))
    {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ 1 τ U) : ContDiffOn ℝ 1 (fun s => F s (τ s)) U := by
  -- the velocity along the curves is a uniform limit of difference quotients
  have hq (t : ℝ) : ContinuousOn (fun s => F₂ s t) U := by
    have hlim : TendstoUniformlyOn (fun h s => h⁻¹ • (F s (t + h) - F s t)) (fun s => F₂ s t)
        (𝓝[≠] 0) U := by
      refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      have h0 : ∀ᶠ h : ℝ in 𝓝[≠] 0, C * |h| < ε := by
        refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_)
        simpa using hε
      filter_upwards [h0, self_mem_nhdsWithin] with h hh hne s hs
      have hne : h ≠ 0 := hne
      have hd : ∀ r ∈ uIcc t (t + h), HasDerivWithinAt (fun r => F s r - r • F₂ s t)
          (F₂ s r - F₂ s t) (uIcc t (t + h)) r := fun r _ => by
        have := (h2 s hs r).fun_sub ((hasDerivAt_id' r).smul_const (F₂ s t))
        rw [one_smul] at this
        exact this.hasDerivWithinAt
      have hb : ∀ r ∈ uIcc t (t + h), ‖F₂ s r - F₂ s t‖ ≤ C * |h| := fun r hr => by
        refine ((h2C s hs).norm_sub_le r t).trans ?_
        gcongr
        rw [Real.norm_eq_abs]
        simpa using abs_sub_left_of_mem_uIcc hr
      have := (convex_uIcc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
        left_mem_uIcc right_mem_uIcc
      rw [dist_comm, dist_eq_norm]
      refine lt_of_le_of_lt ?_ hh
      have e : h⁻¹ • (F s (t + h) - F s t) - F₂ s t
          = h⁻¹ • (F s (t + h) - (t + h) • F₂ s t - (F s t - t • F₂ s t)) := by
        rw [add_smul, smul_sub, smul_sub, smul_sub, smul_sub, smul_add, smul_smul h⁻¹ h,
          inv_mul_cancel₀ hne, one_smul]
        abel
      rw [e, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.2 hne), mul_comm]
      simpa using this
    refine hlim.continuousOn (Eventually.frequently (Eventually.of_forall fun h s hs => ?_))
    exact ((((h1 s hs (t + h)).continuousAt.sub (h1 s hs t).continuousAt)).const_smul
      h⁻¹).continuousWithinAt
  have h2c : ContinuousOn (fun p : ℝ × ℝ => F₂ p.1 p.2) (U ×ˢ univ) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' (fun p : ℝ × ℝ => F₂ p.1 p.2) C
      (fun s hs => (h2C s hs).lipschitzOnWith) fun t _ => hq t
  have hO : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hd : ∀ s ∈ U, ∀ t, HasStrictFDerivAt (fun p : ℝ × ℝ => F p.1 p.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (F₁ s t)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (F₂ s t))) (s, t) := by
    intro s hs t
    have hn : U ×ˢ (univ : Set ℝ) ∈ 𝓝 (s, t) := hO.mem_nhds ⟨hs, mem_univ t⟩
    have hc : Continuous (ContinuousLinearMap.toSpanSingleton ℝ : W → ℝ →L[ℝ] W) :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := W)).continuous
    refine hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (s, t)) (f := F)
      (f₁ := fun s t => ContinuousLinearMap.toSpanSingleton ℝ (F₁ s t))
      (f₂ := fun s t => ContinuousLinearMap.toSpanSingleton ℝ (F₂ s t)) ?_ ?_ ?_ ?_
    · filter_upwards [hn] with p hp
      exact (h1 p.1 hp.1 p.2).hasFDerivAt
    · filter_upwards [hn] with p hp
      exact (h2 p.1 hp.1 p.2).hasFDerivAt
    · exact hc.continuousAt.comp (h1c.continuousAt hn)
    · exact hc.continuousAt.comp (h2c.continuousAt hn)
  have hτd : ∀ s ∈ U, HasDerivAt τ (deriv τ s) s := fun s hs =>
    ((hτ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hs)).hasDerivAt
  have hv : ∀ s ∈ U, HasDerivAt (fun s => F s (τ s)) (F₁ s (τ s) + deriv τ s • F₂ s (τ s)) s := by
    intro s hs
    have h := (hd s hs (τ s)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hτd s hs))
    exact HasDerivAt.congr_deriv (f := fun s => F s (τ s)) h
      (congrArg (· + deriv τ s • F₂ s (τ s)) (one_smul ℝ (F₁ s (τ s))))
  have hdτ : ContinuousOn (deriv τ) U := hτ.continuousOn_deriv_of_isOpen hU le_rfl
  have hm : ContinuousOn (fun s => (s, τ s)) U := continuousOn_id.prodMk hτ.continuousOn
  have hmm : MapsTo (fun s => (s, τ s)) U (U ×ˢ univ) := fun s hs => ⟨hs, mem_univ _⟩
  refine (contDiffOn_one_iff_derivWithin hU.uniqueDiffOn).2
    ⟨fun s hs => (hv s hs).differentiableAt.differentiableWithinAt, ?_⟩
  refine ((h1c.comp hm hmm).add (hdτ.smul (h2c.comp hm hmm))).congr fun s hs => ?_
  exact ((hv s hs).hasDerivWithinAt.derivWithin (hU.uniqueDiffOn s hs))

/-! ### Curves of discs -/

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W']
  {Tα Tβ K : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W} {θ : W → W →L[ℝ] ℝ}
  {gα gβ : W → ℝ} {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
  {b : ℝ × ℝ}

/-- The values of the discs along a line of the strip have velocities with a common Lipschitz
constant. -/
private theorem IsConfinedPair.exists_lipschitz_velocity (h : IsConfinedPair Tα Tβ J e θ gα gβ K)
    (hb : b.1 ∈ Icc (0 : ℝ) 1) : ∃ C : ℝ≥0, ∀ v, IsDiscBetween Tα Tβ J x y v →
      ∃ w : ℝ → W, LipschitzWith C w ∧
        ∀ t, HasDerivAt (fun t => e (stripForm v (b.1, t))) (w t) t := by
  obtain ⟨A, hA, C, hC⟩ := h.exists_isBoundedStrip
  refine ⟨(C 2).toNNReal, fun v hv => ?_⟩
  have hv := hC x y v hv
  have hs := hv.contDiffOn h.contMDiff
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hu : UniqueDiffOn ℝ S := uniqueDiffOn_Icc_prod_univ
  have hm (t : ℝ) : (b.1, t) ∈ S := ⟨hb, mem_univ t⟩
  have hL : LipschitzOnWith (C 2).toNNReal (fderivWithin ℝ (e ∘ stripForm v) S) S := by
    refine (convex_Icc 0 1 |>.prod convex_univ).lipschitzOnWith_of_nnnorm_fderivWithin_le (𝕜 := ℝ)
      ((hs.fderivWithin hu (m := ∞) (by simp)).differentiableOn (by simp)) fun z hz => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, ← norm_iteratedFDerivWithin_one _ (hu z hz),
      norm_iteratedFDerivWithin_fderivWithin hu hz]
    exact (hv.deriv_le 2 z hz).trans (Real.le_coe_toNNReal _)
  refine ⟨fun t => fderivWithin ℝ (e ∘ stripForm v) S (b.1, t) (0, 1), ?_, fun t => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun t t' => ?_
    have h1 := hL.dist_le_mul _ (hm t) _ (hm t')
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h1
    refine le_trans ?_ h1
    rw [dist_eq_norm, dist_eq_norm, ← sub_apply]
    exact ((_ : ℝ × ℝ →L[ℝ] W).le_opNorm _).trans_eq (by simp)
  · have h1 := ((hs.differentiableOn (by simp)) (b.1, t) (hm t)).hasFDerivWithinAt
    have h2 : HasDerivWithinAt (fun t : ℝ => (b.1, t)) ((0 : ℝ), (1 : ℝ)) univ t :=
      ((hasDerivAt_const t b.1).prodMk (hasDerivAt_id' t)).hasDerivWithinAt
    exact (h1.comp_hasDerivWithinAt t h2 fun t _ => hm t).hasDerivAt univ_mem

/-- **A curve of discs.**  Near a disc of index at most one more than the number of conditions that
are cut out transversally there, the discs with the same mean are sections on a curve. -/
theorem IsStraightPair.exists_sectionCurve (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤) (hfred : HasFredholmDiscs p Tα Tβ J)
    (hu : IsDiscBetween Tα Tβ J x y u) (hreg : IsRegularOfIndex p Tα Tβ J x y u n) (hn : n ≤ k + 1)
    {c : MeanCondition d X k} (hc : c.IsDefinedAt (stripForm u))
    (hr : c.IsRegularAt p Tα Tβ J x y u) {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {O : Set ((ℝ × ℝ) × X)}
    {ρ R : ℝ} (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V O ρ R) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ u) :
    ∃ γ : ℝ → StripSections d p, ContDiffAt ℝ 1 γ 0 ∧ γ 0 = ξ ∧
      (∀ᶠ s in 𝓝 0, ∃ v, IsDiscBetween Tα Tβ J x y v ∧ IsSectionOf Φ ρ (γ s) v) ∧
      ∀ N ∈ 𝓝 (0 : ℝ), ∀ᶠ v in 𝓝[{v | IsDiscBetween Tα Tβ J x y v}] u,
        c.value (stripForm v) = c.value (stripForm u) → ∃ s ∈ N, IsSectionOf Φ ρ (γ s) v := by
  obtain ⟨hsurj, hfin, hker⟩ := hreg Φ Ψ V O ρ R hΦ ξ hξ
  obtain ⟨hU, heq⟩ := Continuation.isOpen_and_contDiffOn_equation (p := p) hp hp'
    ((hT.isStraightJoining hJ 0).isStripCoeff hΦ)
  have hzero {v : C(closedBall (0 : ℂ) 1, X)} {ζ : StripSections d p}
      (hv : IsDiscBetween Tα Tβ J x y v) (hζ : IsSectionOf Φ ρ ζ v) :
      equation (p := p) Φ (fun _ => J) ζ = 0 :=
    IsDiscBetween.stripMap_eq_zero (F := fun _ : EuclideanSpace ℝ (Fin 0) => J) hΦ hJ.1 hv hζ
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  obtain ⟨hD, hv, -⟩ := c.contDiffOn_value hp hp' hΦ
  have hξD := hc.section_mem (a := ⟨x, hu.left_mem⟩) (a' := ⟨y, hu.right_mem⟩) hΦ hξ
  obtain ⟨L, hL, hL'⟩ := c.hasStrictFDerivAt_value (a := ⟨x, hu.left_mem⟩)
    (a' := ⟨y, hu.right_mem⟩) hp hp' hΦ hξ hc
  have hval {v : C(closedBall (0 : ℂ) 1, X)} {ζ : StripSections d p} (hζ : IsSectionOf Φ ρ ζ v) :
      c.value (fun q => Φ (q, CR.rep ζ q)) = c.value (stripForm v) :=
    c.value_congr fun q hq => (hζ.2 q (c.support_subset_strip hq)).symm
  set E : StripSections d p → Lp (Fin d → ℂ) p (volume.restrict HeegaardFloer.strip) ×
      (Fin k → ℝ) := fun ζ => (equation (p := p) Φ (fun _ => J) ζ,
        c.value (fun q => Φ (q, CR.rep ζ q))) with hEdef
  have hE : fderiv ℝ E ξ = (linearisation Φ J ξ).prod L := by
    rw [← hT.fderiv_equation hJ hp hp' hΦ hξ]
    exact ((((heq.contDiffAt (hU.mem_nhds hξ.1)).differentiableAt (by simp)).hasFDerivAt).prodMk
      hL.hasFDerivAt).fderiv
  have hsE : Function.Surjective ((linearisation Φ J ξ).toLinearMap.prod L.toLinearMap) :=
    fun z => by
      obtain ⟨v, hv⟩ := hr Φ Ψ V O ρ R hΦ ξ hξ z
      exact ⟨v, (congrArg (Prod.mk (linearisation Φ J ξ v)) (hL' v)).trans hv⟩
  obtain ⟨h1, h2⟩ := finrank_ker_prod_add (linearisation Φ J ξ).toLinearMap L.toLinearMap hsE
  have hk : (fderiv ℝ E ξ).ker = ((linearisation Φ J ξ).toLinearMap.prod L.toLinearMap).ker := by
    rw [hE]
    rfl
  have : FiniteDimensional ℝ (fderiv ℝ E ξ).ker := by rwa [hk]
  have hEs : ContDiffAt ℝ 1 E ξ := ((heq.contDiffAt (hU.mem_nhds hξ.1)).prodMk
    (hv.contDiffAt (hD.mem_nhds hξD))).of_le (by simp)
  obtain ⟨γ, hγ, hγ0, hγE, hcov⟩ := exists_levelCurve hEs (by rw [hE]; exact hsE) (by
    rw [hk]
    rw [Module.finrank_fin_fun] at h2
    omega)
  refine ⟨γ, hγ, hγ0, ?_, fun N hN => ?_⟩
  · filter_upwards [hγE, hγ.continuousAt.eventually (hγ0.symm ▸ hU.mem_nhds hξ.1)] with s hs hsU
    obtain ⟨v, hv, hvh, hvξ⟩ := TR.exists_disc_of_stripMap_eq_zero
      (J := fun _ : EuclideanSpace ℝ (Fin 0) => J) hp hp' hΦ (c := 0) hJ.1 hu.left_mem hu.right_mem
      hsU ((congrArg Prod.fst hs).trans (hzero hu hξ))
    exact ⟨v, ⟨hu.left_mem, hu.right_mem, hv, hvh⟩, hvξ⟩
  · have h3 := (Continuous.tendsto (by fun_prop) u : Tendsto (fun v => (J, v)) (𝓝 u) (𝓝 (J, u)))
      |>.eventually (hT.eventually_exists_section_mem hJ hfred hΦ hp hp' hu hξ (hcov N hN))
    filter_upwards [mem_nhdsWithin_of_mem_nhds h3, self_mem_nhdsWithin] with v hv hvd hvc
    obtain ⟨⟨ζ, hζ⟩, hall⟩ := hv hJ hvd
    obtain ⟨s, hs, rfl⟩ := hall ζ hζ (Prod.ext ((hzero hvd hζ).trans (hzero hu hξ).symm)
      ((hval hζ).trans (hvc.trans (hval hξ).symm)))
    exact ⟨s, hs, hζ⟩

/-- Along a curve of discs the values at a point that moves with the disc are of class `C¹`. -/
private theorem IsConfinedPair.exists_contDiffOn_value (h : IsConfinedPair Tα Tβ J e θ gα gβ K)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hu : IsDiscBetween Tα Tβ J x y u)
    {g : MeanCondition d X 1} (hg : g.IsDefinedAt (stripForm u)) (hb : b.1 ∈ Icc (0 : ℝ) 1)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {O : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V O ρ R) {γ : ℝ → StripSections d p} (hγ : ContDiffAt ℝ 1 γ 0)
    (hξ : IsSectionOf Φ ρ (γ 0) u)
    (hγd : ∀ᶠ s in 𝓝 0, ∃ v, IsDiscBetween Tα Tβ J x y v ∧ IsSectionOf Φ ρ (γ s) v) :
    ∃ δ > 0, ∃ m : ℝ → W, ContDiffOn ℝ 1 m (ball 0 δ) ∧ ∀ s ∈ ball (0 : ℝ) δ, ∀ v,
      IsSectionOf Φ ρ (γ s) v → m s = e (stripForm v (b.1, b.2 + g.value (stripForm v) 0)) := by
  obtain ⟨hD, hv, -⟩ := g.contDiffOn_value hp hp' hΦ
  have hξD := hg.section_mem (a := ⟨x, hu.left_mem⟩) (a' := ⟨y, hu.right_mem⟩) hΦ hξ
  obtain ⟨C, hC⟩ := h.exists_lipschitz_velocity (x := x) (y := y) hb
  obtain ⟨N, hN, hγN⟩ := hγ.contDiffOn le_rfl (by simp)
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (inter_mem hγd
    (hγ.continuousAt.eventually (hD.mem_nhds hξD))))
  set G : (ℝ × ℝ) × (Fin d → ℂ) → W := e ∘ Φ with hG
  have hGs : ContDiffOn ℝ ∞ G V := contMDiffOn_iff_contDiffOn.1
    (h.contMDiff.comp_contMDiffOn hΦ.contMDiffOn)
  set j := TR.stripEval (d := d) (p := p) hp hp' with hj
  have hS (t : ℝ) : (b.1, t) ∈ HeegaardFloer.strip := ⟨hb, mem_univ t⟩
  have hjr (η : StripSections d p) (t : ℝ) : j η (b.1, t) = CR.rep η (b.1, t) := by
    rw [hj, TR.stripEval_apply, TR.stripClamp_of_mem (hS t)]
  have hsec : ∀ s ∈ ball (0 : ℝ) δ, ∀ t, ((b.1, t), j (γ s) (b.1, t)) ∈ V := fun s hs t => by
    obtain ⟨v, -, hv⟩ := (hδN hs).2.1
    rw [hjr]
    exact hΦ.subset_source ⟨hS t, hv.mem_ball _⟩
  have hγδ := hγN.mono fun s hs => (hδN hs).1
  have hγd (s) (hs : s ∈ ball (0 : ℝ) δ) : HasDerivAt γ (deriv γ s) s :=
    ((hγδ.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hs)).hasDerivAt
  have hw : ∀ s ∈ ball (0 : ℝ) δ, ∃ w : ℝ → W, LipschitzWith C w ∧
      ∀ t, HasDerivAt (fun t => G ((b.1, t), j (γ s) (b.1, t))) (w t) t := fun s hs => by
    obtain ⟨v, hvd, hv⟩ := (hδN hs).2.1
    obtain ⟨w, hw, hwd⟩ := hC v hvd
    refine ⟨w, hw, fun t => ?_⟩
    simpa only [hG, Function.comp_apply, hjr, ← hv.2 _ (hS _)] using hwd t
  choose! w hwC hwd using hw
  have hτ : ContDiffOn ℝ 1 (fun s => b.2 + g.value (fun q => Φ (q, CR.rep (γ s) q)) 0)
      (ball 0 δ) := contDiffOn_const.add (contDiffOn_pi.1 ((hv.of_le (by simp)).comp hγδ
        fun s hs => (hδN hs).2.2) 0)
  have hc1 : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ G ((b.1, q.2), j (γ q.1) (b.1, q.2))
      (0, j (deriv γ q.1) (b.1, q.2))) (ball 0 δ ×ˢ univ) := by
    have h1 {η : ℝ → StripSections d p} (hη : ContinuousOn η (ball 0 δ)) :
        ContinuousOn (fun q : ℝ × ℝ => j (η q.1) (b.1, q.2)) (ball 0 δ ×ˢ univ) :=
      continuous_eval.comp_continuousOn ((j.continuous.comp_continuousOn (hη.comp
        continuousOn_fst fun q hq => hq.1)).prodMk (by fun_prop))
    refine ContinuousOn.clm_apply ((hGs.continuousOn_fderiv_of_isOpen hΦ.isOpen_source
      (by simp)).comp (ContinuousOn.prodMk (by fun_prop) (h1 hγδ.continuousOn)) fun q hq =>
        hsec q.1 hq.1 q.2) (continuousOn_const.prodMk
          (h1 (hγδ.continuousOn_deriv_of_isOpen isOpen_ball le_rfl)))
  refine ⟨δ, hδ, _, contDiffOn_moving (F := fun s t => G ((b.1, t), j (γ s) (b.1, t)))
    (F₁ := fun s t => fderiv ℝ G ((b.1, t), j (γ s) (b.1, t)) (0, j (deriv γ s) (b.1, t)))
    isOpen_ball (fun s hs t => ?_) hc1 hwd hwC hτ, fun s hs v hv => ?_⟩
  · have h1 := ((hGs.contDiffAt (hΦ.isOpen_source.mem_nhds (hsec s hs t))).differentiableAt
      (by simp)).hasFDerivAt
    have h2 := ((BoundedContinuousFunction.evalCLM ℝ (b.1, t)).comp j).hasFDerivAt.comp_hasDerivAt
      s (hγd s hs)
    exact h1.comp_hasDerivAt s ((hasDerivAt_const s (b.1, t)).prodMk h2)
  · have h1 : g.value (fun q => Φ (q, CR.rep (γ s) q)) = g.value (stripForm v) :=
      g.value_congr fun q hq => (hv.2 q (g.support_subset_strip hq)).symm
    simp only [hG, Function.comp_apply, hjr, ← hv.2 _ (hS _), h1]

/-- A smooth map of a manifold is near each point a smooth function of an immersion. -/
private theorem exists_contDiffAt_comp [FiniteDimensional ℝ W] {e : X → W}
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e) {z : X}
    (hd : Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e z)) {f : X → W'}
    (hf : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W') ∞ f) :
    ∃ F : W → W', ContDiffAt ℝ ∞ F (e z) ∧ ∀ᶠ x in 𝓝 z, F (e x) = f x := by
  obtain ⟨π, hπ, hπe⟩ := Manifold.exists_localRetraction he hd
  have h1 := (chartAt (Fin d → ℂ) z).open_source.mem_nhds (mem_chart_source (Fin d → ℂ) z)
  refine ⟨f ∘ (chartAt (Fin d → ℂ) z).symm ∘ π, ?_, ?_⟩
  · refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, Fin d → ℂ)) (e z)
      hf.contMDiffAt (ContMDiffAt.comp_of_eq (I' := 𝓘(ℝ, Fin d → ℂ)) ?_ hπ hπe.self_of_nhds))
    exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)).contMDiffAt
      ((chartAt (Fin d → ℂ) z).open_target.mem_nhds (mem_chart_target (Fin d → ℂ) z))
  · filter_upwards [hπe, h1] with x hx hxs
    simp [hx, (chartAt (Fin d → ℂ) z).left_inv hxs]

/-- **A curve of values.**  Near a disc of index at most one more than the number of conditions that
are cut out transversally there, the values of the discs with the same mean, at a point that moves
with the disc, lie on a curve of class `C¹`. -/
theorem IsConfinedPair.exists_valueCurve [FiniteDimensional ℝ W]
    (h : IsConfinedPair Tα Tβ J e θ gα gβ K) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : HasFredholmDiscs p Tα Tβ J) (hu : IsDiscBetween Tα Tβ J x y u)
    (hreg : IsRegularOfIndex p Tα Tβ J x y u n) (hn : n ≤ k + 1) {c : MeanCondition d X k}
    (hc : c.IsDefinedAt (stripForm u)) (hr : c.IsRegularAt p Tα Tβ J x y u)
    {g : MeanCondition d X 1} (hg : g.IsDefinedAt (stripForm u)) (hb : b.1 ∈ Icc (0 : ℝ) 1)
    {f : X → W'} (hf : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W') ∞ f) :
    ∃ γ : ℝ → W', ContDiff ℝ 1 γ ∧ ∀ᶠ v in 𝓝[{v | IsDiscBetween Tα Tβ J x y v}] u,
      c.value (stripForm v) = c.value (stripForm u) →
        f (stripForm v (b.1, b.2 + g.value (stripForm v) 0)) ∈ range γ := by
  have : T2Space X := h.isClosedEmbedding.isEmbedding.t2Space
  obtain ⟨Φ, Ψ, V, O, ρ, R, hΦ, ξ, hξ⟩ := h.straight.exists_sectionChart h.tamedPath p hu.left_mem
    hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨σ, hσ, rfl, hσd, hcov⟩ := h.straight.exists_sectionCurve h.tamedPath hp hp' hfred hu hreg
    hn hc hr hΦ hξ
  obtain ⟨δ, hδ, m, hm, hmv⟩ := h.exists_contDiffOn_value hp hp' hu hg hb hΦ hσ hξ hσd
  set z := stripForm u (b.1, b.2 + g.value (stripForm u) 0) with hz
  have hm0 : m 0 = e z := hmv 0 (mem_ball_self hδ) u hξ
  obtain ⟨F, hF, hFe⟩ := exists_contDiffAt_comp h.contMDiff (h.injective_mfderiv z) hf
  obtain ⟨Q, hQ, hFQ⟩ := hF.contDiffOn (m := 1) (by simp) (by simp)
  rw [h.isClosedEmbedding.isInducing.nhds_eq_comap, eventually_comap] at hFe
  have hmc : ContinuousAt m 0 := hm.continuousOn.continuousAt (ball_mem_nhds 0 hδ)
  obtain ⟨ε, hε, hεm⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds 0 hδ)
    (hmc.eventually (hm0.symm ▸ inter_mem hQ hFe)))
  have hb' := OpenPartialHomeomorph.univBall_target (0 : ℝ) hε
  have hmaps (s : ℝ) : OpenPartialHomeomorph.univBall (0 : ℝ) ε s ∈ ball (0 : ℝ) ε :=
    hb' ▸ (OpenPartialHomeomorph.univBall (0 : ℝ) ε).map_source (by simp)
  refine ⟨fun s => F (m (OpenPartialHomeomorph.univBall (0 : ℝ) ε s)), ?_, ?_⟩
  · exact contDiffOn_univ.1 (hFQ.comp (hm.comp OpenPartialHomeomorph.contDiff_univBall.contDiffOn
      fun s _ => (hεm (hmaps s)).1) fun s _ => (hεm (hmaps s)).2.1)
  · filter_upwards [hcov _ (ball_mem_nhds 0 hε)] with v hv hvc
    obtain ⟨s, hs, hvs⟩ := hv hvc
    obtain ⟨h1, -, h2⟩ := hεm hs
    refine ⟨(OpenPartialHomeomorph.univBall (0 : ℝ) ε).symm s, ?_⟩
    dsimp only
    rw [OpenPartialHomeomorph.right_inv _ (hb' ▸ hs), ← h2 _ (hmv s h1 v hvs).symm, hmv s h1 v hvs]

/-- **Countably many curves of values.**  If at each disc of a set, of index at most one more than
their number, conditions are cut out transversally whose mean is constant on the discs of the set
nearby, then the values of these discs, at a point that moves with the disc, lie on countably many
curves of class `C¹`. -/
theorem IsConfinedPair.exists_valueCurves [FiniteDimensional ℝ W] [SecondCountableTopology X]
    (h : IsConfinedPair Tα Tβ J e θ gα gβ K) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : HasFredholmDiscs p Tα Tβ J) {S : Set C(closedBall (0 : ℂ) 1, X)}
    {T : C(closedBall (0 : ℂ) 1, X) → ℝ} (hS : ∀ u ∈ S, ∀ x y, IsDiscBetween Tα Tβ J x y u →
      (∃ n ≤ k + 1, IsRegularOfIndex p Tα Tβ J x y u n) ∧
        ∃ (c : MeanCondition d X k) (g : MeanCondition d X 1), c.IsDefinedAt (stripForm u) ∧
          c.IsRegularAt p Tα Tβ J x y u ∧ g.IsDefinedAt (stripForm u) ∧
            ∀ᶠ v in 𝓝[S ∩ {v | IsDiscBetween Tα Tβ J x y v}] u,
              c.value (stripForm v) = c.value (stripForm u) ∧ g.value (stripForm v) 0 = T v)
    (hb : b.1 ∈ Icc (0 : ℝ) 1) {f : X → W'} (hf : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W') ∞ f) :
    ∃ γ : ℕ → ℝ → W', (∀ j, ContDiff ℝ 1 (γ j)) ∧ ∀ u ∈ S, ∀ x y, IsDiscBetween Tα Tβ J x y u →
      f (stripForm u (b.1, b.2 + T u)) ∈ ⋃ j, range (γ j) := by
  have h1 (x y : X) : ∃ Γ : Set (ℝ → W'), Γ.Countable ∧ (∀ γ ∈ Γ, ContDiff ℝ 1 γ) ∧
      ∀ u ∈ S ∩ {v | IsDiscBetween Tα Tβ J x y v}, ∃ γ ∈ Γ,
        f (stripForm u (b.1, b.2 + T u)) ∈ range γ := by
    have h2 : ∀ u ∈ S ∩ {v | IsDiscBetween Tα Tβ J x y v}, ∃ γ : ℝ → W', ContDiff ℝ 1 γ ∧
        {v | f (stripForm v (b.1, b.2 + T v)) ∈ range γ} ∈
          𝓝[S ∩ {v | IsDiscBetween Tα Tβ J x y v}] u := fun u hu => by
      obtain ⟨⟨n, hn, hreg⟩, c, g, hc, hr, hg, hcg⟩ := hS u hu.1 x y hu.2
      obtain ⟨γ, hγ, hv⟩ := h.exists_valueCurve hp hp' hfred hu.2 hreg hn hc hr hg hb hf
      refine ⟨γ, hγ, ?_⟩
      filter_upwards [nhdsWithin_mono u inter_subset_right hv, hcg] with v hv h3
      rw [← h3.2]
      exact hv h3.1
    choose! γ hγ hγn using h2
    obtain ⟨t, ht, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hγn
    refine ⟨γ '' t, htc.image γ, forall_mem_image.2 fun u hu => hγ u (ht hu), fun u hu => ?_⟩
    obtain ⟨v, hv, huv⟩ := mem_iUnion₂.1 (hcov hu)
    exact ⟨γ v, mem_image_of_mem γ hv, huv⟩
  choose Γ hΓ hΓs hΓu using h1
  obtain ⟨γ, hγ⟩ := ((h.finite_inter.countable.biUnion fun x _ =>
    h.finite_inter.countable.biUnion fun y _ => hΓ x y).insert fun _ => 0).exists_eq_range
      (insert_nonempty _ _)
  refine ⟨γ, fun j => ?_, fun u hu x y hxy => ?_⟩
  · obtain hj | hj := hγ.symm ▸ mem_range_self j
    · exact hj ▸ contDiff_const
    · simp only [mem_iUnion] at hj
      obtain ⟨x, -, y, -, hj⟩ := hj
      exact hΓs x y _ hj
  · obtain ⟨σ, hσ, hm⟩ := hΓu x y u ⟨hu, hxy⟩
    obtain ⟨j, rfl⟩ := hγ ▸ mem_insert_of_mem _ (mem_iUnion₂.2 ⟨x, hxy.left_mem,
      mem_iUnion₂.2 ⟨y, hxy.right_mem, hσ⟩⟩)
    exact mem_iUnion.2 ⟨j, hm⟩

end SeidelSmith
