/-
The Lagrangians of framed knots exist, with their brane data.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.LagrangianEmbedding
import Canon.Lemmas.FurtherProofs.SkeinCount.ChartDeformation
import Canon.Lemmas.FurtherProofs.SkeinCount.ClosedCurves
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalChain
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalEnd
import Canon.Lemmas.FurtherProofs.SkeinCount.FramedKnot

/-!
# Brane data on the Lagrangians of knots

## Main results

* `SkeinCount.exists_isKnotLagrangian_fourChain`, `SkeinCount.exists_isKnotLagrangian`: a framed
  knot has a Lagrangian in the resolved conifold with a four-chain for every tame almost complex
  structure.
* `SkeinCount.IsKnotLagrangian.conifoldFlow_notMem`: closed holomorphic curves shrink without
  meeting it.
-/

open ConifoldTransition Filter Homfly Real Set
open scoped ContDiff Manifold Topology

namespace SkeinCount

/-- **The Lagrangian of a framed knot exists, with brane data**: for every tame almost complex
structure it has a four-chain with the vertical vector field. -/
theorem exists_isKnotLagrangian_fourChain
    {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} (hinf : IsAsymptoticToConeForm η)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {σ : SymplecticForm 𝓘(ℝ, E) X}
    (he : IsResolvedConifold η e σ) {γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hF : IsKnotFrame γ T e₁ e₂)
    (hdet : ∀ t, 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![γ t, T t, e₁ t, e₂ t])
    {w : ℝ → EuclideanSpace ℝ (Fin 4)} (hw : ∀ t, ∃ r b : ℝ, 0 < r ∧ w t = r • e₁ t + b • T t) :
    ∃ i : thickening Annulus.region → X, IsKnotLagrangian η γ w (e ∘ i) ∧
      ∀ J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
        IsAlmostComplexStructure J → σ.IsTamed J →
          Nonempty (FourChain J i (thickeningOrientation Annulus.region) (upward _)) := by
  obtain ⟨r, ε, C, s₀, Φ, hΦ⟩ := exists_isChartIsotopy he.isKahlerForm hinf hF
  obtain ⟨τ₀, hτ₀⟩ := exists_isConormalDeformation hF he.isKahlerForm hdet hΦ
  obtain ⟨τ, h0, h1, h2, h3⟩ :
      ∃ τ, τ₀ ≤ τ ∧ s₀ ≤ τ ∧ 1 ≤ τ ∧ C * exp (-ε * (τ - 1)) ≤ r / 4 := by
    have hdec : Tendsto (fun τ : ℝ => C * exp (-ε * (τ - 1))) atTop (𝓝 0) := by
      simpa [sub_eq_add_neg] using (tendsto_exp_atBot.comp
        ((tendsto_atTop_add_const_right atTop (-1) tendsto_id).const_mul_atTop_of_neg
          (neg_neg_of_pos hΦ.rate_pos))).const_mul C
    exact ((eventually_ge_atTop τ₀).and ((eventually_ge_atTop s₀).and ((eventually_ge_atTop 1).and
      (hdec.eventually_le_const (div_pos hΦ.radius_pos four_pos))))).exists
  obtain ⟨C', hC'⟩ := hτ₀ τ h0
  have hG := (hC'.isProperSolidTorus 1 (right_mem_Icc.2 zero_le_one)).2.1
  have hr : ∀ x, conifoldMap (chartTorus γ T e₁ e₂ (Φ 1) τ x) ∈ range e := fun x =>
    he.range_eq ▸ (conifoldMap_mem (hF.chartMap_mem _).1 (hF.chartMap_snd_ne_zero _)).1
  choose i hi using fun m : thickening Annulus.region => hr (torusCoord 0 m)
  have hix : ∀ x, e (i (torusPoint x)) = conifoldMap (chartTorus γ T e₁ e₂ (Φ 1) τ x) := fun x => by
    rw [hi]
    exact congrArg conifoldMap (apply_eq_of_periodic
      (G := fun q : ℝ × ℝ × ℂ => chartTorus γ T e₁ e₂ (Φ 1) τ q.2) (fun q => by
        simpa [Prod.add_def] using hG q.2.1 q.2.2) 0
        (torusPoint_torusCoord 0 (torusPoint x)).symm)
  have hΦ0 : chartTorus γ T e₁ e₂ (Φ 0) τ = displacedTorus γ T e₁ e₂ (exp τ) := by
    rw [show Φ 0 = id from funext hΦ.apply_zero, chartTorus_id hF]
  have hK : IsKnotLagrangian η γ w (e ∘ i) :=
    ⟨he.isKahlerForm, hinf, ε, C', _, hC', fun t => by
      simpa only [hΦ0] using (exists_displacedTorus_framing_iff hF _ t).2 (hw t),
      fun x => (hix x).symm⟩
  exact ⟨i, hK, fun J hJ ht => hΦ.nonempty_fourChain hF h1 h2 h3 he hJ ht
    (FurtherProofs.OoguriVafa.isLagrangianEmbedding_of_isKnotLagrangian he hK) hix⟩

/-- **A framed knot of three-space has a Lagrangian in the resolved conifold**, with brane data for
every tame almost complex structure. -/
theorem exists_isKnotLagrangian
    {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} (hinf : IsAsymptoticToConeForm η)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {σ : SymplecticForm 𝓘(ℝ, E) X}
    (he : IsResolvedConifold η e σ) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ i : thickening Annulus.region → X,
      IsKnotLagrangian η (fun t => spherePoint (K.toFun 0 t))
        (fun t => fderiv ℝ spherePoint (K.toFun 0 t) (K.framing 0 t)) (e ∘ i) ∧
      ∀ J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
        IsAlmostComplexStructure J → σ.IsTamed J →
          Nonempty (FourChain J i (thickeningOrientation Annulus.region) (upward _)) := by
  obtain ⟨T, e₁, e₂, hF, hdet, hw⟩ := exists_isKnotFrame_of_framedLink K
  exact exists_isKnotLagrangian_fourChain hinf he hF hdet hw

/-- The closed holomorphic curves in the resolved conifold, with its complex structure, shrink to
the zero section without meeting the Lagrangian of a knot. -/
theorem IsKnotLagrangian.conifoldFlow_notMem
    {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
    {γ w : ℝ → EuclideanSpace ℝ (Fin 4)}
    {i : thickening Annulus.region → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hi : IsKnotLagrangian η γ w i) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {σ : SymplecticForm 𝓘(ℝ, E) X}
    (he : IsResolvedConifold η e σ)
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x (J x v) =
      complexStructure (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x v))
    {u : BareMap (∅ : Set X)} (hu : u.IsHolomorphic fun _ => J) (p : u.carrier) (s : ℝ) :
    conifoldFlow s (e (u.toFun p)) ∉ range i := by
  rintro ⟨m, hm⟩
  have h1 := mem_zeroSection_of_isHolomorphic he.isSmoothEmbedding.contMDiff
    he.isSmoothEmbedding.isEmbedding.injective he.range_eq.subset hJ hu p
  have h2 := hm ▸ hi.mem m
  exact h2.2 ⟨h2.1, (congrArg (Real.exp (s / 2) • ·) h1.2).trans (smul_zero _)⟩

end SkeinCount
