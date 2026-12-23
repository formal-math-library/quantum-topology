/-
Along a link the linearisation has smooth coefficients up to a compact operator.
-/
import Canon.Lemmas.Gauge.NahmPole.KnotOperator
import Canon.Lemmas.Gauge.NahmPole.SmoothFredholm

/-!
# Smooth coefficients up to a compact operator along a link

At fields with the Nahm pole condition modified along a link the coefficient of order zero of `y L`
need not be smooth up to the faces.  The linearisation differs from that at other fields with the
same condition, at which all coefficients are smooth, by a compact operator between the doubly
weighted spaces.  So for every pair of weights both are Fredholm or none is.

## Main results

* `KapustinWitten.isCompactOperator_iterated_sub_of_eq_add`: the difference is compact.
* `KapustinWitten.exists_smooth_comparison_isFredholm_of_isKnotPole`: the comparison.
-/

open Set MeasureTheory FurtherTheorems.NahmPole
open scoped Manifold ContDiff Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)} {k : ℕ} {K : Fin k → Set W}

/-- **The linearisations at fields with the same pole differ by a compact operator** between the
doubly weighted spaces.  The hypothesis is the comparison of `y L` at both pairs of fields. -/
theorem isCompactOperator_iterated_sub_of_eq_add {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸] {G : Submonoid 𝔸}
    {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F F₁ : Fields P}
    (h : ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
      ∃ c : Coord → fieldValues G →L[ℝ] equationValues G, ContinuousOn c (domain φ) ∧
        (∀ z ∈ domain φ, z 3 = 0 → c z = 0) ∧
        ∀ u : Coord → fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → scaledLinearization g F φ i u z =
          scaledLinearization g F₁ φ i u z + c z (u z))
    {𝒰 : Atlas P o} {ρ : W → ℝ} {hρ : IsKnotDistance K ρ} {mu nu : ℝ}
    {T T₁ : IteratedEdgeSobolev 𝒰 hρ mu nu →L[ℝ] IteratedEdgeLebesgue 𝒰 hρ (mu - 1) (nu - 1)}
    (hT : IsIteratedLinearisationOn g F T) (hT₁ : IsIteratedLinearisationOn g F₁ T₁) :
    IsCompactOperator (T - T₁) := by
  obtain ⟨f, hf⟩ := exists_isLogWeight hρ (mu - nu)
  obtain ⟨e, he⟩ := exists_equiv_iteratedSobolev hρ hf 𝒰
  obtain ⟨e', he'⟩ := exists_equiv_iteratedLebesgue hρ hf 𝒰
  choose c hc hc₀ hL using fun d =>
    h (𝒰.chart d) (𝒰.isOrientedChart d) (𝒰.triv d) (𝒰.source_subset d)
  have hD : IsCompactOperator ((e' : _ →L[ℝ] EdgeLebesgue 𝒰 (nu - 1)).comp
      ((T - T₁).comp (e.symm : EdgeSobolev 𝒰 nu →L[ℝ] _))) := by
    refine isCompactOperator_of_norm_rep_le (fun d => (hc d).norm)
      (fun d z hz h0 => by rw [hc₀ d z hz h0, norm_zero]) fun w d => ?_
    filter_upwards [he (e.symm w) d, he' ((T - T₁) (e.symm w)) d, hT (e.symm w) d,
      hT₁ (e.symm w) d, Lp.coeFn_sub ((T (e.symm w)).1 d) ((T₁ (e.symm w)).1 d),
      w.isWeightedForm_rep.1.1 d, w.isWeightedForm_rep.2.1 d,
      ae_restrict_mem (𝒰.isOpen_region d).measurableSet] with z h1 h2 h3 h4 h5 h6 h7 hz
    set j := (e.symm w).rep d z
    set ε := Real.exp (-f (param (𝒰.chart d) z))
    have hε : 0 < ε := Real.exp_pos _
    rw [e.apply_symm_apply] at h1
    have hw : ((w.rep d z).1.1, (w.rep d z).2.1) = ε • (j.1.1, j.2.1) := by
      rw [h1]
      rfl
    have hj : (j.1.1, j.2.1) ∈ fieldValues G := by
      rw [← inv_smul_smul₀ hε.ne' (j.1.1, j.2.1), ← hw]
      exact (fieldValues G).smul_mem _ fun ν => ⟨h6.1 ν, h7.1 ν⟩
    have hv : ((T - T₁) (e.symm w)).rep d z =
        (T (e.symm w)).rep d z - (T₁ (e.symm w)).rep d z := by
      rw [IteratedEdgeLebesgue.rep, IteratedEdgeLebesgue.rep, IteratedEdgeLebesgue.rep, ← smul_sub]
      exact congrArg _ h5
    refine (congrArg norm h2).trans_le ?_
    rw [hv, h3, h4, hw, norm_smul, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (norm_smul_linearization_sub_le hz.2
      (fun u => hL d u z hz.1.1 hz.2) nu hj) (norm_nonneg _)
  have hE := (hD.clm_comp e'.symm.toContinuousLinearMap).comp_clm e.toContinuousLinearMap
  have he : (e'.symm.toContinuousLinearMap ∘ (e' : _ →L[ℝ] EdgeLebesgue 𝒰 (nu - 1)).comp
      ((T - T₁).comp (e.symm : EdgeSobolev 𝒰 nu →L[ℝ] _))) ∘ e.toContinuousLinearMap =
        ⇑(T - T₁) := funext fun u => by simp
  exact he ▸ hE

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- **Along a link the linearisation has smooth coefficients up to a compact operator.**  For fields
`F` on a compact manifold with the Nahm pole condition modified along a link there are fields `F₁`
with the same condition at which `y L` is elliptic in the iterated-edge calculus with all
coefficients smooth up to the faces.  Both linearisations have the same indicial roots and elliptic
weights, and between the doubly weighted spaces, for every pair of weights, they are bounded
operators that differ by a compact one, so that one of them is Fredholm exactly when the other
is. -/
theorem exists_smooth_comparison_isFredholm_of_isKnotPole
    (hG : Gauge.IsCompactSimpleUnitaryGroup G) (hK : IsBoundaryLink K) {t : Fin 3 → Matrix n n ℂ}
    {d : Fin k → (x : W) → TangentSpace (𝓡∂ 4) x} {H : Fin k → Matrix n n ℂ} {F : Fields P}
    (hpole : IsKnotPole g o t K d H F) :
    ∃ F₁ : Fields P, IsKnotPole g o t K d H F₁ ∧
      IsEllipticIteratedEdge P o (⋃ j, K j) (scaledLinearization g F₁) ∞ ∧
      (∀ x lam, IsIndicialRoot P o (scaledLinearization g F) x lam ↔
        IsIndicialRoot P o (scaledLinearization g F₁) x lam) ∧
      (∀ lam, IsEllipticWeight P o (scaledLinearization g F) lam ↔
        IsEllipticWeight P o (scaledLinearization g F₁) lam) ∧
      ∀ (𝒰 : Atlas P o) {ρ : W → ℝ} (hρ : IsKnotDistance K ρ) (mu nu : ℝ),
        ∃ T T₁ : IteratedEdgeSobolev 𝒰 hρ mu nu →L[ℝ] IteratedEdgeLebesgue 𝒰 hρ (mu - 1) (nu - 1),
          IsIteratedLinearisationOn g F T ∧ IsIteratedLinearisationOn g F₁ T₁ ∧
            IsCompactOperator (T - T₁) ∧ (T.IsFredholm ↔ T₁.IsFredholm) := by
  obtain ⟨F₁, hpole₁, hell, hadd, hroot, hweight⟩ := exists_smooth_comparison_of_isKnotPole hG hK
    hpole
  refine ⟨F₁, hpole₁, hell, hroot, hweight, fun 𝒰 ρ hρ mu nu => ?_⟩
  obtain ⟨T, hT⟩ := exists_isIteratedLinearisationOn_of_isKnotPole hG hpole 𝒰 hρ mu nu
  obtain ⟨T₁, hT₁⟩ := exists_isIteratedLinearisationOn_of_isKnotPole hG hpole₁ 𝒰 hρ mu nu
  have hC := isCompactOperator_iterated_sub_of_eq_add hadd hT hT₁
  obtain ⟨f, hf⟩ := exists_isLogWeight hρ (mu - nu)
  obtain ⟨e, -⟩ := exists_equiv_iteratedSobolev hρ hf 𝒰
  obtain ⟨e', -⟩ := exists_equiv_iteratedLebesgue hρ hf 𝒰
  have := (completeSpace_congr (e := e.toLinearEquiv.toEquiv) e.isUniformEmbedding).2 inferInstance
  have := (completeSpace_congr (e := e'.toLinearEquiv.toEquiv) e'.isUniformEmbedding).2
    inferInstance
  refine ⟨T, T₁, hT, hT₁, hC, fun h => ?_, fun h => ?_⟩
  · simpa using (FloerAnalysis.isFredholm_add_compact h (K := T₁ - T) (by simpa using hC.neg)).1
  · simpa using (FloerAnalysis.isFredholm_add_compact h hC).1

end KapustinWitten

end
