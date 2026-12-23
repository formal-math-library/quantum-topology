/-
The Fredholm property of the linearisation at a Nahm pole from a model of the Lie algebra.
-/
import Canon.Gauge.NahmPole.EdgeSobolev
import Canon.Lemmas.Analysis.NahmPole.FredholmDual
import Canon.Lemmas.FloerAnalysis.CR.FredholmLocalisation
import Canon.Lemmas.Gauge.NahmPole.AdaptedAtlas
import Canon.Lemmas.Gauge.NahmPole.Annihilator.Estimate
import Canon.Lemmas.Gauge.NahmPole.Complete
import Canon.Lemmas.Gauge.NahmPole.Forward.Estimate
import Canon.Lemmas.Gauge.NahmPole.Operator
import Canon.Lemmas.Gauge.NahmPole.Refine.Equiv
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# The Fredholm property from a model of the Lie algebra

The linearisation at fields with a Nahm pole is Fredholm on every atlas for the weights of
`(-1/2, 3/2)` as soon as the span of the Lie algebra carries an inner product for which the triple
acts by skew operators with Casimir at least two.  On a manifold without boundary it is Fredholm for
every weight.

## Main results

* `FurtherTheorems.NahmPole.isFredholm_of_model`: the Fredholm property.
* `FurtherTheorems.NahmPole.isFredholm_of_span_eq_bot`: the case of a finite group.
-/

open MeasureTheory NahmPole KapustinWitten
open scoped Manifold ContDiff Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.NahmPole

/-- **The Fredholm property from a model.**  An atlas is exchanged for one made of charts of the
boundary condition near the boundary and interior charts.  There the model at the pole gives a
collar inequality for `|λ - 1/2| < 1`; with Gårding's inequality in the interior and Rellich
compactness it bounds an element by its image and a compact term, and, through the adjoint system,
a functional vanishing on the range by a compact term. -/
theorem isFredholm_of_model {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸] {G : Submonoid 𝔸} {t : Fin 3 → 𝔸}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V} {cl : Fin 3 → V →ₗ[ℝ] V}
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a)
    (hskew : ∀ a p q, ⟪cl a p, q⟫ = -⟪p, cl a q⟫) (htr : IsTriple cl)
    (hC : ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir cl p⟫)
    {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {o : Manifold.Orientation (𝓡∂ 4) W} {P : Gauge.MatrixBundle (𝓡∂ 4) W G} {F : Fields P}
    (hpole : IsNahmPole g o t F) {𝒰 : Atlas P o} {lam : ℝ}
    (hlam : ((𝓡∂ 4).boundary W).Nonempty → lam ∈ Set.Ioo (-(1 / 2) : ℝ) (3 / 2))
    {T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)} (hT : IsLinearisationOn g F T) :
    T.IsFredholm := by
  obtain ⟨Q, hQ⟩ : ∃ Q : PoleCover g o t F,
      Fin Q.size → lam ∈ Set.Ioo (-(1 / 2) : ℝ) (3 / 2) := by
    by_cases h : ((𝓡∂ 4).boundary W).Nonempty
    · obtain ⟨Q⟩ := nonempty_poleCover hpole
      exact ⟨Q, fun _ => hlam h⟩
    · obtain ⟨ε, hε, -⟩ := hpole.2
      exact ⟨⟨ε, hε, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0,
        fun j => j.elim0, fun j => j.elim0, fun x hx => absurd ⟨x, hx⟩ h⟩, Fin.elim0⟩
  let L : ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ
      ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨δ₁, hδ₁, forward⟩ := exists_forward_estimate_of_model hinc hproj hlie hcl hskew htr hC L Q
    hQ
  obtain ⟨δ₂, hδ₂, annihilator⟩ := exists_annihilator_estimate_of_model Q hQ hinc hproj hlie
    hskew htr hC hcl
  have hpos : ∀ j, 0 < min (δ₁ j) (δ₂ j) := fun j => lt_min (hδ₁ j) (hδ₂ j)
  obtain ⟨A⟩ := Q.nonempty_adaptedAtlas _ hpos
  obtain ⟨e, e', hee'⟩ := exists_equiv_atlas 𝒰 A.atlas lam
  have hT' := hee' g F T hT
  set T' := e'.toContinuousLinearMap.comp
    (T.comp (e.symm : EdgeSobolev A.atlas lam →L[ℝ] EdgeSobolev 𝒰 lam))
  obtain ⟨K, hK, C, hC⟩ := forward _ (fun j => min_le_left _ _) A T' hT'
  obtain ⟨Z', _, _, S, hS, K', hK', C', hC'⟩ :=
    annihilator _ hpos (fun j => min_le_right _ _) A T' hT'
  have hF : T'.IsFredholm :=
    NahmPole.isFredholm_of_annihilator_estimate T' K hK hC S hS K' hK' hC'
  have h := (FloerAnalysis.isFredholm_equiv_comp hF e e'.symm).1
  convert h using 1
  ext1 f
  simp [T']

/-- The linearisation is Fredholm where the Lie algebra is zero, as the weighted spaces are. -/
theorem isFredholm_of_span_eq_bot {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {G : Submonoid 𝔸} (h : Submodule.span ℝ (Gauge.lieAlgebra G) = ⊥)
    {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
    {P : Gauge.MatrixBundle (𝓡∂ 4) W G} {𝒰 : Atlas P o} {lam : ℝ}
    (T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)) : T.IsFredholm := by
  have h1 : ∀ f : EdgeSobolev 𝒰 lam, f = 0 := by
    rintro ⟨f, j, hj, h1, h2⟩
    refine Subtype.ext (funext fun c => (Lp.eq_zero_iff_ae_eq_zero).2 ?_)
    filter_upwards [hj c, h1.1 c, h2.1 c] with z hz hz1 hz2
    simp only [h, Submodule.mem_bot] at hz1 hz2
    rw [hz]
    exact Prod.ext (Prod.ext (funext hz1.1) (funext₂ hz1.2))
      (Prod.ext (funext hz2.1) (funext₂ hz2.2))
  have h2 : ∀ f : EdgeLebesgue 𝒰 (lam - 1), f = 0 := by
    rintro ⟨f, j, hj, h1⟩
    refine Subtype.ext (funext fun c => (Lp.eq_zero_iff_ae_eq_zero).2 ?_)
    filter_upwards [hj c, h1.1 c] with z hz hz1
    simp only [h, Submodule.mem_bot] at hz1
    rw [hz]
    exact Prod.ext (funext₂ fun μ ν => (hz1.1 μ ν).2) (Prod.ext hz1.2.1 hz1.2.2)
  exact FloerAnalysis.isFredholm_equiv (.equivOfInverse T 0 (fun f => (h1 _).trans (h1 f).symm)
    fun f => (h2 _).trans (h2 f).symm)

end FurtherTheorems.NahmPole
