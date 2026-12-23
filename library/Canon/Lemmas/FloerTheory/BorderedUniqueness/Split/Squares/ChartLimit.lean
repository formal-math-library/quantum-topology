/-
Limits of triangles in one of the three charts.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Squares.Disc
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Squares.EndInput
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Squares.Removal

/-!
# The limit in a chart

Let triangles be tamed solutions in a chart for structures that eventually are those of a limit
near every point of the triangle but finitely many.  A continuous limit off the vertices solves
the limit equation in the chart and converges at its end.

## Main results

* `FloerTheory.BorderedUniqueness.exists_limit_chart`: the limit and its end.
-/

open Complex Set Metric Filter MeasureTheory FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {T₀ T₁ : Set X} {e : X → W} {K : Set X}
  {Tame : (∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) → Prop}
  (hsmall : ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (D : Set (ℝ × ℝ))
    (F : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (v : ℝ × ℝ → X),
    IsTamedSolution T₀ T₁ K Tame D F v →
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ ρ, closedBall z δ ⊆ D →
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ v) w‖ ^ 2) ≤ ENNReal.ofReal η)

include hsmall in
/-- **The limit in a chart** solves the limit equation and converges at the end. -/
theorem exists_limit_chart (T : IsStripTarget (E := E) T₀ T₁ e) (hK : IsClosed K) (r : Circle)
    {D : Set (ℝ × ℝ)}
    (havoid : ∀ p ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      discChart (r : ℂ) (p.1 + p.2 * I) ∈ puncturedTriangle)
    {J' : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hfam : IsLocalStructureFamily T₀ T₁ D
      fun (_ : Unit) (p : ℝ × ℝ) => J' (discChart (r : ℂ) (p.1 + p.2 * I)))
    (hJc : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∈ D → ∀ y ∈ (chartAt E x).target,
      Tendsto (fun a : ℕ × E => chartCoeff (chartAt E x)
          (fun q => J' (discChart (r : ℂ) (q.1 + q.2 * I))) (z, a.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x)
          (fun q => J' (discChart (r : ℂ) (q.1 + q.2 * I))) (z, y))))
    (hTame : ∀ z ∈ ball (0 : ℂ) 1, Tame (J' z))
    {J : ℕ → ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    (hv : ∀ n, IsTamedSolution T₀ T₁ K Tame D
      (fun p => J n (discChart (r : ℂ) (p.1 + p.2 * I)))
      (cornerForm (r : ℂ) (diskExtension (u n))))
    {A : ℝ} (hA : ∀ n, dirichletIntegral (e ∘ cornerForm (r : ℂ) (diskExtension (u n))) univ ≤
      ENNReal.ofReal A)
    {B : Set ℂ} (hB : B.Finite)
    (heq : ∀ z ∈ puncturedTriangle, z ∉ B →
      ∃ U ∈ 𝓝 z, ∀ᶠ n in atTop, ∀ y ∈ ball (0 : ℂ) 1 ∩ U, J n y = J' y)
    {f : ℂ → X} (hfc : ContinuousOn f puncturedTriangle)
    (hlim : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ puncturedTriangle →
      Tendsto (fun n => u n z) atTop (𝓝 (f z)))
    {σ R : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hwin : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ σ * z.2 → closedBall z 1 ⊆ D) :
    IsStripSolution T₀ T₁ (fun p => J' (discChart (r : ℂ) (p.1 + p.2 * I))) D
        (cornerForm (r : ℂ) f) ∧
      ∃ q ∈ T₀ ∩ T₁, ∀ ε > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R',
        dist (e (cornerForm (r : ℂ) f z)) (e q) < ε := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
  set π : ℝ × ℝ → ℂ := fun p => discChart (r : ℂ) (p.1 + p.2 * I)
  have hπc : ∀ p ∈ S, ContinuousAt π p := fun p hp =>
    (contDiffAt_discChart_coord hp.1).continuousAt
  have hπb : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), π p ∈ ball (0 : ℂ) 1 := fun p hp =>
    mem_ball_zero_iff.2 (norm_discChart_lt (Circle.norm_coe r) (by rw [re_coord]; exact hp.1))
  have hB' : {p ∈ S | π p ∈ B}.Finite := Set.Finite.of_finite_image
    (hB.subset (image_subset_iff.2 fun p hp => hp.2))
    ((injOn_discChart (Circle.coe_ne_zero r)).mono fun p hp => hp.1)
  have hgc : ContinuousOn (cornerForm (r : ℂ) f) (D ∩ S) :=
    hfc.comp (f := π) (fun p hp => (hπc p hp.2).continuousWithinAt) fun q hq => havoid q hq
  have hglim : ∀ p ∈ D ∩ S, Tendsto (fun n => cornerForm (r : ℂ) (diskExtension (u n)) p) atTop
      (𝓝 (cornerForm (r : ℂ) f p)) := fun p hp => by
    refine (hlim ⟨π p, (havoid p hp).1⟩ (havoid p hp)).congr fun n => ?_
    simp only [cornerForm]
    rw [diskExtension, dif_pos (havoid p hp).1]
  obtain ⟨hsol, hen⟩ := isStripSolution_limit_offFinite hsmall T (hv 0).solution.isOpen hfam hJc
    hv hA hB' (fun p hp => by
      have hpB : π p ∉ B := fun h => hp.1.2 ⟨hp.2, h⟩
      obtain ⟨U, hU, hev⟩ := heq _ (havoid p ⟨hp.1.1, hp.2⟩) hpB
      obtain ⟨s, hs, hsU⟩ := nhds_basis_closedBall.mem_iff.1 ((hπc p hp.2) hU)
      exact ⟨s, hs, hev.mono fun n hn y hy =>
        congrFun (hn _ ⟨hπb y hy.2, hsU hy.1⟩) _⟩) hgc hglim
  have hg : IsTamedSolution T₀ T₁ K Tame D (fun p => J' (π p)) (cornerForm (r : ℂ) f) :=
    ⟨hsol, (hv 0).isPreconnected, (hv 0).exists_edge, fun p hp =>
      hK.mem_of_tendsto (hglim p hp) (Eventually.of_forall fun n => (hv n).mem p hp),
      fun p hp => hTame _ (hπb p hp.2)⟩
  refine ⟨hsol, exists_end_of_tamedSolution hsmall T hfam hg hσ hwin ?_⟩
  refine ((hen _ (fun p hp => ⟨hwin p ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩ hp.2
    (mem_closedBall_self zero_le_one), hp.1, mem_univ _⟩)
    (measurableSet_Ioo.prod ?_)).trans_lt ENNReal.ofReal_lt_top).ne
  exact (isClosed_le continuous_const (continuous_const.mul continuous_id)).measurableSet

end FloerTheory.BorderedUniqueness

end
