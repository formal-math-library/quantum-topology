/-
The complex structure of a marked surface as a field of endomorphisms.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.SphereFree.Precomposition
import Canon.Lemmas.FloerAnalysis.HS.CompositionLimit
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Complete
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.SmoothFamily

/-!
# Complex structures as fields of endomorphisms

The complex structure of a marked surface of `S` is a smooth field of endomorphisms on `S`.  Smooth
fields that converge do so with all derivatives of their coefficients in the charts.

## Main definition

* `FurtherNotions.IsStructure X j`: the field `j` is the complex structure of `X`.

## Main results

* `FurtherNotions.tendsto_iteratedFDerivWithin_coefficients`: the derivatives of the coefficients.
* `FurtherNotions.IsStructure.contDiffOn_coefficients`: smoothness.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
  FloerAnalysis.PathSpace FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherNotions

section Fields

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {ι : Type*} {l : Filter ι}

/-- Fields converge with all derivatives of their coefficients. -/
theorem tendsto_iteratedFDerivWithin_coefficients [FiniteDimensional ℝ E]
    {j : ι → EndomorphismField 𝓘(ℝ, E) X} {j₀ : EndomorphismField 𝓘(ℝ, E) X}
    (h : Tendsto j l (𝓝 j₀))
    (hj : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (fun _ => j i) x₀) (chartDomain E x₀))
    (hj₀ : ∀ x₀, ContDiffOn ℝ ∞ (coefficients (fun _ => j₀) x₀) (chartDomain E x₀)) (x₀ : X)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (k : ℕ) :
    Tendsto (fun p : ι × E => iteratedFDerivWithin ℝ k
        (fun y => coefficients (fun _ => j p.1) x₀ (0, y)) (extChartAt 𝓘(ℝ, E) x₀).target p.2)
      (l ×ˢ 𝓝[(extChartAt 𝓘(ℝ, E) x₀).target] z)
      (𝓝 (iteratedFDerivWithin ℝ k (fun y => coefficients (fun _ => j₀) x₀ (0, y))
        (extChartAt 𝓘(ℝ, E) x₀).target z)) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hu : UniqueDiffOn ℝ (extChartAt 𝓘(ℝ, E) x₀).target :=
    (isOpen_extChartAt_target x₀).uniqueDiffOn
  have hu' : UniqueDiffOn ℝ (chartDomain E x₀) :=
    (uniqueDiffOn_Icc zero_lt_one).prod hu
  have hi : ContDiffOn ℝ ∞ (fun y : E => ((0 : ℝ), y)) (extChartAt 𝓘(ℝ, E) x₀).target :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hm : MapsTo (fun y : E => ((0 : ℝ), y)) (extChartAt 𝓘(ℝ, E) x₀).target (chartDomain E x₀) :=
    fun y hy => ⟨⟨le_rfl, zero_le_one⟩, hy⟩
  have hc : @Continuous (EndomorphismField 𝓘(ℝ, E) X) (EndomorphismPath 𝓘(ℝ, E) X) _ _
      fun J _ => J := continuous_induced_dom
  have h' : @Tendsto ι (EndomorphismPath 𝓘(ℝ, E) X) (fun i _ => j i) l (𝓝 fun _ => j₀) :=
    (hc.tendsto j₀).comp h
  obtain ⟨ρ, hρ, hρT⟩ := nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x₀).mem_nhds hz)
  refine tendsto_iteratedFDerivWithin_comp (f := fun _ y => ((0 : ℝ), y))
    (g := fun i => coefficients (fun _ => j i) x₀) hu hu' (fun _ => hi) hi (fun i => hj i x₀)
    (hj₀ x₀) (fun _ => hm) hm hz (tendsto_iteratedFDerivWithin_self hu hi hz) (fun m => ?_) k
  refine tendsto_prod_nhdsWithin_of_tendstoUniformlyOn
    (K := Icc (0 : ℝ) 1 ×ˢ closedBall z ρ) ?_
    ((hj₀ x₀).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hu' _ (hm hz))
    (tendsto_nhds_iff.1 h' x₀ m _ (isCompact_Icc.prod (isCompact_closedBall z ρ))
      (prod_mono subset_rfl hρT))
  exact mem_of_superset (inter_mem_nhdsWithin _
    (prod_mem_nhds univ_mem (closedBall_mem_nhds z hρ))) fun q hq => ⟨hq.1.1, hq.2.2⟩

end Fields

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The field `j` is the complex structure of the marked surface `X`, read on `S`. -/
def IsStructure (X : MarkedSurface S) (j : EndomorphismField 𝓘(ℝ, ℂ) S) : Prop :=
  ∀ (p : S) (v : ℂ), (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map p (j p v)) =
    Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map p v)

variable [RiemannSurface S] {X : MarkedSurface S} {j : EndomorphismField 𝓘(ℝ, ℂ) S}

/-- The complex structure of a marked surface has smooth coefficients. -/
theorem IsStructure.contDiffOn_coefficients (h : IsStructure X j) (x₀ : S) :
    ContDiffOn ℝ ∞ (coefficients (fun _ => j) x₀) (chartDomain ℂ x₀) := by
  obtain ⟨K, hK, hKs⟩ := (X.isSurfaceFamily_const (univ : Set ℝ)).dependsSmoothly
  have hKj : ∀ (t : ℝ) z, K t z = j z := fun t z => ContinuousLinearMap.ext fun v =>
    (X.map.mfderivToContinuousLinearEquiv (by simp) z).injective
      ((hK t (mem_univ t) z (mem_univ z) v).trans (h z v).symm)
  simp only [hKj] at hKs
  exact HeegaardFloer.PathCoefficients.contDiffOn_coefficients
    (hKs.mono fun q _ => ⟨mem_univ _, mem_univ _⟩) x₀

/-- In a chart the coefficients of the complex structure are carried to multiplication by `i`. -/
theorem IsStructure.mfderiv_coefficients (h : IsStructure X j) (p₀ : S) {z : ℂ}
    (hz : z ∈ (chartAt ℂ p₀).target) (s : ℝ) (v : ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map ∘ (chartAt ℂ p₀).symm) z
      (coefficients (fun _ => j) p₀ (s, z) v)) =
    Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map ∘ (chartAt ℂ p₀).symm) z v) := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p₀).symm z :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := p₀)).contMDiffAt
      ((chartAt ℂ p₀).open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hc : ∀ w : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map ∘ (chartAt ℂ p₀).symm) z w) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map ((chartAt ℂ p₀).symm z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p₀).symm z w) := fun w =>
    DFunLike.congr_fun (mfderiv_comp z (X.map.mdifferentiable (by simp) _) hsymm) w
  have hz' : z ∈ (extChartAt 𝓘(ℝ, ℂ) p₀).target := by simpa using hz
  refine (hc _).trans (Eq.trans ?_ (congrArg (Complex.I * ·) (hc v)).symm)
  refine Eq.trans ?_ (h _ _)
  exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map ((chartAt ℂ p₀).symm z))
    (mfderiv_chart_symm_apply p₀ hz' _)

/-- The complex structure of the surface itself. -/
theorem isStructure_refl :
    IsStructure (.refl S) fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ := fun p v => by
  have h : ∀ w : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (MarkedSurface.refl S).map p w) = w :=
    fun w => by
      show (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : S → S) p w) = w
      rw [mfderiv_id]
      rfl
  exact (h _).trans (congrArg (Complex.I * ·) (h v)).symm

/-- In a chart the complex structure of the surface is multiplication by `i`. -/
theorem coefficients_I (p₀ : S) {z : ℂ} (hz : z ∈ (chartAt ℂ p₀).target) (s : ℝ) (v : ℂ) :
    coefficients (X := S) (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) p₀ (s, z) v =
      Complex.I * v := by
  obtain ⟨-, c, hc0, hc⟩ := MarkedSurface.exists_mfderiv_chart_symm p₀ hz
  have h := isStructure_refl.mfderiv_coefficients p₀ hz s v
  have hc' : ∀ w : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      ((MarkedSurface.refl S).map ∘ (chartAt ℂ p₀).symm) z w) = c * w := hc
  rw [hc', hc', mul_left_comm] at h
  exact mul_left_cancel₀ hc0 h

end FurtherNotions
