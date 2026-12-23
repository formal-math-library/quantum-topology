/-
Lemmas only: free regular paths and paths tamed by the metric of given data.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerApplications.Based.TR.PathSpace.Taming
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.Transfer

/-!
# Paths of an upper step

At a path whose free discs of index at most one are regular the free non-constant discs have
positive index; for a good right path this is so on the capped pieces with the circles of the node.
Near a path that a metric tames, the paths that are the complex structure on the same set are
tamed by it too.

## Main results

* `FloerTheory.BorderedUniqueness.exists_one_le_index_of_isFreeRegular`,
  `exists_one_le_index_of_isGoodRight`: the indices.
* `FloerTheory.BorderedUniqueness.eventually_isNearlySymmetricPathFor_of_isPath`: taming.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FarFloer.Based
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FloerTheory.BorderedUniqueness

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Positive index.**  At a free regular path of data a free non-constant disc has index at
least one. -/
theorem exists_one_le_index_of_isFreeRegular {D : BasedDiagram} (A : AnalyticData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hreg : IsFreeRegular D J) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hφ : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ)
    (hne : ∃ c c', u c ≠ u c') :
    ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ ν := by
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex φ
  refine ⟨μ, ?_, hμ⟩
  by_contra hlt
  have h := (TR.regular_moduli hp hp' (A.hasDiscIndex hp hp') (TR.hasSmoothDiscs A x y)
    (J := ⟨J, hJ⟩) (fun v hv => hreg x y φ μ (by omega) hφ hμ v hv.1 hv.2) hμ).1 (by omega)
  exact eq_empty_iff_forall_notMem.1 h u ⟨hu, hne⟩

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {Q : Set (GluedSurface L H)}
  {a : Fin H.genus → Circle → GluedSurface L H}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **At a good right path the free discs of the capped pieces have positive index.** -/
theorem exists_one_le_index_of_isGoodRight (h : IsRightNode L H Q a)
    {D : (i : Fin 2) → AnalyticData (cappedBased L h.diagram i)}
    {J : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus)}
    (hJ : IsGoodRight L h.diagram D J) (i : Fin 2)
    {g g' : SymmetricProductSpace (gluedBased L H).Surface H.genus}
    (hg : g ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a))
    (hg' : g' ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a))
    {φ : WhitneyClass (torus (range ∘ (cappedBased L H i).lower)) (torus (range ∘ a)) g g'}
    (hφ : IsWFree (range ∘ (cappedBased L H i).lower) (range ∘ a) (cappedBased L H i).w φ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (gluedBased L H).Surface H.genus)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin H.genus → ℂ) J (torus (range ∘ (cappedBased L H i).lower))
      (torus (range ∘ a)) g g' φ)
    (hne : ∃ c c', u c ≠ u c') :
    ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ (cappedBased L H i).lower) (range ∘ a) φ ν := by
  obtain ⟨hpath, hreg⟩ := hJ.2 i
  suffices key : ∀ B : Fin H.genus → Set (GluedSurface L H),
      B = range ∘ (cappedBased L h.diagram i).upper →
      g ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus B →
      g' ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus B →
      ∀ φ : WhitneyClass (torus (range ∘ (cappedBased L H i).lower)) (torus B) g g',
        IsWFree (range ∘ (cappedBased L H i).lower) B (cappedBased L H i).w φ →
        u ∈ moduliSpace 𝓘(ℝ, Fin H.genus → ℂ) J (torus (range ∘ (cappedBased L H i).lower))
          (torus B) g g' φ →
        ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ (cappedBased L H i).lower) B φ ν by
    exact key _ (funext fun k => (range_upper_cappedDiagram h i k).symm) hg hg' φ hφ hu
  rintro _ rfl hg hg' φ hφ hu
  exact exists_one_le_index_of_isFreeRegular (D := cappedBased L h.diagram i) (D i) hpath hreg
    (x := ⟨g, hg⟩) (y := ⟨g', hg'⟩) hφ hu hne

/-- **Taming is open.**  Near a path tamed by `g` the paths that are the complex structure on `V`
are tamed by `g`. -/
theorem eventually_isNearlySymmetricPathFor_of_isPath {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [CompactSpace S] {d : ℕ}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun q : S => TangentSpace 𝓘(ℝ, ℂ) q}
    (hVo : IsOpen V)
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀) :
    ∀ᶠ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) in 𝓝 J₀,
      IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, J s x v = Complex.I • v) →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J :=
  (eventually_nhdsWithin_iff.1
    (FloerAnalysis.eventually_isNearlySymmetricPathFor hVo hV hJ₀)).mono
      fun _ h h₁ h₂ => h (mem_smoothPaths_iff.2 ⟨h₁, h₂⟩)

end FloerTheory.BorderedUniqueness

end
