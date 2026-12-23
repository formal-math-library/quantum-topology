/-
A smooth curve of complex structures through a sequence of choices near a given one.
-/
import Canon.Lemmas.FurtherNotions.NearbyChoices.Proofs.Reading
import Canon.Lemmas.FurtherNotions.NearbyChoices.RelativeCurve

/-!
# Sequences of choices for one embedded diagram

A property of choices that fails arbitrarily close to a given choice fails along a sequence of
choices that converges to it and whose complex structures lie on a smooth curve.

## Main definition

* `FurtherNotions.smoothPairs D`: the pairs of smooth fields.

## Main results

* `FurtherNotions.isCountablyGenerated_nhdsWithin_smoothPairs`: they have countable bases of
  neighbourhoods.
* `FurtherNotions.exists_curve_of_frequently`: the curve.
-/

open scoped Manifold ContDiff
open Set Function Filter Topology HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
  FloerAnalysis.PathSpace FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality

noncomputable section

namespace FurtherNotions

section Countable

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

/-- Inducing maps pull countable bases of neighbourhoods back. -/
theorem isCountablyGenerated_nhdsWithin_preimage {f : α → β} (hf : IsInducing f) {s : Set β} {a : α}
    [(𝓝[s] (f a)).IsCountablyGenerated] : (𝓝[f ⁻¹' s] a).IsCountablyGenerated := by
  have h : 𝓝[f ⁻¹' s] a = comap f (𝓝[s] (f a)) := by
    simp only [nhdsWithin, hf.nhds_eq_comap, comap_inf, comap_principal]
  exact h ▸ inferInstance

/-- The paths of endomorphisms with smooth coefficients. -/
def smoothFamilies (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] : Set (EndomorphismPath 𝓘(ℝ, E) X) :=
  {J | ∀ x₀, ContDiffOn ℝ ∞ (coefficients J x₀) (chartDomain E x₀)}

/-- These have countable bases of neighbourhoods. -/
theorem isCountablyGenerated_nhdsWithin_smoothFamilies {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] [LindelofSpace X] {J : EndomorphismPath 𝓘(ℝ, E) X}
    (hJ : J ∈ smoothFamilies E X) : (𝓝[smoothFamilies E X] J).IsCountablyGenerated := by
  have h : smoothFamilies E X = smoothPaths E fun _ _ => univ :=
    Set.ext fun K => ⟨fun h => ⟨h, fun _ _ _ => mem_univ _⟩, fun h => h.1⟩
  rw [h] at hJ ⊢
  exact isCountablyGenerated_nhdsWithin_smoothPaths hJ

end Countable

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}

/-- The fields of a pair, as two paths. -/
def pathsOf (p : StructurePair D) : EndomorphismPath 𝓘(ℝ, ℂ) D.Surface ×
    EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) (distinctTuples D) :=
  (fun _ => p.1, p.2)

/-- The pairs have the topology of the two paths. -/
theorem isInducing_pathsOf : IsInducing (pathsOf (D := D)) :=
  (⟨rfl⟩ : @IsInducing (EndomorphismField 𝓘(ℝ, ℂ) D.Surface) (EndomorphismPath 𝓘(ℝ, ℂ) D.Surface)
    _ _ fun j _ => j).prodMap .id

variable (D) in
/-- The pairs of a smooth field on the surface and a smooth path on the tuples of distinct
points. -/
def smoothPairs : Set (StructurePair D) :=
  pathsOf ⁻¹' smoothFamilies ℂ D.Surface ×ˢ
    smoothFamilies (Fin (D.genus + 1 - 1) → ℂ) (distinctTuples D)

/-- The surface of a diagram is compact. -/
theorem compactSpace_surface (D : AnalyticDiagram X.orientation) : CompactSpace D.Surface :=
  INV.compactSpace_surface D.isDiagram

/-- **Smooth pairs have countable bases of neighbourhoods.** -/
theorem isCountablyGenerated_nhdsWithin_smoothPairs {p : StructurePair D} (hp : p ∈ smoothPairs D) :
    (𝓝[smoothPairs D] p).IsCountablyGenerated := by
  have := compactSpace_surface D
  have : CompactSpace D.SymProduct :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : SecondCountableTopology D.SymProduct :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin (D.genus + 1 - 1) → ℂ) D.SymProduct
  have h1 := isCountablyGenerated_nhdsWithin_smoothFamilies hp.1
  have h2 := isCountablyGenerated_nhdsWithin_smoothFamilies hp.2
  have h3 : (𝓝[smoothFamilies ℂ D.Surface ×ˢ
      smoothFamilies (Fin (D.genus + 1 - 1) → ℂ) (distinctTuples D)]
        (pathsOf p)).IsCountablyGenerated := by
    rw [← Prod.mk.eta (p := pathsOf p), nhdsWithin_prod_eq]
    infer_instance
  exact isCountablyGenerated_nhdsWithin_preimage isInducing_pathsOf

variable {E : AnalyticDiagram X.orientation} {K : E.StructurePath}

/-- The path on the marked surface is one of almost complex structures. -/
theorem isAlmostComplexPath_markedPath {i : D.Surface ≃ₜ E.Surface}
    {F : D.SymProduct → E.SymProduct} (hA : AgreeUpToStructure D E i F)
    (hK : IsAlmostComplexPath 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) K) :
    IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) (markedPath hA K) := by
  obtain ⟨g, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := E
  obtain rfl : g = D.genus := hA.1.1
  exact hK

/-- The pair of a choice is smooth. -/
theorem mem_smoothPairs_of_isChoice {p : StructurePair D} (h : IsChoice D p E K) :
    p ∈ smoothPairs D := by
  obtain ⟨hK, i, F, hA, h'⟩ := h
  have hr := (isChoice_iff_reads hA hK p).1 ⟨hK, i, F, hA, h'⟩
  exact ⟨hr.1.contDiffOn_coefficients, hr.contDiffOn (isAlmostComplexPath_markedPath hA hK.1)⟩

/-- **A smooth curve through a sequence of choices.**  If choices with a property are arbitrarily
close to a given choice, then such choices converge to it whose complex structures are on a smooth
curve of marked surfaces. -/
theorem exists_curve_of_frequently {p₀ : StructurePair D} {E₀ : AnalyticDiagram X.orientation}
    {K₀ : E₀.StructurePath} {i₀ : D.Surface ≃ₜ E₀.Surface} {F₀ : D.SymProduct → E₀.SymProduct}
    (hA₀ : AgreeUpToStructure D E₀ i₀ F₀) (h₀ : IsChoice D p₀ E₀ K₀)
    {Q : StructurePair D → ∀ E : AnalyticDiagram X.orientation, E.StructurePath → Prop}
    (h : ∃ᶠ p in 𝓝 p₀, ∃ E K, IsChoice D p E K ∧ Q p E K) :
    ∃ (Z : ℝ → MarkedSurface D.Surface) (p : ℕ → StructurePair D)
      (E : ℕ → AnalyticDiagram X.orientation) (K : ∀ n, (E n).StructurePath)
      (i : ∀ n, D.Surface ≃ₜ (E n).Surface) (F : ∀ n, D.SymProduct → (E n).SymProduct)
      (hA : ∀ n, AgreeUpToStructure D (E n) (i n) (F n)),
      IsSurfaceFamily univ (fun t => (Z t).map) ∧ Z 0 = markedSurface hA₀ ∧
        (∀ n : ℕ, Z (2⁻¹ ^ n) = markedSurface (hA n)) ∧ Tendsto p atTop (𝓝 p₀) ∧
          ∀ n, IsChoice D (p n) (E n) (K n) ∧ Q (p n) (E n) (K n) := by
  have := compactSpace_surface D
  have := isCountablyGenerated_nhdsWithin_smoothPairs (mem_smoothPairs_of_isChoice h₀)
  have h' : ∃ᶠ p in 𝓝[smoothPairs D] p₀, ∃ E K, IsChoice D p E K ∧ Q p E K := by
    refine frequently_nhdsWithin_iff.2 (h.mono fun p hp => ⟨hp, ?_⟩)
    obtain ⟨E, K, hc, -⟩ := hp
    exact mem_smoothPairs_of_isChoice hc
  obtain ⟨p, hp, hq⟩ := exists_seq_forall_of_frequently h'
  choose E K hc hQ using hq
  choose hK i F hA hr using fun n => hc n
  have hlim : Tendsto p atTop (𝓝 p₀) := hp.mono_right nhdsWithin_le_nhds
  obtain ⟨φ, Z, hφ, hZ, hZ0, hZi⟩ := exists_curve_of_tendsto (X := fun n => markedSurface (hA n))
    (j := fun n => (p n).1) (fun n => ((isChoice_iff_reads (hA n) (hK n) (p n)).1 (hc n)).1)
    ((isChoice_iff_reads hA₀ h₀.1 p₀).1 h₀).1 ((continuous_fst.tendsto p₀).comp hlim)
  exact ⟨Z, fun n => p (φ n), fun n => E (φ n), fun n => K (φ n), fun n => i (φ n),
    fun n => F (φ n), fun n => hA (φ n), hZ, hZ0, hZi, hlim.comp hφ.tendsto_atTop,
    fun n => ⟨hc _, hQ _⟩⟩

end FurtherNotions
