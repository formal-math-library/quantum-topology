/-
Charts of the spaces of orbits of regular discs of index two.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.DiagramOrbitChart
import Canon.Lemmas.FloerAnalysis.TR.ZeroRegular
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.RegularDisc
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Convergence

/-!
# Charts of the spaces of orbits in index two

When the discs of a class between two different common points are regular of index two, their
orbits under translation form a one-manifold.

## Main results

* `SeidelSmith.IsStraightPair.exists_orbitChart`: the charts on the line.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.GLUA
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : X}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- A disc between different points is not constant. -/
theorem IsDiscBetween.exists_ne (hu : IsDiscBetween Tα Tβ J x y u) (hxy : x ≠ y) :
    ∃ a b, u a ≠ u b :=
  ⟨⟨-Complex.I, by simp⟩, ⟨Complex.I, by simp⟩, by
    rwa [hu.isWhitneyDisk.1 _ rfl, hu.isWhitneyDisk.2.1 _ rfl]⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The members of a moduli space are the discs in the class. -/
theorem mem_moduliSpace_iff (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hx : x ∈ Tα ∩ Tβ)
    (hy : y ∈ Tα ∩ Tβ) {φ : WhitneyClass Tα Tβ x y} :
    u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ ↔
      ∃ h : IsDiscBetween Tα Tβ J x y u, Quot.mk _ ⟨u, h.isWhitneyDisk⟩ = φ :=
  ⟨fun ⟨_, h, hc, hh⟩ => ⟨⟨hx, hy, h, hh⟩, hc⟩,
    fun ⟨h, hc⟩ => ⟨hJ, h.isWhitneyDisk, hc, h.isHolomorphicDisk⟩⟩

/-- **Charts of the orbit space in index two.**  If the discs of the class `φ` between different
points are regular of index two, every point of `M(φ) / ℝ` has a chart on the line. -/
theorem IsStraightPair.exists_orbitChart (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) [TopologicalSpace.MetrizableSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hxy : x ≠ y)
    {φ : WhitneyClass Tα Tβ x y}
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ, IsRegularOfIndex p Tα Tβ J x y u 2)
    (m : UnparametrizedModuliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ) :
    ∃ θ : OpenPartialHomeomorph (UnparametrizedModuliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ) ℝ,
      m ∈ θ.source := by
  let := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨u₀, rfl⟩ := (GLUB.isOpenQuotientMap_mk (x := x) (y := y)).surjective m
  have hdisc := fun {u : C(closedBall (0 : ℂ) 1, X)} =>
    (mem_moduliSpace_iff (u := u) hJ.1 hx hy (φ := φ)).1
  have hsm := fun {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsDiscBetween Tα Tβ J x y u) =>
    hT.smooth_disc hJ hx hy hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨hd₀, hcls⟩ := hdisc u₀.2
  obtain ⟨Φ₀, Ψ₀, V₀, W₀, ρ₀, R₀, hD₀, ξ₁, hξ₁⟩ :=
    hT.exists_sectionChart hJ p hx hy hd₀.isWhitneyDisk hd₀.isHolomorphicDisk
  obtain ⟨Φ, Ψ, V, W, ρ, R, hD, ξ₀, hξ₀, r, hr, hsmall⟩ :=
    GLUB.exists_small_chart hD₀ hd₀.isWhitneyDisk (hsm hd₀).1 (hsm hd₀).2 hξ₁
  obtain ⟨hsurj, hfin, hdim⟩ := hreg u₀.1 u₀.2 _ _ _ _ _ _ hD ξ₀ hξ₀
  have hab := hT.isStripCoeff_const hJ hD (EuclideanSpace ℝ (Fin 0))
  have hdom : ((0 : EuclideanSpace ℝ (Fin 0)), ξ₀) ∈ TR.stripDomain univ ρ :=
    ⟨mem_univ _, hξ₀.1⟩
  refine GLUB.exists_chart_of_regular_disc hp hp' hJ.1
    (fun u hu => (hdisc hu).1.exists_ne hxy) (fun u hu => hsm (hdisc hu).1) hD hab hξ₀ hr hsmall
    (c := 0) ⟨IsDiscBetween.stripMap_eq_zero (F := fun _ : EuclideanSpace ℝ (Fin 0) => J) hD hJ.1
      hd₀ hξ₀, hsurj⟩ ?_ ?_
  · rw [(hasFDerivAt_stripMap_slice hp hp' hab hdom).fderiv]
    exact hdim
  · have hdom' : ∀ᶠ ξ : StripSections d p in 𝓝 ξ₀,
        ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈ TR.stripDomain (univ : Set _) ρ :=
      (Continuous.prodMk_right _).continuousAt.preimage_mem_nhds
        ((TR.isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds hdom)
    filter_upwards [hdom'] with ξ hξ h0
    obtain ⟨v, hv, hhol, hvξ⟩ := TR.exists_disc_of_stripMap_eq_zero
      (J := fun _ : EuclideanSpace ℝ (Fin 0) => J) hp hp' hD (c := 0) hJ.1 hx hy hξ.2 h0
    refine ⟨⟨v, hJ.1, hv, ?_, hhol⟩, hvξ⟩
    exact (GLUB.mk_eq_mk_of_isDiscChart (v := ⟨u₀.1, hd₀.isWhitneyDisk⟩) hD
      (TR.isBallSection_rep hp hp' hvξ.1) (TR.isBallSection_rep hp hp' hξ₀.1) hvξ.2 hξ₀.2).trans
      hcls

end SeidelSmith
