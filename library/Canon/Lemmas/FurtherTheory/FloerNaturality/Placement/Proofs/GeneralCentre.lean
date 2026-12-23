/-
Almost every point of a disc on a Heegaard surface is in general position for a connected sum.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.CrossingValues
import Canon.Lemmas.FloerTheory.Naturality.Proofs.StabilisationFinite
import Canon.Lemmas.FloerTheory.Naturality.StageEdges.Interpolation

/-!
# Centres in general position

A strongly admissible diagram with a generic path has countably many discs of index one, up to
translation, between the generators of a `Spin^c` structure. So almost every point of a disc that
misses the circles is crossed transversally by all of them, and it can be chosen off any countable
set.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_generalCentre`.
-/

noncomputable section

open Set Metric Filter Function MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality.Placement

/-- **A centre in general position.** -/
theorem exists_generalCentre {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} (hadm : D.IsAdmissibleFor Flavour.minus s)
    {J : D.StructurePath} (hJ : J ∈ FloerAnalysis.GenericPaths D)
    {z : OpenPartialHomeomorph D.Surface ℂ}
    (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface) (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hdisj : Disjoint (z.symm '' closedBall 0 1)
      ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i))))
    {F : Set D.Surface} (hF : F.Countable) :
    ∃ a : ℂ, ‖a‖ < 1 ∧ z.symm a ∉ F ∧ ∀ (x y : D.spinGenerators s)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1.1 y.1.1),
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) φ μ ↔ μ = 1) →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1.1 y.1.1 φ,
        ∀ ζ ∈ closedBall (0 : ℂ) 1,
          (∃ p, SymmetricProductSpace.mk p = diskExtension u ζ ∧ ∃ k, p k = z.symm a) →
            ∃ ε : ℤ, IsTransverseCrossing SymmetricProductSpace.mk (z.symm a) u ζ ε := by
  classical
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  obtain ⟨J₀, ⟨-, hBoff, hV, hdiag, -, -, -⟩, -⟩ := D.exists_isNearlySymmetric
  -- the discs of index one up to translation
  let T := Σ (x y : D.spinGenerators s) (n : ℤ),
    DiscLevels.LevelDisc D.lower D.upper D.basepoint J x.1 y.1 n
  have hT : ∀ (x y : D.spinGenerators s) (n : ℤ),
      Finite (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x.1 y.1 n) :=
    FloerTheory.NaturalityStabilisation.finite_levelDisc hadm hJ
  have : Countable T := inferInstance
  have hrep : ∀ t : T, ∃ u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) t.1.1.1 t.2.1.1.1 t.2.2.2.1.1.1,
      t.2.2.2.1.2.1 = {v | IsTranslate u v} := fun t => t.2.2.2.1.2.2
  choose rep hrep horb using hrep
  let bad : T → Set ℂ := fun t => {a ∈ z.target | ∃ ζ ∈ ball (0 : ℂ) 1,
    z.symm a ∈ SymmetricProductSpace.points (diskExtension (rep t) ζ) ∧
    ¬ ∃ ε, IsTransverseCrossing SymmetricProductSpace.mk (z.symm a) (rep t) ζ ε}
  have hnull : volume (z '' F ∪ ⋃ t, bad t) = 0 :=
    measure_union_null ((hF.image z).measure_zero volume) (measure_iUnion_null fun t =>
      volume_badValues hzm (hrep t).2.2.2.1 (finite_diagonalPreimage hV hdiag
        (fun s hs => hJ.1.2.1 s hs) (D.disjoint_closure.mono_left subset_closure) (hrep t)))
  obtain ⟨a, ha, han⟩ : ∃ a ∈ ball (0 : ℂ) 1, a ∉ z '' F ∪ ⋃ t, bad t := by
    by_contra! h
    exact (isOpen_ball.measure_pos volume ⟨0, mem_ball_self one_pos⟩).ne'
      (measure_mono_null h hnull)
  have hat : a ∈ z.target := hz (ball_subset_closedBall ha)
  rw [mem_union, not_or] at han
  refine ⟨a, mem_ball_zero_iff.1 ha, fun h => han.1 ⟨_, h, z.right_inv hat⟩,
    fun x y φ hφ u hu ζ hζ ⟨p, hp, k, hk⟩ => ?_⟩
  have hmem : z.symm a ∈ SymmetricProductSpace.points (diskExtension u ζ) :=
    hp ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, hk⟩
  have hoff : z.symm a ∉ (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) :=
    disjoint_left.1 hdisj (mem_image_of_mem _ (ball_subset_closedBall ha))
  have hcirc : ∀ c : Fin (D.genus + 1 - 1) → Circle → D.Surface,
      diskExtension u ζ ∈ torus (range ∘ c) → z.symm a ∈ ⋃ i, range (c i) := fun c hc => by
    obtain ⟨p', hp', he⟩ := hc
    obtain ⟨k', hk'⟩ := SymmetricProductSpace.mem_points_mk.1 (he ▸ hmem)
    exact mem_iUnion.2 ⟨k', hk' ▸ hp' k'⟩
  -- the crossing is inside the disc
  have hζb : ζ ∈ ball (0 : ℂ) 1 := by
    refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hζ) fun h1 => hoff ?_)
    have hval : diskExtension u ζ = u ⟨ζ, hζ⟩ := dif_pos hζ
    rcases le_total 0 ζ.re with hre | hre
    · exact Or.inl (hcirc _ (hval ▸ hu.2.1.2.2.1 ⟨ζ, hζ⟩ h1 hre))
    · exact Or.inr (hcirc _ (hval ▸ hu.2.1.2.2.2 ⟨ζ, hζ⟩ h1 hre))
  -- the orbit of the disc
  obtain ⟨n, hn, -⟩ := Degeneration.existsUnique_mult (α := D.lower) (β := D.upper)
    (x := x.1) (y := y.1) φ (p := D.basepoint) (by
      have h := disjoint_left.1 hBoff D.basepoint_mem_marked
      simpa [offCurves, curveUnion, forall_and] using h)
  let t : T := ⟨x, y, n, ⟨⟨⟨φ, (hφ 1).2 rfl⟩, ⟨{v | IsTranslate u v}, u, hu, rfl⟩⟩, hn⟩⟩
  have htr : IsTranslate (rep t) u :=
    show u ∈ {v | IsTranslate (rep t) v} from (horb t) ▸ IsTranslate.refl u
  obtain ⟨ζ', hζ', hval, hcross⟩ :=
    exists_isTransverseCrossing_of_isTranslate (q := SymmetricProductSpace.mk) htr hζb
  by_contra hn
  refine han.2 (mem_iUnion.2 ⟨t, hat, ζ', hζ', hval ▸ hmem, fun ⟨ε, hε⟩ => hn ⟨ε, hcross _ _ hε⟩⟩)

end FurtherTheory.FloerNaturality.Placement

end
