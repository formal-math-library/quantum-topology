/-
The points of a disc on a Heegaard surface that are not in general position form a closed null set.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.GenericNeck
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.CrossedPoints
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HeegaardFloer.Invariance.SpinGeneratorsClosed

/-!
# Points in general position

A strongly admissible diagram with a generic path has finitely many discs of index one between the
generators of a `Spin^c` structure, up to translation.  So the points of a disc off the circles that
one of them does not cross transversally form a closed null set.

## Main results

* `FurtherProofs.FloerNaturality.exists_isClosed_isGeneralPosition`: the closed null set.
-/

open Set Metric MeasureTheory HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality FurtherTheory.FloerNaturality.Placement
open FloerAnalysis.AnalyticBridge (pointed data)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **Points in general position.**  The points of a closed disc off the circles which a disc of
index one between the generators of a `Spin^c` structure does not cross transversally form a closed
null set. -/
theorem exists_isClosed_isGeneralPosition {X : BasedThreeManifold}
    {D : AnalyticDiagram X.orientation} (hd : 0 < D.genus + 1 - 1) {s : X.SpinClass}
    (hadm : D.IsAdmissibleFor Flavour.minus s) {J : D.StructurePath} (hJ : J ∈ GenericPaths D)
    {z : OpenPartialHomeomorph D.Surface ℂ}
    (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface) (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hdisj : Disjoint (z.symm '' closedBall 0 1)
      ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)))) :
    ∃ B : Set ℂ, IsClosed B ∧ volume B = 0 ∧ ∀ a ∈ closedBall (0 : ℂ) 1, a ∉ B →
      ∀ (x y : D.spinGenerators s)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1.1 y.1.1),
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) φ μ ↔ μ = 1) →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1.1 y.1.1 φ, ∀ ζ ∈ closedBall (0 : ℂ) 1,
            (∃ p, SymmetricProductSpace.mk p = diskExtension u ζ ∧ ∃ k, p k = z.symm a) →
              ∃ ε : ℤ, IsTransverseCrossing SymmetricProductSpace.mk (z.symm a) u ζ ε := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  obtain ⟨J₀, ⟨-, -, hV, hdiag, -, -, -⟩, -⟩ := D.exists_isNearlySymmetric
  -- the discs of index one up to translation
  let T := Σ x y : D.spinGenerators s, Degeneration.Disc D.lower D.upper J x.1 y.1
  have hS := isClassClosed_spinGenerators' hd (D := D) s
  have hfin : ∀ x y : D.spinGenerators s, Finite (Degeneration.Disc D.lower D.upper J x.1 y.1) :=
    fun x y => (isLowRegular_of_mem_genericPaths hd hJ (D.spinGenerators s)).finite_disc
      (A := data D hd) (by norm_num) ENNReal.ofNat_ne_top hJ.1 rfl
      (fun x hx y h => (hS x y h).1 hx)
      (AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible (hd := hd)
        (hadm.1 (show (-1 : ℤ) < 0 by norm_num))
        (AnalyticBridge.hasIndexPairing D (subset_refl (D.spinGenerators s)))) x.2 y.2
  have : Finite T := inferInstance
  have hrep : ∀ t : T, ∃ u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) t.1.1.1 t.2.1.1.1 t.2.2.1.1,
      t.2.2.2.1 = {v | IsTranslate u v} := fun t => t.2.2.2.2
  choose rep hrep horb using hrep
  have hcirc : ∀ (c : Fin (D.genus + 1 - 1) → Circle → D.Surface) {q : D.SymProduct},
      q ∈ torus (range ∘ c) → ∀ w ∈ SymmetricProductSpace.points q, w ∈ ⋃ i, range (c i) := by
    rintro c - ⟨p, hp, rfl⟩ w hw
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hw
    exact mem_iUnion.2 ⟨k, hp k⟩
  have hbd : ∀ {x y : D.SymProduct} {φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x y}, ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y φ, ∀ ζ : closedBall (0 : ℂ) 1,
      ‖ζ.1‖ = 1 → ∀ a ∈ closedBall (0 : ℂ) 1, z.symm a ∉ SymmetricProductSpace.points (u ζ) :=
    fun u hu ζ hζ a ha hm => disjoint_left.1 hdisj (mem_image_of_mem _ ha) <|
      (le_total 0 ζ.1.re).imp (fun h => hcirc _ (hu.2.1.2.2.1 ζ hζ h) _ hm)
        fun h => hcirc _ (hu.2.1.2.2.2 ζ hζ h) _ hm
  choose B hB hB0 hBt using fun t => exists_isClosed_isTransverseCrossing hzm hz (hrep t).2.2.2.1
    (finite_diagonalPreimage hV hdiag (fun s hs => hJ.1.2.1 s hs)
      (D.disjoint_closure.mono_left subset_closure) (hrep t)) (hbd _ (hrep t))
  refine ⟨⋃ t, B t, isClosed_iUnion_of_finite hB, measure_iUnion_null hB0,
    fun a ha haB x y φ hφ u hu ζ hζ ⟨p, hp, k, hk⟩ => ?_⟩
  have hval : diskExtension u ζ = u ⟨ζ, hζ⟩ := dif_pos hζ
  have hmem : z.symm a ∈ SymmetricProductSpace.points (diskExtension u ζ) :=
    hp ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, hk⟩
  have hζb : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (lt_of_le_of_ne
    (mem_closedBall_zero_iff.1 hζ) fun h => hbd u hu ⟨ζ, hζ⟩ h a ha (hval ▸ hmem))
  -- the orbit of the disc
  let t : T := ⟨x, y, ⟨φ, (hφ 1).2 rfl⟩, {v | IsTranslate u v}, u, hu, rfl⟩
  have htr : IsTranslate (rep t) u :=
    show u ∈ {v | IsTranslate (rep t) v} from horb t ▸ IsTranslate.refl u
  obtain ⟨ζ', hζ', hval', hcross⟩ :=
    exists_isTransverseCrossing_of_isTranslate (q := SymmetricProductSpace.mk) htr hζb
  have hζ'' := ball_subset_closedBall hζ'
  obtain ⟨ε, hε⟩ := hBt t a ha (fun h => haB (mem_iUnion.2 ⟨t, h⟩)) ⟨ζ', hζ''⟩ (by
    rw [← show diskExtension (rep t) ζ' = rep t ⟨ζ', hζ''⟩ from dif_pos hζ'', ← hval']
    exact hmem)
  exact ⟨ε, hcross _ _ hε⟩

end FurtherProofs.FloerNaturality

end
