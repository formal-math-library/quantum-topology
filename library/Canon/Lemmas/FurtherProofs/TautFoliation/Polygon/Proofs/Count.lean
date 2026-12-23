/-
A polygon that is one region counts one near the complex structure.
-/
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Parity
import Canon.Lemmas.FurtherProofs.TautFoliation.Polygon.Proofs.Orbit
import Canon.Lemmas.FurtherProofs.TautFoliation.Polygon.Proofs.Persistence
import Canon.Lemmas.FurtherProofs.TautFoliation.Polygon.RegionIndex

/-!
# The count of a polygon that is one region

Let the domain of a polygon with `2 * n` corners be one region, with or without basepoints.  Below
it there is only the domain zero, so its orbit of discs at the complex structure persists: for every
path near the complex structure the classes with this domain have one orbit.

## Main results

* `FurtherProofs.TautFoliation.eventually_ncard_eq_one_of_isPolygonDomain`: the orbits.
* `FurtherProofs.TautFoliation.eventually_diskCount_eq_one_of_isPolygonDomain`: the count modulo
  two with conditions on the class.
-/

noncomputable section

namespace FurtherProofs.TautFoliation

open Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Cells
open scoped Manifold ContDiff ENNReal Topology

variable {D : PointedDiagram} (A : AnalyticData D) {x y : D.Generator} {f : D.Surface → ℤ} {n : ℕ}
  (hn : 0 < n) (h : IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) n x.1 y.1 f)
  (hoff : interior (closure {q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) | f q = 1}) ⊆
    offCurves (range ∘ D.lower) (range ∘ D.upper))

include hn h hoff

/-- Every class whose domain is a polygon that is one region has index one. -/
theorem isMaslovIndex_one_of_isPolygonDomain {p q : D.Generator}
    {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p.1 q.1}
    (hψ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f) :
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 := by
  obtain ⟨C, e, he, -, hm, -⟩ := (cellPair D).exists_polygonDisc_of_isEmptyPolygon h
  obtain ⟨p₀, j, hj, -⟩ : {p : (cellPair D).Crossing | (cellPair D).IsCorner f p}.Nonempty :=
    nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨ν, hν, -⟩ := (existsUnique_isMaslovIndex_and_index_formula_proved D p q ψ).1
  have h1 := (existsUnique_isMaslovIndex_and_index_formula_proved D p q ψ).2.2 ν f hν hψ
  have h2 := eulerMeasure_add_pointMeasure_eq_one he hoff ((cellPair D).cornerPoint_mem_off (p₀, j))
    hj p.2 q.2 ((cellPair D).hasDefect_of_isDomain hψ)
  exact (show ν = 1 by exact_mod_cast h1.trans h2) ▸ hν

/-- **The count of a polygon that is one region.** -/
theorem eventually_ncard_eq_one_of_isPolygonDomain :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
          (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
        unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard = 1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hJ₀ := A.isPath_complexStructurePath
  obtain ⟨hone, hreg⟩ := ncard_eq_one_and_isRegularDisc_of_isPolygonDomain A hp hp'
    (A.hasDiscIndex hp hp') hn h
  obtain ⟨C, e, he, -, hm, -⟩ := (cellPair D).exists_polygonDisc_of_isEmptyPolygon h
  obtain ⟨p₀, hp₀⟩ : {p : (cellPair D).Crossing | (cellPair D).IsCorner f p}.Nonempty :=
    nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨j, hj, -⟩ := id hp₀
  have hw := (cellPair D).cornerPoint_mem_off (p₀, j)
  refine eventually_ncard_eq_one A hJ₀
    (fun p hp => exists_mem_component_eq_zero he hoff hp₀ false hp)
    (fun p hp => exists_mem_component_eq_zero he hoff hp₀ true hp) ?_ hp hp'
    (fun ψ hψ => isMaslovIndex_one_of_isPolygonDomain hn h hoff hψ) hone hreg
  · intro p q χ hle v hv hne ν hν
    have hW : IsWhitneyDisk _ _ p q v := hv.2.choose
    set p' : D.Generator := ⟨p, (ends_mem_tori hW).1⟩
    set q' : D.Generator := ⟨q, (ends_mem_tori hW).2⟩
    obtain ⟨G, hG⟩ := exists_metric_forall_domain_nonneg_and_energy_le_proved D
    obtain ⟨g, hg, hpos, hconst⟩ := (hG A _ hJ₀ p' q' χ).1 v hv
    have hgc : (cellPair D).IsRegionConstant g :=
      CurvePair.isRegionConstant_of_isDomain (P := cellPair D) hg
    obtain ⟨φ, hφ⟩ := h.1
    have hgf : ∀ r ∈ (cellPair D).off, g r ≤ f r := fun r hr => by
      obtain ⟨z, hz, hzr, hfz⟩ := exists_marked_eq A (x := x) (y := y) hφ hr
      have := hle z hz _ ((hg z (connectedComponentIn_subset _ _ hzr) _).2 rfl)
      rwa [hfz, hgc r hr z hzr] at this
    have hw1 : f ((cellPair D).cornerPoint (p₀, j)) = 1 := hj
    have h0 := (image_ball_eq he hoff hw hw1).2
    -- below the polygon there are only two domains
    by_cases hzero : ∀ r ∈ (cellPair D).off, g r = 0
    · obtain ⟨z, z', hzz⟩ := hne
      exact absurd ((hconst hzero z).trans (hconst hzero z').symm) hzz
    push Not at hzero
    obtain ⟨r, hr, hr0⟩ := hzero
    have hrw : r ∈ (cellPair D).regionOf ((cellPair D).cornerPoint (p₀, j)) := by
      by_contra hrw
      exact hr0 (le_antisymm ((hgf r hr).trans (h0 r hr hrw).le) (hpos r hr))
    have heq : ∀ s ∈ (cellPair D).off, g s = f s := fun s hs => by
      by_cases hsw : s ∈ (cellPair D).regionOf ((cellPair D).cornerPoint (p₀, j))
      · have h1 := hgf _ hw
        have h2 := hpos r hr
        rw [hgc _ hw s hsw, he.const _ hw s hsw, hw1]
        rw [hgc _ hw r hrw] at h2 hr0
        omega
      · exact le_antisymm (hgf s hs) ((h0 s hs hsw).le.trans (hpos s hs))
    exact ((TR.existsUnique_isMaslovIndex χ).unique hν (isMaslovIndex_one_of_isPolygonDomain hn h
      hoff (p := p') (q := q') fun s hs n => (hg s hs n).trans (by rw [heq s hs]))).ge

/-- **The count with conditions on the class.**  For every path near the complex structure the
number of discs from `x` to `y` in the classes with a property is one, if the classes with the
domain of the polygon have this property and no other class with it has a non-negative domain. -/
theorem eventually_diskCount_eq_one_of_isPolygonDomain :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      ∀ Q : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 → Prop,
        (∀ φ, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f → Q φ) →
        (∀ φ g, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g →
          (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ g q) → Q φ →
          ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), g q = f q) →
        diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) K x.1 y.1 Q = 1 := by
  classical
  have hmem : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      A.IsPath K := eventually_mem_nhdsWithin
  obtain ⟨G, hG⟩ := exists_metric_forall_domain_nonneg_and_energy_le_proved D
  filter_upwards [eventually_ncard_eq_one_of_isPolygonDomain A hn h hoff, hmem]
    with K hone hK Q hQ hQ'
  obtain ⟨O, hO⟩ := ncard_eq_one.1 hone
  obtain ⟨φ₀, hφ₀, u₀, hu₀, rfl⟩ := mem_iUnion₂.1 (hO.ge (mem_singleton O))
  unfold diskCount
  refine (finsum_eq_single _ φ₀ fun φ hφ => ?_).trans ?_
  · split_ifs with hφQ
    · suffices h0 : unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ = ∅ by
        exact congrArg (fun s : Set (Set _) => (s.ncard : ZMod 2)) h0 |>.trans (by simp)
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨g, hg, hpos, -⟩ := (hG A K hK x y φ).1 u hu
      have hgf := hQ' φ g hg hpos hφQ.2
      have hφf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f := fun s hs n =>
        (hg s hs n).trans (by rw [hgf s hs])
      have horb : {v | IsTranslate u v} = {v | IsTranslate u₀ v} :=
        hO.le (mem_iUnion₂.2 ⟨φ, hφf, u, hu, rfl⟩)
      obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq
        ((Set.ext_iff.1 horb u₀).2 (IsTranslate.refl u₀))
      obtain ⟨-, hW, hcls, -⟩ := translate_mem_moduliSpace hu τ
      obtain ⟨-, hW', hcls', -⟩ := hu₀
      exact hφ (hcls.symm.trans hcls')
    · rfl
  · have h1 : unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ₀ = {{v | IsTranslate u₀ v}} :=
      Subset.antisymm (fun o ho => hO.le (mem_iUnion₂.2 ⟨φ₀, hφ₀, ho⟩))
        (singleton_subset_iff.2 ⟨u₀, hu₀, rfl⟩)
    refine (if_pos ⟨isMaslovIndex_one_of_isPolygonDomain hn h hoff hφ₀, hQ φ₀ hφ₀⟩).trans ?_
    exact congrArg (fun s : Set (Set _) => (s.ncard : ZMod 2)) h1 |>.trans (by simp)

end FurtherProofs.TautFoliation
