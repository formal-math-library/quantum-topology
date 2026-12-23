/-
The analytic theorem for twisted curves at one structure.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.EvenEnds
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.CountedCurves

/-!
# The ends of twisted curves at one structure

Let the spaces of embedded twisted curves of index zero and one have charts of their dimension,
those of index zero be sequentially compact, each end of a space of index one be an end, and every
sequence in it have a limit or run into an end.  Then the curves of index zero are finitely many in
each class, and the ends of the spaces of index one finitely and evenly many.

## Main results

* `BorderedFloer.Isotopy.finite_of_chart_of_limit`: finitely many curves of index zero.
* `BorderedFloer.Isotopy.TwistedDiagram.finite_ends`: finitely many ends.
* `BorderedFloer.Isotopy.TwistedDiagram.hasEvenEnds`: the theorem.
-/

open Set Filter Metric FloerAnalysis HeegaardFloer
open scoped Manifold Topology

noncomputable section

namespace BorderedFloer.Isotopy

/-- A sequentially compact space with charts to a point is finite. -/
theorem finite_of_chart_of_limit {M : Type*} [TopologicalSpace M]
    (hchart : ∀ w : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 0)), w ∈ Φ.source)
    (hlimit : ∀ w : ℕ → M, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p, Tendsto (w ∘ φ) atTop (𝓝 p)) :
    Finite M := by
  by_contra h
  rw [not_finite_iff_infinite] at h
  obtain ⟨φ, hφ, p, hp⟩ := hlimit (Infinite.natEmbedding M)
  obtain ⟨Φ, hΦ⟩ := hchart p
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hp (Φ.open_source.mem_nhds hΦ))
  exact (hφ N.lt_succ_self).ne ((Infinite.natEmbedding M).injective
    (Φ.injOn (hN N le_rfl) (hN (N + 1) N.le_succ) (Subsingleton.elim _ _)))

namespace TwistedDiagram

open Orbits (heights clock timed brokenNhd IsEnd IsEndAt)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {J : H.StructureFamily}
  {G : Type*} [MetricSpace G] {e : SymmetricProductSpace H.Surface H.genus → G} {V : Set H.Surface}

/-- **The ends are finitely many.** -/
theorem finite_ends
    (hlf : ∀ x y ρs, (countedCurves H.toAnalyticBorderedDiagram 1 (H.lowerOrbits J) x y ρs).Finite)
    (hmf : ∀ x y ρs, (countedCurves H.toAnalyticBorderedDiagram 0 (tautMaps H J) x y ρs).Finite)
    (huf : ∀ x y ρs,
      (countedCurves H.toAnalyticBorderedDiagram 1 (H.imageModuliSpace J) x y ρs).Finite)
    (x y : H.Generator) (n : H.Surface → ℤ) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    (H.lowerEnds J x y n ρs).Finite ∧ (H.upperEnds J x y n ρs).Finite ∧
      (H.joinEnds J x y n ρs).Finite ∧ (H.oddShuffleEnds J x y n ρs).Finite ∧
      (H.collisionEnds J x y n ρs).Finite := by
  have := finite_generators (H := H.toAnalyticBorderedDiagram)
  have hset : (⋃ l ∈ Iio ρs.length, ⋃ τ, (fun w => (l, τ, w)) ''
      countedCurves H.toAnalyticBorderedDiagram 0 (tautMaps H J) x y (ρs.set l τ)).Finite :=
    (finite_Iio _).biUnion fun l _ => finite_iUnion fun τ => (hmf _ _ _).image _
  refine ⟨((finite_Iic ρs.length).biUnion fun l _ => finite_iUnion fun a : H.Generator =>
      ((hlf x a (ρs.take l)).prod (hmf a y (ρs.drop l))).image fun p => (a, l, p.1, p.2)).subset ?_,
    ((finite_Iic ρs.length).biUnion fun l _ => finite_iUnion fun a : H.Generator =>
      ((hmf x a (ρs.take l)).prod (huf a y (ρs.drop l))).image fun p => (a, l, p.1, p.2)).subset ?_,
    hset.subset ?_, hset.subset ?_, ((finite_Iio ρs.length).biUnion fun l _ =>
      finite_iUnion fun τ => (hmf x y (ρs.take l ++ τ :: ρs.drop (l + 2))).image
        fun w => (l, w)).subset ?_⟩
  · rintro ⟨a, l, O₁, O₂⟩ ⟨hl, n₁, n₂, -, i₁, i₂, m₁, m₂⟩
    exact mem_biUnion hl (mem_iUnion.2 ⟨a, (O₁, O₂), ⟨⟨n₁, i₁, m₁⟩, n₂, i₂, m₂⟩, rfl⟩)
  · rintro ⟨a, l, O₁, O₂⟩ ⟨hl, n₁, n₂, -, i₁, i₂, m₁, m₂⟩
    exact mem_biUnion hl (mem_iUnion.2 ⟨a, (O₁, O₂), ⟨⟨n₁, i₁, m₁⟩, n₂, i₂, m₂⟩, rfl⟩)
  · rintro ⟨l, τ, w⟩ ⟨hl, -, i, m⟩
    exact mem_biUnion hl (mem_iUnion.2 ⟨τ, w, ⟨n, i, m⟩, rfl⟩)
  · rintro ⟨l, τ, w⟩ ⟨hl, -, i, m⟩
    exact mem_biUnion hl (mem_iUnion.2 ⟨τ, w, ⟨n, i, m⟩, rfl⟩)
  · rintro ⟨l, w⟩ ⟨hl, -, i, m⟩
    exact mem_biUnion (show l ∈ Iio ρs.length from Nat.lt_of_succ_lt hl)
      (mem_iUnion.2 ⟨_, w, ⟨n, i, m⟩, rfl⟩)

/-- **The analytic theorem at one structure.** -/
theorem hasEvenEnds (he : Topology.IsEmbedding e) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hadm : ∀ f, H.IsPeriodicDomain f → (∀ a ∈ H.endChart.source \ H.alphaSet, f a = 0) →
      (∀ a ∉ H.alphaSet ∪ H.betaSet ∪ H.twist.support, 0 ≤ f a) →
        ∀ a ∉ H.alphaSet ∪ H.betaSet, f a = 0)
    (hlf : ∀ x y ρs, (countedCurves H.toAnalyticBorderedDiagram 1 (H.lowerOrbits J) x y ρs).Finite)
    (huf : ∀ x y ρs,
      (countedCurves H.toAnalyticBorderedDiagram 1 (H.imageModuliSpace J) x y ρs).Finite)
    (hchart : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (m : ℕ), m = 0 ∨ m = 1 →
      H.embeddedIndex x y n ρs = m → ∀ w : tautMaps H J x y n ρs,
        ∃ Θ : OpenPartialHomeomorph (tautMaps H J x y n ρs) (EuclideanSpace ℝ (Fin m)),
          w ∈ Θ.source)
    (hcompact : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), (∀ ρ ∈ ρs, ρ.Nonempty) →
      IsStronglyBoundaryMonotone Z (H.occupied x) ρs → H.embeddedIndex x y n ρs = 0 →
      ∀ w : ℕ → tautMaps H J x y n ρs, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ p, Tendsto (w ∘ φ) atTop (𝓝 p))
    (hlower : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), H.embeddedIndex x y n ρs = 1 →
      ∀ a l v₁ v₂, H.IsLowerPair J x y n ρs a l v₁ v₂ →
        let _ := he.comapMetricSpace
        ∃ L, IsEnd (brokenNhd (timed (tautMaps H J x y n ρs)) (v₁.prodMk (heights 0 0))
          (v₂.prodMk (heights 0 1))) L)
    (hupper : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), H.embeddedIndex x y n ρs = 1 →
      ∀ a l v₁ v₂, H.IsUpperPair J x y n ρs a l v₁ v₂ →
        let _ := he.comapMetricSpace
        ∃ L, IsEnd (brokenNhd (timed (tautMaps H J x y n ρs)) (v₁.prodMk (heights 1 0))
          (v₂.prodMk (heights 1 1))) L)
    (heast : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), (∀ ρ ∈ ρs, ρ.Nonempty) →
      IsStronglyBoundaryMonotone Z (H.occupied x) ρs → H.embeddedIndex x y n ρs = 1 →
      ∀ v, H.IsEastMap J x y n ρs v →
        ∃ N L, IsEndAt (M := timed (tautMaps H J x y n ρs)) (v.prodMk clock) N L)
    (hbreak : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), (∀ ρ ∈ ρs, ρ.Nonempty) →
      IsStronglyBoundaryMonotone Z (H.occupied x) ρs → H.embeddedIndex x y n ρs = 1 →
      ∀ w : ℕ → tautMaps H J x y n ρs, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ p : tautMaps H J x y n ρs, Tendsto (fun j => (w (φ j)).1) atTop (𝓝 p.1)) ∨
      (∃ v, H.IsEastMap J x y n ρs v ∧ Tendsto (fun j => (w (φ j)).1) atTop (𝓝 v)) ∨
      ∃ (v : Fin 2 → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
        (Q : Fin 3 → SymmetricProductSpace H.Surface H.genus)
        (W : Fin 2 → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus) (c : ℕ → Fin 2 → ℝ),
        IsChainLimit (fun j z => e (stripForm (w (φ j)).1 z)) 2 (e ∘ Q) (fun i z => e (W i z)) c ∧
        (∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (v i) z = W i z) ∧
        (((∀ j, c j 1 = 0) ∧ ∃ a l, H.IsLowerPair J x y n ρs a l (v 0) (v 1)) ∨
          ((∀ j, c j 0 = 0) ∧ ∃ a l, H.IsUpperPair J x y n ρs a l (v 0) (v 1))))) :
    H.HasEvenEnds J := by
  have hfin : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), (∀ ρ ∈ ρs, ρ.Nonempty) →
      IsStronglyBoundaryMonotone Z (H.occupied x) ρs → H.embeddedIndex x y n ρs = 0 →
        (tautMaps H J x y n ρs).Finite := fun x y n ρs hne hm hi =>
    finite_coe_iff.1 (finite_of_chart_of_limit
      (hchart x y n ρs 0 (.inl rfl) (by exact_mod_cast hi)) (hcompact x y n ρs hne hm hi))
  intro x y n ρs hne hm
  refine ⟨hfin x y n ρs hne hm, fun hi => ?_⟩
  have hends := finite_ends hlf (finite_countedCurves hV hJ hadm hfin) huf x y n ρs
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := id hends
  refine ⟨hends, even_ends he hJ hm hne h₁ h₂ h₃ h₄ h₅ (fun w => ?_) (hlower x y n ρs hi)
    (hupper x y n ρs hi) (heast x y n ρs hne hm hi) (hbreak x y n ρs hne hm hi)⟩
  obtain ⟨Θ, hΘ⟩ := hchart x y n ρs 1 (.inr rfl) (by exact_mod_cast hi) w
  exact ⟨Θ.trans (EuclideanSpace.equiv (Fin 1) ℝ |>.toHomeomorph.trans
    (Homeomorph.funUnique (Fin 1) ℝ)).toOpenPartialHomeomorph, by simpa using hΘ⟩

end TwistedDiagram

end BorderedFloer.Isotopy
