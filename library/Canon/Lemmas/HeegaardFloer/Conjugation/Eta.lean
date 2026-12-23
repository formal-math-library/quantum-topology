/-
The map `η` between the complexes of conjugate vertices is an isomorphism of complexes.
-/
import Canon.Lemmas.HeegaardFloer.ComplexTransport
import Canon.Lemmas.HeegaardFloer.Conjugation.Count
import Canon.Lemmas.HeegaardFloer.Conjugation.Matching

/-!
# `η` is an isomorphism of Floer complexes

At conjugate vertices the holomorphic disks from `x` to `y` are, reflected, those from the image
of `x` to the image of `y`, with the same indices and multiplicities, so the relabelling `η` of
generators commutes with the differentials as well as with `U`.

## Main results

* `HeegaardFloer.IsConjugateDiagram.levelCount_eq`: the coefficients of conjugate diagrams.
* `FloerAnalysis.FloerVertex.IsConjugate.isEquivariantChainMap_conjugationIso`: `η` is an
  equivariant chain map.
-/

open scoped Manifold ContDiff
open HeegaardFloer

namespace HeegaardFloer

namespace Conjugation

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d d' : ℕ}
  {h : S ≃ₜ S'}

/-- The coefficients between tuples carried by an antiholomorphic homeomorphism agree, for paths
intertwined by any map that carries every tuple to its image. -/
theorem levelCount_carries (hd : d = d') (hh : IsAntiBiholomorphic h) {a b : Fin d → Set S}
    {a' b' : Fin d' → Set S'} (τ σ : Fin d' ≃ Fin d) (hτ : ∀ i, a' i = h '' b (τ i))
    (hσ : ∀ i, b' i = h '' a (σ i)) (hac : ∀ i, IsClosed (a i)) (hbc : ∀ i, IsClosed (b i))
    (had : Pairwise fun i j => Disjoint (a i) (a j))
    (hbd : Pairwise fun i j => Disjoint (b i) (b j)) (z : S)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J' : ℝ → ∀ x : SymmetricProductSpace S' d',
      TangentSpace 𝓘(ℝ, Fin d' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d' → ℂ) x}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d' → ℂ) J')
    (hJJ' : FloerAnalysis.IntertwinesPaths h J fun r x => -J' (1 - r) x)
    {x y : SymmetricProductSpace S d} {x' y' : SymmetricProductSpace S' d'}
    (hx : FloerAnalysis.Carries h x x') (hy : FloerAnalysis.Carries h y y') (n : ℤ) :
    levelCount SymmetricProductSpace.mk a' b' (h z) J' x' y' n =
      levelCount SymmetricProductSpace.mk a b z J x y n := by
  subst hd
  obtain rfl := (carries_iff_eq h x x').1 hx
  obtain rfl := (carries_iff_eq h y y').1 hy
  obtain ⟨F, hF, hFJ⟩ := hJJ'
  obtain rfl : F = symHomeomorph h d := funext fun t => ((carries_iff_eq h t (F t)).1 (hF t)).symm
  exact levelCount_symHomeomorph ⟨hh, ⟨τ, hτ⟩, ⟨σ, hσ⟩, hac, hbc, had, hbd⟩ z hJ hJ'
    (fun r hr p v => hFJ r hr p v) x y n

end Conjugation

namespace IsConjugateDiagram

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D D' : AnalyticDiagram o} {h : D.Surface ≃ₜ D'.Surface}

/-- The identification of the surfaces of conjugate diagrams is antiholomorphic both ways. -/
theorem isAntiBiholomorphic (hh : IsConjugateDiagram D D' h) :
    Conjugation.IsAntiBiholomorphic h :=
  ⟨hh.2.2.2.2.1, fun p => (hh.bijective_mfderiv p).1⟩

/-- A curve of one diagram is the image of the curve of the other with the same image in the
manifold. -/
theorem range_eq_image (hh : IsConjugateDiagram D D' h) {c : Circle → D.Surface}
    {c' : Circle → D'.Surface}
    (e : Set.range (D'.inclusion ∘ c') = Set.range (D.inclusion ∘ c)) :
    Set.range c' = h '' Set.range c := by
  apply Set.image_injective.2 D'.isDiagram.complexStructure.isEmbedding.injective
  rw [← Set.image_comp, ← Set.range_comp, ← Set.range_comp, hh.2.2.2.1]
  exact e

/-- **The coefficients of the differentials of conjugate diagrams agree** at the generators that
the identification of the surfaces matches, for conjugate paths. -/
theorem levelCount_eq (hh : IsConjugateDiagram D D' h) {J : D.StructurePath}
    {J' : D'.StructurePath}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J)
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) J')
    (hJJ' : FloerAnalysis.IntertwinesPaths h J fun r x => -J' (1 - r) x)
    {x y : D.SymProduct} {x' y' : D'.SymProduct}
    (hx : FloerAnalysis.Carries h x x') (hy : FloerAnalysis.Carries h y y') (n : ℤ) :
    levelCount SymmetricProductSpace.mk (Set.range ∘ D'.lower) (Set.range ∘ D'.upper) D'.basepoint
        J' x' y' n =
      levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint
        J x y n := by
  obtain ⟨τ, hτ⟩ := hh.exists_lower_equiv
  obtain ⟨σ, hσ⟩ := hh.exists_upper_equiv
  have hι := D.isDiagram.complexStructure.isEmbedding
  have hclosed : ∀ c : Circle → D.Surface, Continuous (D.inclusion ∘ c) →
      IsClosed (Set.range c) := fun c hc =>
    ((isCompact_range (hι.continuous_iff.2 hc)).isClosed)
  have hdisj : ∀ c c' : Circle → D.Surface,
      Disjoint (Set.range (D.inclusion ∘ c)) (Set.range (D.inclusion ∘ c')) →
        Disjoint (Set.range c) (Set.range c') := fun c c' hcc => by
    rw [Set.range_comp, Set.range_comp] at hcc
    exact (Set.disjoint_image_iff hι.injective).1 hcc
  rw [← hh.2.2.2.2.2.2.2]
  exact Conjugation.levelCount_carries (by rw [hh.1]) hh.isAntiBiholomorphic τ σ
    (fun i => hh.range_eq_image (hτ i)) (fun i => hh.range_eq_image (hσ i))
    (fun i => hclosed _ (D.isDiagram.lower_isSmoothEmbedding i).contMDiff.continuous)
    (fun i => hclosed _ (D.isDiagram.upper_isSmoothEmbedding i).contMDiff.continuous)
    (fun i j hij => hdisj _ _ (D.isDiagram.isPointed.lower_disjoint hij))
    (fun i j hij => hdisj _ _ (D.isDiagram.isPointed.upper_disjoint hij))
    D.basepoint hJ hJ' hJJ' hx hy n

end IsConjugateDiagram

end HeegaardFloer

namespace FloerAnalysis.FloerVertex.IsConjugate

variable {X : BasedThreeManifold} {f : Flavour} {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier}
   {n : FloerVertex X f s} {n' : FloerVertex X f s'}
  {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}

/-- The map `η` commutes with the differentials. -/
theorem conjugationIso_chainDifferential (hc : n.IsConjugate n' h)
    (hs : SmoothEulerStructure.conj s = s') (hs' : SmoothEulerStructure.conj s' = s) :
    n.conjugationIso n' h ∘ₗ n.chainDifferential =
      n'.chainDifferential ∘ₗ n.conjugationIso n' h := by
  obtain ⟨e, hcarry, he⟩ := hc.exists_equiv hs hs'
  have hdom : (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map e id) :
      n.Chains →ₗ[ZMod 2] n'.Chains) =
      (Finsupp.domLCongr (e.prodCongr (Equiv.refl f.levels))).toLinearMap := by
    refine Finsupp.lhom_ext fun p r => ?_
    simp [Finsupp.mapDomain_single, Prod.map]
  rw [he, hdom]
  refine LinearMap.ext fun v => ?_
  refine (ComplexTransport.linearCombination_domLCongr (e.prodCongr (Equiv.refl f.levels))
    (fun p q => ?_) v).symm
  exact hc.1.levelCount_eq n.mem_generic.1.1 n'.mem_generic.1.1 hc.2
    ((hcarry p.1 (e p.1)).2 rfl) ((hcarry q.1 (e q.1)).2 rfl) _

/-- **The map `η` is an equivariant chain map.**  With
`FloerAnalysis.FloerVertex.IsConjugate.bijective_conjugationIso` it is an isomorphism of
complexes. -/
theorem isEquivariantChainMap_conjugationIso (hc : n.IsConjugate n' h)
    (hs : SmoothEulerStructure.conj s = s') (hs' : SmoothEulerStructure.conj s' = s) :
    IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential
      (n.conjugationIso n' h) :=
  ⟨hc.conjugationIso_chainU hs hs', hc.conjugationIso_chainDifferential hs hs'⟩

end FloerAnalysis.FloerVertex.IsConjugate
