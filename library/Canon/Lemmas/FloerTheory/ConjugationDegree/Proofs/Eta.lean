/-
The map `η` is homotopic to a homogeneous map.
-/
import Canon.Lemmas.FloerTheory.ConjugationDegree.Proofs.StripMoves
import Canon.Lemmas.HeegaardFloer.Conjugation.Eta

/-!
# The degree of `η`

At conjugate vertices the classes from `x` to `y` are, reflected, those between the images with
the same index and multiplicity at the basepoint.  So in a torsion self-conjugate structure `η`
keeps the differences of relative degrees.

## Main results

* `FloerTheory.ConjugationDegree.isHomogeneousUpToHomotopy_conjugationIso`: the degree of `η`.
-/

open scoped Manifold ContDiff
open Set Function FloerAnalysis HeegaardFloer HeegaardFloer.Conjugation
open KnotFloer (IsHomogeneous)

noncomputable section

namespace FloerTheory.ConjugationDegree

section Reflected

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d d' : ℕ}
  {h : S ≃ₜ S'}

/-- A reflected class, between the carried tuples. -/
theorem exists_class_reflected (hd : d = d') (hh : IsAntiBiholomorphic h) {a b : Fin d → Set S}
    {a' b' : Fin d' → Set S'} (τ σ : Fin d' ≃ Fin d) (hτ : ∀ i, a' i = h '' b (τ i))
    (hσ : ∀ i, b' i = h '' a (σ i)) (hac : ∀ i, IsClosed (a i)) (hbc : ∀ i, IsClosed (b i))
    (had : Pairwise fun i j => Disjoint (a i) (a j))
    (hbd : Pairwise fun i j => Disjoint (b i) (b j)) (z : S)
    {x y : SymmetricProductSpace S d} {x' y' : SymmetricProductSpace S' d'}
    (hx : Carries h x x') (hy : Carries h y y') {φ : WhitneyClass (torus a) (torus b) x y}
    {μ n : ℤ} (hμ : IsMaslovIndex a b φ μ) (hn : IsClassMultiplicity a b z φ n) :
    ∃ ψ : WhitneyClass (torus a') (torus b') x' y',
      IsMaslovIndex a' b' ψ μ ∧ IsClassMultiplicity a' b' (h z) ψ n := by
  subst hd
  obtain rfl := (carries_iff_eq h x x').1 hx
  obtain rfl := (carries_iff_eq h y y').1 hy
  have H : IsConjugateCurves h a b a' b' := ⟨hh, ⟨τ, hτ⟩, ⟨σ, hσ⟩, hac, hbc, had, hbd⟩
  exact ⟨H.classEquiv x y φ, (hasClassMaslovIndex_classEquiv_iff H φ μ).2 hμ,
    (hasClassMultiplicity_classEquiv_iff H z φ n).2 hn⟩

end Reflected

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  (ht : HasTorsionChernClass X.orientation s)
include ht

/-- **Conjugate diagrams have the same differences of relative degrees.** -/
theorem sub_eq_of_isConjugateDiagram {D D' : AnalyticDiagram X.orientation}
    {h : D.Surface ≃ₜ D'.Surface} (hh : IsConjugateDiagram D D' h) {M : D.Generator → ℤ}
    (hM : D.IsRelativeGrading (D.spinGenerators s) M) {M' : D'.Generator → ℤ}
    (hM' : D'.IsRelativeGrading (D'.spinGenerators s) M') {x x' : D.Generator}
    (hx : x ∈ D.spinGenerators s) (hx' : x' ∈ D.spinGenerators s) {y y' : D'.Generator}
    (hy : y ∈ D'.spinGenerators s) (hy' : y' ∈ D'.spinGenerators s)
    (h₁ : Carries h x.1 y.1) (h₂ : Carries h x'.1 y'.1) : M' y - M' y' = M x - M x' := by
  obtain ⟨φ, μ, k, hμ, hk⟩ := exists_class hx hx'
  obtain ⟨τ, hτ⟩ := hh.exists_lower_equiv
  obtain ⟨σ, hσ⟩ := hh.exists_upper_equiv
  obtain ⟨ha, hb, -⟩ := RationalGrading.crossing_families D
  obtain ⟨ψ, hμ', hk'⟩ := exists_class_reflected (by rw [hh.1]) hh.isAntiBiholomorphic τ σ
    (fun i => hh.range_eq_image (hτ i)) (fun i => hh.range_eq_image (hσ i))
    ha.isClosed_range hb.isClosed_range ha.disjoint hb.disjoint D.basepoint h₁ h₂ hμ hk
  rw [hh.2.2.2.2.2.2.2] at hk'
  rw [sub_eq_shiftedIndex ht hM hx hx' φ hμ hk, sub_eq_shiftedIndex ht hM' hy hy' ψ hμ' hk']

/-- **The map `η`** of a self-conjugate torsion structure. -/
theorem isHomogeneousUpToHomotopy_conjugationIso {n n' : FloerVertex X f s}
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface} (hc : n.IsConjugate n' h)
    (hs : SmoothEulerStructure.conj s = s) {M : n.diagram.Generator → ℤ}
    {M' : n'.diagram.Generator → ℤ}
    (hM : n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M)
    (hM' : n'.diagram.IsRelativeGrading (n'.diagram.spinGenerators s) M') :
    IsHomogeneousUpToHomotopy n n' M M' (n.conjugationIso n' h) := by
  have h₀ := hc.isEquivariantChainMap_conjugationIso hs hs
  rw [hc.conjugationIso_eq hs] at h₀ ⊢
  refine isHomogeneousUpToHomotopy_of_levelMap h₀.homotopic fun x y k x' y' k' h₁ h₂ => ?_
  simp only [pointCoefficient, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h₁ h₂
  have := sub_eq_of_isConjugateDiagram ht hc.1 hM hM' x.2 x'.2 y.2 y'.2 h₁.2 h₂.2
  omega

end FloerTheory.ConjugationDegree

end
