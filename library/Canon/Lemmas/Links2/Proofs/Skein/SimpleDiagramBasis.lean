/-
The basis of simple diagrams of a skein algebra and the official simple skeins.
-/
import Canon.Lemmas.Links2.Proofs.Skein.CurveClass
import Canon.Lemmas.Links2.Proofs.Surface.SimpleDiagram
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.Realization
import Canon.Skein.SimpleDiagramSkein

/-!
# The basis of simple diagrams

The Kauffman bracket skein algebra of a surface has a basis that consists of the classes of the
simple diagrams: the systems of disjoint simple closed curves none of which bounds a disc.  The
proofs index it by the numbers of curves in the isotopy classes and call it
`Canon.Skein.BandModel.monomialBasis`.  Officially an element of the skein algebra that is the class
of a simple diagram is a simple skein, `Skein.IsSimpleDiagramSkein`.

## Main results

* `Published2.Links.Skein.isSimpleDiagramSkein_iff_exists_monomial`: the simple skeins are the
  monomials of simple diagrams.
* `Published2.Links.Skein.image_range_monomialBasis`: the members of the basis are the simple
  skeins.
-/

open scoped Manifold ContDiff

namespace Published2.Links.Skein

open SkeinBoundary

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [SecondCountableTopology F] [IsManifold (𝓡∂ 2) ∞ F] (o : Manifold.Orientation (𝓡∂ 2) F)
  (hF : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)

/-- An element of the skein algebra of a surface is officially a simple skein exactly when it is the
monomial, in the classes of simple closed curves, with the exponents of a simple diagram. -/
theorem isSimpleDiagramSkein_iff_exists_monomial (R : Type*) [CommRing R] (A : Rˣ)
    (x : _root_.Skein.SkeinAlgebra o R A) :
    _root_.Skein.IsSimpleDiagramSkein o R A x ↔
      ∃ n ∈ Set.range (Canon.SimpleDiagram.exponent (I := 𝓡∂ 2) (F := F)),
        algebraEquiv o hF R A (Canon.SkeinAlgebra.monomial o.toOther R A n) = x := by
  constructor
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨D, rfl, -⟩ := SimpleDiagram.isSmoothMulticurve_iff.1 hC
    refine ⟨_, ⟨D, rfl⟩, ?_⟩
    rw [Canon.SkeinAlgebra.monomial_exponent, algebraEquiv_diagram]
  · rintro ⟨_, ⟨D, rfl⟩, rfl⟩
    obtain ⟨D', h, hD'⟩ := Canon.Multicurve.exists_interior hF (.mk D)
    have hi : D'.support ⊆ (𝓡∂ 2).interior F := Set.iUnion_subset fun i =>
      Set.range_subset_iff.2 (hD' i)
    refine ⟨D'.support, SimpleDiagram.isSmoothMulticurve_iff.2 ⟨D', rfl, hi⟩, ?_⟩
    have he : D'.exponent = D.exponent := Canon.SimpleDiagram.IsIsotopic.exponent_eq
      (Canon.SimpleDiagram.isIsotopic_equivalence.quot_mk_eq_iff _ _ |>.1 h)
    rw [← he, Canon.SkeinAlgebra.monomial_exponent, algebraEquiv_diagram]

variable {o} {G : Canon.Skein.BandModel.BandData F}
  {hG : Canon.Skein.BandModel.IsBandGraph o.toOther G} {k₀ : Type*} [Field k₀] {a₀ : k₀ˣ}
  {C₀ : Canon.ChordCalculus.Rules (Fin G.numEdges) k₀ (Canon.SkeinAlgebra o.toOther k₀ a₀)}
  (hC₀ : Canon.Skein.BandModel.IsColourModel o.toOther G k₀ a₀ C₀)
  (ha₀ : (a₀ : k₀) ^ 2 + (↑a₀⁻¹ : k₀) ^ 2 ≠ 0) {k : Type*} [Field k] {A : kˣ}
  {C : Canon.ChordCalculus.Rules (Fin G.numEdges) k (Canon.SkeinAlgebra o.toOther k A)}
  (hC : Canon.Skein.BandModel.IsColourModel o.toOther G k A C)

/-- **The basis of simple diagrams.**  The isomorphism of the skein algebras of a surface takes the
members of the basis to the elements that are officially simple skeins. -/
theorem image_range_monomialBasis :
    algebraEquiv o hF k A ''
      Set.range (Canon.Skein.BandModel.monomialBasis hF hC₀ ha₀ hG hC) =
        {x | _root_.Skein.IsSimpleDiagramSkein o k A x} := by
  ext x
  rw [Set.mem_ofPred_eq, isSimpleDiagramSkein_iff_exists_monomial o hF]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, n.2, by rw [Canon.Skein.BandModel.monomialBasis_apply]⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨_, ⟨⟨n, hn⟩, rfl⟩, by rw [Canon.Skein.BandModel.monomialBasis_apply]⟩

end Published2.Links.Skein
