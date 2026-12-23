/-
The characteristic vectors of a pointed triple are the first Chern classes of Spin^c structures.
-/
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Proofs.BoundaryParity
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Placement
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Smooth
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.TwistedPair
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.CharacteristicVector
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.DegreeFunction
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.PlacedDomain
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Proofs.RightHanded
import Canon.Lemmas.Manifold.FourIntersectionForm
import Canon.Lemmas.Manifold3.HandlebodyUnionDiagram
import Canon.Lemmas.Manifold3.Proofs.HandlebodyFieldExists

/-!
# Characteristic vectors and `Spin^c` structures

The characteristic vectors of a pointed Heegaard triple are the first Chern classes of the `Spin^c`
structures of its four-manifold.  The parity of a first Chern class is that of the
self-intersection.  Every characteristic vector is reached from one of them by maps of the surface
to the circle, which change an almost complex structure in two of the handlebodies.

## Main results

* `FloerAnalysis.exists_forall_hasChernValue`: the first Chern class is a characteristic vector.
* `FloerAnalysis.exists_surjective_characteristicVector`: every characteristic vector is one.
-/

open Set Function AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

open HeegaardFloer TripleManifold TriangleSpinClass IsCobordismMap FloerTheory.CobordismDegree

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

section Vector

variable {ι : Fin 3 → S → Manifold3.handlebody d} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {o : Manifold.Orientation (𝓡∂ 4) X} {h : Space ι ≃ₜ X}

/-- The value on a two-cycle is read from every cocycle of the first Chern class. -/
private theorem eq_of_hasChernValue [CompactSpace X] {J : AlmostComplexPair o}
    {φ : relativeCocycles ℤ X ℤ (∅ : Set X) 2} (hφ : J.IsChernClass (Submodule.Quotient.mk φ))
    {ζ : singularChain X 2} {l : ℤ} (hl : HasChernValue J.spinC ζ l) :
    l = Finsupp.linearCombination ℤ φ.1 ζ := by
  obtain ⟨hζ, J', φ', hJ, hφ', rfl⟩ := hl
  exact linearCombination_eq_of_mk_eq (J.existsUnique_isChernClass.unique
    ((AlmostComplexPair.isChernClass_iff_of_spinC_eq hJ _).1 hφ') hφ) hζ

/-- The characteristic vector of the first Chern class of a pair. -/
theorem exists_characteristicVector_eq [CompactSpace X] (hT : IsPointedTriple a b c z)
    (hX : IsTripleManifold a b c o h) {J : AlmostComplexPair o}
    {φ : relativeCocycles ℤ X ℤ (∅ : Set X) 2} (hφ : J.IsChernClass (Submodule.Quotient.mk φ)) :
    ∃ K : CharacteristicVector a b c z, ∀ {P ja jb jc ζ}, HasPeriodicBoundary a b c z P ja jb jc →
      IsDomainCycle h a b c ja jb jc ζ → K P = Finsupp.linearCombination ℤ φ.1 ζ := by
  obtain ⟨Q, hQ, -⟩ := Manifold.existsUnique_isHomologyIntersectionForm_four o
  obtain ⟨e, he⟩ := exists_equiv_characteristicVector hT hX hQ
  have hne : ((𝓡∂ 4).boundary X).Nonempty :=
    ⟨edge h z, (hX.mem_boundary_iff_shadow _).2 ⟨2, shadow_base h _⟩⟩
  let κ : H₂ X →+ ℤ := (singularCocycleEval ℤ 2 ⟨φ.1, φ.2.2⟩).toAddMonoidHom
  let K := e.symm
    ⟨κ, ComparisonTheorems.QuadraticLinking.even_chernClass_sub_intersectionForm hne J hφ hQ⟩
  refine ⟨K, fun {P ja jb jc ζ} hP hζ => ?_⟩
  have h1 := he K P (twoClass ζ) ⟨![ja, jb, jc], ζ, hP, hζ, rfl⟩
  rw [← h1, e.apply_symm_apply]
  exact kronecker_mk_cycleClass_symm ⟨φ.1, φ.2.2⟩ ζ hζ.boundary_eq_zero

/-- **The first Chern class** of every `Spin^c` structure of the four-manifold of a triple is a
characteristic vector. -/
theorem exists_forall_hasChernValue [CompactSpace X] (hT : IsPointedTriple a b c z)
    (hX : IsTripleManifold a b c o h) (s : SpinCStructure o) :
    ∃ K : CharacteristicVector a b c z, ∀ {P ja jb jc ζ}, HasPeriodicBoundary a b c z P ja jb jc →
      IsDomainCycle h a b c ja jb jc ζ → HasChernValue s ζ (K P) := by
  obtain ⟨J, rfl⟩ := Quot.exists_rep s
  obtain ⟨x, hx, -⟩ := J.existsUnique_isChernClass
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨K, hK⟩ := exists_characteristicVector_eq hT hX hx
  exact ⟨K, fun hP hζ => ⟨hζ.boundary_eq_zero, J, φ, rfl, hx, hK hP hζ⟩⟩

end Vector

/-- **The characteristic vectors of a pointed triple are the first Chern classes** of the `Spin^c`
structures of its four-manifold: the value of the vector at a triply periodic domain is that of the
first Chern class on the two-cycles of the domain. -/
theorem exists_surjective_characteristicVector (hT : IsPointedTriple a b c z) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ChartedSpace (EuclideanHalfSpace 4) X) (_ : IsManifold (𝓡∂ 4) ∞ X)
      (o : Manifold.Orientation (𝓡∂ 4) X) (ι : Fin 3 → S → Manifold3.handlebody d)
      (h : Space ι ≃ₜ X) (c₁ : SpinCStructure o → CharacteristicVector a b c z),
      IsTripleManifold a b c o h ∧ Surjective c₁ ∧
        ∀ s P ja jb jc ζ, HasPeriodicBoundary a b c z P ja jb jc →
          IsDomainCycle h a b c ja jb jc ζ → HasChernValue s ζ (c₁ s P) := by
  have := hT.1.compactSpace
  have : Nonempty S := ⟨z⟩
  obtain ⟨oS, hoS⟩ := Diag.exists_complexPositive_orientation S
  have hoS' (p) : oS.toFun p = PlanarDomain.complexOrientation :=
    (hoS p).trans (Complex.basisOneI.orientation_reindex _)
  choose V _ _ _ _ _ oV k w c₀ e₀ hV hw using fun i =>
    Manifold3.exists_isHandlebodyField hT.1 (isAttachingFamily hT i) oS
  obtain ⟨X, _, _, _, _, _, o, j, f, ι, h, hG, hj, hf, hjo, hs, hX⟩ :=
    exists_isGluing_isTripleManifold hoS' hV
  obtain ⟨M, N, u, v, u', v', p, e, hM, hN, hcu, hcv, heu, hev, hP⟩ := hG.exists_isPlacement hj hV
  have := (hM.isComplexHeegaardDiagram (hV 0) (hV 1) hoS' hT.2.1 hT.2.2.1
    hT.2.2.2.2.1).complexStructure.isHeegaardSplitting.connectedSpace
  have := (hN.isComplexHeegaardDiagram (hV 0) (hV 2) hoS' hT.2.1 hT.2.2.2.1
    hT.2.2.2.2.2.1).complexStructure.isHeegaardSplitting.connectedSpace
  obtain ⟨_, _, ho⟩ := exists_isRightHanded M.orientation
  obtain ⟨_, _, ho'⟩ := exists_isRightHanded N.orientation
  obtain ⟨J, hJ⟩ := hG.exists_shifted_pair hj hjo hV hw hM hN hcu hcv heu hev hP ho ho'
  choose c₁ hc₁ using exists_forall_hasChernValue hT hX
  refine ⟨X, _, ‹_›, ‹_›, _, ‹_›, o, ι, h, c₁, hX, fun K => ?_, fun s P ja jb jc ζ hP hζ =>
    hc₁ s hP hζ⟩
  have hι := hX.isHandlebodyOf
  obtain ⟨Q, hQ, -⟩ := Manifold.existsUnique_isHomologyIntersectionForm_four o
  obtain ⟨E, hE⟩ := exists_equiv_characteristicVector hT hX hQ
  obtain ⟨x₀, hx₀, -⟩ := J.existsUnique_isChernClass
  obtain ⟨φ₀, rfl⟩ := Submodule.Quotient.mk_surjective _ x₀
  obtain ⟨K₀, hK₀⟩ := exists_characteristicVector_eq hT hX hx₀
  have hhalf (x : H₂ X) : ∃ n, (E K₀).1 x - (E K).1 x = 2 * n := by
    obtain ⟨m, hm⟩ := (E K₀).2 x
    obtain ⟨n, hn⟩ := (E K).2 x
    exact ⟨m - n, by linarith⟩
  choose n hn using hhalf
  obtain ⟨t, t', ht⟩ := exists_eq_sum_degree (h := h) hT hι (AddMonoidHom.mk' n fun x y => by
    have h1 := hn (x + y)
    rw [map_add, map_add] at h1
    linarith [hn x, hn y])
  obtain ⟨J', hJ'⟩ := hJ t t'
  obtain ⟨x', hx', -⟩ := J'.existsUnique_isChernClass
  obtain ⟨φ', rfl⟩ := Submodule.Quotient.mk_surjective _ x'
  refine ⟨J'.spinC, E.injective (Subtype.ext (AddMonoidHom.ext fun x => ?_))⟩
  obtain ⟨P, -, hx⟩ := exists_isTriplyPeriodicDomain (h := h) hT hι x
  obtain ⟨i, -, hPi, -, -⟩ := id hx
  obtain ⟨ζ, hζ, hζ'⟩ := hG.exists_isClosedDomain hT hι hf hs hcu hcv hev hPi
  have h1 := eq_of_hasChernValue hx' (hc₁ J'.spinC hPi hζ')
  have h2 := hJ' hx₀ hx' (b := circles hT 1) (g' := circles hT 2) hζ
  have h3 := ht (hζ'.hasCircleBoundary_circles hT hι)
  have h4 : x = twoClass ζ := (hx.eq_iff hT hι ⟨i, ζ, hPi, hζ', rfl⟩).2 fun _ _ => rfl
  have h5 := hn x
  rw [hE _ P x hx, hE _ P x hx] at h5 ⊢
  rw [h1, h2, ← h3, ← hK₀ hPi hζ', ← h4]
  change K₀ P - 2 * n x = K P
  linarith

end FloerAnalysis
