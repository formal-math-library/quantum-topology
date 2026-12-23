/-
The first Chern class of a Spin^c structure on two-cycles, read from a relative rational class.
-/
import Canon.Lemmas.NegativeDefiniteFilling.ChernClass.Invariance
import Canon.Lemmas.RelativeCohomology.EvalChain

/-!
# Values of the first Chern class

The square `c₁(s)²` of a four-manifold with boundary is that of a relative rational class whose
image is `c₁(s)`.  On a two-cycle this relative class has the value of `c₁(s)`.

## Main results

* `FloerTheory.CobordismDegree.intCast_eq_of_isChernClass`.
-/

open AlgebraicTopology FloerAnalysis Set
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.CobordismDegree

variable {X : Type} [TopologicalSpace X]

/-- Cocycles of one class have the same value on a cycle. -/
theorem linearCombination_eq_of_mk_eq {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    {m : ℕ} {φ ψ : relativeCocycles R X A (∅ : Set X) m}
    (h : (Submodule.Quotient.mk φ : relativeCohomology R X A (∅ : Set X) m) =
      Submodule.Quotient.mk ψ) {ζ : singularChain X m} (hζ : singularChainBoundary X m ζ = 0) :
    Finsupp.linearCombination ℤ φ.1 ζ = Finsupp.linearCombination ℤ ψ.1 ζ :=
  congrArg (relativeCohomology.evalChain R A ζ (hζ ▸ Submodule.zero_mem _)) h

/-- **The first Chern class on a two-cycle** has the value of every relative rational class with the
same image. -/
theorem intCast_eq_of_isChernClass [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    [T2Space X] [CompactSpace X] {oX : Manifold.Orientation (𝓡∂ 4) X} {S S' : AlmostComplexPair oX}
    (h : S.spinC = S'.spinC) {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2} (hc : S.IsChernClass c)
    {B : Set X} {x : relativeCocycles ℚ X ℚ B 2}
    (hx : IsRationalImage c (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id X) (mapsTo_empty _ _)
      (Submodule.Quotient.mk x))) {φ : relativeCocycles ℤ X ℤ (∅ : Set X) 2}
    (hφ : S'.IsChernClass (Submodule.Quotient.mk φ)) {ζ : singularChain X 2}
    (hζ : singularChainBoundary X 2 ζ = 0) :
    ((Finsupp.linearCombination ℤ φ.1 ζ : ℤ) : ℚ) = Finsupp.linearCombination ℤ x.1 ζ := by
  obtain ⟨φ', ψ, hψ, rfl, h'⟩ := hx
  have h1 := (S.existsUnique_isChernClass).unique hc
    ((AlmostComplexPair.isChernClass_iff_of_spinC_eq h _).2 hφ)
  rw [relativeCohomology.map_mk] at h'
  have h2 : Finsupp.linearCombination ℤ ψ.1 ζ = Finsupp.linearCombination ℤ x.1 ζ :=
    (linearCombination_eq_of_mk_eq h' hζ).trans (congrArg (Finsupp.linearCombination ℤ · ζ)
      (LinearMap.congr_fun (singularCochainMap_id ℚ ℚ 2) x.1))
  rw [← linearCombination_eq_of_mk_eq h1 hζ, ← h2]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, hψ]

end FloerTheory.CobordismDegree

end
