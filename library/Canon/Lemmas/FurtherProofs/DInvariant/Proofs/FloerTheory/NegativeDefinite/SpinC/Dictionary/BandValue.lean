import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Value
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.Section

/-!
# The number on circles

The number of a structure is the value of primitives on loops of the ends less that of the cocycle
on a chain.  For loops given on the circle it is read by the values on circles.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.circleLoop`: a loop of the circle on
  the line.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.hasTraceValue_circleLoop`: the number
  on circles.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.HasTraceValue.exists_pairPrimitive`:
  its data with a primitive by pairs. -/

open Set AlgebraicTopology FloerAnalysis SingularSimplex

open CategoryTheory Simplicial

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- A loop of the circle as a periodic path on the line. -/
def circleLoop {Y : Type*} [TopologicalSpace Y] (f : C(Circle, Y)) : C(ℝ, Y) :=
  ⟨fun t => f (Circle.exp (2 * π * t)), f.continuous.comp
    (Circle.exp.continuous.comp (continuous_const.mul continuous_id))⟩

/-- The segment of the loop is the loop. -/
theorem seg_circleLoop {Y : Type} [TopologicalSpace Y] (f : C(Circle, Y)) :
    seg (circleLoop f) 0 1 = ofPath (loopPath f) :=
  seg_eq_ofPath (circleLoop f) 0 1 (loopPath f) fun t => by
    show f (Circle.exp _) = f (Circle.exp _)
    congr 2
    simp only [smul_eq_mul]
    ring

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}

/-- **The number on circles.** -/
theorem hasTraceValue_circleLoop {S : AlmostComplexPair W.orientation}
    {ψ : relativeCocycles ℤ W.carrier ℤ (∅ : Set W.carrier) 2}
    (hc : S.IsChernClass (Submodule.Quotient.mk ψ)) {ζM : singularCochain M.carrier ℚ 1}
    {ζN : singularCochain N.carrier ℚ 1}
    (hζM : singularCoboundary ℚ M.carrier ℚ 1 ζM =
      singularCochainMap ℚ ℚ 2 W.inEnd (fun σ => (ψ.1 σ : ℚ)))
    (hζN : singularCoboundary ℚ N.carrier ℚ 1 ζN =
      singularCochainMap ℚ ℚ 2 W.outEnd (fun σ => (ψ.1 σ : ℚ)))
    (f : C(Circle, N.carrier)) (l : C(Circle, M.carrier)) (A : singularChain W.carrier 2) :
    HasTraceValue (circleLoop f) (circleLoop l) A S.spinC
      (loopValue ζN f - loopValue ζM l -
        Finsupp.linearCombination ℤ (fun σ => (ψ.1 σ : ℚ)) A) :=
  ⟨S, ψ, ζM, ζN, rfl, hc, hζM, hζN, by rw [seg_circleLoop, seg_circleLoop]; rfl⟩

/-- **The data of the number for a chosen pair**, with a primitive by pairs. -/
theorem HasTraceValue.exists_pairPrimitive
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier) {f : C(Circle, N.carrier)}
    {l : C(Circle, M.carrier)} {A : singularChain W.carrier 2}
    (hA : singularChainBoundary W.carrier 2 A =
      Finsupp.single (seg (W.outEnd.comp (circleLoop f)) 0 1) 1 -
        Finsupp.single (seg (W.inEnd.comp (circleLoop l)) 0 1) 1)
    {S : AlmostComplexPair W.orientation} {Λ : ℚ}
    (h : HasTraceValue (circleLoop f) (circleLoop l) A S.spinC Λ) :
    ∃ (ψ : singularCochain W.carrier ℚ 2) (η : singularCochain S.Pairs ℚ 1)
      (ζM : singularCochain M.carrier ℚ 1) (ζN : singularCochain N.carrier ℚ 1),
      singularCoboundary ℚ W.carrier ℚ 2 ψ = 0 ∧ IsPairPrimitive S ψ η ∧
      singularCoboundary ℚ M.carrier ℚ 1 ζM = singularCochainMap ℚ ℚ 2 W.inEnd ψ ∧
      singularCoboundary ℚ N.carrier ℚ 1 ζN = singularCochainMap ℚ ℚ 2 W.outEnd ψ ∧
      Λ = loopValue ζN f - loopValue ζM l - Finsupp.linearCombination ℤ ψ A := by
  obtain ⟨c, hc, -⟩ := S.existsUnique_isChernClass
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨η, hη⟩ := exists_isPairPrimitive S hc ψ rfl
  have hψ := mem_singularCocycles_iff.1 (rat_mem_relativeCocycles ψ).2
  obtain ⟨ζM, hζM⟩ := exists_primitive_of_isRationalHomologySphere hM M.orientation
    (φ := singularCochainMap ℚ ℚ 2 W.inEnd (fun σ => (ψ.1 σ : ℚ)))
    (by rw [← singularCochainMap_singularCoboundary ℚ ℚ 2 W.inEnd, hψ, map_zero])
  obtain ⟨ζN, hζN⟩ := exists_primitive_of_isRationalHomologySphere hN N.orientation
    (φ := singularCochainMap ℚ ℚ 2 W.outEnd (fun σ => (ψ.1 σ : ℚ)))
    (by rw [← singularCochainMap_singularCoboundary ℚ ℚ 2 W.outEnd, hψ, map_zero])
  have hloop : ∀ {Y : Type} [TopologicalSpace Y] (g : C(Circle, Y)),
      circleLoop g 0 = circleLoop g 1 := fun g => by
    show g (Circle.exp _) = g (Circle.exp _)
    rw [mul_zero, mul_one, Circle.exp_zero, Circle.exp_two_pi]
  exact ⟨_, η, ζM, ζN, hψ, hη, hζM, hζN,
    h.unique hM hN (hloop f) (hloop l) hA (hasTraceValue_circleLoop hc hζM hζN f l A)⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
