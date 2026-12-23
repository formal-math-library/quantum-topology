/-
The structures of the generators at the basepoints of one pair.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.Proofs.BasepointClass
import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.Proofs.QuadrupleStep
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.Potentials

/-!
# Blocks at the basepoints of a pushed frame

A pair of a quadruple is a diagram at each of its marked basepoints.  Two generators of one
structure at one basepoint are of one structure at every other, as the classes of discs do not
see the basepoint.  At two basepoints in one region of the pair every generator has the same
structure, so for the pair of the pushed lower circles with the meridian system the structures
are the same at every basepoint of the annulus.

## Main results

* `FloerTheory.NegativeDefinite.spinGenerators_pairDiagramAt_eq_of_mem`: blocks stay together.
* `FloerTheory.NegativeDefinite.spinGenerators_pairDiagramAt_of_mem_region`: one region.
* `FloerTheory.NegativeDefinite.spinGenerators_pairDiagramAt_pushPoint`: the meridian slot.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Winding
  FloerAnalysis.BasepointChange

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {ι : S → M}

section Pair

variable {F : TriangleFrame S t} {h : F.IsSmall Q K circ lo hi ch q hε hε'}
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}
  {Δ : MultiAnalyticData (F.quadruple h hS hc)} {j : Fin 4} {hj : (0 : Fin 4) ≠ j} {p p' : S}
  {hp : p ∈ Δ.marked} {hp' : p' ∈ Δ.marked}
  {hd : IsComplexHeegaardDiagram o (t + 1) 1 H₁ H₂
    (fun k : Fin (t + 1 + 1 - 1) => ι ∘ (F.quadruple h hS hc).curve 0 k)
    (fun k : Fin (t + 1 + 1 - 1) => ι ∘ (F.quadruple h hS hc).curve j k) (fun _ => ι p) ι}
  {hd' : IsComplexHeegaardDiagram o (t + 1) 1 H₁ H₂
    (fun k : Fin (t + 1 + 1 - 1) => ι ∘ (F.quadruple h hS hc).curve 0 k)
    (fun k : Fin (t + 1 + 1 - 1) => ι ∘ (F.quadruple h hS hc).curve j k) (fun _ => ι p') ι}
  {hs : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
    u 0 ∈ torus (range ∘ (F.quadruple h hS hc).curve 0) ∩
      torus (range ∘ (F.quadruple h hS hc).curve j) → ∀ z, u z = u 0}

/-- **Blocks stay together.**  The generators of the structure of one generator are the same at
any two basepoints of a pair. -/
theorem spinGenerators_pairDiagramAt_eq_of_mem {s s' : Manifold.VectorFieldClass (𝓡 3) M}
    {x : (pairDiagramAt Δ j hj hp hd hs).Generator}
    (hx : x ∈ (pairDiagramAt Δ j hj hp hd hs).spinGenerators s)
    (hx' : x ∈ (pairDiagramAt Δ j hj hp' hd' hs).spinGenerators s') :
    (pairDiagramAt Δ j hj hp' hd' hs).spinGenerators s' =
      (pairDiagramAt Δ j hj hp hd hs).spinGenerators s :=
  Set.ext fun y => (SpinClass.mem_spinGenerators_iff_joined _ (y := y) hx').trans
    (SpinClass.mem_spinGenerators_iff_joined (pairDiagramAt Δ j hj hp hd hs) (y := y) hx).symm

/-- The block of a structure at one basepoint is the block of some structure at any other. -/
theorem exists_spinGenerators_pairDiagramAt_eq (hp' : p' ∈ Δ.marked)
    (hd' : IsComplexHeegaardDiagram o (t + 1) 1 H₁ H₂
      (fun k : Fin (t + 1 + 1 - 1) => ι ∘ (F.quadruple h hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι ∘ (F.quadruple h hS hc).curve j k) (fun _ => ι p') ι)
    {s : Manifold.VectorFieldClass (𝓡 3) M}
    (hne : ((pairDiagramAt Δ j hj hp hd hs).spinGenerators s).Nonempty) :
    ∃ s', (pairDiagramAt Δ j hj hp' hd' hs).spinGenerators s' =
      (pairDiagramAt Δ j hj hp hd hs).spinGenerators s := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨s', hs', -⟩ :=
    SpinClass.existsUnique_mem_spinGenerators (pairDiagramAt Δ j hj hp' hd' hs) x
  exact ⟨s', spinGenerators_pairDiagramAt_eq_of_mem hx hs'⟩

/-- **One region.**  At two basepoints in one region of a pair every generator has the same
structure. -/
theorem spinGenerators_pairDiagramAt_of_mem_region
    (hreg : p' ∈ connectedComponentIn (offCurves (range ∘ (F.quadruple h hS hc).curve 0)
      (range ∘ (F.quadruple h hS hc).curve j)) p) (s : Manifold.VectorFieldClass (𝓡 3) M) :
    (pairDiagramAt Δ j hj hp' hd' hs).spinGenerators s =
      (pairDiagramAt Δ j hj hp hd hs).spinGenerators s := by
  have hsub := connectedComponentIn_subset (offCurves (range ∘ (F.quadruple h hS hc).curve 0)
    (range ∘ (F.quadruple h hS hc).curve j)) p
  have hmem := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hreg⟩)
  ext y
  exact ⟨fun hy => SpinClass.exists_isGeneratorSpinClass_of_region
      (pairDiagramAt Δ j hj hp' hd' hs) isPreconnected_connectedComponentIn
      (fun i => disjoint_left.2 fun _ hq hc => hsub hq (Or.inl (mem_iUnion.2 ⟨i, hc⟩)))
      (fun k => disjoint_left.2 fun _ hq hc => hsub hq (Or.inr (mem_iUnion.2 ⟨k, hc⟩)))
      hreg hmem hy,
    fun hy => SpinClass.exists_isGeneratorSpinClass_of_region
      (pairDiagramAt Δ j hj hp hd hs) isPreconnected_connectedComponentIn
      (fun i => disjoint_left.2 fun _ hq hc => hsub hq (Or.inl (mem_iUnion.2 ⟨i, hc⟩)))
      (fun k => disjoint_left.2 fun _ hq hc => hsub hq (Or.inr (mem_iUnion.2 ⟨k, hc⟩)))
      hmem hreg hy⟩

end Pair

variable {F : TriangleFrame S t} {a : ℕ} {w : ℝ}

/-- **The meridian slot of a pushed frame.**  For the pair of the pushed lower circles with the
meridian system every generator has the same structure at all basepoints of the annulus. -/
theorem spinGenerators_pairDiagramAt_pushPoint (hpush : IsPush F a w) (ha : 0 < a) {m i k : ℕ}
    (hm : m ≤ a) (hi' : i ≤ a) (hk : k ≤ a)
    {h : (hpush.frame ha hm).IsSmall Q K circ lo hi ch q hε hε'}
    {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
    {hc : ∀ l, l ≠ 0 → IsPreconnected (circleSet ((hpush.frame ha hm).families hε hε' l))ᶜ}
    {Δ : MultiAnalyticData ((hpush.frame ha hm).quadruple h hS hc)}
    {hpi : pushPoint F w a i ∈ Δ.marked} {hpk : pushPoint F w a k ∈ Δ.marked}
    {hdi : IsComplexHeegaardDiagram o (t + 1) 1 H₁ H₂
      (fun l : Fin (t + 1 + 1 - 1) => ι ∘ ((hpush.frame ha hm).quadruple h hS hc).curve 0 l)
      (fun l : Fin (t + 1 + 1 - 1) => ι ∘ ((hpush.frame ha hm).quadruple h hS hc).curve 1 l)
      (fun _ => ι (pushPoint F w a i)) ι}
    {hdk : IsComplexHeegaardDiagram o (t + 1) 1 H₁ H₂
      (fun l : Fin (t + 1 + 1 - 1) => ι ∘ ((hpush.frame ha hm).quadruple h hS hc).curve 0 l)
      (fun l : Fin (t + 1 + 1 - 1) => ι ∘ ((hpush.frame ha hm).quadruple h hS hc).curve 1 l)
      (fun _ => ι (pushPoint F w a k)) ι}
    {hs : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((hpush.frame ha hm).quadruple h hS hc).curve 0) ∩
        torus (range ∘ ((hpush.frame ha hm).quadruple h hS hc).curve 1) → ∀ z, u z = u 0}
    (s : Manifold.VectorFieldClass (𝓡 3) M) :
    (pairDiagramAt Δ 1 (by decide) hpi hdi hs).spinGenerators s =
      (pairDiagramAt Δ 1 (by decide) hpk hdk hs).spinGenerators s :=
  by
  refine spinGenerators_pairDiagramAt_of_mem_region ?_ s
  exact pushPoint_mem_meridian_region hpush ha hm hk hi'

end FloerTheory.NegativeDefinite

end
