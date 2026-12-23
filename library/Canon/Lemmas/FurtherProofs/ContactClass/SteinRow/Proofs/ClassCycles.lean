/-
A class at a vertex that is not zero has a cycle that is no boundary.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.Vertex
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.SpinChains

/-!
# Cycles of the classes at a vertex

A class at a vertex in the hat flavour that is represented on a set of generators and is not zero
comes from a cycle on this set that is no boundary, also of chains on all generators.

## Main result

* `FurtherProofs.ContactClass.exists_cycle_of_isVertexClassOn`: the cycle.
-/

open Set HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis FloerAnalysis.TwoHandle
open scoped Manifold

noncomputable section

namespace FurtherProofs.ContactClass

/-- A class on `T` that is not zero is the class of a cycle on `T` that is no boundary. -/
theorem exists_cycle_of_isClassOn {G ι : Type*} [Finite G] {σ : G → ι} {s : ι}
    {c : G → G → ℤ → ZMod 2} {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    (D : IsLabelledDifferential c σ d) {T : Set G} {h : blockHomology c σ s}
    (hh : IsClassOn (R := ZMod 2) (G := ↥(σ ⁻¹' {s})) {y | y.1 ∈ T} h) (h0 : h ≠ 0) :
    ∃ a : G →₀ ZMod 2, (∀ x ∈ a.support, x ∈ T ∧ σ x = s) ∧ d a = 0 ∧ a ∉ LinearMap.range d := by
  classical
  obtain ⟨v, hv, hvT, rfl⟩ := hh
  have hv' := (mem_stableCycles (D.commute s)).1 hv
  refine ⟨labelInclusion σ s v, fun x hx => ?_, by rw [D.comm_inclusion, hv', map_zero], ?_⟩
  · obtain ⟨p, hp, hpx⟩ : ∃ p ∈ v.support, (p.1.1, p.2) = (x, (⟨0, rfl⟩ : Flavour.hat.levels)) := by
      by_contra! hp
      refine Finsupp.mem_support_iff.1 hx ((DFunLike.congr_fun (hatLevelEquiv_labelInclusion σ s v)
        (x, ⟨0, rfl⟩)).trans (Finsupp.notMem_support_iff.1 fun h => ?_))
      obtain ⟨p, hp', hpx⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
      exact hp p hp' hpx
    obtain rfl : p.1.1 = x := congrArg Prod.fst hpx
    exact ⟨hvT p hp, p.1.2⟩
  · rintro ⟨y, hy⟩
    refine h0 ((cycleClass_eq_zero (D.commute s) (hv := hv')).2 ⟨labelProjection σ s y, ?_⟩)
    rw [← D.comm_projection, hy, labelProjection_labelInclusion]

variable {X : BasedThreeManifold} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- **A class that is not zero** at a vertex has a cycle that is no boundary. -/
theorem exists_cycle_of_isVertexClassOn (n : FloerVertex X Flavour.hat s)
    {T : Set n.diagram.Generator} {h : n.floerGroup} (hh : IsVertexClassOn n T h) (h0 : h ≠ 0) :
    ∃ a : n.diagram.Generator →₀ ZMod 2,
      (∀ x ∈ a.support, x ∈ T ∧ x ∈ n.diagram.spinGenerators s) ∧
      hatFloerDifferential SymmetricProductSpace.mk (range ∘ n.diagram.lower)
        (range ∘ n.diagram.upper) (fun _ : Fin 1 => n.diagram.basepoint)
        (fun _ : Fin 1 => n.diagram.basepoint) n.path a = 0 ∧
      a ∉ LinearMap.range (hatFloerDifferential SymmetricProductSpace.mk (range ∘ n.diagram.lower)
        (range ∘ n.diagram.upper) (fun _ : Fin 1 => n.diagram.basepoint)
        (fun _ : Fin 1 => n.diagram.basepoint) n.path) := by
  have := AnalyticBridge.finite_generator n.diagram
  have key : ∀ (G : Set n.diagram.Generator), (· ∈ n.diagram.spinGenerators s) ⁻¹' {True} = G →
      ∀ h : n.diagram.homology n.path Flavour.hat G, IsClassOn (R := ZMod 2) (G := ↥G)
        (c := fun u v => levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower)
          (range ∘ n.diagram.upper) n.diagram.basepoint n.path u.1.1 v.1.1)
        (L := Flavour.hat.levels) {y | y.1 ∈ T} h → h ≠ 0 →
      ∃ a : n.diagram.Generator →₀ ZMod 2, (∀ x ∈ a.support, x ∈ T ∧ x ∈ G) ∧
        hatFloerDifferential SymmetricProductSpace.mk (range ∘ n.diagram.lower)
          (range ∘ n.diagram.upper) (fun _ : Fin 1 => n.diagram.basepoint)
          (fun _ : Fin 1 => n.diagram.basepoint) n.path a = 0 ∧
        a ∉ LinearMap.range (hatFloerDifferential SymmetricProductSpace.mk
          (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) (fun _ : Fin 1 => n.diagram.basepoint)
          (fun _ : Fin 1 => n.diagram.basepoint) n.path) := by
    rintro _ rfl h hh h0
    exact exists_cycle_of_isClassOn
      (isLabelledDifferential_mem_spinGenerators n.diagram n.path s) hh h0
  exact key _ (preimage_mem_spinGenerators n.diagram) h hh h0

end FurtherProofs.ContactClass

end
