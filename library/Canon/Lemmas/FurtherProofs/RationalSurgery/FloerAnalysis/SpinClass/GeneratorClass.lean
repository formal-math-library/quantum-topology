/-
Each generator of a diagram with analytic data has at most one class.
-/
import Canon.HeegaardFloer.Invariance
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.FieldIndependence

/-!
# The class of a generator

A generator of a diagram with analytic data is an unordered tuple with one point on each circle of
either family.  Its class does not depend on the numbering of the tuple, and so, when the manifold
has a frame, the generators of different classes are disjoint.

## Main results

* `FloerAnalysis.SpinClass.isGeneratorSpinClass_comp_perm`
* `FloerAnalysis.SpinClass.eq_of_mem_spinGenerators`
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass

/-- Renumbering the tuple keeps its class. -/
theorem isGeneratorSpinClass_comp_perm {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M]
    [IsManifold (𝓡 3) ∞ M] {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {z : M}
    {x : Fin g → M} (π : Equiv.Perm (Fin g)) {s : Manifold.VectorFieldClass (𝓡 3) M}
    (h : IsGeneratorSpinClass H₁ H₂ α β z x s) :
    IsGeneratorSpinClass H₁ H₂ α β z (x ∘ π) s := by
  obtain ⟨w, hw, B₀, B, γ₀, γ, hB₀, hB, hd, hdd, h₀, hγ, v, hv, hvw, hs⟩ := h
  refine ⟨w, hw, B₀, B ∘ π, γ₀, γ ∘ π, hB₀, fun k => hB _, fun k => hd _,
    fun k l hkl => hdd (π.injective.ne hkl), h₀, fun k => hγ _, v, hv, fun q hq => hvw q ?_, hs⟩
  rintro (hq' | hq')
  · exact hq (Or.inl hq')
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hq'
    exact hq (Or.inr (mem_iUnion.2 ⟨π.symm k, by simpa using hk⟩))

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **One class for each generator.**  On a manifold with a frame a generator is in the set of
at most one class. -/
theorem eq_of_mem_spinGenerators
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (D : AnalyticDiagram o)
    {x : D.Generator} {s t : Manifold.VectorFieldClass (𝓡 3) M}
    (hs : x ∈ D.spinGenerators s) (ht : x ∈ D.spinGenerators t) : s = t := by
  obtain ⟨p, hpx, hp⟩ := hs
  obtain ⟨p', hpx', hp'⟩ := ht
  obtain ⟨π, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p p').1 (hpx.trans hpx'.symm)
  have hp'' : IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) (D.inclusion ∘ p) t := by
    have h := isGeneratorSpinClass_comp_perm π.symm hp'
    rwa [show (D.inclusion ∘ p ∘ π) ∘ π.symm = D.inclusion ∘ p from funext fun k => by simp] at h
  obtain ⟨⟨a, ha, hax⟩, b, hb, hbx⟩ := x.2
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff a p).1 (hax.trans hpx.symm)
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff b p).1 (hbx.trans hpx.symm)
  have hD := D.isDiagram.isPointed
  have hz := hD.basepoint_mem 0
  refine isGeneratorSpinClass_unique he hD.isHeegaardSplitting.union_eq_univ
    (fun i => (hD.lower_isEmbedding i).continuous) (fun i => (hD.upper_isEmbedding i).continuous)
    σ τ (fun k => ?_) (fun k => ?_) hz.1 (fun i h => hz.2 (Or.inl (mem_iUnion.2 ⟨i, h⟩)))
    (fun i h => hz.2 (Or.inr (mem_iUnion.2 ⟨i, h⟩))) hp hp''
  · obtain ⟨c, hc⟩ := ha (σ k)
    exact ⟨c, by simp [hσ, hc]⟩
  · obtain ⟨c, hc⟩ := hb (τ k)
    exact ⟨c, by simp [hτ, hc]⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
