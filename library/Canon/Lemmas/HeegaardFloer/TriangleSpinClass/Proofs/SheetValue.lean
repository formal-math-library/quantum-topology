/-
The first Chern class on the closed domains of a framed link.
-/
import Canon.Lemmas.Bordism.OutEndEmbedding
import Canon.Lemmas.HeegaardFloer.CobordismMap.Proofs.LinkTriple
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.CirclePrimitives

/-!
# The first Chern class on the closed domains of a framed link

In the trace of the surgery on a framed link a triply periodic domain, closed by chains of the
handlebodies, is a chain of the product of the lower handlebody with the interval, closed by chains
of the two upper handlebodies along the circles of the two upper families.  So the first Chern class
has on it the value that is read from its primitives on the handlebodies.

## Main results

* `FloerAnalysis.IsCobordismMap.IsLinkTriple.hasChernValue_of_hasCirclePrimitives`: the value.
-/

open scoped Manifold ContDiff
open HeegaardFloer Manifold Set AlgebraicTopology
open FloerAnalysis.TriangleSpinClass FloerTheory.NegativeDefinite

noncomputable section

namespace FloerAnalysis.IsCobordismMap.IsLinkTriple

open FloerTheory.NegativeDefinite.TraceSquare (Plane)

variable {M N : BordismB.ClosedOrientedManifold 3} {D : AnalyticDiagram M.orientation}
  {D' : AnalyticDiagram N.orientation} {r : ℕ}
  {T : Fin r → FramedSphere.Embedding M.orientation 1 2} {W : BordismB M N}
  {c : M.carrier × unitInterval → W.carrier} {h : Fin r → Plane × Plane → W.carrier}
  {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} {hd : D.genus + 1 - 1 = D'.genus + 1 - 1}

/-- **The value of the first Chern class on a closed domain** from the differences of its primitives
along the circles of the two upper families. -/
theorem hasChernValue_of_hasCirclePrimitives (H : IsLinkTriple T W c h e hd)
    {S : AlmostComplexPair W.orientation} {φ : relativeCocycles ℤ W.carrier ℤ (∅ : Set W.carrier) 2}
    (hφ : S.IsChernClass (Submodule.Quotient.mk φ)) {β γ : Fin (D.genus + 1 - 1) → ℤ}
    (hp : HasCirclePrimitives (fun σ => (φ.1 σ : ℚ)) c W.outEnd D.lowerBody D.upperBody D'.upperBody
      D.inclusion (D'.inclusion ∘ e) D.upper (pull e hd D'.upper) β γ)
    (hub : ∀ k, Continuous (D.upper k)) (hug : ∀ k, Continuous (pull e hd D'.upper k))
    {ja jb jc : Fin (D.genus + 1 - 1) → ℤ} {ζ : singularChain W.carrier 2}
    (hζ : IsClosedDomain (range fun p => c (D.inclusion p, 1))
      ((fun x => c (x, 1)) '' D.lowerBody) ((fun x => c (x, 1)) '' D.upperBody)
      (W.outEnd '' D'.upperBody) (fun i => (fun p => c (D.inclusion p, 1)) ∘ D.lower i)
      (fun i => (fun p => c (D.inclusion p, 1)) ∘ D.upper i)
      (fun i => (fun p => c (D.inclusion p, 1)) ∘ pull e hd D'.upper i) ja jb jc ζ) :
    HasChernValue S.spinC ζ (∑ k, jb k * β k + ∑ k, jc k * γ k) := by
  obtain ⟨GA, GB, GC, ζA, ζB, ζC, hGA, hGB, hGC, hA, hB, hC, hb, hg⟩ := hp
  have hc := H.isLinkBordism.1
  have hD := D.isDiagram.complexStructure
  have hD' := D'.isDiagram.complexStructure
  have hψ : singularCoboundary ℚ W.carrier ℚ 2 (fun σ => (φ.1 σ : ℚ)) = 0 := by
    refine (singularCoboundary_comp_addMonoidHom_ringChange ℤ ℚ (Int.castAddHom ℚ) φ.1).trans ?_
    rw [φ.2.2]
    exact funext fun _ => Int.cast_zero
  -- the primitive on the upper handlebody, extended to a cylinder
  let GB' : C(D.upperBody × unitInterval, W.carrier) :=
    ⟨fun a => c (a.1, a.2), hc.continuous.comp (by fun_prop)⟩
  obtain rfl : GB = GB'.comp (cylinderStart _) := ContinuousMap.ext hGB
  obtain ⟨ξ, hξ, hξe⟩ := IsPrimitiveAlong.exists_prod hψ hB
  -- the points of the surface
  let lo : C(D.Surface, D.lowerBody) :=
    ⟨fun p => ⟨D.inclusion p, (hD.range_eq.le (mem_range_self p)).1⟩,
      hD.isEmbedding.continuous.subtype_mk _⟩
  let up : C(D.Surface, D.upperBody) :=
    ⟨fun p => ⟨D.inclusion p, (hD.range_eq.le (mem_range_self p)).2⟩,
      hD.isEmbedding.continuous.subtype_mk _⟩
  let up' : C(D.Surface, D'.upperBody) :=
    ⟨fun p => ⟨D'.inclusion (e p), (hD'.range_eq.le (mem_range_self (e p))).2⟩,
      (hD'.isEmbedding.continuous.comp e.continuous).subtype_mk _⟩
  let atTime {Z : Type} [TopologicalSpace Z] (t : unitInterval) : C(Z, Z × unitInterval) :=
    ⟨fun a => (a, t), by fun_prop⟩
  have hcom : ∀ p, W.outEnd (D'.inclusion (e p)) = c (D.inclusion p, 1) := H.isCommonSurface.2.2.1
  let b : Fin (D.genus + 1 - 1) → C(Circle, D.Surface) := fun k => ⟨D.upper k, hub k⟩
  let g : Fin (D.genus + 1 - 1) → C(Circle, D.Surface) := fun k => ⟨_, hug k⟩
  refine hasChernValue_of_linearCombination_eq hφ hζ ?_
  have key := linearCombination_eq_of_isClosedDomain (j := GA) (j' := GB') (j'' := GC)
    (by
      rw [show ⇑GA = _ from funext hGA]
      exact hc.isEmbedding.comp
        (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id))
    (hc.isEmbedding.comp (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id))
    (by
      rw [show ⇑GC = _ from funext hGC]
      exact W.isEmbedding_outEnd.comp Topology.IsEmbedding.subtypeVal) hA hξ hC
    (range_subset_iff.2 fun p => ⟨(lo p, 1), hGA _⟩)
    (image_subset_iff.2 fun x hx => ⟨(⟨x, hx⟩, 1), hGA _⟩)
    (image_subset_iff.2 fun x hx => ⟨(⟨x, hx⟩, 1), rfl⟩)
    (image_subset_iff.2 fun x hx => ⟨⟨x, hx⟩, hGC _⟩) hζ
    (b₀ := fun k => (atTime 1).comp (lo.comp (b k)))
    (c₀ := fun k => (atTime 1).comp (lo.comp (g k)))
    (b₁ := fun k => (atTime 1).comp (up.comp (b k))) (c₁ := fun k => up'.comp (g k))
    (fun k z => hGA _) (fun k z => hGA _) (fun k z => rfl)
    (fun k z => (hGC _).trans (hcom _))
  rw [key]
  push_cast
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  · rw [← hb k ((atTime 0).comp (lo.comp (b k))) (up.comp (b k)) fun _ => ⟨rfl, rfl, rfl⟩, ← hξe]
    exact (IsPrimitiveAlong.loopValue_sub_eq hA hξ
      (G := ⟨fun q => (lo (b k q.2), q.1), by fun_prop⟩)
      (G' := ⟨fun q => (up (b k q.2), q.1), by fun_prop⟩) fun _ => hGA _).symm
  · exact hg k _ _ fun _ => ⟨rfl, rfl, rfl⟩

end FloerAnalysis.IsCobordismMap.IsLinkTriple

end
