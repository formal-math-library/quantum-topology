/-
Faces and further families of Heegaard multi-diagrams.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.AddFamily
import Canon.Lemmas.FloerAnalysis.Diagram.Face
import Canon.Lemmas.Links2.Heegaard.Velocity
import Canon.Lemmas.Links2.Proofs.AttachingCircles.Pointed
import Canon.Published2.MultiDiagram.Families

/-!
# The families of a Heegaard multi-diagram

The proofs choose some of the families of a multi-diagram and add a further one to it.  The chosen
families form the official sub-diagram, and the circles that can be added are the official further
families.

## Main results

* `Published2.Links.MultiDiagram.subdiagram_eq_face`: the sub-diagrams agree.
* `Published2.Links.MultiDiagram.isFurtherFamily_iff`: the further families agree.
-/

open Function HeegaardFloer Set
open scoped ContDiff Manifold

namespace Published2.Links.MultiDiagram

variable {m n : ℕ} (D : FloerAnalysis.MultiDiagram n)

/-- **The sub-diagrams agree**: the official sub-diagram of some families of a multi-diagram is the
face of the proofs, for every injective choice of two or more families. -/
theorem subdiagram_eq_face {e : Fin m → Fin n} (he : Injective e) (hm : 2 ≤ m) :
    Published2.MultiDiagram.subdiagram D ⟨e, he⟩ hm = D.face e he hm :=
  rfl

/-- **The further families agree**: the circles that the proofs can add to a multi-diagram are the
official further families. -/
theorem isFurtherFamily_iff {c : Fin D.d → Circle → D.Surface} :
    D.IsFurtherFamily c ↔ Published2.MultiDiagram.IsFurtherFamily D c := by
  have hv : ∀ hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k), ∀ i,
      CurveFamily.Crosses (D.curve i) c ↔
        ∀ k l, Manifold.Transverse (𝓡 1) (𝓡 1) 𝓘(ℝ, ℂ) (D.curve i k) (c l) := fun hc i =>
    forall₂_congr fun k l => (Heegaard.transverse_iff_velocity
      (D.curve_isSmoothEmbedding i k).contMDiff (hc l).contMDiff).symm
  constructor
  · intro h
    have hp := (AttachingCircles.isPointedFamily_iff D.isOfType D.d_add_one).1
      ⟨h.isSmoothEmbedding, h.disjoint, h.w_notMem, h.component⟩
    refine ⟨hp, fun i => (hv h.isSmoothEmbedding i).1 (h.crosses i), fun i j hij k l r => ?_⟩
    rw [disjoint_left]
    exact fun x hx hx' => (h.no_triple i j hij).le
      ⟨⟨mem_iUnion.2 ⟨k, hx.1⟩, mem_iUnion.2 ⟨l, hx.2⟩⟩, mem_iUnion.2 ⟨r, hx'⟩⟩
  · intro h
    have hp := (AttachingCircles.isPointedFamily_iff D.isOfType D.d_add_one).2 h.isPointedSet
    refine ⟨hp.isSmoothEmbedding, hp.disjoint, hp.notMem, hp.component,
      fun i => (hv hp.isSmoothEmbedding i).2 (h.transverse i), fun i j hij => ?_⟩
    refine eq_empty_of_forall_notMem fun x ⟨⟨hx, hx'⟩, hx''⟩ => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨l, hl⟩ := mem_iUnion.1 hx'
    obtain ⟨r, hr⟩ := mem_iUnion.1 hx''
    exact disjoint_left.1 (h.no_triple_point i j hij k l r) ⟨hk, hl⟩ hr

end Published2.Links.MultiDiagram
