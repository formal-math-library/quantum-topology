/-
Extensions of framed links: the notion of the proofs and official sublinks.
-/
import Canon.Lemmas.Links2.Proofs.Knot.SpatialFramedLink
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Defs
import Canon.Published2.FramedSublink

/-!
# Extensions of framed links

The framed links of the proofs are framed by vector fields. One of them is an extension of another
when it has all components of the other, with their fields, and further ones. The framings of the
official framed links are integers. An extension contains the smaller link as an official sublink.

## Main results

* `Published2.Links.SpatialFramedLink.isExtension_iff`: a framed link is an extension of an official
  sublink with the same fields.
* `Published2.Links.SpatialFramedLink.exists_isExtension`: every official sublink arises so.
-/

noncomputable section

open Canon

namespace Published2.Links.SpatialFramedLink

variable {F G : SpatialFramedLink}

/-- The framed link `G` extends `F`, whose components have the numbers `e i` in `G`, exactly when
the official framed link of `F` is the sublink of that of `G` given by `e` and the fields of the
common components are the same. -/
theorem isExtension_iff {e : Fin F.numComponents ↪ Fin G.numComponents} :
    F.IsExtension G e ↔ sphereLink F = IntFramedLink.sublink (sphereLink G) e ∧
      ∀ i, G.framing (e i) = F.framing i := by
  refine ⟨fun h => ⟨?_, fun i => (h i).2⟩, fun ⟨h, hv⟩ i => ⟨funext fun t => ?_, hv i⟩⟩
  · obtain ⟨⟨n, γ, _, _, _, _⟩, v, _⟩ := F
    change Fin n ↪ _ at e
    change Fin n → _ at v
    obtain rfl : (fun i => G.curve (e i)) = γ := funext fun i => (h i).1
    obtain rfl : (fun i => G.framing (e i)) = v := funext fun i => (h i).2
    rfl
  · have ht : (2 * Real.pi)⁻¹ * (2 * Real.pi * t) = t := inv_mul_cancel_left₀ (by positivity) t
    have h' := Knot.stereoInv_injective (congrArg (fun L => L.toLink i (2 * Real.pi * t)) h)
    change F.curve i ((2 * Real.pi)⁻¹ * (2 * Real.pi * t)) =
      G.curve (e i) ((2 * Real.pi)⁻¹ * (2 * Real.pi * t)) at h'
    rw [ht] at h'
    exact h'.symm

/-- Every official sublink of a framed link of the proofs belongs to a framed link that it
extends. -/
theorem exists_isExtension (G : SpatialFramedLink) {m : ℕ} (e : Fin m ↪ Fin G.numComponents) :
    IntFramedLink.sublink (sphereLink G) e = sphereLink (G.selectComponents e) ∧
      (G.selectComponents e).IsExtension G e :=
  ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩

end Published2.Links.SpatialFramedLink
