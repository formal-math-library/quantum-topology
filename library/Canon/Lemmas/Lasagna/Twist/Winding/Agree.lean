/-
Links with the same vectors in a part of the sphere.
-/
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Lasagna.Twist.Base.Cylinder
import Canon.Lemmas.Lasagna.Twist.Saddle.Basic

/-!
# Agreement of links

A union has the vectors of one of its parts off the other part, a planar level depends on the
vectors in the chart only, and a map which fixes the points outside a set keeps a link inside.

## Main results

* `Lasagna.SphereLink.carrier_eq_union`: the points of a union.
* `Lasagna.SphereLink.mem_iff_of_union`: a union off one part.
* `Lasagna.SphereLink.IsPlanarLevel.of_mem_iff`: a level of the vectors in the chart.
* `Lasagna.SphereLink.carrier_subset_of_isMappedTo`: an image inside a set.
-/

open scoped Manifold ContDiff
open Set Function
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna.SphereLink

/-- The sphere. -/
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {K K' M U : SphereLink}

/-- The points of a union. -/
theorem carrier_eq_union (ht : U.tangents = K.tangents ∪ M.tangents) :
    U.carrier = K.carrier ∪ M.carrier := by
  rw [OrientedFramedLink.carrier, ht, image_union]
  rfl

/-- Off the points of `M` a union of `K` and `M` has the vectors of `K`. -/
theorem mem_iff_of_union (ht : U.tangents = K.tangents ∪ M.tangents)
    (hf : U.framing = K.framing ∪ M.framing) {v : TangentBundle (𝓡 3) S3}
    (hv : v.proj ∉ M.carrier) :
    (v ∈ K.tangents ↔ v ∈ U.tangents) ∧ (v ∈ K.framing ↔ v ∈ U.framing) := by
  rw [ht, hf]
  exact ⟨⟨Or.inl, fun h => h.resolve_right fun h' => hv ⟨v, h', rfl⟩⟩,
    ⟨Or.inl, fun h => h.resolve_right fun h' => hv (M.proj_mem_carrier_of_mem_framing h')⟩⟩

/-- Links with the same vectors over the chart are the same levels in it. -/
theorem IsPlanarLevel.of_mem_iff {q : Slice → S3} {V : Set Slice} {f : ℂ → ℝ}
    (h : K.IsPlanarLevel q V f)
    (hm : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∈ q '' V →
      (v ∈ K.tangents ↔ v ∈ K'.tangents) ∧ (v ∈ K.framing ↔ v ∈ K'.framing)) :
    K'.IsPlanarLevel q V f := by
  refine ⟨fun p hp => (Iff.trans ?_ (h.mem_carrier p hp)),
    fun v hv => (hm v hv).1.symm.trans (h.mem_tangents v hv),
    fun v hv => (hm v hv).2.symm.trans (h.mem_framing v hv)⟩
  constructor
  · rintro ⟨v, hv, hvp⟩
    exact ⟨v, (hm v ⟨p, hp, hvp.symm⟩).1.2 hv, hvp⟩
  · rintro ⟨v, hv, hvp⟩
    exact ⟨v, (hm v ⟨p, hp, hvp.symm⟩).1.1 hv, hvp⟩

/-- A map which fixes the points outside a set keeps a link in it. -/
theorem carrier_subset_of_isMappedTo {d : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (h : K.IsMappedTo d K')
    {O : Set S3} (hK : K.carrier ⊆ O) (hd : ∀ y ∉ O, d y = y) : K'.carrier ⊆ O := by
  rw [OrientedFramedLink.carrier_eq_image h]
  rintro _ ⟨x, hx, rfl⟩
  by_contra hy
  exact hy ((d.injective (hd _ hy)).symm ▸ hK hx)

end Lasagna.SphereLink

end
