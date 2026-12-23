/-
The surfaces with two collars that are bordisms.
-/
import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalIsometry
import Canon.Lemmas.Topology.OpenPieces

/-!
# The surfaces from which composites of bordisms are glued

The composite of two bordisms is glued from two subsets of their surfaces: the first surface without
the negative side and the core of its outgoing collar, and the second one without that part of the
positive side of its incoming collar which lies outside a neighbourhood of the core.  Both have to
be open, for a surface without boundary to come out.  This is the case if and only if the core of a
bordism has no boundary besides the cores of its collars.

## Main result

* `FurtherTheory.Bordism.exists_eq_iff_isOpen`
-/

open TopologicalSpace Set

universe u

namespace FurtherTheory.Bordism

open CSManifold

variable {S : CSManifold.{u}} {Y₀ Y₁ : Collar S} {M : EuclideanFamily S}
  {i₀ : LocalHom Y₀.total M.total} {i₁ : LocalHom Y₁.total M.total}

/-- **The surfaces that are bordisms.**  Let `i₀` and `i₁` map neighbourhoods of the cores of two
collars to a surface `M` by isometries.  This is a bordism if and only if both positive sides are
embedded in the complement of the negative side and the core of `Y₁`, the core is proper over the
parameters, and the pieces of which composites are made are open: `M` without the negative side and
the core of `Y₁`, and, for each neighbourhood `V` of the core of `Y₀`, `M` without the part of the
positive side of `Y₀` outside `V`. -/
theorem exists_eq_iff_isOpen (h₀ : EuclideanFamily.IsIsometry (.id S) Y₀.toEuclideanFamily M i₀)
    (h₁ : EuclideanFamily.IsIsometry (.id S) Y₁.toEuclideanFamily M i₁)
    (hd₀ : range Y₀.incl ⊆ i₀.domain) (hd₁ : range Y₁.incl ⊆ i₁.domain) :
    (∃ B : Bordism Y₀ Y₁, (⟨B.surface, B.source, B.target⟩ : Σ M : EuclideanFamily S,
      LocalHom Y₀.total M.total × LocalHom Y₁.total M.total) = ⟨M, i₀, i₁⟩) ↔
      (InjOn i₀.map (Subtype.val ⁻¹' (Y₀.plus : Set Y₀.total.space)) ∧
        InjOn i₁.map (Subtype.val ⁻¹' (Y₁.plus : Set Y₁.total.space)) ∧
        Disjoint (i₀.image Y₀.plus) (i₁.image (Y₁.minus ∪ range Y₁.incl)) ∧
        Disjoint (i₁.image Y₁.plus) (i₁.image (Y₁.minus ∪ range Y₁.incl))) ∧
      IsProperMap (fun x : ↥(i₀.image Y₀.plus ∪ i₁.image Y₁.minus)ᶜ => M.proj x.1) ∧
      IsOpen (i₁.image (Y₁.minus ∪ range Y₁.incl))ᶜ ∧
        ∀ V : Opens Y₀.total.space, range Y₀.incl ⊆ V → IsOpen (i₀.image (Y₀.plus \ V))ᶜ := by
  have key (hi : InjOn i₀.map (Subtype.val ⁻¹' (Y₀.plus : Set Y₀.total.space)))
      (h : Disjoint (i₀.image Y₀.plus) (i₁.image (Y₁.minus ∪ range Y₁.incl)))
      (h' : Disjoint (i₁.image Y₁.plus) (i₁.image (Y₁.minus ∪ range Y₁.incl))) := by
    have hm := h'.mono_right (i₁.image_mono subset_union_left)
    exact forall_compl_subset_interior_iff_isOpen (K := range Y₀.incl) h₀.isOpenMap h₁.isOpenMap
      i₁.map.toContinuousMap.continuous hd₁ (Y₁.isClosed_image_core h₁ hd₁) Y₁.compl_core.subset
        hi h (by
          rw [preimage_union, image_union]
          exact hm.union_left (Y₁.disjoint_image_core i₁
            (h₁.isOpenMap _ (Y₁.minus.2.preimage continuous_subtype_val)) hm))
  constructor
  · rintro ⟨B, hB⟩
    cases hB
    exact ⟨⟨B.injOn_source, B.injOn_target, B.disjoint_source, B.disjoint_target⟩,
      B.isProperMap_core, (key B.injOn_source B.disjoint_source B.disjoint_target).1 B.isThickening⟩
  · rintro ⟨⟨hi, hi', h, h'⟩, hp, ho⟩
    exact ⟨⟨M, i₀, i₁, h₀, h₁, hd₀, hd₁, hi, hi', h, h', hp, (key hi h h').2 ho⟩, rfl⟩

end FurtherTheory.Bordism
