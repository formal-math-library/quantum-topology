import Canon.Bridge.Proofs.KneserMilnor.TopOrientation
import Canon.Export.Manifold.Orientation

/-!
# Preservation of an orientation at a point

Two conditions say that the germ of a map at a point carries the orientation of its source to that
of its target, by restriction to a small neighbourhood.  The one asks for a neighbourhood on which
the map is injective, the other for one on which it takes the value at the point only once.

## Main results

* `Published3.Links.carries_iff_preservesOrientationAt`
-/

open AlgebraicTopology Set

universe u

namespace Published3.Links

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [T1Space M] [TopologicalSpace N]

/-- **Preservation of orientations at a point**: a map carries the local classes of one orientation
to those of another at the point `x`, in the sense of `KneserMilnor.Carries`, exactly when it
preserves the orientations at `x` and is injective near `x`. -/
theorem carries_iff_preservesOrientationAt (o : TopManifold.ROrientation ℤ n M)
    (o' : TopManifold.ROrientation ℤ n N) (f : M → N) (x : M) :
    KneserMilnor.Carries (fun y => (o.toFun y).val) (fun y => (o'.toFun y).val) f x ↔
      Export.Manifold.PreservesOrientationAt o o' f x ∧
        ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ InjOn f U := by
  constructor
  · rintro ⟨U, hU, ⟨y, hy⟩, rfl, hc, hi, α, hα, hfα⟩
    exact ⟨⟨U, hU, hy, hc, fun z hz h => hi hz hy h, α, hα, hfα⟩, U, hU, hy, hi⟩
  · rintro ⟨⟨U, hU, hx, hc, hne, α, hα, hfα⟩, V, hV, hxV, hi⟩
    let w : ↥(U ∩ V) := ⟨x, hx, hxV⟩
    let ι : ↥(U ∩ V) → U := inclusion inter_subset_left
    have hι : Topology.IsOpenEmbedding ι :=
      .of_comp _ hU.isOpenEmbedding_subtypeVal (hU.inter hV).isOpenEmbedding_subtypeVal
    obtain ⟨β, rfl⟩ := (homologyAlong.bijective_map ℤ ι hι w n).2 α
    have hfc : Continuous (f ∘ (Subtype.val : ↥(U ∩ V) → M)) := hc.domRestrict.comp hι.continuous
    have hfi : Function.Injective (f ∘ (Subtype.val : ↥(U ∩ V) → M)) :=
      fun a b h => Subtype.ext (hi a.2.2 b.2.2 h)
    refine KneserMilnor.Carries.intro (hU.inter hV).isOpenEmbedding_subtypeVal w hfc hfi β ?_ ?_
    · exact (homologyAlong.map_map ℤ ι hι.continuous hι.injective Subtype.val continuous_subtype_val
        Subtype.val_injective w n β).symm.trans hα
    · refine Eq.trans ?_ hfα
      exact congrArg (fun φ => φ.hom β) (relativeHomology.map_comp ℤ (⟨ι, hι.continuous⟩ : C(_, U))
        (⟨fun y => f y.1, hc.domRestrict⟩ : C(U, N)) (subset_univ ({w}ᶜ : Set ↥(U ∩ V)))
        (subset_univ ({ι w}ᶜ : Set U)) (subset_univ ({f x}ᶜ : Set N)) (mapsTo_univ _ _)
        (fun _ hy h => hy (hι.injective h)) (mapsTo_univ _ _)
        (fun (y : U) hy h => hy (Subtype.ext (hne y.1 y.2 (mem_singleton_iff.1 h)))) n)

end Published3.Links
