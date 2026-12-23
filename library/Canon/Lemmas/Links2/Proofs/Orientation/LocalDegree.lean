import Canon.Lemmas.Export.LocalDegreePreserves

/-!
# Matching orientations and preserving orientation at a point

The proofs compare orientations of two manifolds `M` and `N` along a pair of open embeddings
`j : W → M` and `g : W → N` (`Export.Matches`): at a point `w` some class of the local homology of
`W` goes to the orientation of `M` under `j` and to that of `N` under `g`. The official notion is
that a map `f : M → N` preserves orientation at a point (`Export.Manifold.PreservesOrientationAt`).
They agree for every map `f` that extends `g ∘ j⁻¹`.

## Main statements

* `Published2.Links.Orientation.matches_iff_preservesOrientationAt`
-/

open AlgebraicTopology Set Topology TopManifold

universe u

namespace Published2.Links.Orientation

variable {n : ℕ} {M N W : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace W]

/-- Let `j : W → M` and `g : W → N` be open embeddings and `f : M → N` any map with `f ∘ j = g`. The
embeddings match the orientations `o` of `M` and `o'` of `N` at the point `w` exactly when `f`
preserves orientation at `j w`. -/
theorem matches_iff_preservesOrientationAt [T2Space M] {j : W → M} (hj : IsOpenEmbedding j)
    {g : W → N} (hg : IsOpenEmbedding g) {f : M → N} (hf : ∀ w, f (j w) = g w)
    (o : ROrientation ℤ n M) (o' : ROrientation ℤ n N) (w : W) :
    Export.Matches j hj g hg (fun x => (o.toFun x).val) (fun y => (o'.toFun y).val) w ↔
      Export.Manifold.PreservesOrientationAt o o' f (j w) := by
  obtain rfl : f ∘ j = g := funext hf
  let i : W ≃ₜ range j := hj.isEmbedding.toHomeomorph
  have hi : IsOpenEmbedding i := i.isOpenEmbedding
  have he : IsOpenEmbedding ((range j).domRestrict f) := by
    convert hg.comp i.symm.isOpenEmbedding
    exact funext fun x => congrArg ((range j).domRestrict f) (i.apply_symm_apply x).symm
  rw [Export.preservesOrientationAt_iff_matches hj.isOpen_range he o o' (mem_range_self w)]
  have h₁ (α : homologyAlong ℤ ({w} : Set W) n) := homologyAlong.map_map ℤ i hi.continuous
    hi.injective Subtype.val continuous_subtype_val Subtype.val_injective w n α
  have h₂ (α : homologyAlong ℤ ({w} : Set W) n) := homologyAlong.map_map ℤ i hi.continuous
    hi.injective ((range j).domRestrict f) he.continuous he.injective w n α
  constructor
  · rintro ⟨α, h, h'⟩
    exact ⟨(homologyAlong.map ℤ i hi.continuous hi.injective w n).hom α, (h₁ α).trans h,
      (h₂ α).trans h'⟩
  · rintro ⟨β, h, h'⟩
    obtain ⟨α, rfl⟩ := (homologyAlong.bijective_map ℤ i hi w n).2 β
    exact ⟨α, (h₁ α).symm.trans h, (h₂ α).symm.trans h'⟩

end Published2.Links.Orientation
