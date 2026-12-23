import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Stable.FullInclusion

/-!
# A full inclusion is full on edges

## Main results

* `SSet.IsFullInclusion.exists_edge_map_eq`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.IsFullInclusion

variable {S X : SSet.{u}} {i : S ⟶ X}

/-- A full inclusion is full on edges. -/
theorem exists_edge_map_eq (hi : IsFullInclusion i) {x y : S _⦋0⦌}
    (e : Edge (i.app _ x) (i.app _ y)) : ∃ f : Edge x y, f.map i = e := by
  obtain ⟨g, hg⟩ := hi.exists_lift (SSet.yonedaEquiv.symm e.edge) fun t => by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    obtain rfl | rfl : j = 0 ∨ j = 1 := by
      revert j
      decide
    · exact ⟨x, ((InfinityCat.yonedaEquiv_symm_app_zero e.edge).trans e.src_eq).symm⟩
    · exact ⟨y, ((InfinityCat.yonedaEquiv_symm_app_one e.edge).trans e.tgt_eq).symm⟩
  have he : i.app _ (SSet.yonedaEquiv g) = e.edge := by
    rw [← yonedaEquiv_comp, hg, Equiv.apply_symm_apply]
  exact ⟨Edge.mk (SSet.yonedaEquiv g)
    (hi.app_injective ((δ_naturality_apply i 1 _).trans ((congrArg _ he).trans e.src_eq)))
    (hi.app_injective ((δ_naturality_apply i 0 _).trans ((congrArg _ he).trans e.tgt_eq))),
    Edge.ext he⟩

end SSet.IsFullInclusion
