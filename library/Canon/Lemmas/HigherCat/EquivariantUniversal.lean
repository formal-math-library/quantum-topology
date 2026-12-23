/-
The universal property of the simplicial set of equivariant maps.
-/
import Canon.Lemmas.HigherCat.EquivariantPairing

/-!
# The universal property of the simplicial set of equivariant maps

Let a simplicial monoid `G` act on `S` and `K`.  The maps from a simplicial set `W` to the
simplicial set of equivariant maps from `S` to `K` are the maps `W × S ⟶ K` that are equivariant in
the second argument.

## Main results

* `HigherCat.equivariantHom.existsUnique_curry_eq`: the universal property.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace HigherCat

/-- **The universal property of `map(S, K)^G`**: every map from `W` to the simplicial set of
equivariant maps from `S` to `K` is given by exactly one map `W × S ⟶ K` that is equivariant in the
second argument. -/
theorem equivariantHom.existsUnique_curry_eq (G : SSet.{u}) [MonObj G] {W S K : SSet.{u}}
    [ModObj G S] [ModObj G K] (f : W ⟶ (equivariantHom G S K).toSSet) :
    ∃! p : W ⊗ S ⟶ K, ∃ hp : ∀ (c : SimplexCategoryᵒᵖ) (w : W.obj c) (g : G.obj c) (s : S.obj c),
      p.app c (w, smulApp G S g s) = smulApp G K g (p.app c (w, s)), curry G p hp = f := by
  have hf : ∀ {c d : SimplexCategoryᵒᵖ} (θ : c ⟶ d) (w : W.obj c) (s : S.obj d),
      (f.app d (W.map θ w)).1.app d (𝟙 d) s = (f.app c w).1.app d θ s := fun {c d} θ w s =>
    (congrArg (fun x => x.1.app d (𝟙 d) s) (congrArg (fun k => k w) (f.naturality θ))).trans
      (congrArg (fun b => (f.app c w).1.app d b s) (Category.comp_id θ))
  refine ⟨{ app := fun c => ↾fun x => (f.app c x.1).1.app c (𝟙 c) x.2
            naturality := fun c d θ => ?_ }, ⟨fun c w g s => (f.app c w).2 c (𝟙 c) g s, ?_⟩, ?_⟩
  · ext x
    refine (hf θ x.1 (S.map θ x.2)).trans ?_
    refine (congrArg (fun b => (f.app c x.1).1.app d b (S.map θ x.2))
      (Category.id_comp θ).symm).trans ?_
    exact congrArg (fun k => k x.2) ((f.app c x.1).1.naturality θ (𝟙 c))
  · ext n z
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext s
    exact hf b z s
  · rintro p ⟨hp, rfl⟩
    ext c x
    exact congrArg (fun w => p.app c (w, x.2)) (Functor.map_id_apply W _ x.1).symm

end HigherCat
