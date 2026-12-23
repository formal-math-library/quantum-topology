import Canon.HigherFusion.Ribbon.Directions

/-!
# The indices of the levels in two directions

The level `(a, b, •)` of a triple simplicial space sits at the multi-indices `(a, b, c)`.  An
operator of the last entry carries such an index into every multi-index with the same first two
entries.

## Main definitions

* `HigherFusion.levelIndex a b c`: the multi-index `(a, b, c)`.
* `HigherFusion.levelOperator k θ`: into `k`, the identities and `θ`.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

/-- The multi-index `(a, b, c)` of a level in two directions. -/
abbrev levelIndex (a b c : SimplexCategory) : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (a, (consFunctor 1).obj (b, (consFunctor 0).obj (c, zeroIndex 0)))

/-- The operator into a multi-index with the given last component and identities before. -/
def levelOperator (k : Fin 3 → SimplexCategory) {c : SimplexCategory} (θ : c ⟶ k 2) :
    levelIndex (k 0) (k 1) c ⟶ k := fun i =>
  Fin.cases (motive := fun i => levelIndex (k 0) (k 1) c i ⟶ k i) (𝟙 _)
    (Fin.cases (motive := fun i => levelIndex (k 0) (k 1) c i.succ ⟶ k i.succ) (𝟙 _)
      (Fin.cases (motive := fun i => levelIndex (k 0) (k 1) c i.succ.succ ⟶ k i.succ.succ) θ
        fun i => i.elim0)) i

/-- It is natural in the multi-index. -/
theorem levelOperator_comp {k k' : Fin 3 → SimplexCategory} (f : k' ⟶ k) {c c' : SimplexCategory}
    (θ : c' ⟶ k' 2) (φ : c' ⟶ c) (θ' : c ⟶ k 2) (h : θ ≫ f 2 = φ ≫ θ') :
    levelOperator k' θ ≫ f = (consFunctor 2).map (Prod.mkHom (f 0) ((consFunctor 1).map
      (Prod.mkHom (f 1) ((consFunctor 0).map (Prod.mkHom φ (𝟙 (zeroIndex 0))))))) ≫
        levelOperator k θ' := by
  refine funext (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
  · change 𝟙 (k' 0) ≫ f 0 = f 0 ≫ 𝟙 (k 0)
    rw [Category.id_comp, Category.comp_id]
  · change 𝟙 (k' 1) ≫ f 1 = f 1 ≫ 𝟙 (k 1)
    rw [Category.id_comp, Category.comp_id]
  · exact h

/-- Operators of the last entry compose into it. -/
theorem map_comp_levelOperator (k : Fin 3 → SimplexCategory) {c c' : SimplexCategory}
    (φ : c' ⟶ c) (θ : c ⟶ k 2) :
    (consFunctor 2).map (Prod.mkHom (𝟙 (k 0)) ((consFunctor 1).map (Prod.mkHom (𝟙 (k 1))
      ((consFunctor 0).map (Prod.mkHom φ (𝟙 (zeroIndex 0))))))) ≫ levelOperator k θ =
        levelOperator k (φ ≫ θ) := by
  refine funext (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
  · exact Category.id_comp (𝟙 (k 0))
  · exact Category.id_comp (𝟙 (k 1))
  · rfl

end HigherFusion

end
