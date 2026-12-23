import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.Truncation

/-!
# Truncation and extension of diagrams of multi-simplicial spaces

A diagram of `n`-uple simplicial spaces over finite pointed sets is truncated, and extended by a
constant last direction, value by value: at every finite pointed set the truncation is
`HigherCat.NUpleSimplicialSpace.truncation` and the extension is
`HigherCat.NUpleSimplicialSpace.extensionFunctor`.  The same holds for maps and for the canonical
map from the extended truncation.
-/

universe u

namespace Published3.Links.SegalTruncation

open CategoryTheory Opposite HigherCat

variable {n : ℕ}

/-- The truncation of a diagram is the diagram of the truncations of its values. -/
theorem truncate_levels (A : Canon.GammaSpace.{u} (n + 1)) :
    A.truncate.levels = A.levels ⋙ NUpleSimplicialSpace.truncation n 1 := by
  have h : A.truncate = (𝟭 Canon.SegalGamma).prod (appendZeroFunctor n 1).op ⋙ A := by
    rw [← Bridge.snocZero_eq_appendZeroFunctor]
    rfl
  rw [h]
  refine Functor.hext (fun m => rfl) fun m m' f => heq_of_eq (NatTrans.ext (funext fun K => ?_))
  have e : ∀ L (g g' : (L : (Canon.MultiSimplex (n + 1))ᵒᵖ) ⟶ L), g = g' →
      A.map ((f, g) : (m, L) ⟶ (m', L)) = A.map ((f, g') : (m, L) ⟶ (m', L)) := by
    rintro L g g' rfl
    rfl
  exact e _ _ _ ((appendZeroFunctor n 1).op.map_id K)

/-- The extension of a diagram is the diagram of the extensions of its values. -/
theorem extend_levels (A : Canon.GammaSpace.{u} n) :
    A.extend.levels = A.levels ⋙ NUpleSimplicialSpace.extensionFunctor n :=
  rfl

/-- A map of diagrams is extended value by value. -/
theorem extendMap_app {A B : Canon.GammaSpace.{u} n} (F : A ⟶ B) (m : Canon.SegalGamma) :
    (Functor.curry.map (Canon.GammaSpace.extendMap F)).app m =
      (NUpleSimplicialSpace.extensionFunctor n).map ((Functor.curry.map F).app m) :=
  rfl

/-- The canonical map from the extended truncation of a diagram is, at every finite pointed set,
the canonical map from the extended truncation of the value. -/
theorem fromTruncate_app (A : Canon.GammaSpace.{u} (n + 1)) (m : Canon.SegalGamma) :
    (Functor.curry.map A.fromTruncate).app m =
      (NUpleSimplicialSpace.extensionFunctor n).map
          (eqToHom (Functor.congr_obj (truncate_levels A) m)) ≫
        (NUpleSimplicialSpace.truncation.ι n).app (A.levels.obj m) := by
  refine NatTrans.ext (funext fun K => ?_)
  have h := congrArg (fun g => (A.levels.obj m).map g.op) (Bridge.toSnocZero_comp_eqToHom K.unop)
  have h' : (A.levels.obj m).map (eqToHom (Functor.congr_obj
        (Bridge.snocZero_eq_appendZeroFunctor n) ((initFunctor n).obj K.unop))).op ≫
      (A.levels.obj m).map (Canon.MultiSimplex.toSnocZero K.unop).op =
      (A.levels.obj m).map ((collapseLast n).app K.unop).op :=
    ((A.levels.obj m).map_comp _ _).symm.trans h
  change (A.levels.obj m).map (Canon.MultiSimplex.toSnocZero K.unop).op =
    (eqToHom (Functor.congr_obj (truncate_levels A) m)).app (op ((initFunctor n).obj K.unop)) ≫
      (A.levels.obj m).map ((collapseLast n).app K.unop).op
  rw [← h', eqToHom_app, eqToHom_op, eqToHom_map]
  exact ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)).symm

end Published3.Links.SegalTruncation
