import Canon.HigherCat.RowsAmbient
import Canon.InfinityCat.AlgebraObjects

/-!
# Values of maps into the powers of a family of rows

A point of the `Γ`-object of all maps into the powers of a family of rows, at `⟨1⟩`, is a chain of
maps to the first power of a row.  The first of them has values in the row.

## Main definitions

* `HigherCat.rowsAmbient.firstValue p`: the value at `p` of the first map of a chain.
* `HigherCat.rowsAmbient.constant 𝒱 K`: the constant chains of constant maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A O G V N : SSet.{u}} (t : A _⦋0⦌) (q : O _⦋0⦌) (i : G _⦋0⦌)

/-- The value at `q` of the transpose of a map `f` is the value of `f` at `q`. -/
theorem curry_comp_evalVertex (f : O ⊗ V ⟶ N) :
    MonoidalClosed.curry f ≫ evalVertex N q = lift (SSet.const q) (𝟙 V) ≫ f := by
  rw [evalVertex, comp_lift_assoc, comp_const, Category.comp_id,
    ← Category.id_comp (MonoidalClosed.curry f), ← lift_whiskerLeft_assoc,
    MonoidalClosed.whiskerLeft_curry_ihom_ev_app]

/-- A point of the simplicial set of maps from `A` to the maps from `O` to the product of `N` with
the maps from `G` to `V` has values in `V` at three vertices.  They can be evaluated one after the
other. -/
theorem evalVertex_comp_app (y : ((ihom A).obj ((ihom O).obj ((ihom G).obj V ⊗ N))) _⦋0⦌) :
    (evalVertex _ t ≫ evalVertex _ q ≫ fst _ _ ≫ evalVertex _ i).app _ y =
      (lift (SSet.const i) (𝟙 O) ≫ MonoidalClosed.uncurry
        ((homVertexEquiv _ _).symm (((homVertexEquiv _ _).symm y).app _ t) ≫ fst _ _)).app _ q := by
  obtain ⟨g, rfl⟩ := (homVertexEquiv _ _).surjective y
  obtain ⟨h, hh⟩ := (homVertexEquiv _ _).surjective (g.app _ t)
  rw [Equiv.symm_apply_apply, ← hh, Equiv.symm_apply_apply, MonoidalClosed.uncurry_eq,
    lift_whiskerLeft_assoc, Category.id_comp]
  refine (congrArg (fun z => (fst _ _ ≫ evalVertex _ i).app _ ((evalVertex _ q).app _ z))
    ((evalVertex_homVertexEquiv g t).trans hh.symm)).trans ?_
  refine (congrArg ((fst _ _ ≫ evalVertex _ i).app _) (evalVertex_homVertexEquiv h q)).trans ?_
  have e : h ≫ fst _ _ ≫ evalVertex V i =
      lift (SSet.const i) (h ≫ fst _ _) ≫ (ihom.ev G).app V := by
    rw [evalVertex, comp_lift_assoc, comp_lift_assoc, comp_const, comp_const, Category.comp_id]
  exact congrArg (fun φ => φ.app _ q) e

/-- The value at three vertices of the maps that do not depend on their arguments. -/
theorem curry_snd_comp_evalVertex (π : O ⟶ N) :
    MonoidalClosed.curry (snd A V ≫ MonoidalClosed.curry
      (lift (snd O V ≫ MonoidalClosed.curry (snd G V)) (fst O V ≫ π))) ≫
        evalVertex _ t ≫ evalVertex _ q ≫ fst _ _ ≫ evalVertex _ i = 𝟙 V := by
  rw [← Category.assoc, curry_comp_evalVertex, lift_snd_assoc, Category.id_comp,
    ← Category.assoc, curry_comp_evalVertex, Category.assoc, lift_fst_assoc, Category.assoc,
    curry_comp_evalVertex, lift_snd_assoc, lift_snd, Category.id_comp]

end InfinityCat

namespace HigherCat.rowsAmbient

open InfinityCat

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {K : Fin (n + 1 + m) → SimplexCategory}
  (p : (NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))) _⦋0⦌)

/-- The value at `p` of the first map of a chain, in a row. -/
noncomputable def firstValue : ((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K) ⟶
    𝒱.obj (op ((dropFunctor (n + 1) m).obj K)) :=
  evalVertex _ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) ≫ evalVertex _ p ≫
    fst _ _ ≫ evalVertex _ (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj (1 : ℕ)))))

variable (𝒱 K) in
/-- The constant chains of the maps that are constant in the first power of a row. -/
noncomputable def constant : 𝒱.obj (op ((dropFunctor (n + 1) m).obj K)) ⟶
    ((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K) :=
  MonoidalClosed.curry (snd _ _ ≫ MonoidalClosed.curry (lift
    (snd _ _ ≫ MonoidalClosed.curry (snd (gammaUnder.{u}.obj (op ((1 : ℕ) : SegalGamma))) _))
    (fst _ _ ≫ NDelta.overProj ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)))))

/-- The values of a constant chain. -/
theorem constant_comp_firstValue : constant 𝒱 K ≫ firstValue p = 𝟙 _ := by
  exact curry_snd_comp_evalVertex _ p _ _

end HigherCat.rowsAmbient
