import Canon.Lemmas.HigherCat.CoherentReindex
import Canon.Lemmas.HigherCat.CoherentNat

/-!
# Evaluation of restricted coherent transformations

A coherent transformation restricted along a functor of shapes and composed with transformations
at both ends evaluates as the given one at the image of the object and of the vertex.

## Main results

* `HigherCat.coherentNat.reindex_evalAt`, `HigherCat.coherentHom.map_evalAt`.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {D D' : Type} [SmallCategory D] [SmallCategory D']

/-- Evaluation after restriction is evaluation at the image. -/
theorem coherentNat.reindex_evalAt (Φ : D' ⥤ D) (F G : D ⥤ SSet.{u}) (d : D')
    (x : F.obj (Φ.obj d) _⦋0⦌) :
    coherentNat.reindex Φ F G ≫ coherentNat.evalAt (F := Φ ⋙ F) d x =
      coherentNat.evalAt (Φ.obj d) x := by
  have key : ∀ {K : SSet.{u}} (φ : CoherentFamily F G K) (τ : ComposableArrows D 0)
      (e : τ = ComposableArrows.mk₀ (Φ.obj d)) (y : F.obj τ.left _⦋0⦌) (hy : HEq y x),
      HEq (lift (SSet.const y)
        (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) ≫ φ 0 τ)
        (φ.evalAt (Φ.obj d) x) := by
    rintro K φ _ rfl y hy
    cases hy
    rfl
  ext Δ φ
  exact congrArg SSet.yonedaEquiv
    (eq_of_heq (key φ.1 (ComposableArrows.mk₀ d ⋙ Φ) (ComposableArrows.ext₀ rfl) x HEq.rfl))

variable {n : ℕ}

/-- On the spaces of objects, a map of coherent transformations evaluates as its source at the
image of the vertex. -/
theorem coherentHom.map_evalAt {P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ}
    {P' : D' ⥤ (Fin n → SimplexCategory)ᵒᵖ} {F G : D ⥤ SSet.{u}} {F' G' : D' ⥤ SSet.{u}}
    (Φ : D' ⥤ D) (h : Φ ⋙ P = P') (α : F' ⟶ Φ ⋙ F) (β : Φ ⋙ G ⟶ G') (d : D')
    (x : F'.obj d _⦋0⦌) :
    (coherentHom.map Φ h α β).app (op (zeroIndex n)) ≫
        coherentHom.evalAt P' (F := F') (G := G') d x =
      coherentHom.evalAt P (F := F) (G := G) (Φ.obj d) ((α.app d).app _ x) ≫ β.app d := by
  subst h
  let cell := (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)
  let a : F' ⊗ ((Φ ⋙ P) ⋙ cell) ⟶ Φ ⋙ (F ⊗ (P ⋙ cell)) :=
    α ⊗ₘ Functor.whiskerRight (eqToHom (rfl : Φ ⋙ P = Φ ⋙ P)) cell
  let y : ((F' ⊗ ((Φ ⋙ P) ⋙ cell)).obj d) _⦋0⦌ :=
    ⟨x, ULift.up (Quot.mk _ (toZero ((Φ ⋙ P).obj d).unop))⟩
  change (coherentNat.reindex Φ (F ⊗ (P ⋙ cell)) G ≫ coherentNat.precomp a (Φ ⋙ G) ≫
    coherentNat.postcomp _ β) ≫ coherentNat.evalAt d y = _
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
  refine (congrArg (fun t => _ ≫ _ ≫ t) (coherentNat.postcomp_evalAt β d y)).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ β.app d) (coherentNat.precomp_evalAt a d y)))).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ β.app d) ?_)
  have hy : (a.app d).app _ y =
      (⟨(α.app d).app _ x, ULift.up (Quot.mk _ (toZero (P.obj (Φ.obj d)).unop))⟩ :
        ((Φ ⋙ (F ⊗ (P ⋙ cell))).obj d) _⦋0⦌) :=
    Prod.ext rfl (ULift.ext _ _ (congrArg (Quot.mk _) (funext fun _ => Subsingleton.elim _ _)))
  exact (coherentNat.reindex_evalAt Φ (F ⊗ (P ⋙ cell)) G d ((a.app d).app _ y)).trans
    (congrArg (coherentNat.evalAt (Φ.obj d)) hy)

end HigherCat
