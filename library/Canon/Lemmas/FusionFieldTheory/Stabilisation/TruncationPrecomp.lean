import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.Truncation
import Canon.Lemmas.HigherCat.EquivariantPairing
import Canon.Lemmas.HigherCat.CoherentReindexEval

/-!
# Restriction of functors to a truncation

A map `T` of a `Γ`-object in `n` directions into the truncation of one in `n + 1` directions
restricts the symmetric monoidal functors out of the latter to functors out of the former with
values in the truncated target.  The restriction commutes with restriction along pairings that
`T` intertwines.

## Main definitions

* `FusionFieldTheory.Stabilise.truncationUnit n`: a diagram into the truncation of its
  extension.
* `FusionFieldTheory.Stabilise.truncationPrecomp T A`: the restriction on spaces of objects.

## Main results

* `FusionFieldTheory.Stabilise.truncationPrecomp_evalAt`: its values at cells.
* `FusionFieldTheory.Stabilise.pair_truncationPrecomp`: its square with two pairings.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

open HigherCat

namespace FusionFieldTheory.Stabilise

open HigherCat.NUpleSimplicialSpace (extensionFunctor truncation)

/-- The canonical map of a diagram to the truncation of its extension: the identity of the level
of an index, read at the index with a zero appended and forgotten. -/
def truncationUnit (n : ℕ) :
    𝟭 (NUpleSimplicialSpace.{u} n) ⟶ extensionFunctor n ⋙ truncation n 1 where
  app X := Functor.whiskerRight
    (eqToHom (congrArg Functor.op (appendZeroFunctor_comp_initFunctor n).symm) :
      (𝟭 (Fin n → SimplexCategory)).op ⟶ (appendZeroFunctor n 1 ⋙ initFunctor n).op) X
  naturality _ _ f := by
    ext k : 2
    exact (f.naturality _).symm


variable {n : ℕ}

/-- An index with a zero appended in a new last direction. -/
abbrev appendZeroShape (n : ℕ) :
    SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ :=
  (𝟭 SegalGamma).prod (appendZeroFunctor n 1).op

/-- The walking objects agree on the indices with a zero appended. -/
def cellAppendZero (n : ℕ) :
    CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n) ⟶
      appendZeroShape n ⋙ CategoryTheory.Prod.snd SegalGamma (Fin (n + 1) → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} (n + 1)).obj (zeroIndex (n + 1)) where
  app d :=
    { app := fun _ => ↾fun _ => ULift.up (Quot.mk _ (toZero ((appendZeroShape n).obj d).2.unop))
      naturality := fun _ _ _ => rfl }
  naturality d d' f := by
    ext c x
    exact ULift.ext _ _ (congrArg (Quot.mk _) (funext fun _ => Subsingleton.elim _ _))

variable {P : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
  {P' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}

/-- Restriction of symmetric monoidal functors along a map into the truncation of their source,
with values in the truncation of their target. -/
def truncationPrecomp (T : P ⟶ P' ⋙ NUpleSimplicialSpace.truncation n 1)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    (symmMonoidalFun P' A).core ⟶
      (symmMonoidalFun P (A ⋙ NUpleSimplicialSpace.truncation n 1)).core :=
  coherentNat.reindex (appendZeroShape n) _ _ ≫
    coherentNat.precomp (Functor.uncurry.map T ⊗ₘ cellAppendZero n) _

/-- The value of a restricted functor at a cell is the value of the functor at its image. -/
theorem truncationPrecomp_evalAt (T : P ⟶ P' ⋙ NUpleSimplicialSpace.truncation n 1)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (x : ((P.obj (1 : ℕ)).obj K) _⦋0⦌) :
    truncationPrecomp T A ≫
        symmMonoidalFun.evalAt (A ⋙ NUpleSimplicialSpace.truncation n 1) K x =
      symmMonoidalFun.evalAt A ((appendZeroFunctor n 1).op.obj K)
        (((T.app (1 : ℕ)).app K).app _ x) := by
  let d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ := ((1 : ℕ), K)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (coherentNat.precomp_evalAt
    (Functor.uncurry.map T ⊗ₘ cellAppendZero n) d _)).trans ?_)
  exact coherentNat.reindex_evalAt (appendZeroShape n) _ _ d _

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
  {R' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} {S S' : SSet.{u}}

/-- Restriction to a truncation commutes with restriction along two pairings intertwined by the
maps into the truncations. -/
theorem pair_truncationPrecomp
    (j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (R.obj m).obj K ⊗ S ⟶ (P.obj m).obj K)
    (hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (R.obj m).map g ▷ S ≫ j m K' = j m K ≫ (P.obj m).map g)
    (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (R.map f).app K ▷ S ≫ j m' K = j m K ≫ (P.map f).app K)
    (j' : ∀ (m : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ),
      (R'.obj m).obj K ⊗ S' ⟶ (P'.obj m).obj K)
    (hmap' : ∀ (m : SegalGamma) (K K' : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (R'.obj m).map g ▷ S' ≫ j' m K' = j' m K ≫ (P'.obj m).map g)
    (happ' : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ),
      (R'.map f).app K ▷ S' ≫ j' m' K = j' m K ≫ (P'.map f).app K)
    (T : P ⟶ P' ⋙ NUpleSimplicialSpace.truncation n 1)
    (T₀ : R ⟶ R' ⋙ NUpleSimplicialSpace.truncation n 1) (g : S ⟶ S')
    (h : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      j m K ≫ (T.app m).app K = ((T₀.app m).app K ⊗ₘ g) ≫ j' m ((appendZeroFunctor n 1).op.obj K))
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    (truncationPrecomp T A ⊗ₘ 𝟙 S) ≫
        symmMonoidalFun.pair j hmap happ (A ⋙ NUpleSimplicialSpace.truncation n 1) =
      ((symmMonoidalFun P' A).core ◁ g) ≫ symmMonoidalFun.pair j' hmap' happ' A ≫
        truncationPrecomp T₀ A := by
  ext c ⟨Z, s⟩
  refine Subtype.ext (funext fun q => funext fun σ => ?_)
  ext e x
  refine congrArg (fun w => (Z.1 q (σ ⋙ appendZeroShape n)).app e (w, x.2)) (Prod.ext ?_ ?_)
  · refine (congrArg (fun ψ => ψ.app e (x.1.1, (SSet.yonedaEquiv.symm s).app e x.2.2))
      (h σ.left.1 σ.left.2)).trans ?_
    exact congrArg (fun v => (j' σ.left.1 ((appendZeroFunctor n 1).op.obj σ.left.2)).app e
        (((T₀.app σ.left.1).app σ.left.2).app e x.1.1, v))
      (congrArg (fun f => f.app e x.2.2) (SSet.yonedaEquiv_symm_comp s g))
  · exact ULift.ext _ _ (congrArg (Quot.mk _) (funext fun _ => Subsingleton.elim _ _))

end FusionFieldTheory.Stabilise
