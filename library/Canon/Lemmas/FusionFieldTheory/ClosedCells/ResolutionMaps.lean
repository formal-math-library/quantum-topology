/-
Maps of resolutions of targets and of their truncations.
-/
import Canon.HigherCat.LaxArrow
import Canon.HigherCat.Truncation
import Canon.Lemmas.FusionFieldTheory.Stabilisation.TruncationPrecomp
import Canon.Lemmas.HigherCat.Strictification

/-!
# Maps of resolutions

A map of targets gives one of their resolutions, and the truncation of the resolution of a target
maps to the resolution of its truncation; both are compatible with the units.  The strict model
of a homotopy coherent map followed by a map of targets is the strict model followed by the map
of resolutions, and the strict model of a restriction along a map into a truncation is that map
followed by the truncated strict model and the comparison.

## Main definitions

* `FusionFieldTheory.resolutionMap g`: the map of resolutions.
* `FusionFieldTheory.resolutionTruncation A`: the comparison of the truncated resolution.

## Main results

* `FusionFieldTheory.strictify_postcompObj`, `FusionFieldTheory.strictify_truncationPrecomp`:
  the strict models.
* `FusionFieldTheory.isWeakEquivalence_resolutionTruncation`: the comparison is a levelwise weak
  equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Stabilise (appendZeroShape cellAppendZero truncationPrecomp)

noncomputable section

namespace FusionFieldTheory

variable {n : ℕ}

section Postcomposition

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The map of resolutions given by a map of targets. -/
def resolutionMap (g : A ⟶ B) : symmMonoidalFun.resolution A ⟶ symmMonoidalFun.resolution B :=
  Functor.curry.map (Functor.whiskerRight (cobar.map (Functor.uncurry.map g)) kanReplacement)

/-- A component of the map of resolutions. -/
theorem resolutionMap_app_app (g : A ⟶ B) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((resolutionMap g).app m).app K =
      kanReplacement.map ((cobar.map (Functor.uncurry.map g)).app (m, K)) :=
  rfl

/-- The map of resolutions commutes with the units. -/
theorem resolutionUnit_comp_resolutionMap (g : A ⟶ B) :
    symmMonoidalFun.resolutionUnit A ≫ resolutionMap g =
      g ≫ symmMonoidalFun.resolutionUnit B := by
  refine NatTrans.ext (funext fun m => NatTrans.ext (funext fun K => ?_))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (kanReplacementUnit.naturality _).symm)
    |>.trans ((Category.assoc _ _ _).symm.trans ?_))
  exact (congrArg (· ≫ _) (NatTrans.congr_app (cobar.unit_map (Functor.uncurry.map g))
    (m, K))).trans (Category.assoc _ _ _)

/-- **The strict model after a map of targets** is the strict model followed by the map of
resolutions. -/
theorem strictify_postcompObj {F : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (g : A ⟶ B)
    (Z : (symmMonoidalFun F A).Obj) :
    symmMonoidalFun.strictify (symmMonoidalFun.postcompObj g Z) =
      symmMonoidalFun.strictify Z ≫ resolutionMap g := by
  refine NatTrans.ext (funext fun m => NatTrans.ext (funext fun K => ?_))
  have h : cobar.transpose (symmMonoidalFun.postcompObj g Z) =
      cobar.transpose Z ≫ cobar.map (Functor.uncurry.map g) :=
    cobar.transpose_postcomp (Functor.uncurry.map g) Z
  have hm := NatTrans.congr_app h (m, K)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg ((symmMonoidalFun.pointCell F).app (m, K) ≫ ·) ?_
  refine (congrArg (· ≫ _) hm).trans ((Category.assoc _ _ _).trans (Eq.trans
    (congrArg (_ ≫ ·) (kanReplacementUnit.naturality _)) (Category.assoc _ _ _).symm))

end Postcomposition

section Truncation

variable {D D' : Type} [SmallCategory D] [SmallCategory D'] (Φ : D' ⥤ D)

/-- The arrows out of an object go to the arrows out of its image. -/
def corepresentedPush (d : D') :
    corepresented.{u} d ⋙ discrete ⟶ Φ ⋙ corepresented.{u} (Φ.obj d) ⋙ discrete :=
  Functor.whiskerRight
    (show corepresented.{u} d ⟶ Φ ⋙ corepresented.{u} (Φ.obj d) from
      { app := fun e => ↾fun p => ULift.up (Φ.map p.down)
        naturality := fun _ _ _ => by
          ext p
          exact ULift.ext _ _ (Φ.map_comp _ _) }) discrete

/-- The cobar resolution restricted along a functor, in the cobar resolution of the
restriction. -/
def cobarReindex (G : D ⥤ SSet.{u}) : Φ ⋙ cobar G ⟶ cobar (Φ ⋙ G) where
  app d := coherentNat.reindex Φ (corepresented.{u} (Φ.obj d) ⋙ discrete) G ≫
    coherentNat.precomp (corepresentedPush Φ d) (Φ ⋙ G)
  naturality d d' h := by
    ext c φ
    refine Subtype.ext (funext fun q => funext fun σ => ?_)
    refine discrete_tensor_hom_ext fun p => ?_
    ext e y
    exact congrArg (fun v => (φ.1 q (σ ⋙ Φ)).app e (v, y))
      (ULift.ext _ _ (Φ.map_comp h p.down).symm)

/-- The comparison commutes with the units. -/
theorem unit_comp_cobarReindex (G : D ⥤ SSet.{u}) :
    Functor.whiskerLeft Φ (cobar.unit G) ≫ cobarReindex Φ G = cobar.unit (Φ ⋙ G) := by
  ext d c y
  refine Subtype.ext (funext fun q => funext fun σ => ?_)
  refine discrete_tensor_hom_ext fun p => ?_
  ext e x
  change (G.map (Φ.map p.down ≫ ComposableArrows.hom (σ ⋙ Φ))).app e
      ((SSet.yonedaEquiv.symm y).app e x.2) =
    (G.map (Φ.map (p.down ≫ σ.hom))).app e ((SSet.yonedaEquiv.symm y).app e x.2)
  rw [Φ.map_comp]
  rfl

/-- The transpose of a restricted transformation. -/
theorem transpose_reindex {F G : D ⥤ SSet.{u}} (Z : coherentNat F G _⦋0⦌) :
    cobar.transpose ((coherentNat.reindex Φ F G).app _ Z) =
      Functor.whiskerLeft Φ (cobar.transpose Z) ≫ cobarReindex Φ G := by
  ext d c x
  refine Subtype.ext (funext fun q => funext fun σ => ?_)
  refine discrete_tensor_hom_ext fun p => ?_
  ext e y
  rfl

end Truncation

/-- Two commuting squares inside a row of composites. -/
theorem comp_comp_of_squares {C : Type*} [Category C] {X₀ X₁ X₂ Y₁ Y₂ Y₂' Y₃ : C}
    {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {t : X₀ ⟶ Y₁} {p : Y₁ ⟶ X₂} (c : X₂ ⟶ Y₂) (c' : Y₂ ⟶ Y₂')
    {k : Y₂' ⟶ Y₃} {W : C} {k' : Y₂ ⟶ W} {r : W ⟶ Y₃} (hp : a ≫ b = t ≫ p)
    (hk : c' ≫ k = k' ≫ r) :
    a ≫ (b ≫ c ≫ c') ≫ k = t ≫ (p ≫ c ≫ k') ≫ r := by
  simp only [Category.assoc, hk]
  rw [reassoc_of% hp]

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))

/-- The truncation of the resolution of a target, in the resolution of its truncation. -/
def resolutionTruncation :
    symmMonoidalFun.resolution A ⋙ truncation n 1 ⟶
      symmMonoidalFun.resolution (A ⋙ truncation n 1) where
  app m :=
    { app := fun K => kanReplacement.map
        ((cobarReindex (appendZeroShape n) (Functor.uncurry.obj A)).app (m, K))
      naturality := fun K K' g => by
        refine (kanReplacement.map_comp _ _).symm.trans ((congrArg kanReplacement.map ?_).trans
          (kanReplacement.map_comp _ _))
        exact (cobarReindex (appendZeroShape n) (Functor.uncurry.obj A)).naturality
          ((𝟙 m, g) : (m, K) ⟶ (m, K')) }
  naturality m m' f := NatTrans.ext (funext fun K => by
    refine (kanReplacement.map_comp _ _).symm.trans (Eq.trans ?_ (kanReplacement.map_comp _ _))
    refine congrArg kanReplacement.map (Eq.trans ?_
      ((cobarReindex (appendZeroShape n) (Functor.uncurry.obj A)).naturality
        ((f, 𝟙 K) : (m, K) ⟶ (m', K))))
    refine congrArg (· ≫ _) ?_
    exact congrArg (fun t => (cobar (Functor.uncurry.obj A)).map t)
      (Prod.ext rfl ((appendZeroFunctor n 1).op.map_id K).symm :
        ((f, 𝟙 ((appendZeroFunctor n 1).op.obj K)) :
          (m, (appendZeroFunctor n 1).op.obj K) ⟶ (m', (appendZeroFunctor n 1).op.obj K)) =
          (f, (appendZeroFunctor n 1).op.map (𝟙 K))))

/-- A component of the comparison. -/
theorem resolutionTruncation_app_app (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((resolutionTruncation A).app m).app K = kanReplacement.map
      ((cobarReindex (appendZeroShape n) (Functor.uncurry.obj A)).app (m, K)) :=
  rfl

/-- The comparison commutes with the units. -/
theorem resolutionUnit_comp_resolutionTruncation :
    Functor.whiskerRight (symmMonoidalFun.resolutionUnit A) (truncation n 1) ≫
        resolutionTruncation A = symmMonoidalFun.resolutionUnit (A ⋙ truncation n 1) := by
  refine NatTrans.ext (funext fun m => NatTrans.ext (funext fun K => ?_))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (kanReplacementUnit.naturality _).symm)
    |>.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))
  exact NatTrans.congr_app (unit_comp_cobarReindex (appendZeroShape n) (Functor.uncurry.obj A))
    (m, K)

variable {A}

/-- **The strict model of a restriction to a truncation.** -/
theorem strictify_truncationPrecomp {P : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {P' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (T : P ⟶ P' ⋙ truncation n 1)
    (Z : (symmMonoidalFun P' A).Obj) :
    symmMonoidalFun.strictify ((truncationPrecomp T A).app (op ⦋0⦌) Z) =
      T ≫ Functor.whiskerRight (symmMonoidalFun.strictify Z) (truncation n 1) ≫
        resolutionTruncation A := by
  refine NatTrans.ext (funext fun m => NatTrans.ext (funext fun K => ?_))
  have h : cobar.transpose ((truncationPrecomp T A).app (op ⦋0⦌) Z) =
      (Functor.uncurry.map T ⊗ₘ cellAppendZero n) ≫
        Functor.whiskerLeft (appendZeroShape n) (cobar.transpose Z) ≫
          cobarReindex (appendZeroShape n) (Functor.uncurry.obj A) :=
    (cobar.transpose_precomp _ _).trans
      (congrArg (_ ≫ ·) (transpose_reindex (appendZeroShape n) Z))
  have hm := NatTrans.congr_app h (m, K)
  have hp : (symmMonoidalFun.pointCell P).app (m, K) ≫
      (Functor.uncurry.map T ⊗ₘ cellAppendZero n).app (m, K) =
      (T.app m).app K ≫
        (symmMonoidalFun.pointCell P').app (m, (appendZeroFunctor n 1).op.obj K) := by
    ext c x
    exact Prod.ext rfl (ULift.ext _ _ (congrArg (Quot.mk _)
      (funext fun _ => Subsingleton.elim _ _)))
  refine (congrArg (fun t => (symmMonoidalFun.pointCell P).app (m, K) ≫ t ≫
    kanReplacementUnit.app _) hm).trans ?_
  exact comp_comp_of_squares _ _ hp (kanReplacementUnit.naturality _)

/-- The comparison is a levelwise weak equivalence. -/
theorem isWeakEquivalence_resolutionTruncation (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((resolutionTruncation A).app m).app K) := by
  have h := symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app (A ⋙ truncation n 1) m K
  rw [← resolutionUnit_comp_resolutionTruncation A] at h
  exact HigherCat.IsWeakEquivalence.of_comp_left
    (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A m
      ((appendZeroFunctor n 1).op.obj K)) h

end FusionFieldTheory
