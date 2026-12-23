import Canon.Lemmas.HigherCat.PathSpace
import Canon.Other.Proofs.HigherCategory.PresentableQuasicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Homotopy

/-!
# The paths of a homotopy of maps of diagrams

A homotopy between two maps of diagrams gives, naturally in the source, paths between the two
compositions with them on mapping spaces, constant at maps along which it stands still.

## Main definitions

* `HigherCat.postcompPaths`: the paths.

## Main results

* `HigherCat.postcompPaths_ev_zero`, `HigherCat.postcompPaths_ev_one`: their ends.
* `HigherCat.const_postcompPaths`: **where the homotopy stands still.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open Canon (mapSpace)

noncomputable section

namespace HigherCat

variable {J : Type} [SmallCategory J] {W W' X Y : J ⥤ SSet.{0}}
  (G : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Y)

/-- Composition with a homotopy, over the interval. -/
def postcompHomotopy (W : J ⥤ SSet.{0}) : Δ[1] ⊗ mapSpace W X ⟶ mapSpace W Y where
  app l := ↾fun p ↦
    { app := fun j ↦ lift (p.2.app j) (snd _ _ ≫ SSet.yonedaEquiv.symm p.1) ≫ G.app j
      naturality := fun i j a ↦ by
        refine SSet.hom_ext fun m ↦ ?_
        ext ⟨w, t⟩
        refine (congrArg (fun y ↦ (G.app j).app m (y, (SSet.yonedaEquiv.symm p.1).app m t))
          (ConcreteCategory.congr_hom (NatTrans.congr_app (p.2.naturality a) m)
            ((w, t) : (W.obj i).obj m × _))).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (G.naturality a) m)
          (((p.2.app i).app m (w, t), (SSet.yonedaEquiv.symm p.1).app m t) :
            (X.obj i).obj m × _) }
  naturality l l' a := by
    ext ⟨t, φ⟩
    refine NatTrans.ext (funext fun j ↦ ?_)
    change lift (W.obj j ◁ SSet.stdSimplex.map a.unop ≫ φ.app j)
        (snd _ _ ≫ SSet.yonedaEquiv.symm ((Δ[1] : SSet.{0}).map a t)) ≫ G.app j =
      W.obj j ◁ SSet.stdSimplex.map a.unop ≫
        lift (φ.app j) (snd _ _ ≫ SSet.yonedaEquiv.symm t) ≫ G.app j
    rw [← Category.assoc (W.obj j ◁ _)]
    refine congrArg (· ≫ G.app j) (hom_ext _ _ ?_ ?_)
    · simp
    · simp only [lift_snd, Category.assoc, whiskerLeft_snd_assoc]
      exact congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv_symm_naturality_left a.unop t).symm

/-- **The paths of a homotopy** between the compositions with its ends. -/
def postcompPaths (W : J ⥤ SSet.{0}) : mapSpace W X ⟶ pathSpace (mapSpace W Y) :=
  MonoidalClosed.curry (postcompHomotopy G W)

/-- The paths start at the composition with the start. -/
theorem postcompPaths_ev_zero {a : X ⟶ Y} (h : ∀ j, SSet.ι₀ ≫ G.app j = a.app j) :
    postcompPaths G W ≫ pathSpace.ev _ 0 = mapSpace.postcomp W a := by
  rw [pathSpace.comp_ev, postcompPaths, MonoidalClosed.uncurry_curry]
  ext l φ
  refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun m ↦ ?_)
  ext w
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h j) m) ((φ.app j).app m w)

/-- The paths end at the composition with the end. -/
theorem postcompPaths_ev_one {b : X ⟶ Y} (h : ∀ j, SSet.ι₁ ≫ G.app j = b.app j) :
    postcompPaths G W ≫ pathSpace.ev _ 1 = mapSpace.postcomp W b := by
  rw [pathSpace.comp_ev, postcompPaths, MonoidalClosed.uncurry_curry]
  ext l φ
  refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun m ↦ ?_)
  ext w
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h j) m) ((φ.app j).app m w)

/-- The paths are natural in the source. -/
theorem precomp_postcompPaths (f : W' ⟶ W) :
    postcompPaths G W ≫ (ihom Δ[1]).map (mapSpace.precomp f Y) =
      mapSpace.precomp f X ≫ postcompPaths G W' := by
  rw [postcompPaths, postcompPaths, ← MonoidalClosed.curry_natural_right,
    ← MonoidalClosed.curry_natural_left]
  refine congrArg MonoidalClosed.curry ?_
  ext l ⟨t, φ⟩
  exact NatTrans.ext (funext fun j ↦ SSet.hom_ext fun m ↦ by ext; rfl)

/-- **Where the homotopy stands still**, at a map into its source, the path is constant. -/
theorem const_postcompPaths (s : W ⟶ X) {a : X ⟶ Y}
    (h : Functor.whiskerRight s (tensorRight (Δ[1] : SSet.{0})) ≫ G =
      mapSpace.proj W Δ[1] ≫ s ≫ a) :
    (SSet.const (mapSpace.ofHom s) : Δ[0] ⟶ _) ≫ postcompPaths G W =
      (SSet.const (mapSpace.ofHom s) : Δ[0] ⟶ _) ≫ mapSpace.postcomp W a ≫
        pathSpace.const (mapSpace W Y) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_left, postcompPaths, pathSpace.const,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  ext l ⟨t, z⟩
  refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun m ↦ ?_)
  ext ⟨w, u⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h j) m)
    ((w, (SSet.yonedaEquiv.symm t).app m u) : (W.obj j).obj m × _)

end HigherCat

end
