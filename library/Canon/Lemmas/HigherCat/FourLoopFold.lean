/-
The monoidal product of 4-fold loops at the unit is their composite.
-/
import Canon.Lemmas.HigherCat.ClosedCellsSource
import Canon.Lemmas.HigherCat.EndomorphismFold
import Canon.Lemmas.HigherCat.LoopGammaMonoidal

/-!
# The product of 4-fold loops at the unit

The 4-fold looping of a 4-uple simplicial space at an object is the space of arrows, from the
threefold iterated identity to itself, of the threefold looping, which is a simplicial space.
Read so, the product of two 4-fold loops at the unit of a symmetric monoidal 4-fold Segal space
is a composite of the two, by the argument of Eckmann and Hilton.

## Main statements

* `HigherCat.NUpleSimplicialSpace.iteratedLooping.sigma_base_three`: the threefold looping with
  its iterated identity, written out.
* `HigherCat.IsSymmetricMonoidal.fourLoop_pair_and_fold`: every pair of loops is the pair of
  factors of a loop over `⟨2⟩`, whose product is the composite of the pair.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace TensorCat

/-- Looping `k + 1` times, with the iterated identity, is looping `k` times at the identity arrow
of the looping. -/
theorem NUpleSimplicialSpace.iteratedLooping.sigma_base_succ (k : ℕ) {n : ℕ}
    (X : NUpleSimplicialSpace.{u} (n + (k + 1))) (x : X.Obj) :
    (⟨iteratedLooping (k + 1) X x, iteratedLooping.base (k + 1) X x⟩ :
      Σ W : NUpleSimplicialSpace.{u} n, W.Obj) =
      ⟨iteratedLooping k (X.homSpace x x) (X.idHom x),
        iteratedLooping.base k (X.homSpace x x) (X.idHom x)⟩ :=
  rfl

/-- The threefold looping with its iterated identity, written out. -/
theorem NUpleSimplicialSpace.iteratedLooping.sigma_base_three (X : NUpleSimplicialSpace.{u} 4)
    (x : X.Obj) :
    (⟨iteratedLooping 3 (n := 1) X x, iteratedLooping.base 3 (n := 1) X x⟩ :
      Σ W : NUpleSimplicialSpace.{u} 1, W.Obj) =
      ⟨((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)).homSpace
          ((X.homSpace x x).idHom (X.idHom x)) ((X.homSpace x x).idHom (X.idHom x)),
        ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)).idHom
          ((X.homSpace x x).idHom (X.idHom x))⟩ :=
  ((iteratedLooping.sigma_base_succ 2 (n := 1) X x).trans
    ((iteratedLooping.sigma_base_succ 1 (n := 1) _ _).trans
      (iteratedLooping.sigma_base_succ 0 (n := 1) _ _)))

/-- The pairs and products of the objects of spaces equal to the endomorphisms of the iterated
identities of a `k`-fold looping, with the maps of `Γ` acting as on these. -/
theorem IsSymmetricMonoidal.exists_factors_and_π₀_mk_fold_eq_iteratedLooping {k : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)} (hA : IsSymmetricMonoidal A)
    (e : (A.obj (0 : ℕ)).Obj) {W : SegalGamma → NUpleSimplicialSpace.{u} 0}
    {φ : ∀ {m m' : SegalGamma}, (m ⟶ m') → (W m ⟶ W m')}
    (hW : ∀ m, W m = (iteratedLooping k (A.obj m) (gammaBase A e m)).homSpace
      (iteratedLooping.base k (A.obj m) (gammaBase A e m))
      (iteratedLooping.base k (A.obj m) (gammaBase A e m)))
    (hφ : ∀ {m m' : SegalGamma} (f : m ⟶ m'), HEq (φ f) (homSpaceMapOfEq
      (iteratedLoopingMap k (A.map f) (objMap_map_gammaBase A e f))
      (objMap_iteratedLoopingMap_base k _ (objMap_map_gammaBase A e f))
      (objMap_iteratedLoopingMap_base k _ (objMap_map_gammaBase A e f))))
    {X : NUpleSimplicialSpace.{u} 1} {x : X.Obj}
    (hX : (⟨iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)),
        iteratedLooping.base k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))⟩ :
      Σ X : NUpleSimplicialSpace.{u} 1, X.Obj) = ⟨X, x⟩) :
    (∀ p q : (W (1 : ℕ)).Obj, ∃ t : (W (2 : ℕ)).Obj,
      SSet.π₀.mk (objMap (φ (SegalGamma.segalMorphism 2 0)) t) = SSet.π₀.mk p ∧
        SSet.π₀.mk (objMap (φ (SegalGamma.segalMorphism 2 1)) t) = SSet.π₀.mk q) ∧
      ∀ (t : (W (2 : ℕ)).Obj) (p q r : (W (1 : ℕ)).Obj) (p' q' r' : (X.homSpace x x).Obj),
        HEq p p' → HEq q q' → HEq r r' → IsCompositeArrow X p' q' r' →
        SSet.π₀.mk (objMap (φ (SegalGamma.segalMorphism 2 0)) t) = SSet.π₀.mk p →
        SSet.π₀.mk (objMap (φ (SegalGamma.segalMorphism 2 1)) t) = SSet.π₀.mk q →
        SSet.π₀.mk (objMap (φ SegalGamma.fold) t) = SSet.π₀.mk r :=
  IsSymmetricMonoidal.exists_factors_and_π₀_mk_fold_eq (L := HigherCat.loopGamma k A e)
    (b := fun m => iteratedLooping.base k (A.obj m) (gammaBase A e m))
    (hb := fun f => objMap_iteratedLoopingMap_base k _ (objMap_map_gammaBase A e f))
    (hA.loopGamma e) hW hφ hX

/-- Every pair of 4-fold loops at the unit of a symmetric monoidal 4-fold Segal space is, up to
paths, the pair of factors of a loop `t` of `A⟨2⟩`; and the product of the factors of such a `t`
is their composite, in any space equal to the threefold looping at the unit. -/
theorem IsSymmetricMonoidal.fourLoop_pair_and_fold
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 4)} (hA : IsSymmetricMonoidal A)
    (e : (A.obj (0 : ℕ)).Obj) {X : NUpleSimplicialSpace.{u} 1} {x : X.Obj}
    (hX : (⟨iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)),
        iteratedLooping.base 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))⟩ :
      Σ X : NUpleSimplicialSpace.{u} 1, X.Obj) = ⟨X, x⟩) :
    (∀ p q : (iteratedLooping 4 (n := 0) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj,
      ∃ t : (iteratedLooping 4 (n := 0) (A.obj (2 : ℕ)) (gammaBase A e (2 : ℕ))).Obj,
        SSet.π₀.mk (objMap (iteratedLoopingMap 4 (n := 0) (A.map (SegalGamma.segalMorphism 2 0))
            (objMap_map_gammaBase A e _)) t) = SSet.π₀.mk p ∧
          SSet.π₀.mk (objMap (iteratedLoopingMap 4 (n := 0) (A.map (SegalGamma.segalMorphism 2 1))
            (objMap_map_gammaBase A e _)) t) = SSet.π₀.mk q) ∧
      ∀ (t : (iteratedLooping 4 (n := 0) (A.obj (2 : ℕ)) (gammaBase A e (2 : ℕ))).Obj)
        (p q r : (iteratedLooping 4 (n := 0) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj)
        (p' q' r' : (X.homSpace x x).Obj),
        HEq p p' → HEq q q' → HEq r r' → IsCompositeArrow X p' q' r' →
        SSet.π₀.mk (objMap (iteratedLoopingMap 4 (n := 0) (A.map (SegalGamma.segalMorphism 2 0))
            (objMap_map_gammaBase A e _)) t) = SSet.π₀.mk p →
        SSet.π₀.mk (objMap (iteratedLoopingMap 4 (n := 0) (A.map (SegalGamma.segalMorphism 2 1))
            (objMap_map_gammaBase A e _)) t) = SSet.π₀.mk q →
        SSet.π₀.mk (objMap (iteratedLoopingMap 4 (n := 0) (A.map SegalGamma.fold)
            (objMap_map_gammaBase A e _)) t) = SSet.π₀.mk r :=
  IsSymmetricMonoidal.exists_factors_and_π₀_mk_fold_eq_iteratedLooping (k := 3) (A := A) hA e
    (W := fun m => iteratedLooping 4 (n := 0) (A.obj m) (gammaBase A e m))
    (φ := fun f => iteratedLoopingMap 4 (n := 0) (A.map f) (objMap_map_gammaBase A e f))
    (fun _ => rfl) (fun _ => heq_of_eq rfl) hX

end HigherCat
