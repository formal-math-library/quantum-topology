import Canon.HigherCat.DwyerKan
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Maps preserve equivalence of objects

A map of n-uple simplicial spaces carries equivalent objects to equivalent objects, and so
induces maps on the classes of arrows up to equivalence. This is what makes the homotopy
category functorial.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- A map of n-uple simplicial spaces carries equivalent objects to equivalent objects. -/
theorem isEquivalentObj_objMap : ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y)
    {x y : X.Obj}, IsEquivalentObj X x y → IsEquivalentObj Y (objMap f x) (objMap f y)
  | 0, _, _, f, _, _, h => congrArg (SSet.mapπ₀ (f.app (op (zeroIndex 0)))) h
  | n + 1, X, Y, f, x, y, ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩ => by
    let F : ∀ a b : X.Obj, Quot (IsEquivalentObj (X.homSpace a b)) →
        Quot (IsEquivalentObj (Y.homSpace (objMap f a) (objMap f b))) := fun a b =>
      Quot.map (objMap (homSpaceMap f a b)) fun _ _ h =>
        isEquivalentObj_objMap (homSpaceMap f a b) h
    have c1 : ∀ (a b c : X.Obj) (s : (X.compSpace a b c).Obj),
        objMap (Y.compFirst _ _ _) (objMap (compSpaceMap f a b c) s) =
          objMap (homSpaceMap f a b) (objMap (X.compFirst a b c) s) := fun a b c s =>
      congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compFirst f a b c)
    have c2 : ∀ (a b c : X.Obj) (s : (X.compSpace a b c).Obj),
        objMap (Y.compSecond _ _ _) (objMap (compSpaceMap f a b c) s) =
          objMap (homSpaceMap f b c) (objMap (X.compSecond a b c) s) := fun a b c s =>
      congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compSecond f a b c)
    have c3 : ∀ (a b c : X.Obj) (s : (X.compSpace a b c).Obj),
        objMap (Y.compComposite _ _ _) (objMap (compSpaceMap f a b c) s) =
          objMap (homSpaceMap f a c) (objMap (X.compComposite a b c) s) := fun a b c s =>
      congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compComposite f a b c)
    refine ⟨F x y u, F y x v, ⟨objMap (compSpaceMap f x y x) t, ?_, ?_, ?_⟩,
      ⟨objMap (compSpaceMap f y x y) t', ?_, ?_, ?_⟩⟩
    · exact (congrArg (Quot.mk _) (c1 x y x t)).trans (congrArg (F x y) h1)
    · exact (congrArg (Quot.mk _) (c2 x y x t)).trans (congrArg (F y x) h2)
    · exact (congrArg (Quot.mk _) (c3 x y x t)).trans ((congrArg (F x x) h3).trans
        (congrArg (Quot.mk _) (objMap_homSpaceMap_idHom f x)))
    · exact (congrArg (Quot.mk _) (c1 y x y t')).trans (congrArg (F y x) h1')
    · exact (congrArg (Quot.mk _) (c2 y x y t')).trans (congrArg (F x y) h2')
    · exact (congrArg (Quot.mk _) (c3 y x y t')).trans ((congrArg (F y y) h3').trans
        (congrArg (Quot.mk _) (objMap_homSpaceMap_idHom f y)))

end HigherCat
