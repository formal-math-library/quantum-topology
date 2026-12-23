/-
Algebroids of frames in the corners of Morita contexts.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BimoduleContexts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.ReflectContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Basic
import Canon.Lemmas.FurtherProofs.MultifusionClassification.SuperContexts

/-!
# Algebroids in the corners of Morita contexts

The frames of the objects of a Morita context over one object `i` give algebroids in its corner at
`i`. The algebroids that come from frames, up to weak equivalences of the corner, form a category
over the category of Morita contexts with one object, and all frames give a functor to it.

## Main definitions

* `IsStrictlySurjective θ`: surjectivity on objects and 1-morphisms.
* `Algebroid.IsRealized`: algebroids that come from frames of a Morita context.
* `CornerAlgebroids k J`: Morita contexts with one object and families of realised algebroids.
* `toAlgebroids a i`: the algebroids of all frames of the objects `a j` over `i`.
-/

universe u

open CategoryTheory Limits HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] {n : ℕ}

/-- The linear Gray category of a Morita context. -/
abbrev gray (W : BimoduleContext k n) : LinearGrayCat.{u, u} k (Fin (n + 1)) :=
  W.toCentralCat.toGrayCat

/-- The corner of a Morita context at an object. -/
abbrev corner (i : Fin (n + 1)) : BimoduleContext k n ⥤ BimoduleContext k 0 :=
  BimoduleContext.reindex fun _ => i

/-- Weak equivalences carry frames to frames. -/
def Frame.map {V W : BimoduleContext k n} (Φ : V ⟶ W) {a i : Fin (n + 1)}
    (y : Frame (gray V) a i) : Frame (gray W) a i :=
  ⟨(Φ.1.functor.obj a i y.obj, Φ.1.functor.obj i a y.dual, mapArr (Φ.1.functor.fn a a) y.ev),
    y.isEvaluation.map Φ.1.functor, fun h => y.2.2 <| by
      have := Φ.2.isEquivalence a i y.obj y.obj
      refine isZero_of_isZero_map (Φ.1.functor.fn a i) ?_
      rw [(Φ.1.functor.fn a i).map_id]
      exact h⟩

/-- All objects of a Morita context have frames. -/
theorem nonempty_frame (W : BimoduleContext k n) (a i : Fin (n + 1)) :
    Nonempty (Frame (gray W) a i) := by
  obtain ⟨y, hy⟩ := W.isInvertible.exists_not_isZero a i
  obtain ⟨x, ev, coev, h⟩ := (W.isInvertible.hasDuals y).2
  exact ⟨⟨(y, x, arr ev), ⟨ev, coev, rfl, h⟩, hy⟩⟩

variable {z z' : BimoduleContext k 0}

/-- A weak equivalence is *strictly surjective* if it is surjective on objects and 1-morphisms. -/
structure IsStrictlySurjective (θ : z ⟶ z') : Prop where
  /-- Surjectivity on objects. -/
  obj_surjective : Function.Surjective (θ.1.functor.obj 0 0)
  /-- Surjectivity on 1-morphisms. -/
  map_surjective (x y : (gray z).hom 0 0) :
    Function.Surjective ((θ.1.functor.fn 0 0).map x y).obj

namespace Algebroid

/-- An algebroid is *realised* if it comes, along weak equivalences, from frames of an object of a
Morita context over another one. -/
inductive IsRealized {G : Type u} : (z : BimoduleContext k 0) → Algebroid (gray z) G → Prop
  /-- Frames. -/
  | ofFrames (W : BimoduleContext k 1) (y : G → Frame (gray W) 1 0) :
      IsRealized ((corner 0).obj W) (.ofFrames (gray W) 0 y)
  /-- Images along weak equivalences. -/
  | map {z z' : BimoduleContext k 0} (θ : z ⟶ z') {A : Algebroid (gray z) G}
      (h : IsRealized z A) : IsRealized z' (A.map θ.1.functor)
  /-- Algebroids with realised images. -/
  | of_map {z z' : BimoduleContext k 0} {θ : z ⟶ z'} (hθ : IsStrictlySurjective θ)
      {A : Algebroid (gray z) G} (h : IsRealized z' (A.map θ.1.functor)) : IsRealized z A

/-- Restrictions of realised algebroids are realised. -/
theorem IsRealized.restrict {G H : Type u} {A : Algebroid (gray z) G} (h : IsRealized z A)
    (φ : H → G) : IsRealized z (A.restrict φ) := by
  induction h with
  | ofFrames W y => exact .ofFrames W fun g => y (φ g)
  | map θ _ ih => exact .map θ ih
  | of_map hθ _ ih => exact .of_map hθ ih

/-- The algebroids of frames are realised. -/
theorem isRealized_ofFrames {G : Type u} (W : BimoduleContext k n) {a i : Fin (n + 1)}
    (y : G → Frame (gray W) a i) : IsRealized ((corner i).obj W) (.ofFrames (gray W) i y) :=
  .ofFrames ((BimoduleContext.reindex ![i, a]).obj W) y

end Algebroid

/-- A realised algebroid on a nonempty set in a Morita context with one object. -/
structure RealizedAlgebroid (z : BimoduleContext k 0) where
  /-- The elements. -/
  index : Type u
  /-- There are elements. -/
  nonempty : Nonempty index
  /-- The algebroid. -/
  toAlgebroid : Algebroid (gray z) index
  /-- It is realised. -/
  isRealized : toAlgebroid.IsRealized

variable (k) in
/-- A Morita context with one object and a family of realised algebroids in it. -/
structure CornerAlgebroids (J : Type) where
  /-- The Morita context. -/
  corner : BimoduleContext k 0
  /-- The algebroids. -/
  algebroid : J → RealizedAlgebroid corner

namespace CornerAlgebroids

variable {I J : Type}

/-- A weak equivalence and maps of the elements of algebroids. -/
@[ext]
structure Hom (X Y : CornerAlgebroids k J) where
  /-- The weak equivalence. -/
  corner : X.corner ⟶ Y.corner
  /-- The maps. -/
  index (j : J) : (X.algebroid j).index → (Y.algebroid j).index
  /-- They respect the algebroids. -/
  map_eq (j : J) : (X.algebroid j).toAlgebroid.map corner.1.functor =
    (Y.algebroid j).toAlgebroid.restrict (index j)

instance : Category (CornerAlgebroids k J) where
  Hom := Hom
  id X := ⟨𝟙 _, fun _ => id, fun _ => rfl⟩
  comp f g := ⟨f.corner ≫ g.corner, fun j => g.index j ∘ f.index j, fun j =>
    (congrArg (Algebroid.map g.corner.1.functor) (f.map_eq j)).trans
      (congrArg (Algebroid.restrict (f.index j)) (g.map_eq j))⟩

/-- Restriction along a map of families. -/
def reindex (f : I → J) : CornerAlgebroids k J ⥤ CornerAlgebroids k I where
  obj X := ⟨X.corner, fun i => X.algebroid (f i)⟩
  map g := ⟨g.corner, fun i => g.index (f i), fun i => g.map_eq (f i)⟩

variable (k J) in
/-- The underlying Morita contexts. -/
def forget : CornerAlgebroids k J ⥤ BimoduleContext k 0 where
  obj X := X.corner
  map g := g.corner

end CornerAlgebroids

/-- The algebroids of all frames of some objects of a Morita context over another one. -/
def toAlgebroids {J : Type} (a : J → Fin (n + 1)) (i : Fin (n + 1)) :
    BimoduleContext k n ⥤ CornerAlgebroids k J where
  obj W := ⟨(corner i).obj W, fun j => ⟨Frame (gray W) (a j) i, nonempty_frame W (a j) i,
    .ofFrames (gray W) i id, Algebroid.isRealized_ofFrames W id⟩⟩
  map {V W} Φ := ⟨(corner i).map Φ, fun _ => Frame.map Φ, fun j => by
    refine Algebroid.ext ?_ ?_ ?_
    · funext g h
      exact Φ.1.functor.obj_tensor _ _
    · funext g h l
      exact (mapArr_leftArr _ _ _).trans (congrArg _ (mapArr_rightArr _ _ _))
    · funext g h l m
      exact (mapCell_leftCell _ _ _).trans (congrArg _ ((mapCell_rightCell _ _ _).trans
        (congrArg _ (mapCell_cross _ _ _))))⟩

end FurtherProofs.MultifusionClassification
