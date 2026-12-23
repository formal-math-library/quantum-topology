import Canon.HigherCat.GammaComplete
import Canon.HigherCat.InvertibleTheory

/-!
# The values of a symmetric monoidal functor into a 2-fold Segal space

For two functors `A`, `C` from Segal's category `Γ` to bisimplicial spaces and a symmetric
monoidal functor `Z` from `A` to `C`, this file names the levels of the bisimplicial spaces, the
value of `Z` at a vertex of a level and the three properties of being assigned an invertible
value: for objects, for 1-morphisms and for 2-morphisms.

## Main definitions

* `HigherCat.TwoFold.index a b`: the multi-index `(a, b)`.
* `HigherCat.TwoFold.Cell A m a b`: the vertices of the level `(a, b)` of `A⟨m⟩`.
* `HigherCat.TwoFold.Cell.reindex`, `HigherCat.TwoFold.Cell.horFace`,
  `HigherCat.TwoFold.Cell.vertFace`, `HigherCat.TwoFold.Cell.push`: the maps between levels.
* `HigherCat.TwoFold.InvObj`, `HigherCat.TwoFold.InvHor`, `HigherCat.TwoFold.InvVert`: an object,
  a 1-morphism, a 2-morphism has an invertible value.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace HigherCat.TwoFold

/-- The multi-index `(a, b)` of a bisimplicial space. -/
abbrev index (a b : ℕ) : Fin (1 + 1) → SimplexCategory :=
  (cellIndexFunctor 1 (1 + 1)).obj (⦋a⦌, ⦋b⦌)

/-- The line `a ↦ (a, b)` of multi-indices, along which 1-morphisms are composed. -/
abbrev horLine (b : ℕ) : SimplexCategory ⥤ (Fin (1 + 1) → SimplexCategory) :=
  Prod.sectL SimplexCategory (⦋b⦌ : SimplexCategory) ⋙ cellIndexFunctor 1 (1 + 1)

/-- The line `b ↦ (a, b)` of multi-indices, along which 2-morphisms are composed. -/
abbrev vertLine (a : ℕ) : SimplexCategory ⥤ (Fin (1 + 1) → SimplexCategory) :=
  Prod.sectR (⦋a⦌ : SimplexCategory) SimplexCategory ⋙ cellIndexFunctor 1 (1 + 1)

/-- The vertices of the level `(a, b)` of the bisimplicial space `A⟨m⟩`. -/
abbrev Cell (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)) (m a b : ℕ) : Type u :=
  ((A.obj (m : ℕ)).obj (op (index a b))) _⦋0⦌

/-- The map of levels given by a pair of monotone maps, one for each direction. -/
abbrev Cell.reindex {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)} {m a a' b b' : ℕ}
    (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (p : Cell A m a b) : Cell A m a' b' :=
  ((A.obj (m : ℕ)).map ((cellIndexFunctor 1 (1 + 1)).map
    (f, g)).op).app (op ⦋0⦌) p

/-- The face `i` of a cell in the direction of 1-morphisms. -/
abbrev Cell.horFace {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)} {m a b : ℕ}
    (i : Fin (a + 2)) (p : Cell A m (a + 1) b) : Cell A m a b :=
  p.reindex (SimplexCategory.δ i) (𝟙 _)

/-- The face `i` of a cell in the direction of 2-morphisms. -/
abbrev Cell.vertFace {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)} {m a b : ℕ}
    (i : Fin (b + 2)) (p : Cell A m a (b + 1)) : Cell A m a b :=
  p.reindex (𝟙 _) (SimplexCategory.δ i)

/-- A cell of the level `(0, 0)` as an object. -/
abbrev Cell.toObj {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)} {m : ℕ}
    (p : Cell A m 0 0) : (A.obj (m : ℕ)).Obj :=
  ((A.obj (m : ℕ)).map (X := op (index 0 0)) (Y := op (zeroIndex (1 + 1)))
    (Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ (index 0 0 i) 0)).app (op ⦋0⦌) p

/-- An object as a cell of the level `(0, 0)`. -/
abbrev Cell.ofObj {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)} {m : ℕ}
    (x : (A.obj (m : ℕ)).Obj) : Cell A m 0 0 :=
  ((A.obj (m : ℕ)).map (toZero (index 0 0)).op).app (op ⦋0⦌) x

/-- The image of a tuple of cells under a map of pointed sets. -/
abbrev Cell.push {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)} {m m' a b : ℕ}
    (f : @Quiver.Hom SegalGamma _ m m') (p : Cell A m a b) : Cell A m' a b :=
  ((A.map f).app (op (index a b))).app (op ⦋0⦌) p

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)}
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)) (Z : (symmMonoidalFun A C).Obj)

/-- The value of `Z` at a vertex of a level of `A⟨1⟩`. -/
noncomputable abbrev value {a b : ℕ} (p : Cell A 1 a b) : Cell C 1 a b :=
  (symmMonoidalFun.evalAt C (op (index a b)) p).app (op ⦋0⦌) Z

/-- The value of `Z` at the object `x` has an inverse for the monoidal product. -/
def InvObj (x : (A.obj (1 : ℕ)).Obj) : Prop :=
  IsInvertibleObj C ((symmMonoidalFun.evalAt C (op (zeroIndex (1 + 1))) x).app (op ⦋0⦌) Z)

/-- The value of `Z` at the 1-morphism `p` is an invertible arrow. -/
def InvHor {b : ℕ} (p : Cell A 1 1 b) : Prop :=
  IsInvertible ((horLine b).op ⋙ C.obj (1 : ℕ)) (value C Z p)

/-- The value of `Z` at `q`, an arrow in the second direction, is an invertible arrow: for
`a = 1` an invertible 2-morphism. -/
def InvVert {a : ℕ} (q : Cell A 1 a 1) : Prop :=
  IsInvertible ((vertLine a).op ⋙ C.obj (1 : ℕ)) (value C Z q)

end HigherCat.TwoFold
