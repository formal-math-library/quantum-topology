/-
Objects of a linear Gray category with frames and strict 2-functors of free left modules with a
common name.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Evaluations
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.ModuleWords
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Basic

/-!
# Names of objects with frames

Let the objects of a linear Gray category `W` have frames over one of them, `o`, and let `θ` be a
strict functor from the endomorphisms of `o` to a linear Gray monoid.  It sends the frames to some
algebroids.  Morphisms of `W` are related to transformations of free left modules over these, if
both have the same values at the frames.

## Main definitions

* `IsColumn θ y q p`: the homomorphism `p` has the values of `q`.
* `IsNamed θ y hA x U`: the object `x` and the strict 2-functor `U` have a common name.
* `IsImage θ y f T`, `IsImageTwo θ y η κ`: morphisms with the same values.
* `framePredicates θ y hA P`: these pairs of objects and morphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Algebroid
open Cells (tensorLeft tensorRight mapFun)

variable {k : Type w} [Field k] {ι : Type} {W : LinearGrayCat.{w, u} k ι} {o : ι}
  {D : LinearGrayCat.{w, u} k (Fin 1)} (θ : (W.reindex fun _ => o) ⟶ D) {G : ι → Type u}
  (y : ∀ i, G i → Frame W i o)

/-- The homomorphism `p` of free left modules has the images of the products of the 1-morphism `q`
with the duals of the frames as its values. -/
structure IsColumn {i : ι} {A : Algebroid D (G i)} (q : Quiver.Total (W.hom i o))
    {X Y : G i × D.hom 0 0} (p : A.ModuleHom X Y) : Prop where
  /-- The values. -/
  arr_app (g : G i) : arr (p.app g) = mapArr (θ.fn 0 0) (leftArr W (y i g).dual q)
  /-- The commutation with the actions is the interchange with the evaluations. -/
  cell_nat (g h : G i) : Cells.cell (p.nat g h).hom =
    mapFun (θ.fn 0 0) (tensorLeft W (y i g).dual (Cells.cross W (y i h).ev.hom q.hom))

variable {A : ∀ i, Algebroid D (G i)} (hA : ∀ i, (A i).IsCoherent) {i j : ι}

/-- The object `x` and the strict 2-functor `U` have a common name: both are units, or both are the
word of two frames and an object of `W`. -/
inductive IsNamed : ∀ {i j : ι}, W.hom i j → (moduleFamily hA).Fun i j → Prop
  /-- Units. -/
  | one (i : ι) : IsNamed (W.unit i) (ActedFamily.Fun.id _ i)
  /-- Words. -/
  | word {i j : ι} (g : G i) (r : W.hom o o) (h : G j) :
    IsNamed (W.tensor (y i g).obj (W.tensor r (y j h).dual)) (word hA g (θ.obj 0 0 r) h)

variable {hA} {x x' : W.hom i j} {U V : (moduleFamily hA).Fun i j}

/-- The 1-morphism `f` and the transformation `T` have the same values at the frames. -/
structure IsImage (f : x ⟶ x') (T : ActedFamily.Trans U V) : Prop where
  /-- The values. -/
  isColumn (l : G j) : IsColumn θ y (rightArr W (y j l).obj (arr f)) (T.app (l, D.unit 0))
  /-- The naturality is the interchange. -/
  cell_nat (l m : G j) (g : G i) :
    Cells.cell (ModuleHom.component (T.nat (evaluation (hA j) (l, D.unit 0) m)).hom g) =
      mapFun (θ.fn 0 0) (tensorLeft W (y i g).dual
        (Cells.cross W f (rightArr W (y j l).obj (y j m).ev).hom))

/-- The 2-morphism `η` and the modification `κ` have the same values at the frames. -/
def IsImageTwo {f f' : x ⟶ x'} {T T' : ActedFamily.Trans U V} (η : f ⟶ f') (κ : T ⟶ T') : Prop :=
  ∀ (l : G j) (g : G i),
    Cells.cell (ModuleHom.component (ActedFamily.component κ (l, D.unit 0)) g) =
      mapFun (θ.fn 0 0) (tensorLeft W (y i g).dual (tensorRight W (y j l).obj (Cells.cell η)))

variable (hA) in
/-- The pairs of objects with a common name and of morphisms with the same values. -/
def framePredicates (P : (moduleFamily hA).FunctorClass) : PairPredicates W P.gray where
  obj x F := IsNamed θ y hA x F.1
  one {_ _ _ _ F F'} f T := IsImage θ y (U := F.1) (V := F'.1) f T
  two {_ _ _ _ F F' _ _ T T'} η κ := IsImageTwo θ y (U := F.1) (V := F'.1) (T := T) (T' := T') η κ

variable {θ y}

/-- Images of products under a strict functor from the endomorphisms of an object. -/
theorem obj_tensor_corner (r s : W.hom o o) :
    θ.obj 0 0 (W.tensor r s) = D.tensor (θ.obj 0 0 r) (θ.obj 0 0 s) :=
  θ.obj_tensor (i := 0) (j := 0) (l := 0) r s

/-- The objects of the algebroid of some frames. -/
theorem obj_eq (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) (g h : G i) :
    (A i).obj g h = θ.obj 0 0 (W.tensor (y i g).dual (y i h).obj) := by
  rw [hy]
  rfl

/-- Products of objects with a common name have a common name. -/
theorem IsNamed.tensor (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) {l : ι} {x : W.hom i j}
    {x' : W.hom j l} {U : (moduleFamily hA).Fun i j} {U' : (moduleFamily hA).Fun j l}
    (h : IsNamed θ y hA x U) (h' : IsNamed θ y hA x' U') :
    IsNamed θ y hA (W.tensor x x') (U.comp U') := by
  cases h with
  | one =>
    rw [W.unit_tensor]
    exact h'
  | word g r h =>
    cases h' with
    | one =>
      rw [W.tensor_unit]
      exact .word g r h
    | word g' r' h' =>
      have e : W.tensor (W.tensor (y i g).obj (W.tensor r (y j h).dual))
          (W.tensor (y j g').obj (W.tensor r' (y l h').dual)) = W.tensor (y i g).obj
            (W.tensor (W.tensor r (W.tensor (W.tensor (y j h).dual (y j g').obj) r'))
              (y l h').dual) := by
        simp only [W.tensor_assoc]
      have e' : D.tensor (θ.obj 0 0 r) (D.tensor ((A j).obj h g') (θ.obj 0 0 r')) =
          θ.obj 0 0 (W.tensor r (W.tensor (W.tensor (y j h).dual (y j g').obj) r')) := by
        rw [obj_eq hy]
        exact ((obj_tensor_corner _ _).trans (congrArg (D.tensor _) (obj_tensor_corner _ _))).symm
      rw [word_comp, e, e']
      exact .word _ _ _

/-- Objects with a common name send a multiple of a frame to multiples of one frame. -/
theorem IsNamed.exists_eq (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) {x : W.hom i j}
    {U : (moduleFamily hA).Fun i j} (h : IsNamed θ y hA x U) (l : G j) (r : W.hom o o) :
    ∃ (g : G i) (r' : W.hom o o), W.tensor x (W.tensor (y j l).obj r) = W.tensor (y i g).obj r' ∧
      U.obj (l, θ.obj 0 0 r) = (g, θ.obj 0 0 r') := by
  cases h with
  | one => exact ⟨l, r, W.unit_tensor _, rfl⟩
  | word g r₀ h =>
    refine ⟨g, W.tensor r₀ (W.tensor (W.tensor (y j h).dual (y j l).obj) r), ?_, ?_⟩
    · simp only [W.tensor_assoc]
    · refine congrArg (Prod.mk g) (Eq.trans ?_ (obj_tensor_corner _ _).symm)
      refine congrArg (D.tensor _) (Eq.trans ?_ (obj_tensor_corner _ _).symm)
      exact congrArg (D.tensor · _) (obj_eq hy _ _)

end FurtherProofs.MultifusionClassification
