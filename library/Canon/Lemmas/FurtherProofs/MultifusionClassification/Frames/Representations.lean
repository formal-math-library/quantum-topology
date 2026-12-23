/-
Morita contexts with frames of given algebroids, and Theorem A for the algebroids of all frames.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Transport
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Slices
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.StructuredArrows

/-!
# Representations of algebroids

Let `m` be realised algebroids in a Morita context `z` with one object. A representation of `m` is a
Morita context whose corner maps to `z`, with frames whose algebroids have the images `m`. By the
relative Theorem A over the corners, the functor that carries a Morita context to the algebroids of
all frames of its objects is a weak equivalence of nerves as soon as the categories of
representations are contractible.

## Main definitions

* `Representation m`: the category of representations.

## Main results

* `isWeakEquivalence_toAlgebroids_of`: contexts and algebroids in their corners.
-/

universe u

open CategoryTheory HigherFusion HigherCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] {n : ℕ} {J : Type}

/-! ### Algebroids in one context -/

namespace CornerAlgebroids

/-- The images of algebroids in a context to which their corner maps. -/
def push (z : BimoduleContext k 0) : CostructuredArrow (CornerAlgebroids.forget k J) z ⥤
    ULiftHom.{1} (J → RealizedAlgebroid z) where
  obj X := ULiftHom.objUp fun j => (RealizedAlgebroid.transport X.hom).obj (X.left.algebroid j)
  map {X Y} f := ULiftHom.up.map (C := J → RealizedAlgebroid z) fun j => ⟨f.left.index j, by
    have h : f.left.corner ≫ Y.hom = X.hom := CostructuredArrow.w f
    have h' := congrArg (Algebroid.map Y.hom.1.functor) (f.left.map_eq j)
    rw [← h]
    exact h'⟩

/-- Algebroids in a context that is their corner. -/
def fibre (z : BimoduleContext k 0) : ULiftHom.{1} (J → RealizedAlgebroid z) ⥤
    CostructuredArrow (CornerAlgebroids.forget k J) z where
  obj m := CostructuredArrow.mk (S := CornerAlgebroids.forget k J)
    (Y := (⟨z, m.objDown⟩ : CornerAlgebroids k J)) (𝟙 z)
  map f := CostructuredArrow.homMk ⟨𝟙 z, fun j => (f.down j).1, fun j => (f.down j).2⟩
    (Category.comp_id (𝟙 z))
  map_id _ := rfl
  map_comp _ _ := CostructuredArrow.hom_ext _ _ (Hom.ext (Category.comp_id (𝟙 z)).symm rfl)

/-- Pushing algebroids forward to `z` is a weak equivalence of nerves. -/
theorem isWeakEquivalence_push (z : BimoduleContext k 0) :
    IsWeakEquivalence (nerveMap (push (J := J) z)) := by
  let η : 𝟭 _ ⟶ push (J := J) z ⋙ fibre z :=
    { app := fun X => CostructuredArrow.homMk ⟨X.hom, fun _ => id, fun _ => rfl⟩
        (Category.comp_id X.hom)
      naturality := fun X Y f => CostructuredArrow.hom_ext _ _ (Hom.ext
        ((CostructuredArrow.w f).trans (Category.comp_id X.hom).symm) rfl) }
  refine isWeakEquivalence_of_homotopyInverse (nerveMap (push z)) (nerveMap (fibre z))
    (homotopyClass_nerveMap_eq η).symm ?_
  have h : fibre z ⋙ push (J := J) z = 𝟭 _ := rfl
  exact congrArg (fun F => HomotopyClass.mk (nerveMap F)) h

end CornerAlgebroids

/-! ### Representations -/

variable {z : BimoduleContext k 0}

/-- A *representation* of realised algebroids in `z`: a Morita context whose corner maps to `z`,
with frames whose algebroids have the given images. -/
structure Representation (m : Fin n → RealizedAlgebroid z) where
  /-- The context. -/
  context : BimoduleContext k n
  /-- The map of its corner. -/
  corner : (corner 0).obj context ⟶ z
  /-- The frames. -/
  frame (j : Fin n) : (m j).index → Frame (gray context) j.succ 0
  /-- Their algebroids have the given images. -/
  toAlgebroid_eq (j : Fin n) : (m j).toAlgebroid =
    (Algebroid.ofFrames (gray context) 0 (frame j)).map corner.1.functor

namespace Representation

variable {m : Fin n → RealizedAlgebroid z}

/-- A morphism of representations respects the frames and the maps of the corners. -/
@[ext]
structure Hom (X Y : Representation m) where
  /-- The weak equivalence. -/
  hom : X.context ⟶ Y.context
  /-- It respects the maps of the corners. -/
  map_corner : (MultifusionClassification.corner 0).map hom ≫ Y.corner = X.corner
  /-- It respects the frames. -/
  map_frame (j : Fin n) (g : (m j).index) : Frame.map hom (X.frame j g) = Y.frame j g

instance : Category (Representation m) where
  Hom := Hom
  id X := ⟨𝟙 _, Category.id_comp _, fun _ _ => rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [Functor.map_comp, Category.assoc, g.map_corner, f.map_corner], fun j a =>
      (congrArg (Frame.map g.hom) (f.map_frame j a)).trans (g.map_frame j a)⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

end Representation

/-! ### Theorem A -/

/-- The algebroids of all frames of a context whose corner maps to `z`, as algebroids in `z`. -/
abbrev toAlgebroidsOver (n : ℕ) (z : BimoduleContext k 0) : CostructuredArrow
    (toAlgebroids (k := k) (n := n) Fin.succ 0 ⋙ CornerAlgebroids.forget k (Fin n)) z ⥤
      ULiftHom.{1} (Fin n → RealizedAlgebroid z) :=
  CostructuredArrow.pre (toAlgebroids Fin.succ 0) (CornerAlgebroids.forget k (Fin n)) z ⋙
    CornerAlgebroids.push z

namespace Representation

variable (m : Fin n → RealizedAlgebroid z)

/-- Representations as structured arrows. -/
def toStructuredArrow :
    Representation m ⥤ StructuredArrow (ULiftHom.objUp m) (toAlgebroidsOver n z) where
  obj X := StructuredArrow.mk (Y := CostructuredArrow.mk (Y := X.context) X.corner)
    (ULiftHom.up.map (C := Fin n → RealizedAlgebroid z) fun j => ⟨X.frame j, X.toAlgebroid_eq j⟩)
  map f := StructuredArrow.homMk (CostructuredArrow.homMk f.hom f.map_corner)
    (congrArg (ULiftHom.up.map (C := Fin n → RealizedAlgebroid z))
      (funext fun j => Subtype.ext (funext (f.map_frame j))))

/-- Structured arrows as representations. -/
def ofStructuredArrow :
    StructuredArrow (ULiftHom.objUp m) (toAlgebroidsOver n z) ⥤ Representation m where
  obj X := ⟨X.right.left, X.right.hom, fun j => (X.hom.down j).1, fun j => (X.hom.down j).2⟩
  map {_ Y} f := ⟨f.right.left, CostructuredArrow.w f.right, fun j g =>
    congrArg (fun a : ULiftHom.objUp m ⟶ (toAlgebroidsOver n z).obj Y.right => (a.down j).1 g)
      (StructuredArrow.w f)⟩

end Representation

/-- **Contexts are algebroids in their corners**, if all categories of representations are
contractible. -/
theorem isWeakEquivalence_toAlgebroids_of (h : ∀ (z : BimoduleContext k 0)
      (m : Fin n → RealizedAlgebroid z), Contracts (Representation m)) :
    IsWeakEquivalence (nerveMap (toAlgebroids (k := k) (n := n) Fin.succ 0)) := by
  refine isWeakEquivalence_nerveMap_of_slices.{max 1 u, u + 1, max 1 u, u + 1} _
    (CornerAlgebroids.forget k (Fin n)) fun z => ?_
  refine IsWeakEquivalence.of_comp_right (CornerAlgebroids.isWeakEquivalence_push z) ?_
  refine isWeakEquivalence_nerveMap_of_structuredArrow.{u + 1, max 1 u} (toAlgebroidsOver n z)
    fun m => ?_
  exact (h z m.objDown).of_equivalence (.mk (Representation.toStructuredArrow m.objDown)
    (Representation.ofStructuredArrow m.objDown) (Iso.refl _) (Iso.refl _))

end FurtherProofs.MultifusionClassification
