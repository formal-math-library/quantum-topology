/-
Strict functors carry endomorphisms of the identity of the unit along.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Split

/-!
# Images of endomorphisms of the identity of the unit

## Main definitions

* `FurtherProofs.MultifusionClassification.pushed`: the image of an endomorphism of the identity
  of the unit under a strict functor.
* `FurtherProofs.MultifusionClassification.Framed.extend`: functors under the identity carry
  endomorphisms of the identity of the unit along.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

section

variable {X Y : CentralCat.{w, u} k (Fin 1) E} (Ψ : X ⟶ Y)

/-- The image of an endomorphism of the identity of the unit. -/
def pushed (a : 𝟙 (X.toGrayCat.unit 0) ⟶ 𝟙 (X.toGrayCat.unit 0)) :
    𝟙 (Y.toGrayCat.unit 0) ⟶ 𝟙 (Y.toGrayCat.unit 0) :=
  Functor.LaxMonoidal.ε (Ψ.functor.endMap 0) ≫ (Ψ.functor.endMap 0).map a ≫
    Functor.OplaxMonoidal.η (Ψ.functor.endMap 0)

/-- The element of an image. -/
theorem cell_pushed (a : 𝟙 (X.toGrayCat.unit 0) ⟶ 𝟙 (X.toGrayCat.unit 0)) :
    cell (pushed Ψ a) = mapFun (Ψ.functor.fn 0 0) (cell a) := by
  refine (cell_comp _ _).trans ((congrArg₂ (· * ·) (cell_eqToHom (Ψ.functor.endMap_id 0).symm)
    (cell_comp _ _)).trans ((one_mul _).trans ?_))
  refine (congrArg (_ * ·) (cell_eqToHom (Ψ.functor.endMap_id 0))).trans ((mul_one _).trans ?_)
  exact cell_endMap Ψ.functor _

end

namespace Framed

/-- Morphisms take the endomorphisms of one object to those of the other. -/
theorem pushed_frame {X Y : Framed.{w, u} k ι E} (Φ : X ⟶ Y) (i : ι) :
    pushed Φ.1 (X.frame i) = Y.frame i :=
  cell_injective ((cell_pushed _ _).trans (Φ.2 i))

variable (K : CentralCat.{w, u} k (Fin 1) E ⥤ CentralCat.{w, u} k (Fin 1) E) (η : 𝟭 _ ⟶ K)

/-- A functor under the identity of linear Gray monoids carries endomorphisms of the identity of
the unit along. -/
def extend : Framed.{w, u} k ι E ⥤ Framed.{w, u} k ι E where
  obj X := ⟨K.obj X.toCentralCat, fun i => pushed (η.app X.toCentralCat) (X.frame i)⟩
  map {X Y} Φ := ⟨K.map Φ.1, fun i => by
    rw [cell_pushed, cell_pushed, ← Φ.2 i]
    exact congrArg (fun Ψ : X.toCentralCat ⟶ K.obj Y.toCentralCat =>
      mapFun (Ψ.functor.fn 0 0) (cell (X.frame i))) (η.naturality Φ.1).symm⟩
  map_id X := Subtype.ext (K.map_id _)
  map_comp Φ Ψ := Subtype.ext (K.map_comp _ _)

/-- The morphisms to the extensions. -/
def toExtend : 𝟭 (Framed.{w, u} k ι E) ⟶ extend K η where
  app X := ⟨η.app X.toCentralCat, fun _ => (cell_pushed _ _).symm⟩
  naturality _ _ Φ := Subtype.ext (η.naturality Φ.1)

end Framed

end FurtherProofs.MultifusionClassification
