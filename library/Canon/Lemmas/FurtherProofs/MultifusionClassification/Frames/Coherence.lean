/-
Coherent algebroids in linear Gray monoids.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Representations
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Words

/-!
# Coherent algebroids

## Main definitions

* `Algebroid.IsCoherent`: the associators satisfy the pentagon and there are units.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification.Algebroid

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {G : Type v}

/-- An algebroid is *coherent* if its associators satisfy the pentagon and it has units: a
1-morphism `η` from the unit to `A l l` for which the multiplications by `η` on the right and on the
left are isomorphic to identities, on the right compatibly with multiplications on the left. -/
structure IsCoherent (A : Algebroid D G) : Prop where
  /-- The pentagon. -/
  pentagon (g h l m n : G) :
    Cells.right (A.mul g m n).hom
        (Cells.tensorRight D (A.obj m n) (Cells.cell (A.assoc g h l m).hom)) *
      Cells.left (rightArr D (A.obj m n) (leftArr D (A.obj g h) (A.mul h l m))).hom
        (Cells.cell (A.assoc g h m n).hom) *
      Cells.right (A.mul g h n).hom
        (Cells.tensorLeft D (A.obj g h) (Cells.cell (A.assoc h l m n).hom)) =
    Cells.left (rightArr D (A.obj m n) (rightArr D (A.obj l m) (A.mul g h l))).hom
        (Cells.cell (A.assoc g l m n).hom) *
      Cells.right (A.mul g l n).hom (Cells.cross D (A.mul g h l).hom (A.mul l m n).hom) *
      Cells.left (leftArr D (A.obj g h) (leftArr D (A.obj h l) (A.mul l m n))).hom
        (Cells.cell (A.assoc g h l n).hom)
  /-- The units. -/
  exists_unit (l : G) : ∃ (η : D.unit 0 ⟶ A.obj l l) (ρ : G → Cell (D.hom 0 0)),
    (∀ g, arr (ρ g).dom = hcomp (leftArr D (A.obj g l) (arr η)) (A.mul g l l) ∧
      arr (ρ g).cod = idArr (A.obj g l) ∧ IsIso (ρ g).hom) ∧
    (∀ g h, Cells.left (leftArr D (A.obj g h) (leftArr D (A.obj h l) (arr η))).hom
          (Cells.cell (A.assoc g h l l).hom) *
        Cells.right (A.mul g h l).hom (Cells.tensorLeft D (A.obj g h) (Cells.cell (ρ h).hom)) =
      Cells.right (A.mul g l l).hom (Cells.crossInv D (A.mul g h l).hom η) *
        Cells.left (A.mul g h l).hom (Cells.cell (ρ g).hom)) ∧
    ∀ g, ∃ c : Cell (D.hom 0 0), IsIso c.hom ∧ arr c.cod = idArr (A.obj l g) ∧
      arr c.dom = hcomp (rightArr D (A.obj l g) (arr η)) (A.mul l l g)

end FurtherProofs.MultifusionClassification.Algebroid
