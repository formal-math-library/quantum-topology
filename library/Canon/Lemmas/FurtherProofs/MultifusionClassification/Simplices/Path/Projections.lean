/-
The projections of squares between points respect central functors.
-/
import Canon.HigherFusion.FusionTwo.Classification.WittContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.CentralSecond

/-!
# The projections of squares over a braided category

## Main definitions

* `pathCat X p`: the linear Gray category of squares with its central functor.
* `pathCatFst`, `pathCatSnd`: its two projections.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayWords PathObj

variable {k : Type w} [Field k] {ι : Type} {t i j : ι} {E : Type u₁} [Category.{v₁} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]
  (X : CentralCat.{w, u} k ι E) (p : ∀ i, X.toGrayCat.hom i t)

/-- The linear Gray category of squares with its central functor. -/
abbrev pathCat : CentralCat.{w, u} k ι E :=
  ⟨pathGray X.toGrayCat p, (pathCore p X.central).toCentralFunctor⟩

variable {X} in
/-- The projection that forgets squares is the identity on values. -/
def fstIso (i : ι) (e : E) : ((pathGrayFst : (pathCat X p).toGrayCat ⟶ X.toGrayCat).endMap i).obj
    (((pathCat X p).central.fn i).obj e) ≅ (X.central.fn i).obj e :=
  Iso.refl ((X.central.fn i).obj e)

/-- The element of an identity. -/
theorem cell_fstIso (i : ι) (e : E) : Cells.cell (fstIso p i e).hom = 1 := Cells.cell_id _

/-- The projection that forgets squares. -/
def pathCatFst : pathCat X p ⟶ X :=
  centralHom (X := pathCat X p) pathGrayFst (fstIso p)
    (fun i e e' a => by
      rw [cell_fstIso, cell_fstIso, mul_one, one_mul]
      rfl)
    (fun i => by
      rw [cell_fstIso, mul_one]
      rfl)
    (fun i e e' => by
      rw [cell_fstIso, cell_fstIso, cell_fstIso, mul_one, map_one, map_one, one_mul, one_mul]
      rfl)
    (fun e i j x => by
      rw [cell_fstIso, cell_fstIso, map_one, map_one, mul_one, one_mul]
      exact centralHalf_fst X.central e x)

variable (hp : ∀ i (x y : X.toGrayCat.hom t t),
  ((X.toGrayCat.left (l := t) (p i)).map x y).IsEquivalence)

variable {X p} in
/-- The underlying strict functor of the second projection. -/
noncomputable def sndFunctor : (pathCat X p).toGrayCat ⟶ (X.reindex fun _ : ι => t).toGrayCat :=
  pathGraySnd hp

variable {X p} in
/-- The projection to endomorphisms of the last object is the identity on values. -/
def sndIso (i : ι) (e : E) : ((sndFunctor hp).endMap i).obj (((pathCat X p).central.fn i).obj e) ≅
    ((X.reindex fun _ : ι => t).central.fn i).obj e :=
  Iso.refl ((X.central.fn t).obj e)

/-- The element of an identity. -/
theorem cell_sndIso (i : ι) (e : E) : Cells.cell (sndIso hp i e).hom = 1 := Cells.cell_id _

/-- The projection to endomorphisms of the last object. -/
noncomputable def pathCatSnd : pathCat X p ⟶ X.reindex fun _ : ι => t :=
  centralHom (X := pathCat X p) (Y := X.reindex fun _ : ι => t) (sndFunctor hp) (sndIso hp)
    (fun i e e' a => by
      rw [cell_sndIso, cell_sndIso, mul_one, one_mul]
      exact congrArg Cells.cell (Hom.second_eq hp (Hom.matches_central X.central a)))
    (fun i => by
      rw [cell_sndIso, mul_one]
      exact Hom.second_unit X.central hp i)
    (fun i e e' => by
      rw [cell_sndIso, cell_sndIso, cell_sndIso, mul_one, map_one, map_one, one_mul, one_mul]
      exact congrArg Cells.cell (Hom.second_eq hp (Hom.matches_centralMul X.central e e')))
    (fun e i j x => by
      rw [cell_sndIso, cell_sndIso, map_one, map_one, mul_one, one_mul]
      exact Hom.second_half X.central hp e x)

end FurtherProofs.MultifusionClassification
