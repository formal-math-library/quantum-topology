/-
Morphisms of linear Gray categories over the identity of a braided category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Restrict
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Central

/-!
# Morphisms over the identity

The restriction of a central functor along a braided functor in words of 2-morphisms.  Restriction
along the identity of `E` does not change the morphisms.

* `overIdentity`, `ofOverIdentity`: morphisms over `E` as morphisms over the identity of `E`.
-/

universe w u v v'

open CategoryTheory HigherFusion

namespace FurtherProofs.RelativeProduct

open Cells
open MultifusionClassification (restricted restrictCentral)

variable {k : Type w} [Field k] {ι : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {E' : Type v'} [Category.{u} E']
  [Preadditive E'] [Linear k E'] [MonoidalCategory E'] [BraidedCategory E'] {t : E ⥤ E'}
  [t.Braided] [t.Additive] [t.Linear k]

section

variable {D : LinearGrayCat.{w, u} k ι} (J : D.CentralFunctor E')

theorem cell_unitIso_restrictCentral (i : ι) : cell (unitIso (restrictCentral t J) i).hom =
    cell (unitIso J i).hom * cell ((J.fn i).map (Functor.LaxMonoidal.ε t)) :=
  (congrArg cell (Functor.LaxMonoidal.comp_ε t (J.fn i))).trans (cell_comp _ _)

theorem cell_mulIso_restrictCentral (i : ι) (e e' : E) :
    cell (mulIso (restrictCentral t J) i e e').hom =
      cell (mulIso J i (t.obj e) (t.obj e')).hom *
        cell ((J.fn i).map (Functor.LaxMonoidal.μ t e e')) :=
  (congrArg cell (Functor.LaxMonoidal.comp_μ t (J.fn i) e e')).trans (cell_comp _ _)

end

theorem cell_fn_id {D : LinearGrayCat.{w, u} k ι} (J : D.CentralFunctor E) (i : ι) (e : E) :
    cell ((J.fn i).map (𝟙 e)) = 1 :=
  (congrArg cell ((J.fn i).map_id e)).trans (cell_id _)

theorem cell_fn_comp {D : LinearGrayCat.{w, u} k ι} (J : D.CentralFunctor E) (i : ι)
    {e e' e'' : E} (a : e ⟶ e') (b : e' ⟶ e'') :
    cell ((J.fn i).map (a ≫ b)) = cell ((J.fn i).map a) * cell ((J.fn i).map b) :=
  (congrArg cell ((J.fn i).map_comp a b)).trans (cell_comp _ _)

theorem cell_unitIso_identity {D : LinearGrayCat.{w, u} k ι} (J : D.CentralFunctor E) (i : ι) :
    cell (unitIso (restrictCentral (𝟭 E) J) i).hom = cell (unitIso J i).hom :=
  (cell_unitIso_restrictCentral J i).trans ((congrArg (_ * ·) (cell_fn_id J i _)).trans
    (mul_one _))

theorem cell_mulIso_identity {D : LinearGrayCat.{w, u} k ι} (J : D.CentralFunctor E) (i : ι)
    (e e' : E) : cell (mulIso (restrictCentral (𝟭 E) J) i e e').hom = cell (mulIso J i e e').hom :=
  (cell_mulIso_restrictCentral J i e e').trans ((congrArg (_ * ·) (cell_fn_id J i _)).trans
    (mul_one _))

section

variable {X Y : CentralCat.{w, u} k ι E}

/-- A morphism of linear Gray categories over `E` as a morphism over the identity of `E`. -/
def overIdentity (Φ : X ⟶ Y) : X ⟶ restricted (𝟭 E) Y :=
  centralHom Φ.functor (compatIso Φ) (compatIso_natural Φ)
    (fun i => (compatIso_unit Φ i).trans (cell_unitIso_identity Y.central i).symm)
    (fun i e e' => (compatIso_mul Φ i e e').trans
      (congrArg (_ * ·) (cell_mulIso_identity Y.central i e e').symm))
    (fun e _ _ x => compatIso_half Φ e x)

/-- A morphism over the identity of `E` is a morphism of linear Gray categories over `E`. -/
def ofOverIdentity (Φ : X ⟶ restricted (𝟭 E) Y) : X ⟶ Y :=
  centralHom Φ.functor (compatIso Φ) (compatIso_natural Φ)
    (fun i => (compatIso_unit Φ i).trans (cell_unitIso_identity Y.central i))
    (fun i e e' => (compatIso_mul Φ i e e').trans
      (congrArg (_ * ·) (cell_mulIso_identity Y.central i e e')))
    (fun e _ _ x => compatIso_half Φ e x)

end

end FurtherProofs.RelativeProduct
