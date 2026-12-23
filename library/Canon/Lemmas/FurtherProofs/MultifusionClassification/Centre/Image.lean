/-
Central endomorphisms along strict functors of linear Gray categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.FunctorCells
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Monoidal

/-!
# Images of central endomorphisms

Let `Φ` be a strict functor of linear Gray categories. A central endomorphism of the source and one
of the target correspond to each other if isomorphisms between the values of the first and the
second carry the half-braidings to the half-braidings at the values of `Φ`. If `Φ` is fully faithful
on 2-morphisms, a family of 2-morphisms commutes with half-braidings of the source if and only if
its image does, and a central endomorphism of the target whose components are values comes from the
source.

## Main definitions

* `FurtherProofs.MultifusionClassification.CentralEnd.IsImage`: the correspondence.
* `FurtherProofs.MultifusionClassification.CentralEnd.pull`: central endomorphisms of the source.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {D D' : LinearGrayCat.{w, u} k ι} {i j : ι}

section

variable (Φ : D ⟶ D') (x : D.hom i j)

/-- A strict functor commutes with the right actions. -/
@[reassoc]
theorem map_actRight {z z' : D.EndUnit i} (θ : z ⟶ z') :
    ((Φ.fn i j).map x x).map ((D.actRight x).map θ) ≫
        eqToHom (Functor.congr_obj (Φ.actRight_comp_fn x) z') =
      eqToHom (Functor.congr_obj (Φ.actRight_comp_fn x) z) ≫
        (D'.actRight (Φ.obj i j x)).map ((Φ.endMap i).map θ) := by
  apply eq_of_cell
  simp

/-- A strict functor commutes with the left actions. -/
@[reassoc]
theorem map_actLeft {z z' : D.EndUnit j} (θ : z ⟶ z') :
    ((Φ.fn i j).map x x).map ((D.actLeft x).map θ) ≫
        eqToHom (Functor.congr_obj (Φ.actLeft_comp_fn x) z') =
      eqToHom (Functor.congr_obj (Φ.actLeft_comp_fn x) z) ≫
        (D'.actLeft (Φ.obj i j x)).map ((Φ.endMap j).map θ) := by
  apply eq_of_cell
  simp

end

namespace CentralEnd

/-- Isomorphisms from the values of a strict functor at the components of a central endomorphism to
the components of another one carry half-braidings to half-braidings. -/
def IsImage (Φ : D ⟶ D') (w : D.CentralEnd) (z : D'.CentralEnd)
    (q : ∀ i, (Φ.endMap i).obj (w.app i) ≅ z.app i) : Prop :=
  ∀ {i j : ι} (x : D.hom i j),
    ((Φ.fn i j).map x x).map (w.halfBraiding x).hom ≫
        eqToHom (Functor.congr_obj (Φ.actLeft_comp_fn x) _) ≫
        (D'.actLeft (Φ.obj i j x)).map (q j).hom =
      eqToHom (Functor.congr_obj (Φ.actRight_comp_fn x) _) ≫
        (D'.actRight (Φ.obj i j x)).map (q i).hom ≫ (z.halfBraiding (Φ.obj i j x)).hom

/-- A family of 2-morphisms commutes with the half-braidings past an object if and only if its image
does. -/
theorem comm_iff {Φ : D ⟶ D'} {w w' : D.CentralEnd} {z z' : D'.CentralEnd}
    {q : ∀ i, (Φ.endMap i).obj (w.app i) ≅ z.app i}
    {q' : ∀ i, (Φ.endMap i).obj (w'.app i) ≅ z'.app i} (hq : IsImage Φ w z q)
    (hq' : IsImage Φ w' z' q') {n : ∀ i, w.app i ⟶ w'.app i} {m : ∀ i, z.app i ⟶ z'.app i}
    (h : ∀ i, (Φ.endMap i).map (n i) ≫ (q' i).hom = (q i).hom ≫ m i) (x : D.hom i j)
    [((Φ.fn i j).map x x).Faithful] :
    (D.actRight x).map (n i) ≫ (w'.halfBraiding x).hom =
        (w.halfBraiding x).hom ≫ (D.actLeft x).map (n j) ↔
      (D'.actRight (Φ.obj i j x)).map (m i) ≫ (z'.halfBraiding (Φ.obj i j x)).hom =
        (z.halfBraiding (Φ.obj i j x)).hom ≫ (D'.actLeft (Φ.obj i j x)).map (m j) := by
  let F := (Φ.fn i j).map x x
  let R := D'.actRight (Φ.obj i j x)
  let L := D'.actLeft (Φ.obj i j x)
  let e := eqToIso (Functor.congr_obj (Φ.actLeft_comp_fn x) (w'.app j)) ≪≫ L.mapIso (q' j)
  let e' := eqToIso (Functor.congr_obj (Φ.actRight_comp_fn x) (w.app i)) ≪≫ R.mapIso (q i)
  have h₁ : F.map ((D.actRight x).map (n i) ≫ (w'.halfBraiding x).hom) ≫ e.hom =
      e'.hom ≫ R.map (m i) ≫ (z'.halfBraiding (Φ.obj i j x)).hom := by
    simp only [e, e', Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, F, R, L,
      CategoryTheory.Functor.map_comp, Category.assoc]
    rw [hq' x, map_actRight_assoc, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc]
  have h₂ : F.map ((w.halfBraiding x).hom ≫ (D.actLeft x).map (n j)) ≫ e.hom =
      e'.hom ≫ (z.halfBraiding (Φ.obj i j x)).hom ≫ L.map (m j) := by
    simp only [e, e', Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, F, R, L,
      CategoryTheory.Functor.map_comp, Category.assoc]
    rw [map_actLeft_assoc, ← Functor.map_comp, h, Functor.map_comp, reassoc_of% hq x]
  rw [← cancel_epi e'.hom, ← h₁, ← h₂, cancel_mono]
  exact F.map_injective.eq_iff.symm

section

variable (Φ : D ⟶ D') (w : ∀ i, D.EndUnit i) (z : D'.CentralEnd)
  (h : ∀ i, z.app i = (Φ.endMap i).obj (w i))

/-- The half-braiding past a value, between values. -/
def valueBraiding (x : D.hom i j) :
    ((Φ.fn i j).map x x).obj ((D.actRight x).obj (w i)) ≅
      ((Φ.fn i j).map x x).obj ((D.actLeft x).obj (w j)) :=
  eqToIso (eq_of_arr (by simp [h])) ≪≫ z.halfBraiding (Φ.obj i j x) ≪≫
    eqToIso (eq_of_arr (by simp [h]))

variable [∀ (i j : ι) (x y : D.hom i j), ((Φ.fn i j).map x y).Full]
  [∀ (i j : ι) (x y : D.hom i j), ((Φ.fn i j).map x y).Faithful]

/-- A central endomorphism of the target of a strict functor whose components are values comes from
the source. -/
noncomputable def pull : D.CentralEnd where
  app := w
  halfBraiding {i j} x := ((Φ.fn i j).map x x).preimageIso (valueBraiding Φ w z h x)
  natural {i j x y} f := by
    apply ((Φ.fn i j).map x y).map_injective
    have := congrArg cell (z.natural (((Φ.fn i j).map x y).obj f))
    apply eq_of_cell
    simp only [CategoryTheory.Functor.map_comp, LinearTwoFun.map_whiskerRight,
      LinearTwoFun.map_whiskerLeft, Functor.preimageIso_hom, Functor.map_preimage]
    simpa [valueBraiding, h] using this
  tensor {i j l} x y := by
    apply ((Φ.fn i l).map _ _).map_injective
    have := congrArg (fun a => cell (z.halfBraiding a).hom) (Φ.obj_tensor x y)
    apply eq_of_cell
    simp only [CategoryTheory.Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage,
      eqToHom_map]
    simp [valueBraiding, this, cell_halfBraiding_tensor]

end

end CentralEnd

end FurtherProofs.MultifusionClassification
