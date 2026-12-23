import Canon.Lemmas.TopologicalTheories.Fusion.CentreBicategory
import Canon.Lemmas.Supplements.FreeLinear.Laws
import Canon.Lemmas.FurtherNotions.CentralEnd.UnitCells
import Canon.Lemmas.FurtherNotions.FusionTwo.CentrePoints
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.EquivalenceOver

/-!
# Central endomorphisms are the endomorphisms of the unit of the Drinfeld centre

The central endomorphisms of a linear Gray category with one object are compared with the
endomorphisms of the unit of the Drinfeld centre of its monoidal 2-category.

## Main results

* `FurtherNotions.CentralEnd.exists_braided_equivalence`: the two braided categories are equivalent.
* `FurtherNotions.CentralEnd.isBraidedEquivalent_centre`: so they are as linear braided categories.
-/

universe w w₁ v₁ u₁ u

open CategoryTheory Bicategory
open HigherFusion hiding idCell
open LinearTwoCat FurtherProofs.MultifusionClassification FurtherProofs.EmergentFermions
open FarTopology.Fusion AdditionalLemmas.EndUnit
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherNotions.CentralEnd

/-- The unit of the Drinfeld centre of a monoidal bicategory: the unit object with the half-braiding
of its two unitors. -/
noncomputable def centreUnit {B : Type*} [Bicategory B] (M : MonoidalBicategory B) :
    HalfBraided M :=
  ⟨M.tensorUnit.unit, (Supplements.unitLaws M).halfBraiding⟩

variable {k : Type w} [Field k] {ι : Type} [Subsingleton ι] {D : LinearGrayCat.{w, u} k ι} {i : ι}

/-! ### Linear Gray categories with one object -/

/-- The central endomorphism of a linear Gray category with one object that is given by an
endomorphism of the unit with its half-braidings. -/
def ofUnique (f : D.EndUnit i) (γ : ∀ x : D.hom i i, (D.actRight x).obj f ≅ (D.actLeft x).obj f)
    (hn : ∀ {x y : D.hom i i} (g : x ⟶ y), (γ x).hom ▷ g ≫ (D.swapLeft f g).hom =
      (D.swapRight f g).hom ≫ g ◁ (γ y).hom)
    (ht : ∀ x y : D.hom i i, cell (γ (D.tensor x y)).hom =
      vcomp (rightCell D y (cell (γ x).hom)) (leftCell D x (cell (γ y).hom))) : D.CentralEnd where
  app j := Subsingleton.elim i j ▸ f
  halfBraiding {j l} x := by
    obtain rfl := Subsingleton.elim i j
    obtain rfl := Subsingleton.elim i l
    exact γ x
  natural {j l x y} g := by
    obtain rfl := Subsingleton.elim i j
    obtain rfl := Subsingleton.elim i l
    exact hn g
  tensor {j l m} x y := by
    obtain rfl := Subsingleton.elim i j
    obtain rfl := Subsingleton.elim i l
    obtain rfl := Subsingleton.elim i m
    exact eq_of_cell ((ht x y).trans (by simp))

/-- A morphism of central endomorphisms of a linear Gray category with one object. -/
def homOfUnique {z z' : D.CentralEnd} (η : z.app i ⟶ z'.app i)
    (h : ∀ x : D.hom i i, (D.actRight x).map η ≫ (z'.halfBraiding x).hom =
      (z.halfBraiding x).hom ≫ (D.actLeft x).map η) : z ⟶ z' where
  app j := by
    obtain rfl := Subsingleton.elim i j
    exact η
  comm {j l} x := by
    obtain rfl := Subsingleton.elim i j
    obtain rfl := Subsingleton.elim i l
    exact h x

/-- Morphisms of central endomorphisms agree when they agree at the one object. -/
theorem hom_ext_of_unique {z z' : D.CentralEnd} {η θ : z ⟶ z'} (h : η.app i = θ.app i) : η = θ :=
  CentralEnd.hom_ext fun j => by
    obtain rfl := Subsingleton.elim i j
    exact h

/-- Central endomorphisms with the same endomorphism of the unit and the same half-braidings are
isomorphic. -/
def isoOfCells {z z' : D.CentralEnd} (e : z.app i = z'.app i)
    (h : ∀ x : D.hom i i, cell (z.halfBraiding x).hom = cell (z'.halfBraiding x).hom) : z ≅ z' :=
  CentralEnd.isoMk (fun j => by
    obtain rfl := Subsingleton.elim i j
    exact eqToIso e) fun {j l} x => by
      obtain rfl := Subsingleton.elim i j
      obtain rfl := Subsingleton.elim i l
      exact eq_of_cell (by simp [eqToHom_map, h])

/-! ### The equivalence -/

variable (D i) in
/-- The central endomorphisms that are given by endomorphisms of the unit of the centre. -/
noncomputable def ofCentre : EndMonoidal (centreUnit (D.monoidalBicategory i)) ⥤ D.CentralEnd where
  obj F := ofUnique (TwoHalfBraiding.Hom.hom F) (toHalfBraiding D i (TwoHalfBraiding.Hom.cell F))
    ((cellNatural_iff (TwoHalfBraiding.Hom.cell F)).1 (TwoHalfBraiding.Hom.natural F))
    ((cellMonoidal_iff (TwoHalfBraiding.Hom.cell F)).1 (TwoHalfBraiding.Hom.monoidal F))
  map {F G} η := homOfUnique (i := i) η.1
    ((cellCompatible_iff (TwoHalfBraiding.Hom.cell F) (TwoHalfBraiding.Hom.cell G)).1 η.2)
  map_id _ := hom_ext_of_unique (i := i) rfl
  map_comp _ _ := hom_ext_of_unique (i := i) rfl

variable (i) in
/-- The endomorphism of the unit of the centre that is given by a central endomorphism. -/
noncomputable def toCentre (z : D.CentralEnd) : EndMonoidal (centreUnit (D.monoidalBicategory i)) :=
  TwoHalfBraiding.Hom.mk (h := (centreUnit (D.monoidalBicategory i)).braiding)
    (k := (centreUnit (D.monoidalBicategory i)).braiding) (z.app i)
    (ofHalfBraiding D i z.halfBraiding)
    ((cellNatural_iff _).2 fun {x y} g => by
      rw [toHalfBraiding_ofHalfBraiding, toHalfBraiding_ofHalfBraiding]
      exact z.natural g)
    ((cellMonoidal_iff _).2 fun x y => by
      rw [toHalfBraiding_ofHalfBraiding, toHalfBraiding_ofHalfBraiding,
        toHalfBraiding_ofHalfBraiding]
      exact CentralEnd.cell_halfBraiding_tensor z x y)

instance : (ofCentre D i).EssSurj where
  mem_essImage z := ⟨toCentre i z, ⟨isoOfCells (i := i) rfl fun x =>
    congrArg (fun e => cell e.hom) (toHalfBraiding_ofHalfBraiding z.halfBraiding x)⟩⟩

instance : (ofCentre D i).Faithful where
  map_injective h := Subtype.ext (congrArg (fun η => η.app i) h)

instance : (ofCentre D i).Full where
  map_surjective θ := ⟨⟨θ.app i, (cellCompatible_iff _ _).2 fun x => θ.comm x⟩,
    hom_ext_of_unique (i := i) rfl⟩

instance : (ofCentre D i).IsEquivalence where

/-- Composites in the centre have the half-braidings of products of central endomorphisms. -/
noncomputable def ofCentreTensor (F G : EndMonoidal (centreUnit (D.monoidalBicategory i))) :
    MonoidalCategoryStruct.tensorObj ((ofCentre D i).obj F) ((ofCentre D i).obj G) ≅
      (ofCentre D i).obj (MonoidalCategoryStruct.tensorObj F G) :=
  isoOfCells (i := i) rfl fun x => (CentralEnd.cell_compBraiding _ _ x).trans (Eq.trans
    (congrArg₂ vcomp (congrArg (rwhisker · _) (cell_toHalfBraiding _ x))
      (congrArg (lwhisker _) (cell_toHalfBraiding _ x)))
    ((cell_toHalfBraiding _ x).trans (cell_compCell _ _ x)).symm)

noncomputable instance : (ofCentre D i).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoOfCells (i := i) rfl fun x => (cell_eqToHom (CentralEnd.actRight_id x)).trans
        ((cell_toHalfBraiding _ x).trans ((cell_eq_idCell (exists_idCell x)).trans
          (congrArg idCell ((arr_comp_unitBraid D i _ x))))).symm
      μIso := ofCentreTensor
      μIso_hom_natural_left := fun _ _ => hom_ext_of_unique (i := i)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun _ _ => hom_ext_of_unique (i := i)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      associativity := fun F G H => hom_ext_of_unique (i := i) (by
        change 𝟙 (TwoHalfBraiding.Hom.hom F ≫ TwoHalfBraiding.Hom.hom G) ▷
            TwoHalfBraiding.Hom.hom H ≫ 𝟙 _ ≫ (α_ _ _ _).hom =
          (α_ _ _ _).hom ≫ TwoHalfBraiding.Hom.hom F ◁
            𝟙 (TwoHalfBraiding.Hom.hom G ≫ TwoHalfBraiding.Hom.hom H) ≫ 𝟙 _
        simp)
      left_unitality := fun F => hom_ext_of_unique (i := i) (by
        change (λ_ (TwoHalfBraiding.Hom.hom F)).hom =
          𝟙 (𝟙 _) ▷ TwoHalfBraiding.Hom.hom F ≫ 𝟙 _ ≫ (λ_ _).hom
        simp)
      right_unitality := fun F => hom_ext_of_unique (i := i) (by
        change (ρ_ (TwoHalfBraiding.Hom.hom F)).hom =
          TwoHalfBraiding.Hom.hom F ◁ 𝟙 (𝟙 _) ≫ 𝟙 _ ≫ (ρ_ _).hom
        simp) }

/-! ### Braidings -/

/-- A monoidal homomorphism is braided on the endomorphisms of the unit. -/
theorem map_endUnitBraiding {B Z : Type*} [Bicategory B] [Bicategory Z] {M : MonoidalBicategory B}
    {MZ : MonoidalBicategory Z} (H : MonoidalHomomorphism MZ M)
    (f g : EndMonoidal MZ.tensorUnit.unit) :
    Functor.LaxMonoidal.μ (H.toPseudofunctor.endFunctor MZ.tensorUnit.unit ⋙ H.ι.endFunctor) f g ≫
        (FurtherNotions.FusionTwo.unitFunctor H).map
          ((Supplements.endUnitBraided MZ).braiding f g).hom =
      ((Supplements.endUnitBraided M).braiding ((FurtherNotions.FusionTwo.unitFunctor H).obj f)
          ((FurtherNotions.FusionTwo.unitFunctor H).obj g)).hom ≫
        Functor.LaxMonoidal.μ (H.toPseudofunctor.endFunctor MZ.tensorUnit.unit ⋙ H.ι.endFunctor)
          g f :=
  (CommSq.vert_inv (g := M.tensorUnit.endSwap _ _ _)
    (h := (FurtherNotions.FusionTwo.unitFunctor H).mapIso (MZ.tensorUnit.endSwap _ g f))
    ⟨UnitBraiding.map_endSwap H _ g f⟩).w

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

attribute [local instance] Supplements.endUnitBraided

/-- **Central endomorphisms are the endomorphisms of the unit of the Drinfeld centre.**  For a
linear Gray category with one object and every Drinfeld centre of its monoidal 2-category, the two
braided categories are equivalent, over the endomorphisms of the unit. -/
theorem exists_braided_equivalence (K : CentralHomomorphism Br (D.monoidalBicategory i))
    (hK : K.IsDrinfeldCentre) :
    ∃ (Φ : EndMonoidal MZ.tensorUnit.unit ⥤ D.CentralEnd) (_ : Φ.Braided), Φ.IsEquivalence ∧
      Φ ⋙ LinearGrayCat.CentralEnd.eval i =
        FurtherNotions.FusionTwo.unitFunctor K.toMonoidalHomomorphism := by
  obtain ⟨t, ht, ht', -⟩ := K.liftsUnit
  let e : Bicategory.Equivalence (centreUnit (D.monoidalBicategory i))
      ((CentralHomomorphism.toHalfBraided K).obj MZ.tensorUnit.unit) :=
    equivalenceOver (X := centreUnit (D.monoidalBicategory i))
      (Y := HalfBraided.mk _ (K.halfBraiding MZ.tensorUnit.unit)) K.ι t ht ht'
  let Φ₁ := (CentralHomomorphism.toHalfBraided K).endFunctor MZ.tensorUnit.unit
  have : Φ₁.IsEquivalence := hK.isEquivalence_lift MZ.tensorUnit.unit MZ.tensorUnit.unit
  have : e.endFunctor.IsEquivalence := endFunctor_isEquivalence e
  have hμ (f g : EndMonoidal MZ.tensorUnit.unit) :
      (Functor.LaxMonoidal.μ (Φ₁ ⋙ e.endFunctor ⋙ ofCentre D i) f g).app i =
        Functor.LaxMonoidal.μ (K.toPseudofunctor.endFunctor MZ.tensorUnit.unit ⋙ K.ι.endFunctor)
          f g := congrArg (· ≫ _) (Category.id_comp _)
  refine ⟨Φ₁ ⋙ e.endFunctor ⋙ ofCentre D i,
    { braided := fun f g => hom_ext_of_unique (i := i) ?_ }, inferInstance, rfl⟩
  exact (congrArg (· ≫ _) (hμ f g)).trans ((map_endUnitBraiding K.toMonoidalHomomorphism f g).trans
    (congrArg₂ (· ≫ ·) (congrArg Iso.hom (braiding_monoidalBicategory D i _ _)) (hμ g f).symm))

/-- **Central endomorphisms are, as a linear braided category, the endomorphisms of the unit of the
linear Drinfeld centre.** -/
theorem isBraidedEquivalent_centre [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]
    (h : IsLinearDrinfeldCentre Br k (D.monoidalBicategory i)) :
    TensorCat.IsBraidedEquivalent k (EndMonoidal MZ.tensorUnit.unit) D.CentralEnd := by
  obtain ⟨-, hD, K, hK, hl⟩ := h
  have := hD.toLocallyLinear
  obtain ⟨Φ, _, _, hΦ⟩ := exists_braided_equivalence K hK
  have hl : (Φ ⋙ LinearGrayCat.CentralEnd.eval (D := D) i).Additive ∧
      (Φ ⋙ LinearGrayCat.CentralEnd.eval (D := D) i).Linear k := by
    rw [hΦ]
    exact additive_and_linear_endFunctor K.toMonoidalHomomorphism hl
  have : Φ.Additive := ⟨fun {_ _ _ _} => hom_ext_of_unique (i := i) hl.1.map_add⟩
  have : Φ.Linear k := ⟨fun f r => hom_ext_of_unique (i := i) (hl.2.map_smul f r)⟩
  exact ⟨Φ, inferInstance, TensorCat.IsTensorFunctor.of_isEquivalence _, inferInstance⟩

end FurtherNotions.CentralEnd
