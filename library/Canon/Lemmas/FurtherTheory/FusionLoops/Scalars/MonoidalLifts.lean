import Canon.HigherFusion.GappedBoundary.Scalars
import Canon.Lemmas.FurtherTheory.FusionLoops.Chains.MarkedMap
import Canon.Lemmas.HigherFusion.GappedBoundary.UnitTransport

/-!
# Monoidal lifts

* `LiftsMonoidally`: in the homotopy bicategories the functor is isomorphic to a monoidal one.
* `liftsMonoidally_pushArrow`: maps of complete fold Segal spaces lift monoidally.
* `comp`: Monoidal lifts compose.
* `inv`: the inverse of an equivalence that lifts monoidally does.
* `exists_isUnitMultiple_vectScalar`: in a presentation every number is the product of the identity
  of vector spaces with an endomorphism of the unit at an identity.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

universe u v v' w w'

open CategoryTheory MonoidalCategory _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace

open FusionFieldTheory.Dualizable _root_.CobordismLow.DimensionTwo.DualPart
  CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace HigherFusion

section Generic

variable {A : Type*} [Category A] {A₁ : Type*} [Category A₁] {A₂ : Type*} [Category A₂]
  {B : Type*} [Category B] [MonoidalCategory B] {B₁ : Type*} [Category B₁] [MonoidalCategory B₁]
  {B₂ : Type*} [Category B₂] [MonoidalCategory B₂] (r : A ⥤ B) (r₁ : A₁ ⥤ B₁) (r₂ : A₂ ⥤ B₂)
  [r.IsEquivalence] [r₁.IsEquivalence] [r₂.IsEquivalence]

/-- The inverse of an equivalence read as a monoidal functor is read as one. -/
theorem exists_monoidal_inv {F : A ⥤ A₁} [F.IsEquivalence] (W : B ⥤ B₁) [W.Monoidal]
    (e : r ⋙ W ≅ F ⋙ r₁) :
    ∃ W' : B₁ ⥤ B, ∃ _ : W'.Monoidal, Nonempty (r₁ ⋙ W' ≅ F.inv ⋙ r) := by
  have : (r ⋙ W).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  have : W.IsEquivalence := Functor.isEquivalence_of_comp_left r W
  let : W.asEquivalence.functor.Monoidal := ‹W.Monoidal›
  exact ⟨W.asEquivalence.inverse, W.asEquivalence.inverseMonoidal,
    ⟨Functor.fullyFaithfulCancelRight W (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ W.asEquivalence.counitIso ≪≫ Functor.rightUnitor _ ≪≫
      (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight F.asEquivalence.counitIso.symm _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ e.symm ≪≫ (Functor.associator _ _ _).symm)⟩⟩

end Generic

variable {n n₁ n₂ : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
  {X₁ : NUpleSimplicialSpace.{u} (n₁ + 2)} {X₂ : NUpleSimplicialSpace.{u} (n₂ + 2)}
  {hX : IsCompleteNFoldSegal X} {hX₁ : IsCompleteNFoldSegal X₁}
  {hX₂ : IsCompleteNFoldSegal X₂} {y : X.Obj} {y₁ : X₁.Obj} {y₂ : X₂.Obj}

/-- The endomorphisms of `y` as endomorphisms in the homotopy bicategory. -/
abbrev realizeAt (hX : IsCompleteNFoldSegal X) (y : X.Obj) :
    hoCat (X.homSpace y y) ⥤ (EndMonoidal (pt hX y))ᴹᵒᵖ :=
  markedRealize hX y (pt hX y) rfl

/-- In the homotopy bicategories the functor is isomorphic to a monoidal one. -/
def LiftsMonoidally (hX : IsCompleteNFoldSegal X) (hX₁ : IsCompleteNFoldSegal X₁)
    (F : hoCat (X.homSpace y y) ⥤ hoCat (X₁.homSpace y₁ y₁)) : Prop :=
  ∃ W : (EndMonoidal (pt hX y))ᴹᵒᵖ ⥤ (EndMonoidal (pt hX₁ y₁))ᴹᵒᵖ, ∃ _ : W.Monoidal,
    Nonempty (realizeAt hX y ⋙ W ≅ F ⋙ realizeAt hX₁ y₁)

/-- Maps of complete fold Segal spaces lift monoidally. -/
theorem liftsMonoidally_pushArrow {X' : NUpleSimplicialSpace.{u} (n + 2)} {y' : X'.Obj}
    (hX' : IsCompleteNFoldSegal X') (g : X ⟶ X') (h : objMap g y = y') :
    LiftsMonoidally hX hX' (pushArrow g h) := by
  have key : ∀ m : MarkedBicat (isMarked_cells hX'), (markedMap g hX hX').obj (pt hX y) = m →
      ∀ hm : m.mark = objMark X' y',
        ∃ W : (EndMonoidal (pt hX y))ᴹᵒᵖ ⥤ (EndMonoidal m)ᴹᵒᵖ, ∃ _ : W.Monoidal,
          Nonempty (realizeAt hX y ⋙ W ≅ pushArrow g h ⋙ markedRealize hX' y' m hm) := by
    rintro m rfl hm
    exact ⟨markedMapFunctor g hX hX' (pt hX y), inferInstance,
      ⟨markedMapIso g h hX hX' (pt hX y) rfl⟩⟩
  refine key _ ?_ rfl
  have e : ∀ {m m' : MarkedBicat (isMarked_cells hX')}, m.mark = m'.mark → m = m' := by
    rintro ⟨a⟩ ⟨b⟩ rfl
    rfl
  exact e (markedMap_mark g h hX hX' rfl)

/-- Monoidal lifts compose. -/
theorem LiftsMonoidally.comp {F : hoCat (X.homSpace y y) ⥤ hoCat (X₁.homSpace y₁ y₁)}
    {G : hoCat (X₁.homSpace y₁ y₁) ⥤ hoCat (X₂.homSpace y₂ y₂)}
    (hF : LiftsMonoidally hX hX₁ F) (hG : LiftsMonoidally hX₁ hX₂ G) :
    LiftsMonoidally hX hX₂ (F ⋙ G) := by
  obtain ⟨W, _, ⟨e⟩⟩ := hF
  obtain ⟨V, _, ⟨d⟩⟩ := hG
  exact ⟨W ⋙ V, inferInstance, ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e V ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F d⟩⟩

/-- The inverse of an equivalence that lifts monoidally does. -/
theorem LiftsMonoidally.inv {F : hoCat (X.homSpace y y) ⥤ hoCat (X₁.homSpace y₁ y₁)}
    [F.IsEquivalence] (hF : LiftsMonoidally hX hX₁ F) : LiftsMonoidally hX₁ hX F.inv := by
  obtain ⟨W, _, ⟨e⟩⟩ := hF
  exact exists_monoidal_inv (realizeAt hX y) (realizeAt hX₁ y₁) W e

end HigherFusion

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion
open HigherFusion.FusEmbedding

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace
  _root_.TensorCat TensorCat

noncomputable section

namespace HigherFusion

section Transport

variable {X Y : NUpleSimplicialSpace.{0} 3} {a : X.Obj} {k : (X.homSpace a a).Obj}

/-- The map on 2-morphisms between named images of one end, in the form with the ends unnamed. -/
theorem hoCatMap_twoHomMap_id_iff {D : Type} [Category.{0} D]
    {S : D ⥤ hoCat ((X.homSpace a a).homSpace k k)} {Z : NUpleSimplicialSpace.{0} 3} (r : X ⟶ Y)
    (q : X ⟶ Z) {a' : Y.Obj} (hr : objMap r a = a') {k' : (Y.homSpace a' a').Obj}
    (hk' : objMap (homSpaceMapOfEq r hr hr) k = k') {a'' : Z.Obj} (hq : objMap q a = a'')
    {k'' : (Z.homSpace a'' a'').Obj} (hk'' : objMap (homSpaceMapOfEq q hq hq) k = k'') {g : D} :
    UnitTransport.HasLifts S (hoCat.map (homSpaceMap (homSpaceMap r a a) k k))
        (hoCat.map (homSpaceMap (homSpaceMap q a a) k k)) g ↔
      UnitTransport.HasLifts S (hoCat.map (twoHomMap r hr hr hk' hk'))
        (hoCat.map (twoHomMap q hq hq hk'' hk'')) g := by
  subst hr hq hk' hk''
  simp only [twoHomMap, ← homSpaceMapOfEq_rfl]
  rfl

end Transport

/-- A morphism is its conjugate by identifications, times an identity. -/
theorem eq_unit_conj {K L : Type*} [Category K] [Category L] (F : K ⥤ L) {k : K} {X : L}
    (h : X = F.obj k) (t : X ⟶ X) :
    t = eqToHom h ≫
      ((Iso.refl _).hom ≫ (eqToHom h.symm ≫ t ≫ eqToHom h) ≫ (Iso.refl _).inv) ≫
        F.map (𝟙 k) ≫ eqToHom h.symm := by
  subst h
  simp

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- In a presentation every number is the product of the identity of vector spaces with an
endomorphism of the unit at an identity. -/
theorem exists_isUnitMultiple_vectScalar (P : TCPresentation ℂ A) (z : ℂ) :
    ∃ (c : hoCat (closedTwoZero (A.obj (0 : ℕ))))
      (φ : (hoCat.map (closedTwoUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).obj c ⟶
        (hoCat.map (closedTwoUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).obj c),
      IsUnitMultiple φ (vectScalar P 1) (vectScalar P z) := by
  obtain ⟨-, e, he⟩ := P.obj_vect
  let R := FinBimodCat.regular (FinTensorCat.vect ℂ)
  let h₁ := map_inclSecond_comp A inclSecond_comp_segalMorphism_one
  let h₂ := map_inclSecond_comp A inclSecond_comp_foldMorphism
  obtain ⟨i⟩ := HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj (P.two_id R)
  have hL := (hoCatMap_twoHomMap_id_iff (S := hoCat.map (twoHomImage (A.map inclSecond) _ _))
    (A.map (SegalGamma.segalMorphism 2 1)) (A.map foldMorphism) (objMap_retract h₁ _)
    (objMap_homSpaceMap_retract h₁ (P.one R)) (objMap_retract h₂ _)
    (objMap_homSpaceMap_retract h₂ (P.one R))).1 (by
      have H := UnitTransport.hasLifts_unit_cell P.monoidal.1
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 he)
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal
          (isCompleteNFoldSegal_homSpace P.complete _ _) _ _).1 (P.one_regular _)).symm i.symm
      simp only [twoHomImage, twoHomMap, ← homSpaceMapOfEq_rfl] at H ⊢
      exact H)
  obtain ⟨t, ⟨hr, hq⟩, -⟩ := hL (eqToHom (twoHomRetract_obj h₂ _) ≫ vectScalar P z ≫
    eqToHom (twoHomRetract_obj h₂ _).symm)
  have h1 : vectScalar P 1 = 𝟙 _ := by
    unfold vectScalar scalarLabel
    rw [one_smul]
    exact (hoCat.homMk_eq_of_isEquivalentObj (P.three_id _)).trans (hoCat.homMk_idHom _)
  refine ⟨_, eqToHom (sideFactor_obj _ _).symm ≫
      (hoCat.map (sideFactor (map_inclSecond_comp_segalMorphism_zero A))).map t ≫
        eqToHom (sideFactor_obj _ _), t, hr.trans ?_, hq, 𝟙 _, Iso.refl _, ?_⟩
  · rw [h1]
    simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]
    rfl
  · exact eq_unit_conj _ _ _

end HigherFusion

end

end FurtherTheory.FusionLoops
