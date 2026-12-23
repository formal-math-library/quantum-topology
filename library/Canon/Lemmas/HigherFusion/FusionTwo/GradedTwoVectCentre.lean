/-
The sylleptic centre of untwisted graded 2-vector spaces.
-/
import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.HigherFusion.FusionTwo.SyllepticCentre
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectBraided
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Coefficients

/-!
# The centre of graded 2-vector spaces

Every object of the symmetric `2Vect_G` lies in the sylleptic centre by a relabelling.  For the
one-element group this is the only trivialisation, so the centre is `2Vect` again.  With two
different degrees it is larger.

## Main results

* `HigherFusion.GradedTwoVect.forgetCentre_isLinearBiequivalence`: the centre of `2Vect` is
  `2Vect`.
* `HigherFusion.GradedTwoVect.not_areLinearlyBiequivalent_centre`: with two degrees it is not.
-/

universe u v

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {X Y Z : GradedTwoVect k G}

/-! ### Cells of the double braiding -/

instance isPlain_rightMap₂ {f g : X ⟶ Y} (η : f ⟶ g) [IsPlain η] (Z : GradedTwoVect k G) :
    IsPlain (rightMap₂ (S := tensorAssociator k G) η Z) := by
  exact isPlain_tensor₂ η (𝟙 (𝟙 Z))

instance isPlain_leftMap₂ {f g : X ⟶ Y} (Z : GradedTwoVect k G) (η : f ⟶ g) [IsPlain η] :
    IsPlain (leftMap₂ (S := tensorAssociator k G) Z η) := by
  exact isPlain_tensor₂ (𝟙 (𝟙 Z)) η

instance isPlain_rightComp (f : X ⟶ Y) (g : Y ⟶ Z) (W : GradedTwoVect k G) :
    IsPlain (rightComp (S := tensorAssociator k G) f g W).hom := by
  exact isPlain_trans ((tensorAssociator k G).tensorHomIso (Iso.refl (f ≫ g)) (λ_ (𝟙 W)).symm)
    ((tensorAssociator k G).tensor.mapComp (f ×ₘ 𝟙 W) (g ×ₘ 𝟙 W))

instance isPlain_leftComp (W : GradedTwoVect k G) (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsPlain (leftComp (S := tensorAssociator k G) W f g).hom := by
  exact isPlain_trans ((tensorAssociator k G).tensorHomIso (λ_ (𝟙 W)).symm (Iso.refl (f ≫ g)))
    ((tensorAssociator k G).tensor.mapComp (𝟙 W ×ₘ f) (𝟙 W ×ₘ g))

theorem rightMap₂_eq {f g : X ⟶ Y} (η : f ⟶ g) (W : GradedTwoVect k G) :
    rightMap₂ (S := tensorAssociator k G) η W = tensor₂ η (𝟙 (𝟙 W)) :=
  rfl

theorem leftMap₂_eq {f g : X ⟶ Y} (W : GradedTwoVect k G) (η : f ⟶ g) :
    leftMap₂ (S := tensorAssociator k G) W η = tensor₂ (𝟙 (𝟙 W)) η :=
  rfl

theorem rightComp_eq (f : X ⟶ Y) (g : Y ⟶ Z) (W : GradedTwoVect k G) :
    rightComp (S := tensorAssociator k G) f g W =
      (tensorAssociator k G).tensorHomIso (Iso.refl (f ≫ g)) (λ_ (𝟙 W)).symm ≪≫
        (tensorator (tensorAssociator k G).tensor f g (𝟙 W) (𝟙 W)).symm :=
  Iso.ext rfl

theorem leftComp_eq (W : GradedTwoVect k G) (f : X ⟶ Y) (g : Y ⟶ Z) :
    leftComp (S := tensorAssociator k G) W f g =
      (tensorAssociator k G).tensorHomIso (λ_ (𝟙 W)).symm (Iso.refl (f ≫ g)) ≪≫
        (tensorator (tensorAssociator k G).tensor (𝟙 W) (𝟙 W) f g).symm :=
  Iso.ext rfl

/-- The bijection of bases of the unit of the associator. -/
def assocUnitEquiv (X Y Z : GradedTwoVect k G) :
    (𝟙 ((tensorAssociator k G).tensorObj ((tensorAssociator k G).tensorObj X Y) Z) :
        (tensorAssociator k G).tensorObj ((tensorAssociator k G).tensorObj X Y) Z ⟶ _).basis ≃
      ((tensorAssociator k G).assocApp X Y Z ≫ (tensorAssociator k G).assocInvApp X Y Z).basis :=
  (isReindexing_assoc k G).unitEquiv ((X, Y), Z)

theorem assocUnitEquiv_src (X Y Z : GradedTwoVect k G) : ∀ p,
    ((tensorAssociator k G).assocApp X Y Z ≫ (tensorAssociator k G).assocInvApp X Y Z).src
        (assocUnitEquiv X Y Z p) =
      (𝟙 ((tensorAssociator k G).tensorObj ((tensorAssociator k G).tensorObj X Y) Z) :
        (tensorAssociator k G).tensorObj ((tensorAssociator k G).tensorObj X Y) Z ⟶ _).src p :=
  fun _ => rfl

theorem assocUnitEquiv_tgt (X Y Z : GradedTwoVect k G) : ∀ p,
    ((tensorAssociator k G).assocApp X Y Z ≫ (tensorAssociator k G).assocInvApp X Y Z).tgt
        (assocUnitEquiv X Y Z p) =
      (𝟙 ((tensorAssociator k G).tensorObj ((tensorAssociator k G).tensorObj X Y) Z) :
        (tensorAssociator k G).tensorObj ((tensorAssociator k G).tensorObj X Y) Z ⟶ _).tgt p :=
  (isReindexing_assoc k G).unitEquiv_tgt ((X, Y), Z)

theorem assocUnitIso_eq (X Y Z : GradedTwoVect k G) :
    (tensorAssociator k G).assocUnitIso X Y Z =
      relabel (assocUnitEquiv X Y Z) (assocUnitEquiv_src X Y Z) (assocUnitEquiv_tgt X Y Z) :=
  Iso.ext rfl

/-- The bijection of bases of the double braiding and the identity. -/
def doubleEquiv (X Y : GradedTwoVect k G) :
    ((swapBraiding k G).bApp X Y ≫ (swapBraiding k G).bApp Y X).basis ≃
      (𝟙 ((tensorAssociator k G).tensorObj X Y) :
        (tensorAssociator k G).tensorObj X Y ⟶ _).basis where
  toFun p := p.fst
  invFun x := Meet.mk x (x.2, x.1) rfl
  left_inv p := Meet.ext rfl p.meet
  right_inv _ := rfl

theorem doubleEquiv_src (X Y : GradedTwoVect k G) : ∀ p,
    (𝟙 ((tensorAssociator k G).tensorObj X Y) :
        (tensorAssociator k G).tensorObj X Y ⟶ _).src (doubleEquiv X Y p) =
      ((swapBraiding k G).bApp X Y ≫ (swapBraiding k G).bApp Y X).src p :=
  fun _ => rfl

theorem doubleEquiv_tgt (X Y : GradedTwoVect k G) : ∀ p,
    (𝟙 ((tensorAssociator k G).tensorObj X Y) :
        (tensorAssociator k G).tensorObj X Y ⟶ _).tgt (doubleEquiv X Y p) =
      ((swapBraiding k G).bApp X Y ≫ (swapBraiding k G).bApp Y X).tgt p :=
  fun p => congrArg (Equiv.prodComm _ _) p.meet

theorem doubleBraiding_naturality {X' Y' : GradedTwoVect k G} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((doubleBraiding (swapBraiding k G)).naturality (f ×ₘ g)).hom =
      (pasteNat ((swapBraiding k G).bNat f g) ((swapBraiding k G).bNat g f)).hom := by
  rfl

/-- The trivialisation of the double braiding by relabelling. -/
def plainTriv (X Y : GradedTwoVect k G) :
    (swapBraiding k G).bApp X Y ≫ (swapBraiding k G).bApp Y X ≅
      𝟙 ((tensorAssociator k G).tensorObj X Y) :=
  relabel (doubleEquiv X Y) (doubleEquiv_src X Y) (doubleEquiv_tgt X Y)

instance isPlain_plainTriv (X Y : GradedTwoVect k G) : IsPlain (plainTriv X Y).hom :=
  isPlain_monoIso _ _ _

theorem commutesWith_plainTriv {X' Y' : GradedTwoVect k G} (f : X ⟶ X') (g : Y ⟶ Y') :
    CommutesWith (doubleBraiding (swapBraiding k G)) (plainTriv X Y) (plainTriv X' Y')
      (f ×ₘ g) := by
  unfold CommutesWith
  rw [doubleBraiding_naturality]
  change _ ≫ (plainTriv X Y).hom ▷ (tensorAssociator k G).tensorHom f g ≫ _ =
    (tensorAssociator k G).tensorHom f g ◁ (plainTriv X' Y').hom ≫ _
  simp only [pasteNat, plainTriv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, bNat_eq, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq,
    rightUnitor_eq, whiskerLeft_monoHom, monoHom_whiskerRight, monoHom_comp]
  exact monoHom_congr (fun _ => rfl) (fun _ => by simp)

theorem trivialiseTensor_plainTriv (X Y Z : GradedTwoVect k G) :
    trivialiseTensor (plainTriv X) Y Z =
      trivialiseFactors (hexagonators k G) (plainTriv X) Y Z := by
  unfold trivialiseTensor trivialiseFactors
  refine @eq_of_isPlain _ _ _ _ _ _ _ ?_ _ _ ?_ ?_
  · exact Function.injective_id
  all_goals repeat' with_reducible
    refine @isPlain_bicategoricalComp _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_
  all_goals infer_instance

/-- Every object with the relabelling trivialisation. -/
def centreOf (X : GradedTwoVect k G) : SyllepticCentre (braided k G) where
  obj := X
  trivialisation := plainTriv X
  natural g := commutesWith_plainTriv _ g
  tensor := trivialiseTensor_plainTriv X

/-! ### Uniqueness for the one-element group -/

section Matrices

omit [CommGroup G]

variable {f g : X ⟶ Y}

/-- Equal monomial matrices have equal coefficients where one of them does not vanish. -/
theorem coeff_eq_of_monoHom_eq {e e' : f.basis ≃ g.basis} {c c' : f.basis → k} {hs ht hs' ht'}
    (h : monoHom e c hs ht = monoHom e' c' hs' ht') (b : f.basis) (hb : c b ≠ 0) :
    c b = c' b := by
  have h' : c b = (monoHom e' c' hs' ht').mat b (e b) := by
    rw [← h, monoHom_mat_apply]
  change c b = ite _ _ _ at h'
  split_ifs at h' with he
  · exact h'
  · exact absurd h' hb

theorem coeff_ne_zero {e : f.basis ≃ g.basis} {c : f.basis → k} {hs ht} (φ : f ≅ g)
    (h : φ.hom = monoHom e c hs ht) (b : f.basis) : c b ≠ 0 := by
  intro hc
  have h1 : (φ.hom ≫ φ.inv).mat b b = (1 : k) := by rw [φ.hom_inv_id, id_mat, if_pos rfl]
  rw [h, monoHom_comp_mat, hc, zero_mul] at h1
  exact zero_ne_one h1

end Matrices

section Coefficients

variable {X' Y' : GradedTwoVect k G}
  {η : (swapBraiding k G).bApp X Y ≫ (swapBraiding k G).bApp Y X ≅
      𝟙 ((tensorAssociator k G).tensorObj X Y)}
  {η' : (swapBraiding k G).bApp X' Y' ≫ (swapBraiding k G).bApp Y' X' ≅
      𝟙 ((tensorAssociator k G).tensorObj X' Y')}

/-- Commutation with the double braiding at `f ⊗ g` equates the coefficients at the two ends of
each basis vector. -/
theorem coeff_eq_of_commutesWith (f : X ⟶ X') (g : Y ⟶ Y')
    (h : CommutesWith (doubleBraiding (swapBraiding k G)) η η' (f ×ₘ g))
    (a : f.basis) (b : g.basis) :
    η.hom.mat ((doubleEquiv X Y).symm (f.src a, g.src b)) (f.src a, g.src b) =
      η'.hom.mat ((doubleEquiv X' Y').symm (f.tgt a, g.tgt b)) (f.tgt a, g.tgt b) := by
  have e := eq_monoHom_of_injective (doubleEquiv X Y) (doubleEquiv_src X Y) (doubleEquiv_tgt X Y)
    Function.injective_id η.hom
  have e' := eq_monoHom_of_injective (doubleEquiv X' Y') (doubleEquiv_src X' Y')
    (doubleEquiv_tgt X' Y') Function.injective_id η'.hom
  unfold CommutesWith at h
  rw [doubleBraiding_naturality] at h
  change _ ≫ η.hom ▷ (tensorAssociator k G).tensorHom f g ≫ _ =
    (tensorAssociator k G).tensorHom f g ◁ η'.hom ≫ _ at h
  rw [e, e'] at h
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    bNat_eq, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq,
    whiskerLeft_monoHom, monoHom_whiskerRight, monoHom_comp] at h
  have hb := coeff_eq_of_monoHom_eq h
    (Meet.mk (a, b) ((doubleEquiv X' Y').symm (f.tgt a, g.tgt b)) rfl)
  simp only [Units.val_one, inv_one, one_mul, mul_one] at hb
  exact hb (coeff_ne_zero η e _)

variable {τ : ∀ W, (swapBraiding k G).bApp X W ≫ (swapBraiding k G).bApp W X ≅
    𝟙 ((tensorAssociator k G).tensorObj X W)}

/-- Compatibility with the tensor product squares the coefficients. -/
theorem coeff_mul_self (c : X.ι → k)
    (hτ : ∀ W, (τ W).hom = monoHom (doubleEquiv X W) (fun p => c p.fst.1) (doubleEquiv_src X W)
      (doubleEquiv_tgt X W))
    (h : trivialiseTensor τ (unitObj k G) (unitObj k G) =
      trivialiseFactors (hexagonators k G) τ (unitObj k G) (unitObj k G)) (i : X.ι) :
    c i * c i = c i := by
  have hne : c i ≠ 0 := coeff_ne_zero (τ (unitObj k G)) (hτ _)
    ((doubleEquiv X (unitObj k G)).symm (i, ()))
  unfold trivialiseTensor trivialiseFactors at h
  have hh : (hexagonators k G).hexR = fun A B C =>
      relabel (hexREquiv A B C) (hexREquiv_src A B C) (hexREquiv_tgt A B C) := rfl
  have hh' : (hexagonators k G).hexS = fun A B C =>
      relabel (hexSEquiv A B C) (hexSEquiv_src A B C) (hexSEquiv_tgt A B C) := rfl
  simp only [hτ, hh, hh', bicategoricalComp, BicategoricalCoherence.iso, rightMap₂_eq,
    leftMap₂_eq, rightComp_eq, leftComp_eq, assocUnitIso_eq, tensorHomIso_inv,
    tensorator_eq, tensor₂_monoHom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        Iso.refl_hom,
    Iso.refl_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, monoIso_hom, monoIso_inv, associator_eq,
    leftUnitor_eq, id_eq_monoHom, tensorIdIso_eq, whiskerLeft_monoHom,
    monoHom_whiskerRight, monoHom_comp] at h
  have hb := coeff_eq_of_monoHom_eq h
    (Meet.mk ((i, ()), ()) (Meet.mk (Meet.mk (i, ((), ())) (((), ()), i) rfl)
      (i, ((), ())) rfl) rfl)
  simp only [Units.val_one, inv_one, one_mul, mul_one] at hb
  exact (hb hne).symm

end Coefficients

section Trivial

variable {k : Type u} [Field k]

/-- For the one-element group every trivialisation relabels. -/
theorem trivialisation_hom_eq (X : SyllepticCentre (braided k PUnit.{1}))
    (y : GradedTwoVect k PUnit.{1}) :
    (X.trivialisation y).hom = (plainTriv X.obj y).hom := by
  let τ : ∀ W, (swapBraiding k PUnit.{1}).bApp X.obj W ≫ (swapBraiding k PUnit.{1}).bApp W X.obj ≅
      𝟙 ((tensorAssociator k PUnit.{1}).tensorObj X.obj W) := X.trivialisation
  let c : X.obj.ι → k := fun i =>
    (τ (unitObj k PUnit.{1})).hom.mat ((doubleEquiv X.obj _).symm (i, ())) (i, ())
  have key : ∀ W, (τ W).hom = monoHom (doubleEquiv X.obj W) (fun p => c p.fst.1)
      (doubleEquiv_src X.obj W) (doubleEquiv_tgt X.obj W) := fun W => by
    refine (eq_monoHom_of_injective (doubleEquiv X.obj W) (doubleEquiv_src X.obj W)
      (doubleEquiv_tgt X.obj W) Function.injective_id (τ W).hom).trans
      (monoHom_congr (fun _ => rfl) fun p => ?_)
    obtain ⟨x, rfl⟩ := (doubleEquiv X.obj W).symm.surjective p
    let g : unitObj k PUnit.{1} ⟶ W := ⟨Unit, id, fun _ => x.2, fun _ => Subsingleton.elim _ _⟩
    exact (coeff_eq_of_commutesWith (η := τ (unitObj k PUnit.{1})) (η' := τ W) (𝟙 X.obj) g
      (X.natural g) x.1 ()).symm
  have hc : ∀ i, c i = 1 := fun i => by
    have hne : c i ≠ 0 := coeff_ne_zero (τ _) (key _)
      ((doubleEquiv X.obj (unitObj k PUnit.{1})).symm (i, ()))
    exact mul_left_cancel₀ hne
      ((coeff_mul_self c key (X.tensor _ _) i).trans (mul_one _).symm)
  exact (key y).trans (monoHom_congr (hs' := doubleEquiv_src X.obj y)
    (ht' := doubleEquiv_tgt X.obj y) (fun _ => rfl) fun p => (hc _).trans Units.val_one.symm)

/-- For the one-element group every 1-morphism between objects of the centre lies in it. -/
theorem isCompatible (a b : SyllepticCentre (braided k PUnit.{1})) (f : a.obj ⟶ b.obj) :
    SyllepticCentre.IsCompatible a b f := fun y => by
  have h := commutesWith_plainTriv f (𝟙 y)
  rwa [← Iso.ext (trivialisation_hom_eq a y), ← Iso.ext (trivialisation_hom_eq b y)] at h

end Trivial

/-- The homomorphism that forgets trivialisations. -/
def forgetCentre : SyllepticCentre (braided k G) ⥤ᵖ GradedTwoVect k G where
  obj X := X.obj
  map f := f.1
  map₂ η := η.hom
  mapId X := Iso.refl (𝟙 X.obj)
  mapComp f g := Iso.refl (f.1 ≫ g.1)
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left f _ _ η := ((Category.id_comp _).trans (Category.comp_id (f.1 ◁ η.hom))).symm
  map₂_whisker_right η h := ((Category.id_comp _).trans (Category.comp_id (η.hom ▷ h.1))).symm
  map₂_associator f g h := by
    change (α_ f.1 g.1 h.1).hom = 𝟙 ((f.1 ≫ g.1) ≫ h.1) ≫ 𝟙 (f.1 ≫ g.1) ▷ h.1 ≫
      (α_ f.1 g.1 h.1).hom ≫ f.1 ◁ 𝟙 (g.1 ≫ h.1) ≫ 𝟙 (f.1 ≫ g.1 ≫ h.1)
    simp
  map₂_left_unitor {a _} f := by
    change (λ_ f.1).hom = 𝟙 (𝟙 a.obj ≫ f.1) ≫ 𝟙 (𝟙 a.obj) ▷ f.1 ≫ (λ_ f.1).hom
    simp
  map₂_right_unitor {_ b} f := by
    change (ρ_ f.1).hom = 𝟙 (f.1 ≫ 𝟙 b.obj) ≫ f.1 ◁ 𝟙 (𝟙 b.obj) ≫ (ρ_ f.1).hom
    simp

/-- Forgetting trivialisations is linear. -/
theorem forgetCentre_isLinear : (forgetCentre (k := k) (G := G)).IsLinear k :=
  ⟨fun _ _ => { map_add := rfl }, fun _ _ => { map_smul := fun _ _ => rfl }⟩

/-- The centre of `2Vect` is `2Vect`: forgetting trivialisations is an equivalence. -/
theorem forgetCentre_isLinearBiequivalence :
    IsLinearBiequivalence k (forgetCentre (k := k) (G := PUnit.{1})) := by
  refine ⟨forgetCentre_isLinear, Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor _
    (fun X => ⟨centreOf X, 𝟙 X, 𝟙 X, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩) fun a b => ?_⟩
  exact {
    faithful := ⟨fun h => ObjectProperty.hom_ext _ h⟩
    full := ⟨fun η => ⟨ObjectProperty.homMk η, rfl⟩⟩
    essSurj := ⟨fun f => ⟨⟨f, isCompatible a b f⟩, ⟨Iso.refl f⟩⟩⟩ }

/-! ### More than one degree -/

section Degrees

variable {k : Type u} [Field k] {G : Type v} [CommGroup G]

/-- An equivalence of bicategories is an equivalence on each category of 1-morphisms. -/
theorem isEquivalence_mapFunctor {B C : Type*} [Bicategory B] [Bicategory C] {F : B ⥤ᵖ C}
    (hF : F.IsEquivalence) (a b : B) : (F.mapFunctor a b).IsEquivalence := by
  obtain ⟨G, ⟨σ, σ', ⟨η⟩, ⟨ε⟩⟩, ⟨τ, τ', ⟨η'⟩, ⟨ε'⟩⟩⟩ := hF
  exact (Pseudofunctor.isBiequivalence_of_quasiInverse F G τ'
    (fun x => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      ⟨ε'.inv.as.app x, ε'.hom.as.app x, congrArg (fun m => m.as.app x) ε'.inv_hom_id,
        congrArg (fun m => m.as.app x) ε'.hom_inv_id⟩
      ⟨η'.inv.as.app x, η'.hom.as.app x, congrArg (fun m => m.as.app x) η'.inv_hom_id,
        congrArg (fun m => m.as.app x) η'.hom_inv_id⟩, rfl⟩)
    σ' fun x => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      ⟨ε.inv.as.app x, ε.hom.as.app x, congrArg (fun m => m.as.app x) ε.inv_hom_id,
        congrArg (fun m => m.as.app x) ε.hom_inv_id⟩
      ⟨η.inv.as.app x, η.hom.as.app x, congrArg (fun m => m.as.app x) η.inv_hom_id,
        congrArg (fun m => m.as.app x) η.hom_inv_id⟩, rfl⟩).2 a b

/-- An equivalence carries two objects with non-zero identities and only zero 1-morphisms from the
first to the second to two such objects. -/
theorem forall_isZero_of_isEquivalence {B C : Type*} [Bicategory B] [Bicategory C]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : C, Preadditive (a ⟶ b)] {F : B ⥤ᵖ C}
    (hF : F.IsEquivalence) {a b : B} (ha : ¬Limits.IsZero (𝟙 a)) (hb : ¬Limits.IsZero (𝟙 b))
    (h : ∀ f : a ⟶ b, Limits.IsZero f) :
    ¬Limits.IsZero (𝟙 (F.obj a)) ∧ ¬Limits.IsZero (𝟙 (F.obj b)) ∧
      ∀ f : F.obj a ⟶ F.obj b, Limits.IsZero f := by
  have hid : ∀ {x : B}, ¬Limits.IsZero (𝟙 x) → ¬Limits.IsZero (𝟙 (F.obj x)) := fun {x} hx hz => by
    have := isEquivalence_mapFunctor hF x x
    have hz' : Limits.IsZero ((F.mapFunctor x x).obj (𝟙 x)) := hz.of_iso (F.mapId x)
    rw [Limits.IsZero.iff_id_eq_zero, ← (F.mapFunctor x x).map_id,
      ← (F.mapFunctor x x).map_zero] at hz'
    exact hx ((Limits.IsZero.iff_id_eq_zero _).2 ((F.mapFunctor x x).map_injective hz'))
  refine ⟨hid ha, hid hb, fun f => ?_⟩
  have := isEquivalence_mapFunctor hF a b
  exact ((F.mapFunctor a b).map_isZero (h _)).of_iso ((F.mapFunctor a b).objObjPreimageIso f).symm

/-- With one degree, between two objects with non-zero identities some functor is non-zero. -/
theorem exists_not_isZero {H : Type*} [Subsingleton H] {X Y : GradedTwoVect k H}
    (hX : ¬Limits.IsZero (𝟙 X)) (hY : ¬Limits.IsZero (𝟙 Y)) :
    ∃ f : X ⟶ Y, ¬Limits.IsZero f := by
  have hne : ∀ {Z : GradedTwoVect k H}, ¬Limits.IsZero (𝟙 Z) → Nonempty Z.ι := fun {Z} hZ => by
    by_contra h
    exact hZ ((Limits.IsZero.iff_id_eq_zero _).2 (hom₂_ext fun b => (h ⟨b⟩).elim))
  obtain ⟨x⟩ := hne hX
  obtain ⟨y⟩ := hne hY
  refine ⟨⟨Unit, fun _ => x, fun _ => y, fun _ => Subsingleton.elim _ _⟩, fun h => ?_⟩
  have h1 := congrArg (fun m => Hom₂.mat m () ()) ((Limits.IsZero.iff_id_eq_zero _).1 h)
  rw [id_mat, if_pos rfl, zero_mat] at h1
  exact one_ne_zero h1

/-- A bicategory with two objects with non-zero identities and only zero 1-morphisms between
them is not equivalent to `2Vect`. -/
theorem not_areLinearlyBiequivalent_of_forall_isZero {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] {H : Type*} [Subsingleton H]
    {a b : B} (ha : ¬Limits.IsZero (𝟙 a)) (hb : ¬Limits.IsZero (𝟙 b))
    (h : ∀ f : a ⟶ b, Limits.IsZero f) :
    ¬ AreLinearlyBiequivalent k B (GradedTwoVect k H) := by
  rintro ⟨F, hF⟩
  obtain ⟨h₁, h₂, h₃⟩ := forall_isZero_of_isEquivalence hF.isEquivalence ha hb h
  obtain ⟨f, hf⟩ := exists_not_isZero h₁ h₂
  exact hf (h₃ f)

omit [CommGroup G] in
theorem not_isZero_id_line (g : G) :
    ¬Limits.IsZero (𝟙 (⟨Unit, fun _ => g⟩ : GradedTwoVect k G)) := fun h => by
  have h1 := congrArg (fun m => Hom₂.mat m () ()) ((Limits.IsZero.iff_id_eq_zero _).1 h)
  rw [id_mat, if_pos rfl, zero_mat] at h1
  exact one_ne_zero h1

omit [CommGroup G] in
theorem isZero_of_deg_ne {g h : G} (hgh : g ≠ h)
    (f : (⟨Unit, fun _ => g⟩ : GradedTwoVect k G) ⟶ ⟨Unit, fun _ => h⟩) : Limits.IsZero f :=
  (Limits.IsZero.iff_id_eq_zero _).2 (hom₂_ext fun b _ => absurd (deg_eq f b).symm hgh)

/-- With two different degrees the centre is larger than `2Vect`. -/
theorem not_areLinearlyBiequivalent_centre {g h : G} (hgh : g ≠ h) {H : Type*} [Subsingleton H] :
    ¬ AreLinearlyBiequivalent k (SyllepticCentre (braided k G)) (GradedTwoVect k H) := by
  refine not_areLinearlyBiequivalent_of_forall_isZero (a := centreOf ⟨Unit, fun _ => g⟩)
    (b := centreOf ⟨Unit, fun _ => h⟩)
    (fun hz => not_isZero_id_line (k := k) g ?_) (fun hz => not_isZero_id_line (k := k) h
        ?_) fun f => ?_
  · exact (Limits.IsZero.iff_id_eq_zero _).2
      (congrArg (fun m => m.hom) ((Limits.IsZero.iff_id_eq_zero _).1 hz))
  · exact (Limits.IsZero.iff_id_eq_zero _).2
      (congrArg (fun m => m.hom) ((Limits.IsZero.iff_id_eq_zero _).1 hz))
  · exact (Limits.IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _
      ((Limits.IsZero.iff_id_eq_zero _).1 (isZero_of_deg_ne hgh f.1)))

end Degrees

end HigherFusion.GradedTwoVect

end
