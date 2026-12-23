/-
Zigzags of pairings of tensor categories in a monoidal category that reads bimodule categories.
-/
import Canon.Lemmas.FusionFieldTheory.Converse.UniversalObject
import Canon.Lemmas.FusionFieldTheory.Dualizable.FreeZigzag
import Canon.Lemmas.FusionFieldTheory.Dualizable.RegularInvertible
import Canon.Lemmas.TensorCat.Dual.ExternalProduct
import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Lemmas.TensorCat.Dual.VectRelativeDeligne
import Canon.Lemmas.TensorCat.Equivalence.Basic
import Canon.Lemmas.TensorCat.ExternalProductTransport
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Zigzags read in a monoidal category

A monoidal reading sends finite tensor categories to objects of a monoidal category and bimodule
categories to morphisms, fully and faithfully up to equivalence, with Deligne products going to
tensor products. Nothing is asked of associators. By naturality of the associator and the unit
constraints, the two zigzags of a pairing and a copairing that are simply transitive in each
factor take the regular module categories to free ones, so they are invertible, and the objects
are dual after correcting the pairing by an isomorphism.

## Main definitions and results

* `FusionFieldTheory.Dualizable.MonoidalReading`
* `FusionFieldTheory.Dualizable.MonoidalReading.exists_exactPairing_correction`,
  `FusionFieldTheory.Dualizable.MonoidalReading.exists_exactPairing`
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

namespace FusionFieldTheory.Dualizable

section General

variable {W : Type u} [Category.{v} W] [MonoidalCategory W] {X Y : W}

/-- The zigzag of a copairing and a pairing at the first object. -/
abbrev zigzagFst (η : 𝟙_ W ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ W) : X ⟶ X :=
  (λ_ X).inv ≫ η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε ≫ (ρ_ X).hom

/-- The zigzag of a copairing and a pairing at the second object. -/
abbrev zigzagSnd (η : 𝟙_ W ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ W) : Y ⟶ Y :=
  (ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X Y).inv ≫ ε ▷ Y ≫ (λ_ Y).hom

variable (η : 𝟙_ W ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ W)

/-- The first zigzag at a point of the first object. -/
theorem comp_zigzagFst (a : 𝟙_ W ⟶ X) :
    a ≫ zigzagFst η ε = η ≫ X ◁ ((ρ_ Y).inv ≫ Y ◁ a ≫ ε) ≫ (ρ_ X).hom := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right_assoc]
  simp [unitors_inv_equal]

/-- The first zigzag at a copoint of the first object. -/
theorem zigzagFst_comp (b : X ⟶ 𝟙_ W) :
    zigzagFst η ε ≫ b = (λ_ X).inv ≫ (η ≫ b ▷ Y ≫ (λ_ Y).hom) ▷ X ≫ ε := by
  simp only [zigzagFst, Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, ← associator_naturality_left_assoc]
  simp [unitors_inv_equal]

/-- The second zigzag at a point of the second object. -/
theorem comp_zigzagSnd (a : 𝟙_ W ⟶ Y) :
    a ≫ zigzagSnd η ε = η ≫ ((λ_ X).inv ≫ a ▷ X ≫ ε) ▷ Y ≫ (λ_ Y).hom := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc]
  simp [unitors_equal]

/-- The second zigzag at a copoint of the second object. -/
theorem zigzagSnd_comp (b : Y ⟶ 𝟙_ W) :
    zigzagSnd η ε ≫ b = (ρ_ Y).inv ≫ Y ◁ (η ≫ X ◁ b ≫ (ρ_ X).hom) ≫ ε := by
  simp only [zigzagSnd, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc]
  simp [unitors_equal]

/-- A copairing whose two zigzags with a pairing are invertible has an exact pairing, whose
evaluation differs from the pairing by an isomorphism. -/
theorem exists_exactPairing_of_isIso [IsIso (zigzagFst η ε)] [IsIso (zigzagSnd η ε)] :
    ∃ e : ExactPairing X Y,
      e.coevaluation' = η ∧ e.evaluation' = Y ◁ inv (zigzagFst η ε) ≫ ε := by
  let z := zigzagFst η ε
  let z' := zigzagSnd η ε
  have h₁ : zigzagFst η (Y ◁ inv z ≫ ε) = 𝟙 X := by
    calc _ = inv z ≫ z := by
          simp only [zigzagFst, z, whiskerLeft_comp, Category.assoc]
          rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
            ← leftUnitor_inv_naturality_assoc]
      _ = 𝟙 X := IsIso.inv_hom_id z
  have h₂ : zigzagSnd η (inv z' ▷ X ≫ ε) = 𝟙 Y := by
    calc _ = inv z' ≫ z' := by
          simp only [zigzagSnd, z', comp_whiskerRight, Category.assoc]
          rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
            ← rightUnitor_inv_naturality_assoc]
      _ = 𝟙 Y := IsIso.inv_hom_id z'
  have key : ∀ e₁ e₂ : Y ⊗ X ⟶ 𝟙_ W,
      zigzagSnd η e₂ ▷ X ≫ e₁ = Y ◁ zigzagFst η e₁ ≫ e₂ := fun e₁ e₂ => by
    simp only [zigzagFst, zigzagSnd, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    calc _ = 𝟙 _ ⊗≫ Y ◁ η ▷ X ⊗≫ (e₂ ▷ (Y ⊗ X) ≫ 𝟙_ W ◁ e₁) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ η ▷ X ⊗≫ ((Y ⊗ X) ◁ e₁ ≫ e₂ ▷ 𝟙_ W) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by monoidal
  have heq : Y ◁ inv z ≫ ε = inv z' ▷ X ≫ ε := by
    have h := key (Y ◁ inv z ≫ ε) (inv z' ▷ X ≫ ε)
    rwa [h₁, h₂, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp] at h
  refine ⟨{ coevaluation' := η, evaluation' := Y ◁ inv z ≫ ε
            coevaluation_evaluation' := ?_, evaluation_coevaluation' := ?_ }, rfl, rfl⟩
  · rw [heq]
    have := congrArg (fun f => (ρ_ Y).hom ≫ f ≫ (λ_ Y).inv) h₂
    simpa [zigzagSnd] using this
  · have := congrArg (fun f => (λ_ X).hom ≫ f ≫ (ρ_ X).inv) h₁
    simpa [zigzagFst] using this

/-- An isomorphism with the unit adapted to a product. -/
theorem exists_unit_prod (ι : 𝟙_ W ≅ X) (χ : X ⊗ X ≅ X) :
    ∃ ι' : 𝟙_ W ≅ X, χ.hom = X ◁ ι'.inv ≫ (ρ_ X).hom := by
  refine ⟨ι ≪≫ χ.symm ≪≫ whiskerRightIso ι.symm X ≪≫ λ_ X, ?_⟩
  rw [← cancel_epi (ι.hom ▷ X), ← whisker_exchange_assoc, rightUnitor_naturality,
    ← unitors_equal, leftUnitor_naturality_assoc]
  simp

end General

variable (k : Type w) [Field k] (W : Type u) [Category.{v} W] [MonoidalCategory W]

/-- A reading of finite tensor categories and bimodule categories in a monoidal category. -/
structure MonoidalReading where
  /-- The object of a tensor category. -/
  pt : FinTensorCat.{w, w, w + 1} k → W
  /-- The morphism of a bimodule category. -/
  one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D → (pt C ⟶ pt D)
  /-- Morphisms agree exactly for equivalent bimodule categories. -/
  one_eq_iff : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D},
    one M = one N ↔ Nonempty (Bicategory.Equivalence M N)
  /-- Every morphism comes from a bimodule category. -/
  exists_one : ∀ {C D : FinTensorCat.{w, w, w + 1} k} (φ : pt C ⟶ pt D), ∃ M, one M = φ
  /-- Regular bimodule categories give identities. -/
  one_regular : ∀ C, one (FinBimodCat.regular C) = 𝟙 (pt C)
  /-- Composites give composites. -/
  one_comp : ∀ {C D E : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D}
    {N : FinBimodCat k D E} {Q : FinBimodCat k C E}, FinBimodCat.Composite M N Q →
      one Q = one M ≫ one N
  /-- Vector spaces give the unit. -/
  unit : 𝟙_ W ≅ pt (FinTensorCat.vect k)
  /-- Deligne products give tensor products. -/
  prod : ∀ {C D E : FinTensorCat.{w, w, w + 1} k}, FinTensorCat.Product C D E →
    (pt C ⊗ pt D ≅ pt E)
  /-- The identification of products is natural in bimodule categories. -/
  prod_natural : ∀ {C D E C' D' E' : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k C C'} {N : FinBimodCat k D D'} {TA : FinTensorCat.Product C D E}
    {TB : FinTensorCat.Product C' D' E'} {Q : FinBimodCat k E E'},
    FinBimodCat.ExternalProduct M N TA TB Q →
      (one M ⊗ₘ one N) ≫ (prod TB).hom = (prod TA).hom ≫ one Q
  /-- The identification of the unit is adapted to that of one product. -/
  unit_prod : ∃ T : FinTensorCat.Product (FinTensorCat.vect k) (FinTensorCat.vect k)
      (FinTensorCat.vect k),
    (prod T).hom = pt (FinTensorCat.vect k) ◁ unit.inv ≫ (ρ_ _).hom

namespace MonoidalReading

open TensorCat.FinTensorCat (vect)

variable {k W} (R : MonoidalReading k W)

variable {C D CD : FinTensorCat.{w, w, w + 1} k}

/-- A product with an identity on the left is a whiskering. -/
theorem whiskerLeft_one {D' E' : FinTensorCat.{w, w, w + 1} k} {N : FinBimodCat k D D'}
    {TA : FinTensorCat.Product C D CD} {TB : FinTensorCat.Product C D' E'}
    {Q : FinBimodCat k CD E'}
    (e : FinBimodCat.ExternalProduct (FinBimodCat.regular C) N TA TB Q) :
    R.pt C ◁ R.one N ≫ (R.prod TB).hom = (R.prod TA).hom ≫ R.one Q := by
  rw [← id_tensorHom, ← R.one_regular]
  exact R.prod_natural e

/-- A product with an identity on the right is a whiskering. -/
theorem whiskerRight_one {C' E' : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C C'}
    {TA : FinTensorCat.Product C D CD} {TB : FinTensorCat.Product C' D E'}
    {Q : FinBimodCat k CD E'}
    (e : FinBimodCat.ExternalProduct M (FinBimodCat.regular D) TA TB Q) :
    R.one M ▷ R.pt D ≫ (R.prod TB).hom = (R.prod TA).hom ≫ R.one Q := by
  rw [← tensorHom_id, ← R.one_regular]
  exact R.prod_natural e

/-- Whiskering with the unit on the right is composition. -/
theorem whiskerRight_unit {X : W} (g : R.pt (vect k) ⟶ X) :
    g ▷ R.pt (vect k) = R.pt (vect k) ◁ R.unit.inv ≫ (ρ_ _).hom ≫ g ≫
      (ρ_ X).inv ≫ X ◁ R.unit.hom := by
  rw [← rightUnitor_naturality_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc,
    ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]

/-- Whiskering with the unit on the left is composition. -/
theorem whiskerLeft_unit {X : W} (g : R.pt (vect k) ⟶ X) :
    R.pt (vect k) ◁ g = R.unit.inv ▷ R.pt (vect k) ≫ (λ_ _).hom ≫ g ≫
      (λ_ X).inv ≫ R.unit.hom ▷ X := by
  rw [← leftUnitor_naturality_assoc, Iso.hom_inv_id_assoc, ← whisker_exchange_assoc,
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]

/-- The product of vector spaces with itself chosen by the reading. -/
noncomputable def unitProduct : FinTensorCat.Product (vect k) (vect k) (vect k) :=
  R.unit_prod.choose

/-- The chosen product of vector spaces is the right unit constraint. -/
theorem prod_unitProduct :
    (R.prod R.unitProduct).hom = R.pt (vect k) ◁ R.unit.inv ≫ (ρ_ _).hom :=
  R.unit_prod.choose_spec

/-- The chosen product of vector spaces is the left unit constraint. -/
theorem prod_unitProduct' :
    (R.prod R.unitProduct).hom = R.unit.inv ▷ R.pt (vect k) ≫ (λ_ _).hom := by
  rw [R.prod_unitProduct, ← cancel_mono R.unit.inv, Category.assoc, Category.assoc,
    ← rightUnitor_naturality, ← leftUnitor_naturality, whisker_exchange_assoc, unitors_equal]

/-- A morphism to vector spaces times the unit is that morphism. -/
theorem whiskerRight_unitProduct (g : R.pt C ⟶ R.pt (vect k)) :
    g ▷ R.pt (vect k) ≫ (R.prod R.unitProduct).hom =
      R.pt C ◁ R.unit.inv ≫ (ρ_ _).hom ≫ g := by
  rw [R.prod_unitProduct, ← whisker_exchange_assoc, rightUnitor_naturality]

/-- The unit times a morphism to vector spaces is that morphism. -/
theorem whiskerLeft_unitProduct (g : R.pt C ⟶ R.pt (vect k)) :
    R.pt (vect k) ◁ g ≫ (R.prod R.unitProduct).hom =
      R.unit.inv ▷ R.pt C ≫ (λ_ _).hom ≫ g := by
  rw [R.prod_unitProduct', whisker_exchange_assoc, leftUnitor_naturality]

variable {X Y E E' : FinTensorCat.{w, w, w + 1} k}
  (T : FinTensorCat.Product Y X E) (T' : FinTensorCat.Product X Y E')
  (K : FinBimodCat k E (vect k)) (K' : FinBimodCat k (vect k) E')

/-- The copairing of a bimodule category from vector spaces to a product. -/
noncomputable abbrev copairing : 𝟙_ W ⟶ R.pt X ⊗ R.pt Y :=
  R.unit.hom ≫ R.one K' ≫ (R.prod T').inv

/-- The pairing of a bimodule category from a product to vector spaces. -/
noncomputable abbrev pairing : R.pt Y ⊗ R.pt X ⟶ 𝟙_ W :=
  (R.prod T).hom ≫ R.one K ≫ R.unit.inv

variable {T K}

include R in
/-- A free module category put in the second slot of a pairing gives a free module category. -/
theorem exists_free_pairing_fst (n : K.carrier)
    (hn : ((Functor.curry.obj T.functor).flip.obj (𝟙_ X.carrier) ⋙
      MonoidalLeftAction.actionRight E.carrier n).IsEquivalence)
    (U : FinBimodCat k (vect k) X) (u : U.carrier)
    [(MonoidalRightAction.actionLeft X.carrier u).IsEquivalence]
    (Ψ : FinBimodCat k Y (vect k))
    (hΨ : R.one Ψ =
      (ρ_ _).inv ≫ R.pt Y ◁ (R.unit.hom ≫ R.one U) ≫ R.pairing T K ≫ R.unit.hom) :
    ∃ g : Ψ.carrier, (MonoidalLeftAction.actionRight Y.carrier g).IsEquivalence := by
  obtain ⟨TA, -⟩ := Y.exists_product_isRightUnit
  obtain ⟨Q, ⟨Z⟩⟩ := FinBimodCat.exists_externalProduct (FinBimodCat.regular Y) U TA T
  obtain ⟨L, ⟨c⟩⟩ := FinBimodCat.exists_composite Q K
  obtain ⟨Q', ⟨Z'⟩⟩ :=
    FinBimodCat.exists_externalProduct Ψ (FinBimodCat.regular (vect k)) TA R.unitProduct
  obtain ⟨l, hl⟩ := exists_actionRight_pairing_fst u Z n hn c
  have h : R.one L = R.one Q' := by
    rw [← cancel_epi (R.prod TA).hom, R.one_comp c, ← reassoc_of% (R.whiskerLeft_one Z),
      ← R.whiskerRight_one Z', R.whiskerRight_unitProduct, hΨ]
    simp
  obtain ⟨r, hr⟩ := exists_actionRight_of_equivalence (R.one_eq_iff.1 h).some l
  exact exists_actionRight_of_external_unit_snd Z' r

include R in
/-- A free module category put in the first slot of a pairing gives a free module category. -/
theorem exists_free_pairing_snd (n : K.carrier)
    (hn : ((Functor.curry.obj T.functor).obj (𝟙_ Y.carrier) ⋙
      MonoidalLeftAction.actionRight E.carrier n).IsEquivalence)
    (U : FinBimodCat k (vect k) Y) (u : U.carrier)
    [(MonoidalRightAction.actionLeft Y.carrier u).IsEquivalence]
    (Ψ : FinBimodCat k X (vect k))
    (hΨ : R.one Ψ =
      (λ_ _).inv ≫ (R.unit.hom ≫ R.one U) ▷ R.pt X ≫ R.pairing T K ≫ R.unit.hom) :
    ∃ g : Ψ.carrier, (MonoidalLeftAction.actionRight X.carrier g).IsEquivalence := by
  obtain ⟨TA, -⟩ := X.exists_product_isLeftUnit
  obtain ⟨Q, ⟨Z⟩⟩ := FinBimodCat.exists_externalProduct U (FinBimodCat.regular X) TA T
  obtain ⟨L, ⟨c⟩⟩ := FinBimodCat.exists_composite Q K
  obtain ⟨Q', ⟨Z'⟩⟩ :=
    FinBimodCat.exists_externalProduct (FinBimodCat.regular (vect k)) Ψ TA R.unitProduct
  obtain ⟨l, hl⟩ := exists_actionRight_pairing_snd u Z n hn c
  have h : R.one L = R.one Q' := by
    rw [← cancel_epi (R.prod TA).hom, R.one_comp c, ← reassoc_of% (R.whiskerRight_one Z),
      ← R.whiskerLeft_one Z', R.whiskerLeft_unitProduct, hΨ]
    simp
  obtain ⟨r, hr⟩ := exists_actionRight_of_equivalence (R.one_eq_iff.1 h).some l
  exact exists_actionRight_of_external_unit_fst Z' r

variable {T' K'}

include R in
/-- A copairing with a free module category in its second slot gives a free module category. -/
theorem exists_free_copairing_fst (m : K'.carrier)
    (hm : ((Functor.curry.obj T'.functor).flip.obj (𝟙_ Y.carrier) ⋙
      MonoidalRightAction.actionLeft E'.carrier m).IsEquivalence)
    (G : FinBimodCat k Y (vect k)) (g : G.carrier)
    [(MonoidalLeftAction.actionRight Y.carrier g).IsEquivalence]
    (Ψ : FinBimodCat k (vect k) X)
    (hΨ : R.one Ψ = R.unit.inv ≫ R.copairing T' K' ≫
      R.pt X ◁ (R.one G ≫ R.unit.inv) ≫ (ρ_ _).hom) :
    ∃ u : Ψ.carrier, (MonoidalRightAction.actionLeft X.carrier u).IsEquivalence := by
  obtain ⟨TB, -⟩ := X.exists_product_isRightUnit
  obtain ⟨Q, ⟨Z⟩⟩ := FinBimodCat.exists_externalProduct (FinBimodCat.regular X) G T' TB
  obtain ⟨L, ⟨c⟩⟩ := FinBimodCat.exists_composite K' Q
  obtain ⟨Q', ⟨Z'⟩⟩ :=
    FinBimodCat.exists_externalProduct Ψ (FinBimodCat.regular (vect k)) R.unitProduct TB
  obtain ⟨l, hl⟩ := exists_actionLeft_copairing_fst g Z m hm c
  have h : R.one L = R.one Q' := by
    rw [← cancel_epi (R.prod R.unitProduct).hom, ← R.whiskerRight_one Z', R.one_comp c,
      (Iso.eq_inv_comp _).2 (R.whiskerLeft_one Z).symm, R.whiskerRight_unit, R.prod_unitProduct,
      hΨ]
    simp
  obtain ⟨r, hr⟩ := exists_actionLeft_of_equivalence (R.one_eq_iff.1 h).some l
  exact exists_actionLeft_of_external_unit_snd Z' r

include R in
/-- A copairing with a free module category in its first slot gives a free module category. -/
theorem exists_free_copairing_snd (m : K'.carrier)
    (hm : ((Functor.curry.obj T'.functor).obj (𝟙_ X.carrier) ⋙
      MonoidalRightAction.actionLeft E'.carrier m).IsEquivalence)
    (G : FinBimodCat k X (vect k)) (g : G.carrier)
    [(MonoidalLeftAction.actionRight X.carrier g).IsEquivalence]
    (Ψ : FinBimodCat k (vect k) Y)
    (hΨ : R.one Ψ = R.unit.inv ≫ R.copairing T' K' ≫
      (R.one G ≫ R.unit.inv) ▷ R.pt Y ≫ (λ_ _).hom) :
    ∃ u : Ψ.carrier, (MonoidalRightAction.actionLeft Y.carrier u).IsEquivalence := by
  obtain ⟨TB, -⟩ := Y.exists_product_isLeftUnit
  obtain ⟨Q, ⟨Z⟩⟩ := FinBimodCat.exists_externalProduct G (FinBimodCat.regular Y) T' TB
  obtain ⟨L, ⟨c⟩⟩ := FinBimodCat.exists_composite K' Q
  obtain ⟨Q', ⟨Z'⟩⟩ :=
    FinBimodCat.exists_externalProduct (FinBimodCat.regular (vect k)) Ψ R.unitProduct TB
  obtain ⟨l, hl⟩ := exists_actionLeft_copairing_snd g Z m hm c
  have h : R.one L = R.one Q' := by
    rw [← cancel_epi (R.prod R.unitProduct).hom, ← R.whiskerLeft_one Z', R.one_comp c,
      (Iso.eq_inv_comp _).2 (R.whiskerRight_one Z).symm, R.whiskerLeft_unit, R.prod_unitProduct',
      hΨ]
    simp
  obtain ⟨r, hr⟩ := exists_actionLeft_of_equivalence (R.one_eq_iff.1 h).some l
  exact exists_actionLeft_of_external_unit_fst Z' r

include R in
/-- A morphism free on both sides is invertible. -/
theorem isIso_of_free [PerfectField k] (φ : R.pt C ⟶ R.pt C)
    (hr : ∀ Q : FinBimodCat k (vect k) C, R.one Q = R.one (vectRegular C) ≫ φ →
      ∃ q : Q.carrier, (MonoidalRightAction.actionLeft C.carrier q).IsEquivalence)
    (hl : ∀ Q : FinBimodCat k C (vect k), R.one Q = φ ≫ R.one (regularVect C) →
      ∃ q : Q.carrier, (MonoidalLeftAction.actionRight C.carrier q).IsEquivalence) :
    IsIso φ := by
  obtain ⟨Z, rfl⟩ := R.exists_one φ
  obtain ⟨Q, ⟨c⟩⟩ := FinBimodCat.exists_composite (vectRegular C) Z
  obtain ⟨q, hq⟩ := hr Q (R.one_comp c)
  obtain ⟨z, hz⟩ := exists_free_right_of_composite c q
  obtain ⟨Q', ⟨c'⟩⟩ := FinBimodCat.exists_composite Z (regularVect C)
  obtain ⟨q', hq'⟩ := hl Q' (R.one_comp c')
  obtain ⟨z', hz'⟩ := exists_free_left_of_composite c' q'
  have := isEquivalence_actionLeft_of_free z z'
  obtain ⟨N, P, P', ⟨d⟩, ⟨d'⟩, hP, hP'⟩ := exists_inverse_of_free z'
  exact ⟨R.one N, by rw [← R.one_comp d, R.one_eq_iff.2 hP, R.one_regular],
    by rw [← R.one_comp d', R.one_eq_iff.2 hP', R.one_regular]⟩

include R in
/-- **Simply transitive pairings give duals.** The pairing is corrected by an automorphism of
its second factor. -/
theorem exists_exactPairing_correction [PerfectField k]
    (T : FinTensorCat.Product Y X E) (T' : FinTensorCat.Product X Y E')
    (K : FinBimodCat k E (vect k)) (K' : FinBimodCat k (vect k) E') (n : K.carrier)
    (hn₁ : ((Functor.curry.obj T.functor).flip.obj (𝟙_ X.carrier) ⋙
      MonoidalLeftAction.actionRight E.carrier n).IsEquivalence)
    (hn₂ : ((Functor.curry.obj T.functor).obj (𝟙_ Y.carrier) ⋙
      MonoidalLeftAction.actionRight E.carrier n).IsEquivalence)
    (m : K'.carrier)
    (hm₁ : ((Functor.curry.obj T'.functor).flip.obj (𝟙_ Y.carrier) ⋙
      MonoidalRightAction.actionLeft E'.carrier m).IsEquivalence)
    (hm₂ : ((Functor.curry.obj T'.functor).obj (𝟙_ X.carrier) ⋙
      MonoidalRightAction.actionLeft E'.carrier m).IsEquivalence) :
    ∃ (e : ExactPairing (R.pt X) (R.pt Y)) (z : R.pt X ≅ R.pt X),
      e.coevaluation' = R.unit.hom ≫ R.one K' ≫ (R.prod T').inv ∧
        e.evaluation' = R.pt Y ◁ z.hom ≫ (R.prod T).hom ≫ R.one K ≫ R.unit.inv := by
  have free : ∀ (C : FinTensorCat.{w, w, w + 1} k),
      (∃ u : (vectRegular C).carrier,
        (MonoidalRightAction.actionLeft C.carrier u).IsEquivalence) ∧
      ∃ g : (regularVect C).carrier,
        (MonoidalLeftAction.actionRight C.carrier g).IsEquivalence := fun C =>
    ⟨⟨(𝟙_ C.carrier : C.carrier), @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (leftUnitorNatIso C.carrier).symm (Functor.isEquivalence_refl (C := C.carrier))⟩,
      ⟨_, FusionFieldTheory.isEquivalence_actionRight_regularVect C⟩⟩
  let η := R.copairing T' K'
  let ε := R.pairing T K
  have : IsIso (zigzagFst η ε) := R.isIso_of_free _ (fun Q hQ => by
    obtain ⟨u, hu⟩ := (free X).1
    obtain ⟨Ψ, hΨ⟩ := R.exists_one
      ((ρ_ _).inv ≫ R.pt Y ◁ (R.unit.hom ≫ R.one (vectRegular X)) ≫ ε ≫ R.unit.hom)
    obtain ⟨g, hg⟩ := R.exists_free_pairing_fst n hn₁ _ u Ψ hΨ
    refine R.exists_free_copairing_fst m hm₁ Ψ g Q ?_
    rw [hQ, hΨ, ← cancel_epi R.unit.hom, ← Category.assoc, comp_zigzagFst]
    simp [η, ε]) fun Q hQ => by
    obtain ⟨g, hg⟩ := (free X).2
    obtain ⟨Ψ, hΨ⟩ := R.exists_one
      (R.unit.inv ≫ η ≫ (R.one (regularVect X) ≫ R.unit.inv) ▷ R.pt Y ≫ (λ_ _).hom)
    obtain ⟨u, hu⟩ := R.exists_free_copairing_snd m hm₂ _ g Ψ hΨ
    refine R.exists_free_pairing_snd n hn₂ Ψ u Q ?_
    rw [hQ, hΨ, ← cancel_mono R.unit.inv, Category.assoc, zigzagFst_comp]
    simp [η, ε]
  have : IsIso (zigzagSnd η ε) := R.isIso_of_free _ (fun Q hQ => by
    obtain ⟨u, hu⟩ := (free Y).1
    obtain ⟨Ψ, hΨ⟩ := R.exists_one
      ((λ_ _).inv ≫ (R.unit.hom ≫ R.one (vectRegular Y)) ▷ R.pt X ≫ ε ≫ R.unit.hom)
    obtain ⟨g, hg⟩ := R.exists_free_pairing_snd n hn₂ _ u Ψ hΨ
    refine R.exists_free_copairing_snd m hm₂ Ψ g Q ?_
    rw [hQ, hΨ, ← cancel_epi R.unit.hom, ← Category.assoc, comp_zigzagSnd]
    simp [η, ε]) fun Q hQ => by
    obtain ⟨g, hg⟩ := (free Y).2
    obtain ⟨Ψ, hΨ⟩ := R.exists_one
      (R.unit.inv ≫ η ≫ R.pt X ◁ (R.one (regularVect Y) ≫ R.unit.inv) ≫ (ρ_ _).hom)
    obtain ⟨u, hu⟩ := R.exists_free_copairing_fst m hm₁ _ g Ψ hΨ
    refine R.exists_free_pairing_fst n hn₁ Ψ u Q ?_
    rw [hQ, hΨ, ← cancel_mono R.unit.inv, Category.assoc, zigzagSnd_comp]
    simp [η, ε]
  obtain ⟨e, h₁, h₂⟩ := exists_exactPairing_of_isIso η ε
  exact ⟨e, (asIso (zigzagFst η ε)).symm, h₁, h₂.trans (by simp [ε])⟩

include R in
/-- **Simply transitive pairings give duals**, the evaluation read along some identification
of the product. -/
theorem exists_exactPairing [PerfectField k]
    (T : FinTensorCat.Product Y X E) (T' : FinTensorCat.Product X Y E')
    (K : FinBimodCat k E (vect k)) (K' : FinBimodCat k (vect k) E') (n : K.carrier)
    (hn₁ : ((Functor.curry.obj T.functor).flip.obj (𝟙_ X.carrier) ⋙
      MonoidalLeftAction.actionRight E.carrier n).IsEquivalence)
    (hn₂ : ((Functor.curry.obj T.functor).obj (𝟙_ Y.carrier) ⋙
      MonoidalLeftAction.actionRight E.carrier n).IsEquivalence)
    (m : K'.carrier)
    (hm₁ : ((Functor.curry.obj T'.functor).flip.obj (𝟙_ Y.carrier) ⋙
      MonoidalRightAction.actionLeft E'.carrier m).IsEquivalence)
    (hm₂ : ((Functor.curry.obj T'.functor).obj (𝟙_ X.carrier) ⋙
      MonoidalRightAction.actionLeft E'.carrier m).IsEquivalence) :
    ∃ (e : ExactPairing (R.pt X) (R.pt Y)) (σ : R.pt Y ⊗ R.pt X ≅ R.pt E),
      e.coevaluation' = R.unit.hom ≫ R.one K' ≫ (R.prod T').inv ∧
        e.evaluation' = σ.hom ≫ R.one K ≫ R.unit.inv := by
  obtain ⟨e, z, h₁, h₂⟩ := R.exists_exactPairing_correction T T' K K' n hn₁ hn₂ m hm₁ hm₂
  exact ⟨e, whiskerLeftIso (R.pt Y) z ≪≫ R.prod T, h₁, h₂.trans (by simp)⟩

end MonoidalReading

end FusionFieldTheory.Dualizable
