/-
The algebra of a surface label in the product of the regions around a line.
-/
import Canon.DefectTQFT.RTDefect.FoldedProduct
import Canon.Lemmas.DefectTQFT.RTDefect.SymmetricFrobeniusImage
import Canon.Lemmas.DefectTQFT.RTDefect.TensorFrobenius
import Canon.Lemmas.FurtherTheory.RTDefect.MonoidalExtension
import Canon.Lemmas.FurtherTheory.RTDefect.PairRibbon
import Canon.Lemmas.RefinedNotions.RTDefect.FoldedTensor
import Canon.Lemmas.TensorCat.ReverseRibbon

/-!
# Images of the algebras of surfaces

A form on an object of a category with a braiding and a twist is turned when its first factor is
twisted and carried past the second.  A monoidal functor from `C ⊠ D^rev` to a ribbon category that
is `X ⊠ Y ↦ S X ⊗ T Y` for braided functors `S` and `T` that keep the twists respects this, although
it need not be braided.  So it carries Δ-separable symmetric Frobenius algebras to such algebras.

## Main results

* `FurtherTheory.RTDefect.turn_imagePairing`: the functor respects turns.
* `FurtherTheory.RTDefect.isDeltaSeparableSymmetric_obj`: the images of the algebras.
-/

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe v v' u u'

namespace FurtherTheory.RTDefect

section Turn

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] (t : 𝟭 E ≅ 𝟭 E)

/-- A pairing after the twist of its first factor and the braiding. -/
def turn {X Y : E} (p : Y ⊗ X ⟶ 𝟙_ E) : X ⊗ Y ⟶ 𝟙_ E :=
  t.hom.app X ▷ Y ≫ (β_ X Y).hom ≫ p

/-- Turning is natural. -/
theorem turn_tensorHom_comp {X Y X' Y' : E} (f : X ⟶ X') (g : Y ⟶ Y') (p : Y' ⊗ X' ⟶ 𝟙_ E) :
    turn t ((g ⊗ₘ f) ≫ p) = (f ⊗ₘ g) ≫ turn t p := by
  have n : t.hom.app X ≫ f = f ≫ t.hom.app X' := (t.hom.naturality f).symm
  unfold turn
  rw [← BraidedCategory.braiding_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, n, Category.id_comp, Category.comp_id]

variable [RightRigidCategory E] {t}

/-- A ribbon structure slides over a pairing. -/
theorem whiskerRight_pairing_of_isRibbon (h : IsRibbon t) {X Y : E} (p : X ⊗ Y ⟶ 𝟙_ E) :
    t.hom.app X ▷ Y ≫ p = X ◁ t.hom.app Y ≫ p := by
  obtain ⟨g, rfl⟩ : ∃ g : X ⟶ (Yᘁ : E), g ▷ Y ≫ ε_ Y (Yᘁ : E) = p := by
    refine ⟨(tensorRightHomEquiv X Y (Yᘁ : E) (𝟙_ E)) p ≫ (λ_ _).hom, ?_⟩
    refine Eq.trans ?_ ((tensorRightHomEquiv X Y (Yᘁ : E) (𝟙_ E)).symm_apply_apply p)
    simp [tensorRightHomEquiv, ← unitors_equal]
  have n : t.hom.app X ≫ g = g ≫ t.hom.app (Yᘁ : E) := (t.hom.naturality g).symm
  rw [← comp_whiskerRight_assoc, n, comp_whiskerRight_assoc,
    whiskerRight_evaluation_of_isRibbon h Y]
  exact (whisker_exchange_assoc g (t.hom.app Y) _).symm

/-- In a ribbon category the other factor may be twisted. -/
theorem turn_eq_braiding (h : IsRibbon t) {X Y : E} (p : Y ⊗ X ⟶ 𝟙_ E) :
    turn t p = (β_ X Y).hom ≫ t.hom.app Y ▷ X ≫ p :=
  (BraidedCategory.braiding_naturality_left_assoc (t.hom.app X) Y p).trans
    (congrArg ((β_ X Y).hom ≫ ·) (whiskerRight_pairing_of_isRibbon h p).symm)

/-- In a ribbon category a pairing is turned as in the category with the reversed braiding and the
inverse twist. -/
theorem turn_eq_reverse (h : IsRibbon t) {X Y : E} (p : Y ⊗ X ⟶ 𝟙_ E) :
    turn t p = t.inv.app X ▷ Y ≫ (β_ Y X).inv ≫ p := by
  let s (Z : E) : Z ⟶ Z := t.hom.app Z
  let s' (Z : E) : Z ⟶ Z := t.inv.app Z
  have e : (β_ Y X).hom ≫ (β_ X Y).hom ≫ (s Y ⊗ₘ s X) ≫ p = p := by
    have n : s (Y ⊗ X) ≫ p = p ≫ s (𝟙_ E) := (t.hom.naturality p).symm
    simpa [s, h.1.app_unit, h.1 Y X] using n
  have e' : (s Y ⊗ₘ s X) ≫ p = Y ◁ s X ≫ Y ◁ s X ≫ p :=
    (congrArg (· ≫ p) (tensorHom_def' (s Y) (s X))).trans <| (Category.assoc _ _ _).trans <|
      congrArg (Y ◁ s X ≫ ·) (whiskerRight_pairing_of_isRibbon h p)
  have e'' : (β_ Y X).inv ≫ p = s X ▷ Y ≫ s X ▷ Y ≫ (β_ X Y).hom ≫ p := by
    rw [Iso.inv_comp_eq, BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_left_assoc, ← e', e]
  have i : s' X ≫ s X = 𝟙 X := t.inv_hom_id_app X
  rw [e'']
  change s X ▷ Y ≫ _ = s' X ▷ Y ≫ _
  rw [← comp_whiskerRight_assoc (s' X), i, id_whiskerRight, Category.id_comp]

/-- Two pairings on crossed strands. -/
def crossed {A₁ B₁ A₂ B₂ : E} (p : A₁ ⊗ A₂ ⟶ 𝟙_ E) (q : B₁ ⊗ B₂ ⟶ 𝟙_ E) :
    (A₁ ⊗ B₁) ⊗ (A₂ ⊗ B₂) ⟶ 𝟙_ E :=
  tensorμ A₁ B₁ A₂ B₂ ≫ (p ⊗ₘ q) ≫ (λ_ (𝟙_ E)).hom

/-- Crossed pairings are turned one by one. -/
theorem turn_crossed (h : IsRibbon t) {A₁ B₁ A₂ B₂ : E} (p : A₁ ⊗ A₂ ⟶ 𝟙_ E)
    (q : B₁ ⊗ B₂ ⟶ 𝟙_ E) : turn t (crossed p q) = crossed (turn t p) (turn t q) := by
  let s (Z : E) : Z ⟶ Z := t.hom.app Z
  have hs : s (A₁ ⊗ B₁) = (β_ A₁ B₁).hom ≫ (β_ B₁ A₁).hom ≫ (s A₁ ⊗ₘ s B₁) := h.1 A₁ B₁
  rw [turn_eq_braiding h, turn_eq_braiding h, turn_eq_braiding h]
  change (β_ _ _).hom ≫ s (A₁ ⊗ B₁) ▷ _ ≫ tensorμ A₁ B₁ A₂ B₂ ≫ _ =
    tensorμ A₂ B₂ A₁ B₁ ≫ (((β_ A₂ A₁).hom ≫ s A₁ ▷ A₂ ≫ p) ⊗ₘ ((β_ B₂ B₁).hom ≫ s B₁ ▷ B₂ ≫ q)) ≫
      (λ_ (𝟙_ E)).hom
  rw [hs]
  simp only [comp_whiskerRight, Category.assoc, tensorμ_natural_left_assoc]
  rw [tensorHom_comp_tensorHom_assoc, ← comp_whiskerRight_assoc,
    DefectTQFT.monodromy_tensorμ_pairings, DefectTQFT.braiding_nested_pairings]

/-- So are pairings on strands that cross by the inverse braiding. -/
theorem turn_crossed_reverse (h : IsRibbon t) {A₁ B₁ A₂ B₂ : E} (p : A₁ ⊗ A₂ ⟶ 𝟙_ E)
    (q : B₁ ⊗ B₂ ⟶ 𝟙_ E) :
    turn t (@crossed E _ _ (reverseBraiding E) _ _ _ _ p q) =
      @crossed E _ _ (reverseBraiding E) _ _ _ _ (turn t p) (turn t q) := by
  have e {X Y : E} (p : Y ⊗ X ⟶ 𝟙_ E) : turn t p = @turn E _ _ (reverseBraiding E) t.symm X Y p :=
    turn_eq_reverse h p
  rw [e, e, e]
  exact @turn_crossed E _ _ (reverseBraiding E) _ _ h.symm_reverseBraiding _ _ _ _ p q

end Turn

section Image

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {E : Type u'} [Category.{v'} E]
  [MonoidalCategory E]

/-- The image of a pairing under a monoidal functor. -/
def imagePairing (F : C ⥤ E) [F.Monoidal] {X Y : C} (p : X ⊗ Y ⟶ 𝟙_ C) :
    F.obj X ⊗ F.obj Y ⟶ 𝟙_ E :=
  μ F X Y ≫ F.map p ≫ η F

/-- An isomorphism of monoidal functors carries the images of a pairing to each other. -/
theorem tensorHom_comp_imagePairing {F G : C ⥤ E} [F.Monoidal] [G.Monoidal] (e : F ≅ G)
    [NatTrans.IsMonoidal e.hom] {X Y : C} (p : X ⊗ Y ⟶ 𝟙_ C) :
    (e.hom.app X ⊗ₘ e.hom.app Y) ≫ imagePairing G p = imagePairing F p := by
  have h : e.hom.app (𝟙_ C) ≫ η G = η F := by
    rw [← cancel_epi (ε F), ← Category.assoc, NatTrans.IsMonoidal.unit, Functor.Monoidal.ε_η,
      Functor.Monoidal.ε_η]
  rw [imagePairing, ← NatTrans.IsMonoidal.tensor_assoc, ← e.hom.naturality_assoc, h, imagePairing]

variable [BraidedCategory C] [BraidedCategory E] (F : C ⥤ E) [F.Braided] {θ : 𝟭 C ≅ 𝟭 C}
  {t : 𝟭 E ≅ 𝟭 E} (hF : ∀ X, t.hom.app (F.obj X) = F.map (θ.hom.app X))

include hF

/-- A braided functor that keeps the twists respects turns. -/
theorem turn_imagePairing_of_braided {X Y : C} (p : Y ⊗ X ⟶ 𝟙_ C) :
    turn t (imagePairing F p) = imagePairing F (turn θ p) := by
  simp only [turn, imagePairing, Functor.map_comp, Category.assoc]
  rw [hF, ← Functor.LaxBraided.braided_assoc]
  exact μ_natural_left_assoc F (θ.hom.app X) Y _

/-- To a ribbon category it respects the turns of the reversed category as well. -/
theorem turn_imagePairing_of_reverse [RightRigidCategory E] (ht : IsRibbon t) {X Y : C}
    (p : Y ⊗ X ⟶ 𝟙_ C) :
    turn t (imagePairing F p) =
      imagePairing F (θ.inv.app X ▷ Y ≫ (β_ Y X).inv ≫ p) := by
  have h : (β_ (F.obj Y) (F.obj X)).inv ≫ μ F Y X = μ F X Y ≫ F.map (β_ Y X).inv := by
    rw [Iso.inv_comp_eq, ← Functor.LaxBraided.braided_assoc, ← F.map_comp, Iso.hom_inv_id,
      F.map_id, Category.comp_id]
  have hF' : t.inv.app (F.obj X) = F.map (θ.inv.app X) := by
    have h₁ : t.inv.app (F.obj X) ≫ t.hom.app (F.obj X) = 𝟙 _ := t.inv_hom_id_app _
    have h₂ : F.map (θ.inv.app X) ≫ F.map (θ.hom.app X) = 𝟙 _ :=
      (F.map_comp _ _).symm.trans ((congrArg F.map (θ.inv_hom_id_app X)).trans (F.map_id _))
    rw [hF] at h₁
    exact (cancel_mono (F.map (θ.hom.app X))).1 (h₁.trans h₂.symm)
  rw [turn_eq_reverse ht, hF']
  simp only [imagePairing, Functor.map_comp, Category.assoc]
  rw [reassoc_of% h]
  exact μ_natural_left_assoc F (θ.inv.app X) Y _

end Image

section FoldedProduct

open DefectTQFT.RTDefect RefinedNotions

variable {k : Type v} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] {θ' : 𝟭 D ≅ 𝟭 D} (Q : FoldedProduct k θ θ')

/-- In a folded product a pairing of pairs is turned in each factor, in the second in reverse. -/
theorem turn_pairing (a b : C × D) (f : b ⊗ a ⟶ 𝟙_ (C × D)) :
    turn Q.twist (imagePairing Q.pairing f) = imagePairing Q.pairing
      (Prod.mkHom (turn θ f.1) (θ'.inv.app a.2 ▷ b.2 ≫ (β_ b.2 a.2).inv ≫ f.2) :
        a ⊗ b ⟶ 𝟙_ (C × D)) := by
  have h₁ : (β_ (Q.pairing.obj a) (Q.pairing.obj b)).hom ≫ μ Q.pairing b a =
      μ Q.pairing a b ≫ Q.pairing.map (Prod.mkHom (β_ a.1 b.1).hom (β_ b.2 a.2).inv) :=
    (Q.isProdBraided a.1 b.1 a.2 b.2).symm
  have h₂ : Q.twist.hom.app (Q.pairing.obj a) =
      Q.pairing.map (Prod.mkHom (θ.hom.app a.1) (θ'.inv.app a.2)) := Q.isProdTwist a.1 a.2
  rw [turn, imagePairing, reassoc_of% h₁, h₂]
  refine (μ_natural_left_assoc Q.pairing _ b _).trans (congrArg (μ Q.pairing a b ≫ ·) ?_)
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc]
  rfl

variable {E : Type u'} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {S : C ⥤ E}
  {T : D ⥤ E} [S.Braided] [T.Braided]

omit [Preadditive C] [Preadditive D] in
/-- The image of a pairing of pairs under the functor of two sides. -/
theorem imagePairing_sides {a b : C × D} (f : a ⊗ b ⟶ 𝟙_ (C × D)) :
    imagePairing (S.prod T ⋙ foldedTensor E) f =
      @crossed E _ _ (reverseBraiding E) _ _ _ _ (imagePairing S f.1) (imagePairing T f.2) := by
  change (@tensorμ E _ _ (reverseBraiding E) _ _ _ _ ≫ (μ S a.1 b.1 ⊗ₘ μ T a.2 b.2)) ≫
    (S.map f.1 ⊗ₘ T.map f.2) ≫ (η S ⊗ₘ η T) ≫ (λ_ (𝟙_ E)).hom = _
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]
  rfl

variable [RightRigidCategory E] {t : 𝟭 E ≅ 𝟭 E} (ht : IsRibbon t)
  (hS : ∀ X, t.hom.app (S.obj X) = S.map (θ.hom.app X))
  (hT : ∀ Y, t.hom.app (T.obj Y) = T.map (θ'.hom.app Y)) [Preadditive E]
  (F : Q.carrier ⥤ E) [F.Monoidal] [F.Additive]
  (e : Q.pairing ⋙ F ≅ S.prod T ⋙ foldedTensor E)
  [NatTrans.IsMonoidal e.hom]

include ht hS hT e

/-- The functor respects the turns of pairings of pairs. -/
theorem turn_imagePairing_pair (a b : C × D)
    (κ : Q.pairing.obj b ⊗ Q.pairing.obj a ⟶ 𝟙_ Q.carrier) :
    turn t (imagePairing F κ) = imagePairing F (turn Q.twist κ) := by
  obtain ⟨g, rfl⟩ : ∃ g : Q.pairing.obj (b ⊗ a) ⟶ Q.pairing.obj (𝟙_ (C × D)),
      μ Q.pairing b a ≫ g ≫ η Q.pairing = κ :=
    ⟨δ Q.pairing b a ≫ κ ≫ ε Q.pairing, by simp⟩
  induction g using pair_hom_induction Q.isDeligneProduct with
  | zero => simp [turn, imagePairing]
  | add φ ψ hφ hψ =>
    simp only [turn, imagePairing, Preadditive.add_comp, Preadditive.comp_add, Functor.map_add]
      at hφ hψ ⊢
    rw [hφ, hψ]
  | map f =>
    have h {p q : C × D} (g : p ⊗ q ⟶ 𝟙_ (C × D)) : imagePairing F (imagePairing Q.pairing g) =
        (e.hom.app p ⊗ₘ e.hom.app q) ≫ imagePairing (S.prod T ⋙ foldedTensor E) g := by
      rw [tensorHom_comp_imagePairing]
      simp [imagePairing]
    change turn t (imagePairing F (imagePairing Q.pairing f)) =
      imagePairing F (turn Q.twist (imagePairing Q.pairing f))
    rw [turn_pairing, h, h, turn_tensorHom_comp, imagePairing_sides, imagePairing_sides]
    erw [turn_crossed_reverse ht]
    rw [turn_imagePairing_of_braided S hS, turn_imagePairing_of_reverse T hT ht]

variable [MonoidalPreadditive E]

/-- The functor respects the turns of all pairings. -/
theorem turn_imagePairing {W Z : Q.carrier} (κ : W ⊗ Z ⟶ 𝟙_ Q.carrier) :
    turn t (imagePairing F κ) = imagePairing F (turn Q.twist κ) := by
  have n {X Y X' Y' : Q.carrier} (f : X ⟶ X') (g : Y ⟶ Y') (p : X' ⊗ Y' ⟶ 𝟙_ Q.carrier) :
      (F.map f ⊗ₘ F.map g) ≫ imagePairing F p = imagePairing F ((f ⊗ₘ g) ≫ p) := by
    rw [imagePairing, μ_natural_assoc, ← F.map_comp_assoc, imagePairing]
  refine hom_ext_two Q.isDeligneProduct fun a b s r => ?_
  rw [← turn_tensorHom_comp, n, n, ← turn_tensorHom_comp,
    turn_imagePairing_pair Q ht hS hT F e]

open MonObj ComonObj in
open scoped CategoryTheory.Obj in
attribute [local instance] FrobeniusObj.map Functor.obj.instComonObj in
/-- The functor carries Δ-separable symmetric Frobenius algebras to such algebras. -/
theorem isDeltaSeparableSymmetric_obj (A : Q.carrier) [FrobeniusObj A]
    (hA : letI := Q.pivotal; IsDeltaSeparableSymmetric A) :
    letI := twistPivotal t ht.1
    IsDeltaSeparableSymmetric (F.obj A) := by
  obtain ⟨h₁, h₂⟩ := (isDeltaSeparableSymmetric_iff_pairing Q.isTwist A).1 hA
  refine (isDeltaSeparableSymmetric_iff_pairing ht.1 (F.obj A)).2 ⟨?_, ?_⟩
  · simp only [Functor.obj.Δ_def, Functor.obj.μ_def, Category.assoc, Functor.Monoidal.δ_μ_assoc,
      ← F.map_comp, h₁, F.map_id]
  · have h : μ[F.obj A] ≫ ε[F.obj A] = imagePairing F (μ[A] ≫ ε[A]) := by
      simp [imagePairing, Functor.obj.μ_def, Functor.obj.ε_def]
    rw [h]
    exact (turn_imagePairing Q ht hS hT F e _).trans (congrArg (imagePairing F) h₂)

end FoldedProduct

end FurtherTheory.RTDefect

end
