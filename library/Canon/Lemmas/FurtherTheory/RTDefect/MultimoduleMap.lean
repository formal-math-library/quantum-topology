/-
Images of cyclic multimodules under ribbon functors.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.Multimodule
import Canon.Lemmas.TensorCat.Equivalence.Ribbon

/-!
# Images of cyclic multimodules

A braided functor that keeps the twists carries a cyclic multimodule over a list of signed algebras
to one over their images.

* `FurtherTheory.RTDefect.CyclicMultimodule.map`
-/

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal

noncomputable section

universe u v w v' w' t

namespace FurtherTheory.RTDefect

section Image

variable {C D : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [Category* D] [MonoidalCategory D] [BraidedCategory D]

/-- Restricting the first of two commuting actions. -/
theorem BraidCommute.restrict_left {X Y Z M : C} {a : X ⊗ M ⟶ M} {b : Y ⊗ M ⟶ M}
    (h : BraidCommute a b) (f : Z ⟶ X) : BraidCommute (f ▷ M ≫ a) b := by
  rw [BraidCommute] at h ⊢
  calc _ = Y ◁ f ▷ M ≫ Y ◁ a ≫ b := by simp
    _ = (α_ Y Z M).inv ≫ (Y ◁ f ≫ (β_ Y X).hom) ▷ M ≫ (α_ X Y M).hom ≫ X ◁ b ≫ a := by
      rw [h, comp_whiskerRight_assoc, associator_inv_naturality_middle_assoc]
    _ = (α_ Y Z M).inv ≫ (β_ Y Z).hom ▷ M ≫ (α_ Z Y M).hom ≫ (f ▷ (Y ⊗ M) ≫ X ◁ b) ≫ a := by
      rw [BraidedCategory.braiding_naturality_right]; simp
    _ = _ := by rw [← whisker_exchange]; simp

variable (F : C ⥤ D) [F.Braided]

/-- The image of an action. -/
def imageAct {A M : C} (a : A ⊗ M ⟶ M) : F.obj A ⊗ F.obj M ⟶ F.obj M :=
  μ F A M ≫ F.map a

/-- The image of a morphism of modules. -/
theorem imageAct_comp_map {A M N : C} {a : A ⊗ M ⟶ M} {b : A ⊗ N ⟶ N} {f : M ⟶ N}
    (h : a ≫ f = A ◁ f ≫ b) : imageAct F a ≫ F.map f = F.obj A ◁ F.map f ≫ imageAct F b := by
  rw [imageAct, imageAct, Category.assoc, ← F.map_comp, h, F.map_comp, μ_natural_right_assoc]

open scoped CategoryTheory.Obj in
/-- The image of an action is one of the image of the algebra. -/
theorem IsAction.image {A : Mon C} {M : C} {a : A.X ⊗ M ⟶ M} (h : IsAction A a) :
    IsAction (F.mapMon.obj A) (imageAct F a) := by
  refine ⟨?_, ?_⟩
  · change (ε F ≫ F.map MonObj.one) ▷ F.obj M ≫ μ F A.X M ≫ F.map a = _
    rw [comp_whiskerRight_assoc, μ_natural_left_assoc, ← F.map_comp, h.1, left_unitality]
  · change (μ F A.X A.X ≫ F.map MonObj.mul) ▷ F.obj M ≫ μ F A.X M ≫ F.map a =
      _ ≫ F.obj A.X ◁ (μ F A.X M ≫ F.map a) ≫ μ F A.X M ≫ F.map a
    rw [comp_whiskerRight_assoc, μ_natural_left_assoc, ← F.map_comp, h.2]
    simp only [F.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [μ_natural_right_assoc, associativity_assoc]
    rfl

/-- The images of commuting actions commute. -/
theorem BraidCommute.image {X Y M : C} {a : X ⊗ M ⟶ M} {b : Y ⊗ M ⟶ M} (h : BraidCommute a b) :
    BraidCommute (imageAct F a) (imageAct F b) := by
  rw [BraidCommute] at h ⊢
  simp only [imageAct, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [μ_natural_right_assoc, ← F.map_comp, h, μ_natural_right_assoc]
  simp only [F.map_comp]
  rw [associativity_inv_assoc, ← μ_natural_left_assoc, ← comp_whiskerRight_assoc,
    Functor.LaxBraided.braided, comp_whiskerRight_assoc, associativity_assoc]

/-- The opposite of a morphism to the image of an algebra. -/
def oppositeMap {A' : Mon D} {A : Mon C} (f : A' ⟶ F.mapMon.obj A) :
    Mon.braidedOpposite A' ⟶ F.mapMon.obj (Mon.braidedOpposite A) :=
  have : IsMonHom (M := (Mon.braidedOpposite A').X)
      (N := (F.mapMon.obj (Mon.braidedOpposite A)).X) f.hom :=
    { one_hom := IsMonHom.one_hom f.hom
      mul_hom := by
        let g : A'.X ⟶ F.obj A.X := f.hom
        have h : MonObj.mul ≫ g = (g ⊗ₘ g) ≫ μ F A.X A.X ≫ F.map MonObj.mul :=
          IsMonHom.mul_hom f.hom
        change ((β_ A'.X A'.X).hom ≫ MonObj.mul) ≫ g =
          (g ⊗ₘ g) ≫ μ F A.X A.X ≫ F.map ((β_ A.X A.X).hom ≫ MonObj.mul)
        rw [Category.assoc, h, F.map_comp, ← BraidedCategory.braiding_naturality_assoc,
          Functor.LaxBraided.braided_assoc] }
  ⟨f.hom⟩

end Image

section Map

variable {k : Type u} [CommRing k] {B : LinearRibbonCat.{v, w} k} {k' : Type u} [CommRing k']
  {B' : LinearRibbonCat.{v', w'} k'} (F : B.Obj ⥤ B'.Obj) [F.Braided]

/-- Turning a restricted action. -/
theorem turnedAction_restrict {A A' M : B.Obj} (f : A' ⟶ A) (a : A ⊗ M ⟶ M) :
    turnedAction B (f ▷ M ≫ a) = f ▷ M ≫ turnedAction B a := by
  rw [turnedAction_eq_conj, turnedAction_eq_conj]
  dsimp only [Functor.id_obj]
  rw [Category.assoc, whisker_exchange_assoc]

/-- The image of a signed algebra. -/
def signedMap {L : Type t} {alg : L → Mon B.Obj} {alg' : L → Mon B'.Obj}
    (e : ∀ l, alg' l ⟶ F.mapMon.obj (alg l)) (a : L × ℤˣ) :
    signedAlgebra B' alg' a ⟶ F.mapMon.obj (signedAlgebra B alg a) := by
  unfold signedAlgebra
  split
  · exact e a.1
  · exact oppositeMap F (e a.1)

variable (hF : ∀ X, B'.twist.hom.app (F.obj X) = F.map (B.twist.hom.app X))

include hF

/-- The image of a turned action. -/
theorem turnedAction_imageAct {A M : B.Obj} (a : A ⊗ M ⟶ M) :
    turnedAction B' (imageAct F a) = imageAct F (turnedAction B a) := by
  have h : B'.twist.inv.app (F.obj M) = F.map (B.twist.inv.app M) := by
    have h₁ : B'.twist.inv.app (F.obj M) ≫ B'.twist.hom.app (F.obj M) = 𝟙 _ :=
      B'.twist.inv_hom_id_app _
    have h₂ : F.map (B.twist.inv.app M) ≫ F.map (B.twist.hom.app M) = 𝟙 _ :=
      (F.map_comp _ _).symm.trans
        ((congrArg F.map (B.twist.inv_hom_id_app M)).trans (F.map_id M))
    rw [hF] at h₁
    exact (cancel_mono (F.map (B.twist.hom.app M))).1 (h₁.trans h₂.symm)
  rw [turnedAction_eq_conj, turnedAction_eq_conj, hF, h]
  simp only [imageAct, F.map_comp, Category.assoc]
  exact μ_natural_right_assoc F A _ _

/-- The image of an action that is turned several times. -/
theorem iterate_turnedAction_imageAct {A M : B.Obj} {A' : B'.Obj} (f : A' ⟶ F.obj A)
    (a : A ⊗ M ⟶ M) (m : ℕ) : (turnedAction B')^[m] (f ▷ F.obj M ≫ imageAct F a) =
      f ▷ F.obj M ≫ imageAct F ((turnedAction B)^[m] a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, turnedAction_restrict,
      turnedAction_imageAct F hF]

variable {L : Type t} {alg : L → Mon B.Obj} {alg' : L → Mon B'.Obj}
  (e : ∀ l, alg' l ⟶ F.mapMon.obj (alg l)) {n : ℕ} {list : Fin n → L × ℤˣ}

/-- The image of a cyclic multimodule. -/
def CyclicMultimodule.map (M : CyclicMultimodule B alg list) :
    CyclicMultimodule B' alg' list where
  obj := F.obj M.obj
  act i a h :=
    have hA : IsAction (signedAlgebra B' alg' a)
        ((signedMap F e a).hom ▷ F.obj M.obj ≫ imageAct F (M.act i h).smul) :=
      IsAction.restrict (signedMap F e a)
        (IsAction.image F ⟨(M.act i h).one_smul, (M.act i h).mul_smul⟩)
    { smul := _
      one_smul := hA.1
      mul_smul := hA.2 }
  act_comm i j hij := ((BraidCommute.image F (M.act_comm i j hij)).restrict_left _).restrict _
  rotation p hp h := F.mapIso (M.rotation p hp h)
  rotation_zero hp h := (congrArg F.mapIso (M.rotation_zero hp h)).trans (F.mapIso_refl _)
  rotation_add p q hp hq hpq h h' h'' :=
    (congrArg F.mapIso (M.rotation_add p q hp hq hpq h h' h'')).trans (F.mapIso_trans _ _)
  rotation_full hp h := Iso.ext
    ((congrArg (fun r : M.obj ≅ M.obj => F.map r.hom) (M.rotation_full hp h)).trans (hF M.obj).symm)
  rotation_act p hp h i := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (imageAct_comp_map F (M.rotation_act p hp h i))).trans ?_)
    refine (whisker_exchange_assoc _ _ _).symm.trans (congrArg (_ ≫ ·) ?_)
    exact (iterate_turnedAction_imageAct F hF _ _ _).symm

end Map

section Equivalence

variable {k : Type u} [CommRing k] {B : LinearRibbonCat.{v, w} k} {k' : Type u} [CommRing k']
  {B' : LinearRibbonCat.{v', w'} k'} (e : B.Obj ≌ B'.Obj) [e.functor.Braided]
  (he : PreservesTwist e.functor B.twist B'.twist) {L : Type t} (alg : L → Mon B'.Obj)

include he

/-- An equivalence of ribbon categories identifies the objects of cyclic multimodules. -/
theorem exists_multimodule_iff {n : ℕ} (list : Fin n → L × ℤˣ) (X : B.Obj) :
    letI := inverseBraided e
    (∃ N : CyclicMultimodule B' alg list, Nonempty (e.functor.obj X ≅ N.obj)) ↔
      ∃ M : CyclicMultimodule B (fun l => e.inverse.mapMon.obj (alg l)) list,
        Nonempty (X ≅ M.obj) := by
  let _ := inverseBraided e
  have he' : PreservesTwist e.inverse B'.twist B.twist := he.inverse e
  constructor
  · rintro ⟨N, ⟨i⟩⟩
    exact ⟨N.map e.inverse (fun Y => (he' Y).symm) fun l => 𝟙 _,
      ⟨e.unitIso.app X ≪≫ e.inverse.mapIso i⟩⟩
  · rintro ⟨M, ⟨i⟩⟩
    have : e.IsMonoidal := isMonoidal_inverseMonoidal e
    exact ⟨M.map e.functor (fun Y => (he Y).symm) fun l => e.mapMon.counitIso.inv.app (alg l),
      ⟨e.functor.mapIso i⟩⟩

end Equivalence

end FurtherTheory.RTDefect

end
