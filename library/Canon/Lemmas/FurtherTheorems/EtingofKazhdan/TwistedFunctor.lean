/-
Functors that annihilate an infinitesimal braiding, and the bimonoids that they define.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.CoinvariantCobracket
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.SeriesAntipode
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.SeriesFunctor
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.TwistedConstantTerm

/-!
# Functors that annihilate an infinitesimal braiding

Let `C` be a linear symmetric monoidal category with an infinitesimal braiding, and `F` a linear
oplax braided functor on `C` whose comparison maps annihilate it.  Then `F`, applied to the
coefficients, is an oplax braided functor on the braided category given by a Drinfeld associator.
A cocommutative comonoid `M` of `C` whose comultiplication annihilates the infinitesimal braiding is
a cocommutative comonoid there.  Hence the bimonoid `F (M ⊗ M)` has a deformation with formal series
as structure maps.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Twisted.functor`: the functor.
* `FurtherTheorems.EtingofKazhdan.Twisted.comonObj`: the comonoid.
* `FurtherTheorems.EtingofKazhdan.Twisted.bimonObj`: the deformed bimonoid.

## Main results

* `FurtherTheorems.EtingofKazhdan.Twisted.isDeformation_bimonObj`: its constant terms.
* `FurtherTheorems.EtingofKazhdan.Twisted.exists_cobracket`: to first order the infinitesimal braiding
  determines how far it is from being cocommutative.
-/

noncomputable section

universe v u v' u' w

open CategoryTheory MonoidalCategory PowerSeries Associator Functor.OplaxMonoidal Quantization
open scoped ComonObj Polynomial

namespace FurtherTheorems.EtingofKazhdan

open InfBraided

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [SymmetricCategory C]
  [MonoidalPreadditive C] [InfBraided C] {k : Type w} [CommRing k] [Algebra ℚ k] [Linear k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]
  [Linear k D] {F : C ⥤ D} [F.Additive] [F.Linear k] [F.OplaxMonoidal]

namespace Series

/-- A comultiplication that annihilates the infinitesimal braiding does not see the associator. -/
theorem comul_twistedAssociator (Φ : LieBialgebra.UnitAssociator k) (X : Series C) [ComonObj X.obj]
    (h : Δ[X.obj] ≫ t X.obj X.obj = 0) :
    (const Δ[X.obj] : X ⟶ X ⊗ X) ≫ (const Δ[X.obj] : X ⟶ X ⊗ X) ▷ X ≫
        (twistedAssociator Φ X X X).hom =
      (const Δ[X.obj] : X ⟶ X ⊗ X) ≫ (const Δ[X.obj] : X ⟶ X ⊗ X) ▷ X ≫ (α_ X X X).hom := by
  have e : (const Δ[X.obj] : X ⟶ X ⊗ X) ≫ (const Δ[X.obj] : X ⟶ X ⊗ X) ▷ X ≫ (α_ X X X).hom =
      const (Δ[X.obj] ≫ Δ[X.obj] ▷ X.obj ≫ (α_ X.obj X.obj X.obj).hom) := by
    rw [const_whiskerRight]
    exact (congrArg (_ ≫ ·) (const_comp_const _ _)).trans (const_comp_const _ _)
  have h₁ : (Δ[X.obj] ≫ Δ[X.obj] ▷ X.obj ≫ (α_ X.obj X.obj X.obj).hom) ≫
      t₁₂ X.obj X.obj X.obj = 0 := by
    simp only [t₁₂, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, h, MonoidalPreadditive.zero_whiskerRight]
    simp
  have h₂ : (Δ[X.obj] ≫ Δ[X.obj] ▷ X.obj ≫ (α_ X.obj X.obj X.obj).hom) ≫
      X.obj ◁ t X.obj X.obj = 0 := by
    rw [← ComonObj.comul_assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h,
      MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]
  rw [twistedAssociator_hom, ← Category.assoc _ (α_ X X X).hom, ← Category.assoc, e]
  exact const_comp_eval Φ h₁ h₂

section

variable (h : ∀ X Y : C, F.map (t X Y) ≫ δ F X Y = 0)
include h

/-- A functor that annihilates the infinitesimal braiding does not see the associator. -/
theorem functor_twistedAssociator (Φ : LieBialgebra.UnitAssociator k) (X Y Z : Series C) :
    (functor F).map (twistedAssociator Φ X Y Z).hom ≫ δ (functor F) X (Y ⊗ Z) ≫
        (functor F).obj X ◁ δ (functor F) Y Z =
      (functor F).map (α_ X Y Z).hom ≫ δ (functor F) X (Y ⊗ Z) ≫
        (functor F).obj X ◁ δ (functor F) Y Z := by
  have h₁ : F.map (t₁₂ X.obj Y.obj Z.obj) ≫ δ F X.obj (Y.obj ⊗ Z.obj) ≫
      F.obj X.obj ◁ δ F Y.obj Z.obj = 0 := by
    rw [t₁₂]
    simp only [Functor.map_comp, Category.assoc]
    rw [← associativity, ← δ_natural_left_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, h,
      MonoidalPreadditive.zero_whiskerRight]
    simp
  have h₂ : F.map (X.obj ◁ t Y.obj Z.obj) ≫ δ F X.obj (Y.obj ⊗ Z.obj) ≫
      F.obj X.obj ◁ δ F Y.obj Z.obj = 0 := by
    rw [← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp, h,
      MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]
  have h₃ : δ (functor F) X (Y ⊗ Z) ≫ (functor F).obj X ◁ δ (functor F) Y Z =
      const (δ F X.obj (Y.obj ⊗ Z.obj) ≫ F.obj X.obj ◁ δ F Y.obj Z.obj) :=
    (congrArg (_ ≫ ·) (whiskerLeft_const _ _)).trans (const_comp_const _ _)
  rw [twistedAssociator_hom, Functor.map_comp, Category.assoc, h₃]
  exact congrArg (_ ≫ ·) (functor_map_eval_comp Φ h₁ h₂)

/-- A functor that annihilates the infinitesimal braiding does not see its exponential. -/
theorem functor_twistedBraiding (X Y : Series C) :
    (functor F).map (twistedBraiding k X Y).hom ≫ δ (functor F) Y X =
      (functor F).map (β_ X Y).hom ≫ δ (functor F) Y X := by
  have h₁ : F.map (t X.obj Y.obj) ≫ F.map (β_ X.obj Y.obj).hom ≫ δ F Y.obj X.obj = 0 := by
    rw [← Functor.map_comp_assoc, t_braiding, Functor.map_comp_assoc, h, Limits.comp_zero]
  have h₂ : (functor F).map (β_ X Y).hom ≫ δ (functor F) Y X =
      const (F.map (β_ X.obj Y.obj).hom ≫ δ F Y.obj X.obj) :=
    (congrArg (· ≫ _) (functor_map_const _)).trans (const_comp_const _ _)
  rw [twistedBraiding_hom, Functor.map_comp, Category.assoc, h₂]
  exact functor_map_halfExp_comp k h₁

end

end Series

namespace Twisted

variable [MonoidalLinear k C] (Φ : LieBialgebra.UnitAssociator k)

section Comonoid

variable (M : C) [ComonObj M] (hM : Δ[M] ≫ t M M = 0)

/-- A comonoid whose comultiplication annihilates the infinitesimal braiding. -/
@[instance_reducible]
def comonObj : ComonObj (of Φ M) where
  __ := Series.comonObj ⟨M⟩
  comul_assoc :=
    (Series.comonObj ⟨M⟩).comul_assoc.trans (Series.comul_twistedAssociator Φ ⟨M⟩ hM).symm

/-- The comonoid is cocommutative if the given one is. -/
theorem isCommComonObj [IsCommComonObj M] :
    letI := comonObj Φ M hM
    IsCommComonObj (of Φ M) :=
  letI := comonObj Φ M hM
  { comul_comm := (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (Series.const_comp_halfExp k (Y := ⟨M ⊗ M⟩) hM)).trans <|
        (Series.const_comp_const _ _).trans <|
          congrArg Series.const (IsCommComonObj.comul_comm M) }

/-- The constant term of the comultiplication. -/
theorem constantTerm_comul :
    letI := comonObj Φ M hM
    (constantTerm C Φ).map Δ[of Φ M] = Δ[M] :=
  Series.coeff_const_zero _

/-- The constant term of the counit. -/
theorem constantTerm_counit :
    letI := comonObj Φ M hM
    (constantTerm C Φ).map ε[of Φ M] = ε[M] :=
  Series.coeff_const_zero _

/-- The constant term of the comultiplication with an endomorphism inserted. -/
theorem constantTerm_twistedComul {p : of Φ M ⊗ of Φ M ⟶ of Φ M ⊗ of Φ M} {q : M ⊗ M ⟶ M ⊗ M}
    (hp : (constantTerm C Φ).map p = q) :
    letI := comonObj Φ M hM
    (constantTerm C Φ).map (twistedComul (of Φ M) p) = twistedComul M q := by
  let := comonObj Φ M hM
  subst hp
  rw [twistedComul, middle]
  simp only [Functor.map_comp, constantTerm_associator_hom, constantTerm_whiskerLeft,
    constantTerm_whiskerRight, constantTerm_associator_inv, constantTerm_tensorHom,
    constantTerm_comul, constantTerm_braiding, constantTerm_tensorμ]
  rfl

end Comonoid

/-- A functor that annihilates the infinitesimal braiding, on the category given by an
associator. -/
def functor (F : C ⥤ D) [F.Additive] [F.OplaxMonoidal]
    (_ : ∀ X Y : C, F.map (t X Y) ≫ δ F X Y = 0) : Twisted C Φ ⥤ Series D :=
  Series.functor F

variable (h : ∀ X Y : C, F.map (t X Y) ≫ δ F X Y = 0)

instance : (functor Φ F h).Additive :=
  inferInstanceAs (Series.functor F).Additive

instance : (functor Φ F h).Linear k[X] :=
  inferInstanceAs ((Series.functor F).Linear k[X])

instance : (functor Φ F h).OplaxMonoidal where
  η := η (Series.functor F)
  δ := δ (Series.functor F)
  δ_natural_left := δ_natural_left (Series.functor F)
  δ_natural_right := δ_natural_right (Series.functor F)
  oplax_associativity X Y Z := (associativity (Series.functor F) X Y Z).trans
    (Series.functor_twistedAssociator h Φ X Y Z).symm
  oplax_left_unitality := left_unitality (Series.functor F)
  oplax_right_unitality := right_unitality (Series.functor F)

/-- The functor commutes with the braidings if the given one does. -/
theorem isBraidedOplax_functor [BraidedCategory D] (hF : IsBraidedOplax F) :
    IsBraidedOplax (functor Φ F h) := fun X Y =>
  (Series.functor_twistedBraiding h X Y).trans (Series.isBraidedOplax_functor hF X Y)

/-- The constant term of the image of a morphism, followed by the comparison. -/
theorem coeff_functor_map_δ {X Y Z : Twisted C Φ} (f : X ⟶ Y ⊗ Z) :
    Series.Hom.coeff ((functor Φ F h).map f ≫ δ (functor Φ F h) Y Z) 0 =
      F.map ((constantTerm C Φ).map f) ≫
        δ F ((constantTerm C Φ).obj Y) ((constantTerm C Φ).obj Z) :=
  (Series.coeff_comp_zero _ _).trans (congrArg (_ ≫ ·) (Series.coeff_const_zero _))

/-- The constant term of the image of a morphism to the unit object, followed by the comparison. -/
theorem coeff_functor_map_η {X : Twisted C Φ} (f : X ⟶ 𝟙_ _) :
    Series.Hom.coeff ((functor Φ F h).map f ≫ η (functor Φ F h)) 0 =
      F.map ((constantTerm C Φ).map f) ≫ η F :=
  (Series.coeff_comp_zero _ _).trans (congrArg (_ ≫ ·) (Series.coeff_const_zero _))

section Bimonoid

variable (M : C) [ComonObj M] (hM : Δ[M] ≫ t M M = 0)

/-- The constant term of the splitting maps. -/
theorem coeff_split (X Y : Twisted C Φ) :
    letI := comonObj Φ M hM
    Series.Hom.coeff (split (functor Φ F h) (of Φ M) X Y) 0 =
      split F M ((constantTerm C Φ).obj X) ((constantTerm C Φ).obj Y) := by
  let := comonObj Φ M hM
  rw [split, coeff_functor_map_δ, (constantTerm C Φ).map_comp, (constantTerm C Φ).map_comp,
    constantTerm_associator_hom, constantTerm_whiskerRight, constantTerm_whiskerRight,
    constantTerm_associator_inv, constantTerm_whiskerLeft, constantTerm_comul]
  rfl

attribute [local instance] Functor.obj.instComonObj

/-- The constant term of the counit of the image of the comonoid. -/
theorem coeff_counit :
    letI := comonObj Φ M hM
    Series.Hom.coeff ε[(functor Φ F h).obj (of Φ M)] 0 = ε[F.obj M] := by
  let := comonObj Φ M hM
  rw [Functor.obj.ε_def, coeff_functor_map_η, constantTerm_counit]
  rfl

/-- The constant term of the comultiplication of the image of the tensor square. -/
theorem coeff_comul_tensor :
    letI := comonObj Φ M hM
    Series.Hom.coeff Δ[(functor Φ F h).obj (of Φ M ⊗ of Φ M)] 0 = Δ[F.obj (M ⊗ M)] := by
  let := comonObj Φ M hM
  rw [Functor.obj.Δ_def, coeff_functor_map_δ, Comon.tensorObj_comul, Functor.map_comp,
    constantTerm_tensorHom, constantTerm_comul, constantTerm_tensorμ, Functor.obj.Δ_def,
    Comon.tensorObj_comul]
  rfl

/-- The constant term of the counit of the image of the tensor square. -/
theorem coeff_counit_tensor :
    letI := comonObj Φ M hM
    Series.Hom.coeff ε[(functor Φ F h).obj (of Φ M ⊗ of Φ M)] 0 = ε[F.obj (M ⊗ M)] := by
  let := comonObj Φ M hM
  rw [Functor.obj.ε_def, coeff_functor_map_η, Comon.tensorObj_counit, Functor.map_comp,
    constantTerm_tensorHom, constantTerm_counit, constantTerm_leftUnitor_hom, Functor.obj.ε_def,
    Comon.tensorObj_counit]
  rfl

/-- The splitting maps are invertible if the given ones are. -/
theorem isIso_split {X Y : Twisted C Φ}
    (H : IsIso (split F M ((constantTerm C Φ).obj X) ((constantTerm C Φ).obj Y))) :
    letI := comonObj Φ M hM
    IsIso (split (functor Φ F h) (of Φ M) X Y) := by
  let := comonObj Φ M hM
  have : IsIso (Series.Hom.coeff (split (functor Φ F h) (of Φ M) X Y) 0) := by
    rwa [coeff_split]
  exact Series.isIso_of_coeff_zero _

/-- The counit of the image of the comonoid is invertible if the given one is. -/
theorem isIso_counit [IsIso ε[F.obj M]] :
    letI := comonObj Φ M hM
    IsIso ε[(functor Φ F h).obj (of Φ M)] := by
  let := comonObj Φ M hM
  have : IsIso (Series.Hom.coeff ε[(functor Φ F h).obj (of Φ M)] 0) := by
    rw [coeff_counit]
    assumption
  exact Series.isIso_of_coeff_zero _

/-- The constant term of the product. -/
theorem coeff_mul [H : IsIso (split F M M M)] :
    letI := comonObj Φ M hM
    haveI := isIso_split Φ h M hM (X := of Φ M) (Y := of Φ M) H
    Series.Hom.coeff (mul (functor Φ F h) (of Φ M)) 0 = mul F M := by
  let := comonObj Φ M hM
  have := isIso_split Φ h M hM (X := of Φ M) (Y := of Φ M) H
  have h₁ : (constantTerm C Φ).map (forgetMiddle (of Φ M)) = forgetMiddle M := by
    rw [forgetMiddle, constantTerm_whiskerRight, Functor.map_comp, constantTerm_whiskerLeft,
      constantTerm_counit, constantTerm_rightUnitor_hom]
    rfl
  have h₂ : Series.Hom.coeff (split (functor Φ F h) (of Φ M) (of Φ M) (of Φ M)) 0 ≫
      Series.Hom.coeff (mul (functor Φ F h) (of Φ M)) 0 = F.map (forgetMiddle M) := by
    rw [← Series.coeff_comp_zero, split_mul, ← h₁]
    rfl
  rw [coeff_split] at h₂
  exact (cancel_epi (split F M M M)).1 (h₂.trans (split_mul F M).symm)

/-- The constant term of the unit. -/
theorem coeff_one [IsIso ε[F.obj M]] :
    letI := comonObj Φ M hM
    haveI := isIso_counit Φ h M hM
    Series.Hom.coeff (one (functor Φ F h) (of Φ M)) 0 = one F M := by
  let := comonObj Φ M hM
  have := isIso_counit Φ h M hM
  have h₂ : Series.Hom.coeff ε[(functor Φ F h).obj (of Φ M)] 0 ≫
      Series.Hom.coeff (one (functor Φ F h) (of Φ M)) 0 = F.map Δ[M] := by
    rw [← Series.coeff_comp_zero, one, IsIso.hom_inv_id_assoc, ← constantTerm_comul Φ M hM]
    rfl
  rw [coeff_counit] at h₂
  exact (cancel_epi ε[F.obj M]).1 (h₂.trans (IsIso.hom_inv_id_assoc _ _).symm)

variable [BraidedCategory D] (hF : IsBraidedOplax F) [IsCommComonObj M]
  [H₁ : IsIso (split F M M M)] [H₂ : IsIso (split F M (M ⊗ M) M)] [IsIso ε[F.obj M]]

/-- The deformation of the bimonoid `F (M ⊗ M)` given by a Drinfeld associator. -/
@[instance_reducible]
def bimonObj : BimonObj ((functor Φ F h).obj (of Φ M ⊗ of Φ M)) :=
  letI := comonObj Φ M hM
  have := isCommComonObj Φ M hM
  have := isIso_split Φ h M hM (X := of Φ M) (Y := of Φ M) H₁
  have := isIso_split Φ h M hM (X := of Φ M ⊗ of Φ M) (Y := of Φ M) H₂
  have := isIso_counit Φ h M hM
  coinvariantBimon (functor Φ F h) (of Φ M) (isBraidedOplax_functor Φ h hF)

/-- The constant terms of the structure maps of the deformation. -/
theorem isDeformation_bimonObj :
    letI := bimonObj Φ h M hM hF
    letI : BimonObj ((functor Φ F h).obj (of Φ M ⊗ of Φ M)).obj := coinvariantBimon F M hF
    Series.IsDeformation ((functor Φ F h).obj (of Φ M ⊗ of Φ M)) :=
  letI := bimonObj Φ h M hM hF
  letI : BimonObj ((functor Φ F h).obj (of Φ M ⊗ of Φ M)).obj := coinvariantBimon F M hF
  { one := coeff_one Φ h M hM
    mul := coeff_mul Φ h M hM
    counit := coeff_counit_tensor Φ h M hM
    comul := coeff_comul_tensor Φ h M hM }

/-- The opposite comultiplication of the deformation minus the comultiplication. -/
theorem exists_cobracket :
    letI := bimonObj Φ h M hM hF
    ∃ d : (functor Φ F h).obj (of Φ M ⊗ of Φ M) ⟶ _, (Polynomial.X : k[X]) • d =
        Δ[(functor Φ F h).obj (of Φ M ⊗ of Φ M)] ≫ (β_ _ _).hom - Δ ∧
      Series.Hom.coeff d 0 = coinvariantCobracket M F (t M M) := by
  let := comonObj Φ M hM
  have := isCommComonObj Φ M hM
  obtain ⟨p, hp, hp'⟩ := exists_braiding_braiding (of Φ M) (of Φ M)
  refine ⟨coinvariantCobracket (of Φ M) (functor Φ F h) p,
    smul_coinvariantCobracket (of Φ M) (functor Φ F h) (isBraidedOplax_functor Φ h hF) hp, ?_⟩
  rw [coinvariantCobracket, coeff_functor_map_δ, constantTerm_twistedComul Φ M hM hp']
  rfl

end Bimonoid

end Twisted

end FurtherTheorems.EtingofKazhdan

end
