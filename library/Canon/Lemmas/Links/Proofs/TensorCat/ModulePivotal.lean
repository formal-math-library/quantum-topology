import Canon.Lemmas.TensorCat.FreeMod.Pivotal
import Canon.Lemmas.TensorCat.PivotalFunctorDual
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.Lemmas.TensorCat.RightModBridge.Equivalence
import Canon.Published.TensorCategory.ModulePivotal

/-!
# The pivotal structure on modules and on retracts of free modules

Let `C` be a braided monoidal category with a twist `θ` and let `A` be a commutative algebra in `C`
with `θ_A = 𝟙`.  A pivotal structure on the modules over `A` is defined twice:

* `Published.TensorCategory.modulePivotal` is the pivotal structure on the category `RightMod A` of
  right `A`-modules, when every module has a dual;
* `TensorCat.ProjMod.pivotal` is the pivotal structure on the category `ProjMod A` of retracts of
  free `A`-modules, when every object of `C` has a dual.

In `RightMod A` the factor `A` of a free module `V ⊗ A` moves past another object by the braiding,
in `ProjMod A` by the inverse braiding.  So the right `A`-modules that are retracts of free modules
form the category `ProjMod (RevBraided.of A)` for the reverse braiding of `C`, and the inverse of
`θ` is a twist for it.  The monoidal functor `retractFunctor A` sends a retract of a free module to
the right module that it is.  We prove that it carries the pivotal structure
`TensorCat.ProjMod.pivotal` to the pivotal structure `Published.TensorCategory.modulePivotal`.  If
`A` is separable, this functor is an equivalence and the two pivotal structures are the same.

## Main results

* `retractFunctor`: the monoidal functor from the retracts of free modules to the right modules,
  with `toKaroubiRetractIso` and `retractFunctor_isEquivalence`.
* `retractFunctor_map_pivotalIso`: it carries one pivotal structure to the other.
* `revRetractFunctor_map_pivotalIso`: the same with the two braidings exchanged.
-/

open CategoryTheory MonoidalCategory BraidedCategory Limits Idempotents TensorCat
open TensorCat.RightMod Published.TensorCategory Published.Links.ModulePairing

namespace Published.Links.ModulePivotal

universe v₁ v₂ v₃ v u₁ u₂ u₃ u

/-! ### Pairings under monoidal functors -/

section MapPairing

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E]
  {K : Type u₃} [Category.{v₃} K] [MonoidalCategory K]

/-- The image of a pairing `X ⊗ Y ⟶ 𝟙` under a monoidal functor `F`, as a pairing
`F.obj X ⊗ F.obj Y ⟶ 𝟙`. -/
def mapPairing (F : D ⥤ E) [F.Monoidal] {X Y : D} (e : X ⊗ Y ⟶ 𝟙_ D) :
    F.obj X ⊗ F.obj Y ⟶ 𝟙_ E :=
  μ F X Y ≫ F.map e ≫ η F

/-- The image of a pairing restricted along two morphisms. -/
theorem mapPairing_tensorHom_comp (F : D ⥤ E) [F.Monoidal] {X X' Y Y' : D} (f : X' ⟶ X)
    (g : Y' ⟶ Y) (e : X ⊗ Y ⟶ 𝟙_ D) :
    mapPairing F ((f ⊗ₘ g) ≫ e) = (F.map f ⊗ₘ F.map g) ≫ mapPairing F e := by
  simp [mapPairing]

/-- The image of a pairing under a composite of monoidal functors. -/
theorem mapPairing_mapPairing (F : D ⥤ E) [F.Monoidal] (G : E ⥤ K) [G.Monoidal] {X Y : D}
    (e : X ⊗ Y ⟶ 𝟙_ D) : mapPairing G (mapPairing F e) = mapPairing (F ⋙ G) e := by
  simp [mapPairing]

/-- A monoidal isomorphism of functors carries the images of a pairing to each other. -/
theorem mapPairing_natural {F G : D ⥤ E} [F.Monoidal] [G.Monoidal] (τ : F ≅ G)
    [NatTrans.IsMonoidal τ.hom] {X Y : D} (e : X ⊗ Y ⟶ 𝟙_ D) :
    (τ.hom.app X ⊗ₘ τ.hom.app Y) ≫ mapPairing G e = mapPairing F e := by
  have h : τ.hom.app (𝟙_ D) ≫ η G = η F := by
    rw [← cancel_epi (ε F), Functor.Monoidal.ε_η, ← Category.assoc, NatTrans.IsMonoidal.unit,
      Functor.Monoidal.ε_η]
  rw [mapPairing, mapPairing, ← NatTrans.IsMonoidal.tensor_assoc, ← τ.hom.naturality_assoc, h]

end MapPairing

/-! ### Monoidal functors on the Karoubi envelope -/

section Karoubi

attribute [local instance] Karoubi.monoidalCategory Karoubi.functorExtensionMonoidal

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E]

/-- The image of a pairing of the Karoubi envelope that is cut from a pairing `e` of the underlying
objects, under a monoidal functor that extends `G`, is the image of `e` under `G` cut in the same
way. -/
theorem mapPairing_karoubi (F : Karoubi D ⥤ E) [F.Monoidal] (G : D ⥤ E) [G.Monoidal]
    (τ : toKaroubi D ⋙ F ≅ G) [NatTrans.IsMonoidal τ.hom] {P Q : Karoubi D}
    (e : P.X ⊗ Q.X ⟶ 𝟙_ D) (g : P ⊗ Q ⟶ 𝟙_ (Karoubi D)) (hg : g.f = (P.p ⊗ₘ Q.p) ≫ e) :
    mapPairing F g = ((F.map P.decompId_i ≫ τ.hom.app P.X) ⊗ₘ
      (F.map Q.decompId_i ≫ τ.hom.app Q.X)) ≫ mapPairing G e := by
  have h : g = (P.decompId_i ⊗ₘ Q.decompId_i) ≫ mapPairing (toKaroubi D) e := by
    refine Karoubi.Hom.ext (hg.trans ?_)
    change _ = (P.p ⊗ₘ Q.p) ≫ 𝟙 (P.X ⊗ Q.X) ≫ e ≫ 𝟙 (𝟙_ D)
    rw [Category.id_comp, Category.comp_id]
  rw [h, mapPairing_tensorHom_comp, mapPairing_mapPairing, ← mapPairing_natural τ,
    ← tensorHom_comp_tensorHom_assoc]

variable (G : D ⥤ E) [G.Monoidal]

/-- The extension of a functor to the Karoubi envelopes restricts to the functor. -/
def toKaroubiExtensionIso :
    toKaroubi D ⋙ (functorExtension₂ D E).obj G ≅ G ⋙ toKaroubi E :=
  (functorExtension₂CompWhiskeringLeftToKaroubiIso D E).app G

/-- The extension of a monoidal functor to the Karoubi envelopes restricts to it monoidally. -/
instance isMonoidal_toKaroubiExtensionIso :
    NatTrans.IsMonoidal (toKaroubiExtensionIso G).hom where
  unit := by
    refine Karoubi.Hom.ext ?_
    change (Functor.LaxMonoidal.ε G ≫ G.map (𝟙 (𝟙_ D))) ≫ 𝟙 _ = 𝟙 (𝟙_ E) ≫ Functor.LaxMonoidal.ε G
    simp
  tensor X Y := by
    refine Karoubi.Hom.ext ?_
    change (((G.map (𝟙 X) ⊗ₘ G.map (𝟙 Y)) ≫ Functor.LaxMonoidal.μ G X Y) ≫ G.map (𝟙 (X ⊗ Y))) ≫
      𝟙 _ = (𝟙 (G.obj X) ⊗ₘ 𝟙 (G.obj Y)) ≫ 𝟙 (G.obj X ⊗ G.obj Y) ≫ Functor.LaxMonoidal.μ G X Y
    simp

variable [IsIdempotentComplete E]

/-- The embedding of a category into its Karoubi envelope is monoidal, as part of an equivalence. -/
instance : (toKaroubiEquivalence E).functor.Monoidal :=
  inferInstanceAs (toKaroubi E).Monoidal

/-- The functor from the Karoubi envelope that splits the idempotents is monoidal. -/
noncomputable instance : (toKaroubiEquivalence E).inverse.Monoidal :=
  (toKaroubiEquivalence E).inverseMonoidal

/-- A category in which idempotents split is monoidally equivalent to its Karoubi envelope. -/
instance : (toKaroubiEquivalence E).IsMonoidal where
  leftAdjoint_ε := rfl
  leftAdjoint_μ _ _ := rfl

/-- The extension of a monoidal functor to a functor from the Karoubi envelope to a category in
which idempotents split is monoidal. -/
noncomputable instance : ((functorExtension D E).obj G).Monoidal :=
  inferInstanceAs ((functorExtension₂ D E).obj G ⋙ (toKaroubiEquivalence E).inverse).Monoidal

/-- An object of a category in which idempotents split is the image of the identity idempotent. -/
noncomputable def toKaroubiInverseIso (E : Type u₂) [Category.{v₂} E] [IsIdempotentComplete E] :
    toKaroubi E ⋙ (toKaroubiEquivalence E).inverse ≅ 𝟭 E :=
  (toKaroubiEquivalence E).unitIso.symm

/-- Splitting the identity idempotents is monoidal. -/
instance : NatTrans.IsMonoidal (toKaroubiInverseIso E).hom := by
  have h : NatTrans.IsMonoidal (toKaroubiEquivalence E).unitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (toKaroubiEquivalence E).unit)
  exact inferInstanceAs (NatTrans.IsMonoidal (toKaroubiEquivalence E).unitIso.inv)

/-- The extension of a functor to the Karoubi envelope restricts to the functor. -/
noncomputable def toKaroubiFunctorExtensionIso :
    toKaroubi D ⋙ (functorExtension D E).obj G ≅ G :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (toKaroubiExtensionIso G) (toKaroubiEquivalence E).inverse ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G (toKaroubiInverseIso E) ≪≫
    Functor.rightUnitor _

/-- The extension of a monoidal functor to the Karoubi envelope restricts to it monoidally. -/
instance : NatTrans.IsMonoidal (toKaroubiFunctorExtensionIso G).hom :=
  inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator (toKaroubi D) ((functorExtension₂ D E).obj G)
        (toKaroubiEquivalence E).inverse).inv ≫
      Functor.whiskerRight (toKaroubiExtensionIso G).hom (toKaroubiEquivalence E).inverse ≫
      (Functor.associator G (toKaroubi E) (toKaroubiEquivalence E).inverse).hom ≫
      Functor.whiskerLeft G (toKaroubiInverseIso E).hom ≫ G.rightUnitor.hom))

end Karoubi

/-! ### Pairings of free modules -/

section Free

open scoped MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A : C} [MonObj A] [IsCommMonObj A]

/-- The pairing of free right modules given by a pairing `e` of their generating objects, on the
generators. -/
theorem freeGen_mapPairing {X Y : C} (e : X ⊗ Y ⟶ 𝟙_ C) :
    freeGen A X Y ≫ (mapPairing (freeFunctor A)
      (FreeMod.inc e : (FreeMod.of (RevBraided.of X) : FreeMod (RevBraided.of A)) ⊗
        FreeMod.of (RevBraided.of Y) ⟶ 𝟙_ (FreeMod (RevBraided.of A)))).1 = e ≫ η[A] := by
  have h : (e ≫ FreeMod.unit A (𝟙_ C)) ≫ (λ_ A).hom = e ≫ η[A] := by
    rw [Category.assoc, unit_comp_leftUnitor]
  refine Eq.trans ?_ h
  refine Eq.trans ?_ (congrArg (· ≫ (λ_ A).hom) (unit_freeMap (e ≫ FreeMod.unit A (𝟙_ C))))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact (Category.assoc _ _ _).symm.trans (congrArg
    (· ≫ (freeMap (e ≫ FreeMod.unit A (𝟙_ C))).1 ≫ (λ_ A).hom) (freeGen_freeTensorIso X Y))

variable (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A)

/-- The twisted pairing of free modules, on the generators. -/
theorem freeGen_twistedModulePairing {X Y : C} (f : free A Y ⊗ free A X ⟶ 𝟙_ (RightMod A)) :
    freeGen A X Y ≫ (twistedModulePairing θ hθ hA f).1 =
      X ◁ θ.hom.app Y ≫ (β_ X Y).hom ≫ freeGen A Y X ≫ f.1 := by
  have key : ∀ (t : Y ⟶ Y) (t' : Y ⊗ A ⟶ Y ⊗ A) (e : (Y ⊗ A) ⊗ (X ⊗ A) ⟶ A),
      FreeMod.unit A Y ≫ t' = t ≫ FreeMod.unit A Y →
      (FreeMod.unit A X ⊗ₘ FreeMod.unit A Y) ≫ (X ⊗ A) ◁ t' ≫ (β_ (X ⊗ A) (Y ⊗ A)).hom ≫ e =
      X ◁ t ≫ (β_ X Y).hom ≫ (FreeMod.unit A Y ⊗ₘ FreeMod.unit A X) ≫ e := by
    intro t t' e h
    rw [tensorHom_comp_whiskerLeft_assoc, h, braiding_naturality_assoc,
      ← whiskerRight_comp_tensorHom_assoc, braiding_naturality_right_assoc]
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·)
    (pairing_twistedModulePairing θ hθ hA f)) ((key _ _ (pairing f)
      (θ.hom.naturality (FreeMod.unit A Y))).trans ?_))
  exact congrArg (fun t => X ◁ θ.hom.app Y ≫ (β_ X Y).hom ≫ t) (Category.assoc _ _ _).symm

/-- The twisted pairing is natural in the module that is moved to the back. -/
theorem twistedModulePairing_whiskerRight {M N N' : RightMod A} (g : N' ⟶ N)
    (f : N ⊗ M ⟶ 𝟙_ (RightMod A)) :
    twistedModulePairing θ hθ hA (g ▷ M ≫ f) = M ◁ g ≫ twistedModulePairing θ hθ hA f := by
  conv_lhs => rw [← twistedModulePairing_twistedModulePairing θ hθ hA f,
    ← twistedModulePairing_whiskerLeft, twistedModulePairing_twistedModulePairing]

/-- The twisted pairing is natural in both modules. -/
theorem twistedModulePairing_tensorHom {M M' N N' : RightMod A} (g : N' ⟶ N) (h : M' ⟶ M)
    (f : N ⊗ M ⟶ 𝟙_ (RightMod A)) :
    twistedModulePairing θ hθ hA ((g ⊗ₘ h) ≫ f) =
      (h ⊗ₘ g) ≫ twistedModulePairing θ hθ hA f := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, twistedModulePairing_whiskerRight,
    twistedModulePairing_whiskerLeft, tensorHom_def', Category.assoc]

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [MonObj A] [IsCommMonObj A] in
include hθ hA in
/-- For morphisms to an object with trivial twist, the twist of `Y` followed by the braiding is the
inverse twist of `X` followed by the inverse braiding. -/
theorem twist_comp_braiding {X Y : C} (g : Y ⊗ X ⟶ A) :
    X ◁ θ.hom.app Y ≫ (β_ X Y).hom ≫ g = θ.inv.app X ▷ Y ≫ (β_ Y X).inv ≫ g := by
  have h := θ.hom.naturality g
  rw [hA] at h
  have key : ∀ (s : X ⟶ X) (s' : X ⟶ X) (t : Y ⟶ Y) (r : Y ⊗ X ⟶ Y ⊗ X), s' ≫ s = 𝟙 X →
      r = (β_ Y X).hom ≫ (β_ X Y).hom ≫ (t ⊗ₘ s) → r ≫ g = g →
      X ◁ t ≫ (β_ X Y).hom ≫ g = s' ▷ Y ≫ (β_ Y X).inv ≫ g := by
    intro s s' t r hs hr hg
    conv_rhs => rw [← hg, hr]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← braiding_naturality_assoc, ← id_tensorHom, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, hs, Category.id_comp]
  exact key (θ.hom.app X) (θ.inv.app X) (θ.hom.app Y) (θ.hom.app (Y ⊗ X))
    (Iso.inv_hom_id_app θ X) (hθ Y X) (h.symm.trans (Category.comp_id g))

/-- The twisted pairing of the pairing of free right modules given by a pairing `e` of their
generating objects is given by `e` twisted for the reverse braiding. -/
theorem twistedModulePairing_mapPairing_free {X Y : C} (e : Y ⊗ X ⟶ 𝟙_ C) :
    twistedModulePairing θ hθ hA (mapPairing (freeFunctor A)
      (FreeMod.inc e : (FreeMod.of (RevBraided.of Y) : FreeMod (RevBraided.of A)) ⊗
        FreeMod.of (RevBraided.of X) ⟶ 𝟙_ (FreeMod (RevBraided.of A)))) =
      mapPairing (freeFunctor A)
        (FreeMod.inc (θ.inv.app X ▷ Y ≫ (β_ Y X).inv ≫ e) :
          (FreeMod.of (RevBraided.of X) : FreeMod (RevBraided.of A)) ⊗
            FreeMod.of (RevBraided.of Y) ⟶ 𝟙_ (FreeMod (RevBraided.of A))) := by
  refine freeTensor_hom_ext ?_
  refine (freeGen_twistedModulePairing θ hθ hA _).trans
    (Eq.trans ?_ (freeGen_mapPairing (A := A) (θ.inv.app X ▷ Y ≫ (β_ Y X).inv ≫ e)).symm)
  refine (congrArg (fun t => X ◁ θ.hom.app Y ≫ (β_ X Y).hom ≫ t)
    (freeGen_mapPairing (A := A) e)).trans ((twist_comp_braiding θ hθ hA (e ≫ η[A])).trans ?_)
  rw [Category.assoc, Category.assoc]

end Free

/-! ### Retracts of free modules as right modules -/

section Retract

attribute [local instance] Karoubi.monoidalCategory Karoubi.functorExtensionMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]

/-- Idempotents split among the right modules over an algebra of a monoidal category with
coequalizers. -/
theorem isIdempotentComplete_rightMod (A : C) [MonObj A] : IsIdempotentComplete (RightMod A) := by
  have : IsIdempotentComplete C := ⟨fun X p hp =>
    ⟨coequalizer (𝟙 X) p, coequalizer.desc p (by rw [hp, Category.id_comp]),
      coequalizer.π (𝟙 X) p, coequalizer.hom_ext (by
        rw [coequalizer.π_desc_assoc, ← coequalizer.condition, Category.id_comp,
          Category.comp_id]), coequalizer.π_desc _ _⟩⟩
  exact isIdempotentComplete

attribute [local instance] isIdempotentComplete_rightMod

variable [BraidedCategory C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

section Functor

variable (A : C) [MonObj A] [IsCommMonObj A]

/-- The functor that sends a retract of a free module, as an object of the idempotent completion of
the category of free modules for the reverse braiding, to the right module that it is: the image of
the idempotent endomorphism of the free right module. -/
noncomputable def retractFunctor : ProjMod (RevBraided.of A) ⥤ RightMod A :=
  (functorExtension (FreeMod (RevBraided.of A)) (RightMod A)).obj (freeFunctor A)

/-- The functor from the retracts of free modules to right modules is monoidal. -/
noncomputable instance : (retractFunctor A).Monoidal :=
  inferInstanceAs
    ((functorExtension (FreeMod (RevBraided.of A)) (RightMod A)).obj (freeFunctor A)).Monoidal

/-- On free modules the functor from the retracts of free modules to right modules is the free
module functor. -/
noncomputable def toKaroubiRetractIso :
    toKaroubi (FreeMod (RevBraided.of A)) ⋙ retractFunctor A ≅ freeFunctor A :=
  toKaroubiFunctorExtensionIso (freeFunctor A)

/-- On free modules the functor from the retracts of free modules to right modules is the free
module functor, monoidally. -/
instance : NatTrans.IsMonoidal (toKaroubiRetractIso A).hom :=
  inferInstanceAs (NatTrans.IsMonoidal (toKaroubiFunctorExtensionIso (freeFunctor A)).hom)

omit [BraidedCategory C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsCommMonObj A] in
variable {A} in
/-- Over a separable algebra every right module is a retract of a free module: the functor from the
retracts of free modules to right modules is an equivalence. -/
theorem retractFunctor_isEquivalence (hA : IsSeparableAlgebra A) :
    (retractFunctor A).IsEquivalence := by
  have : ((functorExtension₂ (FreeMod (RevBraided.of A)) (RightMod A)).obj
      (freeFunctor A)).IsEquivalence :=
    { faithful := functorExtension₂_obj_faithful (freeFunctor A)
      full := functorExtension₂_obj_full (freeFunctor A)
      essSurj := functorExtension₂_obj_essSurj (freeFunctor A) fun M => by
        obtain ⟨i, p, h⟩ := exists_retract_free hA M
        exact ⟨FreeMod.of (RevBraided.of M.X), i, p, h⟩ }
  exact inferInstanceAs ((functorExtension₂ (FreeMod (RevBraided.of A)) (RightMod A)).obj
    (freeFunctor A) ⋙ (toKaroubiEquivalence (RightMod A)).inverse).IsEquivalence

end Functor

variable {A : C} [MonObj A] [IsCommMonObj A]
  (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A)

/-- The twisted pairing of the pairing of two retracts of free modules given by a pairing `e` of the
generating objects is given by `e` twisted for the reverse braiding. -/
theorem twistedModulePairing_mapPairing {P Q : ProjMod (RevBraided.of A)}
    (e : Q.X.obj ⊗ P.X.obj ⟶ 𝟙_ (RevBraided C)) (g : Q ⊗ P ⟶ 𝟙_ (ProjMod (RevBraided.of A)))
    (g' : P ⊗ Q ⟶ 𝟙_ (ProjMod (RevBraided.of A))) (hg : g.f = (Q.p ⊗ₘ P.p) ≫ FreeMod.inc e)
    (hg' : g'.f = (P.p ⊗ₘ Q.p) ≫ FreeMod.inc
      ((RevBraided.twist θ).hom.app P.X.obj ▷ Q.X.obj ≫ (β_ P.X.obj Q.X.obj).hom ≫ e)) :
    twistedModulePairing θ hθ hA (mapPairing (retractFunctor A) g) =
      mapPairing (retractFunctor A) g' := by
  refine (congrArg (twistedModulePairing θ hθ hA)
    (mapPairing_karoubi _ _ (toKaroubiRetractIso A) _ g hg)).trans ?_
  refine (twistedModulePairing_tensorHom θ hθ hA _ _ _).trans (Eq.trans ?_
    (mapPairing_karoubi _ _ (toKaroubiRetractIso A) _ g' hg').symm)
  exact congrArg (_ ≫ ·) (twistedModulePairing_mapPairing_free θ hθ hA e)

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The inverse of a twist is a twist for the reverse braiding. -/
theorem isTwist_revTwist {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) : IsTwist (RevBraided.twist θ) :=
  hθ.symm_reverseBraiding

omit [HasCoequalizers C] [MonoidalCategory C] [BraidedCategory C] in
/-- The inverse of an automorphism of the identity functor that is trivial on `A` is trivial on
`A`. -/
theorem revTwist_app {θ : 𝟭 C ≅ 𝟭 C} (hA : θ.hom.app A = 𝟙 A) :
    (RevBraided.twist θ).hom.app (RevBraided.of A) = 𝟙 (RevBraided.of A) := by
  have h : θ.hom.app A ≫ θ.inv.app A = 𝟙 A := Iso.hom_inv_id_app θ A
  rw [hA] at h
  exact (Category.id_comp _).symm.trans h

section Pivotal

variable [RightRigidCategory C] [RightRigidCategory (RightMod A)]

/-- The functor from the retracts of free modules to right modules is pivotal: it carries both
evaluations of a dual to each other. -/
theorem isPivotalFunctor_retractFunctor :
    @IsPivotalFunctor (ProjMod (RevBraided.of A)) _ _ _
      (ProjMod.pivotal (isTwist_revTwist hθ) (revTwist_app hA)) (RightMod A) _ _ _
      (modulePivotal θ hθ hA) (retractFunctor A) _ := by
  intro P
  refine ⟨(mapRightDualIso (retractFunctor A) P).hom,
    mapRightDualIso_hom_evaluation (retractFunctor A) P, ?_⟩
  refine (congrArg ((retractFunctor A).obj P ◁ (mapRightDualIso (retractFunctor A) P).hom ≫ ·)
    (moduleDoubleDualIso_evaluation θ hθ hA ((retractFunctor A).obj P)
      (((retractFunctor A).obj P)ᘁ) ((((retractFunctor A).obj P)ᘁ)ᘁ))).trans ?_
  rw [← twistedModulePairing_whiskerRight, mapRightDualIso_hom_evaluation]
  refine twistedModulePairing_mapPairing θ hθ hA (ε_ P.X.obj (P.X.objᘁ)) (ε_ P (Pᘁ)) _ rfl ?_
  exact congrArg Karoubi.Hom.f (PivotalCategoryB.isoOfLeftDualPairing_hom_evaluation
    (Karoubi.leftDualPairing (FreeMod.twistedPairing (RevBraided.twist θ))
      (fun f => FreeMod.matesAgree_twistedPairing (isTwist_revTwist hθ) (revTwist_app hA) f) P))

/-- **The pivotal structures on modules agree.**  Let `C` be a braided monoidal category with duals
and a twist `θ`, and let `A` be a commutative algebra in `C` with `θ_A = 𝟙` such that right
`A`-modules have duals.  The functor `retractFunctor A` carries the isomorphism `P ≅ P**` of the
pivotal structure `TensorCat.ProjMod.pivotal` on the retracts of free modules, for the reverse
braiding and the inverse of `θ`, to the isomorphism `M ≅ M**` of the pivotal structure
`Published.TensorCategory.modulePivotal` on right modules, where `M` is the image of `P` and the
images of duals are identified with the duals of images. -/
theorem retractFunctor_map_pivotalIso (P : ProjMod (RevBraided.of A)) :
    (retractFunctor A).map ((ProjMod.pivotal (isTwist_revTwist hθ)
        (revTwist_app hA)).pivotalIso P).hom ≫ (mapDoubleDualIso (retractFunctor A) P).hom =
      ((modulePivotal θ hθ hA).pivotalIso ((retractFunctor A).obj P)).hom :=
  letI := ProjMod.pivotal (isTwist_revTwist hθ) (revTwist_app hA)
  letI := modulePivotal θ hθ hA
  isPivotalFunctor_iff.1 (isPivotalFunctor_retractFunctor θ hθ hA) P

end Pivotal

/-! ### The reverse braiding -/

variable (A) in
/-- The functor that sends a retract of a free module to the right module that it is for the reverse
braiding. -/
noncomputable def revRetractFunctor : ProjMod A ⥤ RightMod (RevBraided.of A) :=
  retractFunctor (RevBraided.of A)

/-- The functor from the retracts of free modules to right modules for the reverse braiding is
monoidal. -/
noncomputable instance : (revRetractFunctor A).Monoidal :=
  inferInstanceAs (retractFunctor (RevBraided.of A)).Monoidal

/-- **The pivotal structures on modules agree.**  As the reverse of the reverse braiding is the
braiding, the functor `revRetractFunctor A` carries the pivotal structure
`TensorCat.ProjMod.pivotal` on the retracts of free `A`-modules to the pivotal structure
`Published.TensorCategory.modulePivotal` on the right `A`-modules for the reverse braiding and the
inverse of `θ`. -/
theorem revRetractFunctor_map_pivotalIso [RightRigidCategory C]
    [RightRigidCategory (RightMod (RevBraided.of A))] (P : ProjMod A) :
    (revRetractFunctor A).map ((ProjMod.pivotal hθ hA).pivotalIso P).hom ≫
        (mapDoubleDualIso (revRetractFunctor A) P).hom =
      ((modulePivotal (RevBraided.twist θ) (isTwist_revTwist hθ) (revTwist_app hA)).pivotalIso
        ((revRetractFunctor A).obj P)).hom :=
  retractFunctor_map_pivotalIso (C := RevBraided C) (RevBraided.twist θ) (isTwist_revTwist hθ)
    (revTwist_app hA) P

end Retract

end Published.Links.ModulePivotal
