/-
The stages of the halves of the Kirby colour, as functors of the colours of the other components.
-/
import Canon.FoamCategories.Kirby.ColouredExtension
import Canon.Lemmas.FoamCategories.Indization.Linear
import Canon.FoamCategories.Kirby.KirbyColour
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Stages of the Kirby colour, with parameters

Let a functor of one colour and a parameter restrict on tensor powers to a functor with values in
a linear category.  The maps into it from the stages of a half `ω_m` of the Kirby colour are
natural in the parameter and jointly epimorphic.  So linear relations between maps of parameters
pass from the tensor powers to `ω_m`.

## Main definitions

* `FoamCat.symPowerIncl`, `FoamCat.symPowerProj`: a symmetric power as a summand.
* `FoamCat.kirbyStage`: the map from a stage.

## Main results

* `FoamCat.kirbyStage_hom_ext`: the stages are jointly epimorphic.
* `FoamCat.kirby_map_eq_smul_add`: linearity in the parameter.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

namespace FoamCat

section

variable {k : Type} [Field k] [CharZero k]

/-- The transition maps of the Kirby systems. -/
theorem kirbySystem_map_succ (m i : ℕ)
    (h : -((m + 2 * i : ℕ) : ℤ) - -((m + 2 * (i + 1) : ℕ) : ℤ) = 2) :
    (kirbySystem k m).map (homOfLE (Nat.le_succ i)) = symPowerStep (m + 2 * i) h :=
  Functor.ofSequence_map_homOfLE_succ
    (fun j : ℕ => symPowerStep (k := k) (t := -((m + 2 * j : ℕ) : ℤ))
      (s := -((m + 2 * (j + 1) : ℕ) : ℤ)) (m + 2 * j) (by push_cast; ring)) i

/-- The symmetric power as a summand of the tensor power. -/
abbrev symPowerIncl (t : ℤ) (n : ℕ) :
    symPower k t n ⟶ (toKaroubi _).obj ((Mat_.embedding _).obj (ShiftedDottedTL.obj k t n)) :=
  Karoubi.decompId_i (symPower k t n)

/-- The projection of the tensor power to the symmetric power. -/
abbrev symPowerProj (t : ℤ) (n : ℕ) :
    (toKaroubi _).obj ((Mat_.embedding _).obj (ShiftedDottedTL.obj k t n)) ⟶ symPower k t n :=
  Karoubi.decompId_p (symPower k t n)

/-- Passing from one symmetric power to another through the tensor powers. -/
theorem map_proj_comp_map_incl {C E : Type*} [Category C] [Category E]
    {F : ShiftedDottedTL k ⥤ C} (Y : C ⥤ E) {H : Karoubi (AnnularBarNatan k) ⥤ E}
    (a : (Mat_.embedding (ShiftedDottedTL k) ⋙ toKaroubi _) ⋙ H ≅ F ⋙ Y) (t : ℤ) (n : ℕ) :
    a.inv.app (ShiftedDottedTL.obj k t n) ≫ H.map (symPowerProj t n) ≫
        H.map (symPowerIncl t n) ≫ a.hom.app (ShiftedDottedTL.obj k t n) =
      Y.map (F.map (dottedSymmetrizer k t n)) := by
  rw [← H.map_comp_assoc, show symPowerProj t n ≫ symPowerIncl t n =
    ((Mat_.embedding (ShiftedDottedTL k) ⋙ toKaroubi _)).map (dottedSymmetrizer k t n) from
      (Karoubi.decomp_p (symPower k t n)).symm]
  change a.inv.app _ ≫ ((Mat_.embedding _ ⋙ toKaroubi _) ⋙ H).map _ ≫ a.hom.app _ = _
  rw [a.hom.naturality, Iso.inv_hom_id_app_assoc]
  rfl

end

variable {k : Type} [Field k] [CharZero k] {J : Type*} [Category J] {D : Type 1} [Category.{0} D]
  {G G' : ShiftedDottedTL k ⥤ J ⥤ D} {Θ Θ' : AnnularColour k ⥤ J ⥤ Ind D}
  (α : colourEmbedding k ⋙ Θ ≅ G ⋙ (Functor.whiskeringRight _ _ _).obj Ind.yoneda)
  (α' : colourEmbedding k ⋙ Θ' ≅ G' ⋙ (Functor.whiskeringRight _ _ _).obj Ind.yoneda)

/-- The tensor power of the `j`-th stage of `ω_m`. -/
abbrev stagePower (k : Type) [CommRing k] (m j : ℕ) : ShiftedDottedTL k :=
  ShiftedDottedTL.obj k (-((m + 2 * j : ℕ) : ℤ)) (m + 2 * j)

/-- A tensor power mapped onto its symmetric power and then to the colour `ω_m`. -/
def stageProjection (m j : ℕ) :
    (colourEmbedding k).obj (stagePower k m j) ⟶ kirbyColourPart k m :=
  Ind.yoneda.map (symPowerProj (-((m + 2 * j : ℕ) : ℤ)) (m + 2 * j)) ≫
    colimit.ι (kirbySystem k m ⋙ Ind.yoneda) j

/-- The map from the `j`-th stage to the value at `ω_m`, natural in the parameter. -/
def kirbyStage (m j : ℕ) : G.obj (stagePower k m j) ⋙ Ind.yoneda ⟶ Θ.obj (kirbyColourPart k m) :=
  α.inv.app _ ≫ Θ.map (stageProjection m j)

/-- The map from a stage, through the stage of the system. -/
theorem kirbyStage_app_comp (m j : ℕ) (x : J) {Z : Ind D}
    (f : (Θ.obj (kirbyColourPart k m)).obj x ⟶ Z) :
    (kirbyStage α m j).app x ≫ f = (α.inv.app (stagePower k m j)).app x ≫
      (Ind.yoneda ⋙ Θ ⋙ (evaluation _ _).obj x).map
        (symPowerProj (-((m + 2 * j : ℕ) : ℤ)) (m + 2 * j)) ≫
      ((Θ ⋙ (evaluation _ _).obj x).mapCocone
        (colimit.cocone (kirbySystem k m ⋙ Ind.yoneda))).ι.app j ≫ f := by
  refine Eq.trans (congrArg (fun e => ((α.inv.app (stagePower k m j)).app x ≫ e) ≫ f)
    ((Θ ⋙ (evaluation J (Ind D)).obj x).map_comp _ _)) ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- The stages are jointly epimorphic. -/
theorem kirbyStage_hom_ext [PreservesColimitsOfShape ℕ Θ] {m : ℕ} {x : J}
    {Z : Ind D} {f g : (Θ.obj (kirbyColourPart k m)).obj x ⟶ Z}
    (h : ∀ j, (kirbyStage α m j).app x ≫ f = (kirbyStage α m j).app x ≫ g) : f = g := by
  refine (isColimitOfPreserves (Θ ⋙ (evaluation _ _).obj x)
    (colimit.isColimit (kirbySystem k m ⋙ Ind.yoneda))).hom_ext fun j => ?_
  let H := Ind.yoneda ⋙ Θ ⋙ (evaluation J (Ind D)).obj x
  let p := symPowerProj (k := k) (-((m + 2 * j : ℕ) : ℤ)) (m + 2 * j)
  have : IsSplitEpi p :=
    ⟨⟨⟨symPowerIncl _ _, (Karoubi.decompId (symPower k _ _)).symm⟩⟩⟩
  have : IsSplitEpi (H.map p) := inferInstance
  refine (cancel_epi (H.map p)).1 ?_
  have hj := h j
  rw [kirbyStage_app_comp, kirbyStage_app_comp] at hj
  exact (cancel_epi ((α.inv.app (stagePower k m j)).app x)).1 hj

variable [Preadditive D] [Linear k D] [PreservesColimitsOfShape ℕ Θ]

include α in
/-- A linear relation of maps of parameters on all tensor powers holds at `ω_m`. -/
theorem kirby_map_eq_smul_add {x y : J} (φ φ₁ φ₂ : x ⟶ y) (c : k)
    (h : ∀ z, (G.obj z).map φ = c • (G.obj z).map φ₁ + (G.obj z).map φ₂) (m : ℕ) :
    (Θ.obj (kirbyColourPart k m)).map φ =
      c • (Θ.obj (kirbyColourPart k m)).map φ₁ + (Θ.obj (kirbyColourPart k m)).map φ₂ := by
  have := Indization.yoneda_additive (A := D)
  have := Indization.yoneda_linear (k := k) (A := D)
  refine kirbyStage_hom_ext α fun j => ?_
  simp only [Preadditive.comp_add, Linear.comp_smul, ← NatTrans.naturality, Functor.comp_map,
    ← Linear.smul_comp, ← Preadditive.add_comp, ← Functor.map_smul, ← Functor.map_add, h]

end FoamCat
