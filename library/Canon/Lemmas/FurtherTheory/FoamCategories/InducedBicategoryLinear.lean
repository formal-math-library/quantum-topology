/-
Presented and induced bicategories are linear.
-/
import Canon.Bicategory.Presented
import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Canon.Lemmas.FoamCategories.InducedLinear

/-!
# Presented and induced bicategories are linear

A bicategory presented over `k` by generators and relations is `k`-linear
(`FurtherTheory.bicategoryLinear_presentedBicategory`), and so is the bicategory that a map of
objects into a `k`-linear one induces (`FurtherTheory.bicategoryLinear_inducedBicategory`).
-/

universe u

namespace FurtherTheory

open CategoryTheory CategoryTheory.Bicategory FoamCat PresentedBicategory

/-- A bicategory presented over `k` by generators and relations is `k`-linear. -/
theorem bicategoryLinear_presentedBicategory {L X G : Type*} (k : Type u) [CommRing k]
    (act : L → X → X) (reg : G → X) (dom cod : G → List L)
    (R : X → List L → List L → Set (PresentedBicategory.PreCell k L G)) :
    BicategoryLinear k (PresentedBicategory k act reg dom cod R) where
  whiskerLeft_add f _ _ η θ := Hom₂.whisker_add [] f.1 f.2 rfl rfl η θ
  whiskerLeft_smul f _ _ r η := Hom₂.whisker_smul [] f.1 f.2 rfl rfl r η
  add_whiskerRight η θ h :=
    Hom₂.whisker_add h.1 [] rfl (List.append_nil _) (List.append_nil _) η θ
  smul_whiskerRight r η h :=
    Hom₂.whisker_smul h.1 [] rfl (List.append_nil _) (List.append_nil _) r η

/-- The bicategory that a map of objects into a `k`-linear one induces is `k`-linear. -/
theorem bicategoryLinear_inducedBicategory {B C : Type*} [Bicategory C] (F : B → C)
    (k : Type u) [CommRing k] [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
    (hC : BicategoryLinear k C) :
    letI := InducedLinear.homPreadditive (F := F)
    letI := InducedLinear.homLinear (k := k) (F := F)
    BicategoryLinear k (InducedBicategory C F) :=
  letI := InducedLinear.homPreadditive (F := F)
  letI := InducedLinear.homLinear (k := k) (F := F)
  { whiskerLeft_add f _ _ η θ := InducedBicategory.hom₂_ext
      (hC.whiskerLeft_add f.hom η.hom θ.hom)
    whiskerLeft_smul f _ _ r η := InducedBicategory.hom₂_ext
      (hC.whiskerLeft_smul f.hom r η.hom)
    add_whiskerRight η θ h := InducedBicategory.hom₂_ext
      (hC.add_whiskerRight η.hom θ.hom h.hom)
    smul_whiskerRight r η h := InducedBicategory.hom₂_ext
      (hC.smul_whiskerRight r η.hom h.hom) }

end FurtherTheory
