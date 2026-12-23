/-
Products of the parts of objects over Segal's category.
-/
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal
import Canon.Lemmas.HigherFusion.Pants.JointLifts

/-!
# Products of parts

Let `T` be a transformation from a diagram `Y` of categories over `Γ` to one with the Segal
condition, which therefore makes the category at `⟨1⟩` symmetric monoidal. The image of an object
over `⟨m⟩` is then the tensor product of those of its parts, naturally in the object and in `m`.

## Main definitions and results

* `HigherFusion.Pants.partsIso T hQ s X`: the comparison.
* `HigherFusion.Pants.partsIso_natural`, `HigherFusion.Pants.partsIso_assoc`,
  `HigherFusion.Pants.partsIso_braiding`
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.Prod Simplicial
open HigherCat HigherCat.SegalDiagram

noncomputable section

namespace HigherFusion.Pants

variable {Y Q : SegalGamma ⥤ Cat.{v, u}} (T : Y ⟶ Q) (hQ : SegalDiagram Q) {m n : ℕ}

/-- The image of a part is the part of the image. -/
def imageIso {k : ℕ} (α : @Quiver.Hom SegalGamma _ m k) :
    gammaPr Y α ⋙ (T.app k).toFunctor ≅ (T.app m).toFunctor ⋙ gammaPr Q α :=
  eqToIso (congrArg Cat.Hom.toFunctor (T.naturality α))

/-- The image of a part. -/
abbrev imagePart (α : @Quiver.Hom SegalGamma _ m (1 : ℕ)) (X : gammaLevel Y m) : gammaLevel Q 1 :=
  (T.app (1 : ℕ)).toFunctor.obj ((gammaPr Y α).obj X)

variable {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)}

/-- **The image of a union is the tensor product** of those of its parts. -/
def partsIso (s : GammaSplit a b c) (X : gammaLevel Y m) :
    hQ.tensorFunctor.obj (imagePart T a X, imagePart T b X) ≅ imagePart T c X :=
  hQ.foldIso s ((imageIso T a).app X) ((imageIso T b).app X) ≪≫ ((imageIso T c).app X).symm

/-- A morphism from the union of parts, on one part. -/
def imagePartMap {φ : @Quiver.Hom SegalGamma _ m n} {X : gammaLevel Y m} {Z : gammaLevel Y n}
    (ε : (gammaPr Y φ).obj X ⟶ Z) (α : @Quiver.Hom SegalGamma _ n (1 : ℕ)) :
    imagePart T (φ ≫ α) X ⟶ imagePart T α Z :=
  (T.app (1 : ℕ)).toFunctor.map (((cmp φ α rfl).app X).hom ≫ (gammaPr Y α).map ε)

theorem imagePartMap_comp_imageIso {φ : @Quiver.Hom SegalGamma _ m n} {X : gammaLevel Y m}
    {Z : gammaLevel Y n} (ε : (gammaPr Y φ).obj X ⟶ Z) (α : @Quiver.Hom SegalGamma _ n (1 : ℕ)) :
    imagePartMap T ε α ≫ ((imageIso T α).app Z).hom =
      ((imageIso T (φ ≫ α)).app X).hom ≫ ((cmp φ α rfl).app ((T.app m).toFunctor.obj X)).hom ≫
        (gammaPr Q α).map (((imageIso T φ).app X).inv ≫ (T.app n).toFunctor.map ε) := by
  have h₁ : (T.app (1 : ℕ)).toFunctor.map ((gammaPr Y α).map ε) ≫ ((imageIso T α).app Z).hom =
      ((imageIso T α).app ((gammaPr Y φ).obj X)).hom ≫
        (gammaPr Q α).map ((T.app n).toFunctor.map ε) := (imageIso T α).hom.naturality ε
  have h₂ : (T.app (1 : ℕ)).toFunctor.map ((cmp φ α rfl).app X).hom ≫
      ((imageIso T α).app ((gammaPr Y φ).obj X)).hom = ((imageIso T (φ ≫ α)).app X).hom ≫
        ((cmp φ α rfl).app ((T.app m).toFunctor.obj X)).hom ≫
          (gammaPr Q α).map ((imageIso T φ).app X).inv := by
    simp only [imageIso, SegalDiagram.cmp, Iso.app_hom, Iso.app_inv, eqToIso.hom, eqToIso.inv,
      eqToHom_app, eqToHom_map, eqToHom_trans]
  rw [imagePartMap, Functor.map_comp, Category.assoc, h₁, ← Category.assoc, h₂, Functor.map_comp]
  simp only [Category.assoc]

/-- **These comparisons are natural.** -/
theorem partsIso_natural {φ : @Quiver.Hom SegalGamma _ m n} {X : gammaLevel Y m}
    {Z : gammaLevel Y n} (ε : (gammaPr Y φ).obj X ⟶ Z) {a b c : @Quiver.Hom SegalGamma _ n (1 : ℕ)}
    (s : GammaSplit a b c) (s' : GammaSplit (φ ≫ a) (φ ≫ b) (φ ≫ c)) :
    (partsIso T hQ s' X).hom ≫ imagePartMap T ε c =
      hQ.tensorFunctor.map (imagePartMap T ε a ×ₘ imagePartMap T ε b) ≫
        (partsIso T hQ s Z).hom := by
  rw [← cancel_mono ((imageIso T c).app Z).hom]
  simp only [partsIso, Iso.trans_hom, Iso.symm_hom, foldIso, asIso_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [imagePartMap_comp_imageIso, Iso.inv_hom_id_assoc, hQ.map_comp_fold,
    imagePartMap_comp_imageIso,
    imagePartMap_comp_imageIso, ← Category.assoc (hQ.fold s' _ _), hQ.fold_comp s φ rfl rfl rfl s',
    hQ.fold_comp_map]
  simp only [Category.assoc]

variable {ab bc abc : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (X : gammaLevel Y m)

theorem partsIso_assoc (s₁ : GammaSplit a b ab) (s₂ : GammaSplit ab c abc) (s₃ : GammaSplit b c bc)
    (s₄ : GammaSplit a bc abc) :
    hQ.tensorFunctor.map ((partsIso T hQ s₁ X).hom ×ₘ 𝟙 (imagePart T c X)) ≫
      (partsIso T hQ s₂ X).hom =
      (hQ.assocIso _ _ _).hom ≫
        hQ.tensorFunctor.map (𝟙 (imagePart T a X) ×ₘ (partsIso T hQ s₃ X).hom) ≫
        (partsIso T hQ s₄ X).hom := by
  rw [← cancel_mono ((imageIso T abc).app X).hom]
  simp only [partsIso, Iso.trans_hom, Iso.symm_hom, foldIso, asIso_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [hQ.map_comp_fold, hQ.map_comp_fold, Category.id_comp, Category.id_comp, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id, Category.comp_id, Category.comp_id,
    hQ.assocIso_fold s₁ s₃ s₂ s₄]

theorem partsIso_braiding (s : GammaSplit a b c) (s' : GammaSplit b a c) :
    (hQ.braidIso _ _).hom ≫ (partsIso T hQ s' X).hom = (partsIso T hQ s X).hom := by
  rw [← cancel_mono ((imageIso T c).app X).hom]
  simp only [partsIso, Iso.trans_hom, Iso.symm_hom, foldIso, asIso_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact hQ.braidIso_fold s s' _ _

section Values

variable {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
  (F : gammaLevel Q 1 ⥤ B)
  (hF : letI := hQ.monoidalCategory; letI := hQ.symmetricCategory; F.Braided)

open Functor.LaxMonoidal

/-- The value of a union is the tensor product of those of its parts. -/
def valuesIso (s : GammaSplit a b c) (X : gammaLevel Y m) :
    F.obj (imagePart T a X) ⊗ F.obj (imagePart T b X) ≅ F.obj (imagePart T c X) :=
  letI := hQ.monoidalCategory
  letI := hQ.symmetricCategory
  Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso (partsIso T hQ s X)

theorem valuesIso_natural {φ : @Quiver.Hom SegalGamma _ m n} {X : gammaLevel Y m}
    {Z : gammaLevel Y n} (ε : (gammaPr Y φ).obj X ⟶ Z) {a b c : @Quiver.Hom SegalGamma _ n (1 : ℕ)}
    (s : GammaSplit a b c) (s' : GammaSplit (φ ≫ a) (φ ≫ b) (φ ≫ c)) :
    (valuesIso T hQ F hF s' X).hom ≫ F.map (imagePartMap T ε c) =
      (F.map (imagePartMap T ε a) ⊗ₘ F.map (imagePartMap T ε b)) ≫
        (valuesIso T hQ F hF s Z).hom := by
  let := hQ.monoidalCategory
  let := hQ.symmetricCategory
  have h := μ_natural F (imagePartMap T ε a) (imagePartMap T ε b)
  simp only [valuesIso, Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom,
    Category.assoc]
  rw [reassoc_of% h, ← F.map_comp, ← F.map_comp]
  exact congrArg (_ ≫ F.map ·) (partsIso_natural T hQ ε s s')

theorem valuesIso_assoc (s₁ : GammaSplit a b ab) (s₂ : GammaSplit ab c abc) (s₃ : GammaSplit b c bc)
    (s₄ : GammaSplit a bc abc) :
    (valuesIso T hQ F hF s₁ X).hom ▷ F.obj (imagePart T c X) ≫ (valuesIso T hQ F hF s₂ X).hom =
      (α_ _ _ _).hom ≫ F.obj (imagePart T a X) ◁ (valuesIso T hQ F hF s₃ X).hom ≫
        (valuesIso T hQ F hF s₄ X).hom := by
  let := hQ.monoidalCategory
  let := hQ.symmetricCategory
  have h₁ := μ_natural_left F (partsIso T hQ s₁ X).hom (imagePart T c X)
  have h₂ := μ_natural_right F (imagePart T a X) (partsIso T hQ s₃ X).hom
  have h₃ := associativity F (imagePart T a X) (imagePart T b X) (imagePart T c X)
  simp only [valuesIso, Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h₄ : F.map ((partsIso T hQ s₁ X).hom ▷ imagePart T c X) ≫ F.map (partsIso T hQ s₂ X).hom =
      F.map (α_ _ _ _).hom ≫ F.map (imagePart T a X ◁ (partsIso T hQ s₃ X).hom) ≫
        F.map (partsIso T hQ s₄ X).hom := by
    simp only [← F.map_comp]
    exact congrArg F.map (partsIso_assoc T hQ X s₁ s₂ s₃ s₄)
  rw [reassoc_of% h₁, reassoc_of% h₂, h₄]
  exact (reassoc_of% h₃) _

theorem valuesIso_braiding (s : GammaSplit a b c) (s' : GammaSplit b a c) :
    (β_ _ _).hom ≫ (valuesIso T hQ F hF s' X).hom = (valuesIso T hQ F hF s X).hom := by
  let := hQ.monoidalCategory
  let := hQ.symmetricCategory
  have h := Functor.LaxBraided.braided (F := F) (imagePart T a X) (imagePart T b X)
  simp only [valuesIso, Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom]
  rw [← reassoc_of% h, ← F.map_comp]
  exact congrArg (_ ≫ F.map ·) (partsIso_braiding T hQ X s s')

end Values

section Edges

/-- Edges with equal ends are the same morphism. -/
theorem hoHom_ofEq {K : SSet.{u}} {x y x' y' : K _⦋0⦌} (e : SSet.Edge x y) (hx : x = x')
    (hy : y = y') : hoHom (e.ofEq hx hy) = eqToHom (congrArg hoVertex hx.symm) ≫ hoHom e ≫
      eqToHom (congrArg hoVertex hy) := by
  subst hx hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The part of an edge. -/
theorem imagePartMap_hoHom {Y Q : SegalGamma ⥤ SSet.{u}} (T : Y ⟶ Q)
    {φ : @Quiver.Hom SegalGamma _ m n}
    {x : (Y.obj m) _⦋0⦌} {y : (Y.obj n) _⦋0⦌} (e : SSet.Edge ((Y.map φ).app _ x) y)
    (α : @Quiver.Hom SegalGamma _ n (1 : ℕ))
    (h : (Y.map α).app _ ((Y.map φ).app _ x) = (Y.map (φ ≫ α)).app _ x) :
    imagePartMap (Functor.whiskerRight T SSet.hoFunctor) (X := hoVertex x) (Z := hoVertex y)
      (hoHom e) α = (hoMap (T.app (1 : ℕ))).map (hoHom ((e.map (Y.map α)).ofEq h rfl)) := by
  refine congrArg (hoMap (T.app (1 : ℕ))).map
    (Eq.trans ?_ (hoHom_ofEq (e.map (Y.map α)) h rfl).symm)
  rw [eqToHom_refl, Category.comp_id, ← hoMap_hoHom]
  refine congrArg (· ≫ _) ?_
  simp only [SegalDiagram.cmp, eqToIso.hom, Iso.app_hom, eqToHom_app]
  rfl

end Edges

end HigherFusion.Pants

end
