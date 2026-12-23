/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.StackLineBundle
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackClass
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.FrameCocycle
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Pullback
import Canon.Lemmas.StatementNotions.AmpleGenerator.Restriction
import Canon.Lemmas.StatementNotions.RankOne

/-!
# Line bundles on a stack from frame cocycles

On a stack with a smooth surjection from a scheme, given by an object `a`, each frame cocycle for
`a` gives a line bundle. Its value at an object `y` is the line bundle of the unit cocycle on the
product of `y` and `a`.

## Main definitions

* `AlgebraicGeometry.FrameCocycle.cover ha y`: the product of `y` with the atlas.
* `AlgebraicGeometry.FrameCocycle.line ha c`: the line bundle of the cocycle `c`.

## Main results

* `AlgebraicGeometry.FrameCocycle.isLineBundle_line`: **it is a line bundle.**
-/

universe u v w

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry

open Functor.IsFiberedInGroupoids

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {p : Y ⥤ Over B} {a : Y}

namespace FrameCocycle

variable (ha : p.IsSchematicAt (@Smooth ⊓ @Surjective) a)

/-- The product of an object with the atlas. -/
def cover (y : Y) : Y := (ha y).choose

/-- The map from the product to the atlas. -/
def frame (y : Y) : cover ha y ⟶ a := (ha y).choose_spec.choose

/-- The map from the product to the object. -/
def proj (y : Y) : cover ha y ⟶ y := (ha y).choose_spec.choose_spec.choose

/-- The product is a limit. -/
def isLimitCover (y : Y) : IsLimit (BinaryFan.mk (frame ha y) (proj ha y)) :=
  (ha y).choose_spec.choose_spec.choose_spec.1.some

instance smooth_proj (y : Y) : Smooth (p.map (proj ha y)).left :=
  (ha y).choose_spec.choose_spec.choose_spec.2.1

instance surjective_proj (y : Y) : Surjective (p.map (proj ha y)).left :=
  (ha y).choose_spec.choose_spec.choose_spec.2.2

/-- The map of products given by a map of objects. -/
def coverMap {y' y : Y} (f : y' ⟶ y) : cover ha y' ⟶ cover ha y :=
  (isLimitCover ha y).lift (BinaryFan.mk (frame ha y') (proj ha y' ≫ f))

/-- The map of products commutes with the maps to the atlas. -/
theorem coverMap_frame {y' y : Y} (f : y' ⟶ y) : coverMap ha f ≫ frame ha y = frame ha y' :=
  (isLimitCover ha y).fac _ ⟨.left⟩

/-- The map of products lies over the map of objects. -/
theorem coverMap_proj {y' y : Y} (f : y' ⟶ y) : coverMap ha f ≫ proj ha y = proj ha y' ≫ f :=
  (isLimitCover ha y).fac _ ⟨.right⟩

/-- Maps to the product agree if they agree on both factors. -/
theorem hom_ext_cover {z y : Y} {f g : z ⟶ cover ha y} (h : f ≫ frame ha y = g ≫ frame ha y)
    (h' : f ≫ proj ha y = g ≫ proj ha y) : f = g :=
  BinaryFan.IsLimit.hom_ext (isLimitCover ha y) h h'

/-- The map of products of an identity. -/
theorem coverMap_id (y : Y) : coverMap ha (𝟙 y) = 𝟙 _ :=
  hom_ext_cover ha (by rw [coverMap_frame, Category.id_comp])
    (by rw [coverMap_proj, Category.comp_id, Category.id_comp])

/-- The map of products of a composite. -/
theorem coverMap_comp {y₁ y₂ y₃ : Y} (f : y₁ ⟶ y₂) (g : y₂ ⟶ y₃) :
    coverMap ha (f ≫ g) = coverMap ha f ≫ coverMap ha g :=
  hom_ext_cover ha (by rw [Category.assoc, coverMap_frame, coverMap_frame, coverMap_frame])
    (by rw [Category.assoc, coverMap_proj, coverMap_proj, ← Category.assoc, ← Category.assoc,
      coverMap_proj])

/-- A map that is the identity acts on functions by restriction. -/
theorem appLE_eq_map_of_eq_id {Z : Scheme.{u}} {l : Z ⟶ Z} (hl : l = 𝟙 Z) {U V : Z.Opens}
    (h : V ≤ l ⁻¹ᵁ U) (h' : V ≤ U) (r : Γ(Z, U)) :
    l.appLE U V h r = Z.presheaf.map (homOfLE h').op r := by
  subst hl
  exact ConcreteCategory.congr_hom (Scheme.Modules.id_appLE h') r

variable [p.IsFiberedInGroupoids] (c : FrameCocycle p a)

/-- The cocycles of two maps of bases correspond. -/
theorem isPullback_unitCocycle {b b' y y' : Y} {s : b ⟶ y} {t : b ⟶ a} {s' : b' ⟶ y'}
    {t' : b' ⟶ a} (l : b' ⟶ b) (f : y' ⟶ y) (hs : l ≫ s = s' ≫ f) (ht : l ≫ t = t') :
    (c.unitCocycle s t).IsPullback (c.unitCocycle s' t') (p.map l).left (p.map f).left where
  comm := by rw [← Over.comp_left, ← p.map_comp, hs, p.map_comp, Over.comp_left]
  unit_eq {T} x x' h := by
    have h' : (x ≫ (p.map l).left) ≫ (p.map s).left = (x' ≫ (p.map l).left) ≫ (p.map s).left := by
      have hl : (p.map l).left ≫ (p.map s).left = (p.map s').left ≫ (p.map f).left := by
        rw [← Over.comp_left, ← p.map_comp, hs, p.map_comp, Over.comp_left]
      rw [Category.assoc, Category.assoc, hl, reassoc_of% h]
    refine (c.existsUnique_unit s' t' x x' h).unique
      (c.existsUnique_unit s' t' x x' h).choose_spec.1 fun z U V hUV e he he' => ?_
    refine ((c.existsUnique_unit s t _ _ h').choose_spec.1 z (U ≫ l) (V ≫ l) ?_ e ?_ ?_).trans ?_
    · rw [Category.assoc, hs, reassoc_of% hUV, Category.assoc, hs]
    · rw [p.map_comp, Over.comp_left, he, Category.assoc]
    · rw [p.map_comp, Over.comp_left, he', Category.assoc]
    · rw [Category.assoc, Category.assoc, ht]

/-- A composite acts on functions by the composite. -/
theorem appLE_eq_map_of_eq_comp {Z₁ Z₂ Z₃ : Scheme.{u}} {l : Z₁ ⟶ Z₃} {l₁ : Z₁ ⟶ Z₂}
    {l₂ : Z₂ ⟶ Z₃} (hl : l = l₁ ≫ l₂) {U : Z₃.Opens} {V : Z₂.Opens} {W W' : Z₁.Opens}
    (h : W' ≤ l ⁻¹ᵁ U) (h₁ : W ≤ l₁ ⁻¹ᵁ V) (h₂ : V ≤ l₂ ⁻¹ᵁ U) (i : W' ≤ W) (r : Γ(Z₃, U)) :
    l.appLE U W' h r = Z₁.presheaf.map (homOfLE i).op (l₁.appLE V W h₁ (l₂.appLE U V h₂ r)) := by
  subst hl
  have h3 : l₂.appLE U V h₂ ≫ l₁.appLE V W h₁ ≫ Z₁.presheaf.map (homOfLE i).op =
      (l₁ ≫ l₂).appLE U W' h := by
    rw [Scheme.Hom.appLE_map, Scheme.Hom.appLE_comp_appLE]
  exact (ConcreteCategory.congr_hom h3 r).symm

/-- The cocycle of the product. -/
abbrev coverCocycle (y : Y) : Scheme.UnitCocycle (p.map (proj ha y)).left :=
  c.unitCocycle (proj ha y) (frame ha y)

/-- The cocycles of the products correspond. -/
theorem isPullback_coverCocycle {y' y : Y} (f : y' ⟶ y) : (c.coverCocycle ha y).IsPullback
    (c.coverCocycle ha y') (p.map (coverMap ha f)).left (p.map f).left :=
  c.isPullback_unitCocycle _ f (coverMap_proj ha f) (coverMap_frame ha f)

/-- **The line bundle of a frame cocycle.** -/
def line : StackModule p :=
  .ofIsPullbackComp (fun y => (c.coverCocycle ha y).line)
    (fun f => (c.isPullback_coverCocycle ha f).hom)
    (fun f => (c.isPullback_coverCocycle ha f).isIso_hom)
    (fun {y₁ y₂ y₃} f g hfg => by
      first
        | refine Scheme.Modules.isPullbackComp_of_eq (e' := hfg.symm)
            (Scheme.Modules.pullback_hom_ext fun U x => ?_)
        | refine Scheme.Modules.isPullbackComp_iff.2 (FurtherNotions.PullbackCoherence.map_comp_of_eq
            hfg (Scheme.Modules.pullback_hom_ext fun U x => ?_))
      refine ((c.isPullback_coverCocycle ha (f ≫ g)).hom_app x).trans ?_
      simp -implicitDefEqProofs only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      rw [StatementNotions.pullbackComp_inv_pullbackSection hfg.symm (c.coverCocycle ha y₃).line
        le_rfl (by rw [← hfg]; exact le_rfl), Scheme.Modules.pullbackSection_naturality]
      have hW : (p.map (f ≫ g)).left ⁻¹ᵁ U ≤ (p.map f).left ⁻¹ᵁ (p.map g).left ⁻¹ᵁ U := by
        rw [← hfg]
        exact le_rfl
      refine Eq.trans ?_ (congrArg (fun t => (c.isPullback_coverCocycle ha f).hom.app _
        (Scheme.Modules.pullbackSectionHom _ _ hW t))
        ((c.isPullback_coverCocycle ha g).hom_app x)).symm
      refine Eq.trans ?_ ((c.isPullback_coverCocycle ha f).hom_app_of_le hW _).symm
      refine Subtype.ext (appLE_eq_map_of_eq_comp ?_ _ _ _ _ x.1)
      rw [coverMap_comp, p.map_comp, Over.comp_left])
    fun y => (c.coverCocycle ha y).isInvertible_line.isQuasicoherent

/-- **The line bundle of a frame cocycle is a line bundle.** -/
theorem isLineBundle_line : (c.line ha).IsLineBundle where
  isLocallyFree y := StatementNotions.isLocallyFreeOfRank_one (c.coverCocycle ha y).isInvertible_line

end FrameCocycle

end AlgebraicGeometry
