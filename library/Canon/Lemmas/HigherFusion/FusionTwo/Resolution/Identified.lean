import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.Central
import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.Equivalence
import Canon.Lemmas.HigherFusion.FusionTwo.StrictIdentified

/-!
# Strict equivalences as weak ones

A compatible monoidal equivalence of identified multifusion 2-categories is given by its values, and
each strict one is a weak one.

## Main definitions

* `HigherFusion.StrictIdentified.toIdentified`: strict equivalences as compatible monoidal
  equivalences, a faithful functor.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory

namespace HigherFusion

open LinearGrayCat
open FurtherProofs (Cells)

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F]
  [Linear k F] [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]

namespace IdentifiedMultifusion

variable {X Y Z : IdentifiedMultifusion.{w, u} (k := k) π}

section

variable (Φ : CentralCat.Hom X.toCentralCat.resolution Y.toCentralCat)
  (α : X.centre ⋙ Φ.functor.endMap 0 ≅ Y.identification.centre)

theorem extend_square (h : ∀ e, (Φ.functor.endMap 0).map (X.squareIso.hom.app e) ≫
    α.hom.app (π.obj e) = (Φ.compat.iso 0).hom.app e ≫ Y.identification.square.hom.app e) (e : E) :
    (LinearGrayCat.Functor.endMap (CentralCat.extend Φ).functor 0).map (X.squareIso.hom.app e) ≫
        (liftIso Φ.functor α).hom.app (π.obj e) =
      ((CentralCat.extend Φ).compat.iso 0).hom.app e ≫ Y.squareIso.hom.app e := by
  refine Word.ext_elt ((Word.elt_comp _ _).trans ((congrArg₂ (· * ·)
    (LinearGrayCat.elt_endMap_extend _ _) (LinearGrayCat.elt_liftIso _ α _)).trans
      (Eq.trans ?_ ((Word.elt_comp _ _).trans (congrArg (· * _)
        (CentralCat.elt_extend Φ 0 e))).symm)))
  exact (Cells.cell_comp _ _).symm.trans ((congrArg Cells.cell (h e)).trans (Cells.cell_comp _ _))

/-- A strict functor out of the resolution with its compatibilities, as a compatible monoidal
equivalence. -/
def Hom.extend (h : (Φ.functor.fn 0 0).IsEquivalence) (hα : NatTrans.IsMonoidal α.hom)
    (hs : ∀ e, (Φ.functor.endMap 0).map (X.squareIso.hom.app e) ≫ α.hom.app (π.obj e) =
      (Φ.compat.iso 0).hom.app e ≫ Y.identification.square.hom.app e) : Hom X Y where
  toHom := CentralCat.extend Φ
  preservesGenerators := preservesGenerators_extend _
  isEquivalence := isEquivalence_extend _ h
  centreIso := liftIso Φ.functor α
  isMonoidal := isMonoidal_liftIso _ _ hα
  square := extend_square Φ α hs

end

/-- Compatible monoidal equivalences with the same values are equal. -/
theorem Hom.ext_values {f g : Hom X Y} (h : f.toHom.functor ≫ Y.toCentralCat.toGrayCat.counit =
      g.toHom.functor ≫ Y.toCentralCat.toGrayCat.counit)
    (hE : ∀ i e, Word.elt ((f.toHom.compat.iso i).hom.app e) =
      Word.elt ((g.toHom.compat.iso i).hom.app e))
    (hF : ∀ z, Word.elt (f.centreIso.hom.app z) = Word.elt (g.centreIso.hom.app z)) : f = g := by
  obtain ⟨⟨Φ, c⟩, hΦ, _, α, _, _⟩ := f
  obtain ⟨⟨Ψ, d⟩, hΨ, _, β, _, _⟩ := g
  obtain rfl : Φ = Ψ :=
    (extend_comp_counit_eq hΦ).symm.trans
      ((congrArg LinearGrayCat.extend h).trans (extend_comp_counit_eq hΨ))
  exact Hom.ext' (CentralCat.Hom.ext' rfl fun i e => heq_of_eq (Word.ext_elt (hE i e)))
    fun z => heq_of_eq (Word.ext_elt (hF z))

theorem elt_compat_comp (f : X ⟶ Y) (g : Y ⟶ Z) (i : Fin 1) (e : E) :
    Word.elt (((f ≫ g).toHom.compat.iso i).hom.app e) =
      Cells.mapFun
          (LinearGrayCat.Functor.fn (g.toHom.functor ≫ Z.toCentralCat.toGrayCat.counit) i i)
          (Cells.cell ((f.toHom.compat.iso i).hom.app e)) *
        Word.elt ((g.toHom.compat.iso i).hom.app e) :=
  (congrArg (Cells.mapFun (LinearGrayCat.Functor.fn Z.toCentralCat.toGrayCat.counit i i))
    (Cells.cell_compatIso_comp (X := X.toCentralCat.resolution) (Y := Y.toCentralCat.resolution)
      (Z := Z.toCentralCat.resolution) f.toHom g.toHom i e)).trans (map_mul _ _ _)

theorem elt_centreIso_comp (f : X ⟶ Y) (g : Y ⟶ Z) (z : F) :
    Word.elt ((f ≫ g).centreIso.hom.app z) =
      Cells.mapFun
          (LinearGrayCat.Functor.fn (g.toHom.functor ≫ Z.toCentralCat.toGrayCat.counit) 0 0)
          (Cells.cell (f.centreIso.hom.app z)) * Word.elt (g.centreIso.hom.app z) := by
  refine (congrArg (Cells.mapFun (LinearGrayCat.Functor.fn Z.toCentralCat.toGrayCat.counit 0 0))
    ((congrArg Cells.cell (compIso_app f g z)).trans ((Cells.cell_comp _ _).trans ((congrArg₂
      (· * ·) (Cells.cell_eqToHom _) (Cells.cell_comp _ _)).trans ((one_mul _).trans
        (congrArg (· * _) (Cells.cell_endMap g.toHom.functor _))))))).trans (map_mul _ _ _)

end IdentifiedMultifusion

namespace StrictIdentified

variable {X Y Z : StrictIdentified.{w, u} (k := k) π}

theorem cell_centreIso_comp (f : X ⟶ Y) (g : Y ⟶ Z) (z : F) :
    Cells.cell ((f ≫ g).centreIso.hom.app z) =
      Cells.mapFun (LinearGrayCat.Functor.fn g.toHom.functor 0 0)
        (Cells.cell (f.centreIso.hom.app z)) * Cells.cell (g.centreIso.hom.app z) :=
  (congrArg Cells.cell (compIso_app f g z)).trans ((Cells.cell_comp _ _).trans ((congrArg₂ (· * ·)
    (Cells.cell_eqToHom _) (Cells.cell_comp _ _)).trans ((one_mul _).trans
      (congrArg (· * _) (Cells.cell_endMap g.toHom.functor _)))))

/-- The comparison on Müger centres of a strict equivalence, on the values of the resolution. -/
def valueCentreIso (f : X ⟶ Y) : IdentifiedMultifusion.centre X ⋙
    (CentralCat.counit X.toCentralCat ≫ f.toHom).functor.endMap 0 ≅ Y.identification.centre :=
  LinearGrayCat.compIso (valueIso X.identification.centre) f.centreIso

theorem cell_valueCentreIso (f : X ⟶ Y) (z : F) :
    Cells.cell ((valueCentreIso f).hom.app z) = Cells.cell (f.centreIso.hom.app z) :=
  (cell_compIso _ _ z).trans ((congrArg (· * _) ((congrArg _ (Cells.cell_id _)).trans
    (map_one _))).trans (one_mul _))

/-- A strict equivalence as a compatible monoidal equivalence. -/
def toWeak (f : X ⟶ Y) : IdentifiedMultifusion.Hom X Y :=
  .extend (CentralCat.counit X.toCentralCat ≫ f.toHom) (valueCentreIso f)
    ((X.toCentralCat.toGrayCat.resolution.prop 0 0).comp f.isEquivalence)
    (LinearGrayCat.isMonoidal_compIso _ _ (isMonoidal_valueIso _) f.isMonoidal) fun e =>
      Cells.cell_injective <| (Cells.cell_comp _ _).trans <| (congrArg₂ (· * ·)
        ((cell_endMap_comp X.toCentralCat.toGrayCat.counit f.toHom.functor _).trans
          (Cells.cell_endMap f.toHom.functor _).symm) (cell_valueCentreIso f (π.obj e))).trans <|
      (Cells.cell_comp _ _).symm.trans <| (congrArg Cells.cell (f.square e)).trans <|
      (Cells.cell_comp _ _).trans <| (congrArg (· * _) ((Cells.cell_compatIso_comp _ _ 0 e).trans
        ((congrArg (· * _) ((congrArg _ (Cells.cell_id _)).trans (map_one _))).trans
          (one_mul _))).symm).trans (Cells.cell_comp _ _).symm

theorem elt_toWeak_compat (f : X ⟶ Y) (i : Fin 1) (e : E) :
    Word.elt (((toWeak f).toHom.compat.iso i).hom.app e) =
      Cells.cell ((f.toHom.compat.iso i).hom.app e) :=
  (CentralCat.elt_extend _ i e).trans ((Cells.cell_compatIso_comp _ _ i e).trans
    ((congrArg (· * _) ((congrArg _ (Cells.cell_id _)).trans (map_one _))).trans (one_mul _)))

theorem elt_toWeak_centreIso (f : X ⟶ Y) (z : F) :
    Word.elt ((toWeak f).centreIso.hom.app z) = Cells.cell (f.centreIso.hom.app z) :=
  (elt_liftIso _ _ z).trans (cell_valueCentreIso f z)

/-- Strict equivalences among the compatible monoidal equivalences. -/
def toIdentified :
    StrictIdentified.{w, u} (k := k) π ⥤ IdentifiedMultifusion.{w, u} (k := k) π where
  obj X := X
  map f := toWeak f
  map_id X := IdentifiedMultifusion.Hom.ext_values
    ((Category.comp_id X.toCentralCat.toGrayCat.counit).trans (Category.id_comp _).symm)
    (fun i e => (elt_toWeak_compat (𝟙 X) i e).trans ((Cells.cell_id _).trans
      (Cells.cell_id ((X.toCentralCat.central.fn i).obj e)).symm))
    fun z => (elt_toWeak_centreIso (𝟙 X) z).trans ((Cells.cell_id _).trans
      (Cells.cell_id (X.identification.centre.obj z)).symm)
  map_comp f g := IdentifiedMultifusion.Hom.ext_values rfl
    (fun i e => (elt_toWeak_compat (f ≫ g) i e).trans ((Cells.cell_compatIso_comp _ _ i e).trans
      ((congrArg₂ (fun s t => Cells.mapFun (LinearGrayCat.Functor.fn g.toHom.functor i i) s * t)
        (elt_toWeak_compat f i e) (elt_toWeak_compat g i e)).symm.trans
          (IdentifiedMultifusion.elt_compat_comp (toWeak f) (toWeak g) i e).symm)))
    fun z => (elt_toWeak_centreIso (f ≫ g) z).trans ((cell_centreIso_comp f g z).trans
      ((congrArg₂ (fun s t => Cells.mapFun (LinearGrayCat.Functor.fn g.toHom.functor 0 0) s * t)
        (elt_toWeak_centreIso f z) (elt_toWeak_centreIso g z)).symm.trans
          (IdentifiedMultifusion.elt_centreIso_comp (toWeak f) (toWeak g) z).symm))

/-- Strict equivalences with the same values are equal. -/
instance : (toIdentified.{w, u} (k := k) (π := π)).Faithful where
  map_injective {X Y f g} h := by
    have h₁ := counit_comp_injective (congrArg (fun t : IdentifiedMultifusion.Hom X Y =>
      t.toHom.functor ≫ Y.toCentralCat.toGrayCat.counit) h)
    have h₂ i e := (elt_toWeak_compat f i e).symm.trans ((congrArg
      (fun t : IdentifiedMultifusion.Hom X Y =>
        Word.elt ((t.toHom.compat.iso i).hom.app e)) h).trans (elt_toWeak_compat g i e))
    have h₃ z := (elt_toWeak_centreIso f z).symm.trans ((congrArg
      (fun t : IdentifiedMultifusion.Hom X Y => Word.elt (t.centreIso.hom.app z)) h).trans
        (elt_toWeak_centreIso g z))
    obtain ⟨⟨Φ, c⟩, _, α, _, _⟩ := f
    obtain ⟨⟨Ψ, d⟩, _, β, _, _⟩ := g
    obtain rfl : Φ = Ψ := h₁
    exact Hom.ext' (CentralCat.Hom.ext' rfl fun i e => heq_of_eq (Cells.cell_injective (h₂ i e)))
      fun z => heq_of_eq (Cells.cell_injective (h₃ z))

end StrictIdentified

end HigherFusion
