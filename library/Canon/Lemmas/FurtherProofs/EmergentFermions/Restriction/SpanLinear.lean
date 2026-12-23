/-
The span of a fusion subcategory of the endomorphisms of the unit is semisimple.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SubcategorySemisimple
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Linear
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Span
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.Subcategory
import Canon.TensorCat.Subcategory

/-!
# The span of the unit is linear and semisimple

Let `C` be a fusion 2-category and `S` a fusion subcategory of the endomorphisms of its unit. The
sub-2-category `span S` that the unit generates with endomorphisms in `S` has finite semisimple
categories of 1-morphisms, separable monads split in it, and the endomorphisms of its unit are the
fusion category `S`.
-/

universe w w₁ v u

open CategoryTheory Bicategory Limits TensorCat

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w₁, v} M] {MC : MonoidalBicategory M}

/-- The monad below of a monad on a marked object. -/
@[reducible]
def Restriction.monObjHom {R : Restriction MC} (X : R.Obj) (p : X ⟶ X) [h : MonObj p] :
    MonObj (C := EndMonoidal X.obj) (Restriction.Hom.hom p) where
  one := Restriction.Cell.val h.one
  mul := Restriction.Cell.val h.mul
  one_mul := congrArg Restriction.Cell.val h.one_mul
  mul_one := congrArg Restriction.Cell.val h.mul_one
  mul_assoc := congrArg Restriction.Cell.val h.mul_assoc

section Functors

variable {S : ObjectProperty (EndMonoidal MC.tensorUnit.unit)}

/-- The endomorphism of the unit as which a 1-morphism of presented objects is read. -/
def SpanMark.reading {a b : M} (s : SpanMark S a) (t : SpanMark S b) :
    (a ⟶ b) ⥤ EndMonoidal MC.tensorUnit.unit where
  obj f := s.point ≫ f ≫ t.back
  map η := s.point ◁ η ▷ t.back

variable [S.IsMonoidal] [S.IsStableUnderRetracts]

variable (S) in
/-- The class `S` as the endomorphisms of the unit of the span. -/
def spanUnitEnd : S.FullSubcategory ⥤ EndMonoidal (span S).monoidal.tensorUnit.unit where
  obj p := ⟨p.obj, (show S (𝟙 _ ≫ p.obj ≫ 𝟙 _) from
    SpanMark.prop_of_homMk_eq (S := S) (p := p.obj) p.property (Ho.homMk_congr (λ_ _ ≪≫ ρ_ _)))⟩
  map f := ⟨f.hom⟩

instance : (spanUnitEnd S).Full := ⟨fun η => ⟨⟨Restriction.Cell.val η⟩, rfl⟩⟩

instance : (spanUnitEnd S).Faithful :=
  ⟨fun h => ObjectProperty.hom_ext _ (congrArg Restriction.Cell.val h)⟩

instance : (spanUnitEnd S).EssSurj := ⟨fun p => ⟨⟨Restriction.Hom.hom p,
  SpanMark.prop_of_homMk_eq (S := S) (p := 𝟙 _ ≫ Restriction.Hom.hom p ≫ 𝟙 _) p.mem
    (Ho.homMk_congr (λ_ _ ≪≫ ρ_ _).symm)⟩, ⟨Iso.refl _⟩⟩⟩

instance : (spanUnitEnd S).IsEquivalence where

instance : (spanUnitEnd S).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun ⟨p, _⟩ ⟨q, _⟩ ⟨r, _⟩ => Restriction.Cell.ext (by
        change 𝟙 (p ≫ q) ▷ r ≫ 𝟙 _ ≫ (α_ p q r).hom = (α_ p q r).hom ≫ p ◁ 𝟙 (q ≫ r) ≫ 𝟙 _
        simp)
      left_unitality := fun ⟨p, _⟩ => Restriction.Cell.ext (by
        change (λ_ p).hom = 𝟙 (𝟙 _) ▷ p ≫ 𝟙 _ ≫ (λ_ p).hom
        simp)
      right_unitality := fun ⟨p, _⟩ => Restriction.Cell.ext (by
        change (ρ_ p).hom = p ◁ 𝟙 (𝟙 _) ≫ 𝟙 _ ≫ (ρ_ p).hom
        simp) }

end Functors

variable {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [IsFusion k (EndMonoidal MC.tensorUnit.unit)]
  (S : ObjectProperty (EndMonoidal MC.tensorUnit.unit)) [IsFusionSubcategory k S]

/-- **The categories of 1-morphisms of the span** are finite semisimple. -/
theorem isFiniteSemisimple_span (hC : IsFusionTwoCategory k MC) (X Y : (span S).Obj) :
    Linear.IsFiniteSemisimple k (X ⟶ Y) := by
  have := hC.isLinear.toLocallyLinear
  have hR : (X.mark.reading Y.mark).Additive := ⟨fun {f g η θ} => by
    change X.mark.point ◁ (η + θ) ▷ Y.mark.back = _
    rw [LocallyLinear.add_whiskerRight (k := k), LocallyLinear.whiskerLeft_add (k := k)]
    rfl⟩
  have hS := IsFusionSubcategory.isThickMonoidal k S
  have hXY := hC.isFiniteSemisimpleTwoCategory.isFiniteSemisimple X.obj Y.obj
  refine HigherFusion.Reduction.isFiniteSemisimple_of_closed (Restriction.homForget X Y)
    (fun f g r => ⟨⟨g, S.prop_of_retract (r.map (X.mark.reading Y.mark)) f.mem⟩, ⟨Iso.refl _⟩⟩)
    (fun {n} f => ?_) hXY
  have := hXY.1
  let b := biproduct.bicone fun i => (Restriction.homForget X Y).obj (f i)
  refine ⟨⟨b.pt, ?_⟩, b, ⟨biproduct.isBilimit _⟩, ⟨Iso.refl _⟩⟩
  have := (hC.isFiniteSemisimpleTwoCategory.isFiniteSemisimple MC.tensorUnit.unit
    MC.tensorUnit.unit).1
  exact IsThickMonoidal.prop_of_bicone S ((X.mark.reading Y.mark).mapBicone b)
    (isBilimitOfPreserves (X.mark.reading Y.mark) (biproduct.isBilimit _)) fun j => (f j).mem

/-- **Separable monads split in the span.** -/
theorem separableMonadsSplit_span (hC : IsFusionTwoCategory k MC) :
    SeparableMonadsSplit (span S).Obj := by
  intro X p hp ⟨c, h₁, h₂, h₃⟩
  have := hC.isLinear.toLocallyLinear
  let := Restriction.monObjHom X p
  obtain ⟨b, l, r, D, hD⟩ := hC.isFiniteSemisimpleTwoCategory.separableMonadsSplit X.obj
    (Restriction.Hom.hom p) ⟨Restriction.Cell.val c, congrArg Restriction.Cell.val h₁,
      congrArg Restriction.Cell.val h₂, congrArg Restriction.Cell.val h₃⟩
  have e : X.mark.point ≫ l ≫ r ≫ X.mark.back ≅
      X.mark.point ≫ Restriction.Hom.hom p ≫ X.mark.back :=
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso D.ψ _)
  have hl : S (X.mark.point ≫ l ≫ r ≫ X.mark.back) :=
    SpanMark.prop_of_homMk_eq p.mem (Ho.homMk_congr e)
  have hr : S ((X.mark.point ≫ l) ≫ r ≫ X.mark.back) :=
    SpanMark.prop_of_homMk_eq hl (Ho.homMk_congr (α_ _ _ _))
  let Y : (span S).Obj := ⟨b, X.mark.point ≫ l, r ≫ X.mark.back, hr, by
    obtain ⟨adj, σ, hσ⟩ := X.mark.exists_adjunction
    exact exists_section_comp adj hσ D.adj (IsSplitEpi.id D.adj.counit)⟩
  let L : X ⟶ Y := ⟨l, hl⟩
  let R : Y ⟶ X := ⟨r, hr⟩
  refine ⟨Y, L, R, ⟨⟨⟨D.adj.unit⟩, ⟨D.adj.counit⟩, Restriction.Cell.ext D.adj.left_triangle,
    Restriction.Cell.ext D.adj.right_triangle⟩, Restriction.iso D.ψ, Restriction.Cell.ext D.unit_ψ,
    Restriction.Cell.ext D.mul_ψ⟩, ?_⟩
  exact IsSplitEpi.mk' ⟨⟨section_ D.adj.counit⟩, Restriction.Cell.ext (IsSplitEpi.id D.adj.counit)⟩

/-- **The endomorphisms of the unit of the span** are a fusion category. -/
theorem isFusion_span [IsAlgClosed k] (hC : IsFusionTwoCategory k MC) :
    IsFusion k (EndMonoidal (span S).monoidal.tensorUnit.unit) := by
  have := hC.isLinear.toLocallyLinear
  have := IsFusionSubcategory.isThickMonoidal k S
  have := IsThickMonoidal.isFusion_fullSubcategory k S
  have hA : (spanUnitEnd S).asEquivalence.functor.Additive := ⟨rfl⟩
  have hL : (spanUnitEnd S).asEquivalence.functor.Linear k := ⟨fun _ _ => rfl⟩
  have : (spanUnitEnd S).asEquivalence.functor.Monoidal :=
    inferInstanceAs (spanUnitEnd S).Monoidal
  exact IsFusion.of_equivalence k (spanUnitEnd S).asEquivalence

end FurtherProofs.EmergentFermions
end
