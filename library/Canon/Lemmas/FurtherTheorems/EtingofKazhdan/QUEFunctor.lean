/-
From QUE algebras to co-Poisson deformations of enveloping algebras.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.PrimitiveFunctor
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.QUEClassical

/-!
# The functor from QUE algebras to co-Poisson Hopf monoids

A quantisation of the universal co-Poisson Hopf monoid gives a fully faithful functor from the
category of quantized universal enveloping algebras to the category of co-Poisson deformations of
enveloping algebras.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.CoPoissonEnv.ofMaps`: a co-Poisson deformation of an enveloping
  algebra, given by its structure maps.
* `FurtherTheorems.EtingofKazhdan.Quantisation.queFunctor`: the functor.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory
open FormalHom.SeriesModule (envObj)
open FurtherTheorems.LieQuantization
open scoped TensorProduct Polynomial

namespace FurtherTheorems.EtingofKazhdan

section Neg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [MonoidalPreadditive C] {B : C} [BimonObj B]

/-- The negative of a co-Poisson bracket. -/
@[instance_reducible]
def CoPoissonObj.neg (i : CoPoissonObj B) : CoPoissonObj B where
  cobracket := -i.cobracket
  cobracket_symm := by rw [Preadditive.neg_comp, i.cobracket_symm]
  coleibniz := by
    simpa [whiskerLeft_neg, neg_whiskerRight] using i.coleibniz
  cobracket_comul := by
    rw [whiskerLeft_neg, neg_whiskerRight, Preadditive.neg_comp, i.cobracket_comul]
    simp [add_comm]
  mul_cobracket := by
    rw [Preadditive.comp_neg, i.mul_cobracket]
    simp [MonoidalCategory.tensorHom_def, whiskerLeft_neg, neg_whiskerRight, Preadditive.add_comp,
      add_comm]

end Neg

namespace CoPoissonEnv

variable {k : Type u} [Field k] [CharZero k] {g g' : Type v} [LieRing g] [LieAlgebra k g]
  [LieRing g'] [LieAlgebra k g'] {D : HopfMaps (envObj k g)} {D' : HopfMaps (envObj k g')}

/-- The co-Poisson deformation of an enveloping algebra that is given by its structure maps. -/
def ofMaps (hD : HopfMaps.IsClassical.{max u v} D (constantPart ℚ) Polynomial.X)
    (h₀ : D.IsEnveloping) : CoPoissonEnv.{u, v} k :=
  letI := hD.isModel.hopfObj
  { lie := g
    isCommComonObj := hD.isCommComonObj
    coPoissonObj := hD.coPoissonObj.neg
    isEnvelopingModH := ⟨h₀.mul, h₀.one, h₀.comul, h₀.counit⟩ }

variable {hD : HopfMaps.IsClassical.{max u v} D (constantPart ℚ) Polynomial.X}
  {h₀ : D.IsEnveloping} {hD' : HopfMaps.IsClassical.{max u v} D' (constantPart ℚ) Polynomial.X}
  {h₀' : D'.IsEnveloping}

/-- A morphism of structure maps, as a morphism of co-Poisson deformations. -/
def homOfIsHom {f : envObj k g ⟶ envObj k g'} (hf : D.IsHom D' f) :
    ofMaps hD h₀ ⟶ ofMaps hD' h₀' :=
  { hom := f
    isBimonHom :=
      { one_hom := hf.one
        mul_hom := hf.mul
        hom_counit := hf.counit.symm
        hom_comul := hf.comul.symm }
    hom_cobracket := by
      change (-D.cobracket) ≫ (f ⊗ₘ f) = f ≫ (-D'.cobracket)
      rw [Preadditive.neg_comp, Preadditive.comp_neg, hf.cobracket] }

/-- A morphism of co-Poisson deformations is a morphism of their structure maps. -/
theorem isHom_hom (F : ofMaps hD h₀ ⟶ ofMaps hD' h₀') : D.IsHom D' F.hom := by
  let _ := hD.isModel.hopfObj
  let _ := hD'.isModel.hopfObj
  have key (f : envObj k g ⟶ envObj k g') [H : IsBimonHom f]
      (hf : (-D.cobracket) ≫ (f ⊗ₘ f) = f ≫ (-D'.cobracket)) : D.IsHom D' f := by
    have mul : D.mul ≫ f = (f ⊗ₘ f) ≫ D'.mul := H.mul_hom
    have comul : D.comul ≫ (f ⊗ₘ f) = f ≫ D'.comul := H.hom_comul.symm
    have antipode := hD.isModel.antipode_comp hD'.isModel mul H.one_hom comul H.hom_counit.symm
    rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_inj] at hf
    exact ⟨mul, H.one_hom, comul, H.hom_counit.symm, antipode,
      hD.isModel.antipodeInv_comp hD'.isModel antipode, hf⟩
  exact key F.hom (H := F.isBimonHom) F.hom_cobracket

omit [CharZero k] in
/-- Morphisms of co-Poisson deformations are equal if the underlying morphisms are. -/
theorem ext_hom {A B : CoPoissonEnv.{u, v} k} {F G : A ⟶ B} (h : F.hom = G.hom) : F = G := by
  cases F
  cases G
  cases h
  rfl

end CoPoissonEnv

namespace Quantisation

open CoPoissonEnv

variable (Q : Quantisation.{max u v} ℚ) (k : Type u) [Field k] [CharZero k]

/-- The functor from QUE algebras to co-Poisson deformations of enveloping algebras. -/
def queFunctor : QUEAlgCat.{u, v} k ⥤ CoPoissonEnv.{u, v} k where
  obj A := ofMaps (Q.isClassical_classicalMaps A.str) (Q.isEnveloping_classicalMaps A.str)
  map {A B} F := homOfIsHom (f := (⟨F.1⟩ : envObj k A.lie ⟶ envObj k B.lie))
    (Q.isHom_classicalMaps_iff.2 F.2)
  map_id _ := ext_hom (FormalHom.SeriesModule.hom_ext (FormalLinearMap.seriesConst_eq_const _))
  map_comp _ _ := ext_hom rfl

instance : (Q.queFunctor k).Faithful where
  map_injective h := Subtype.ext (congrArg (fun F => F.hom.series) h)

instance : (Q.queFunctor k).Full where
  map_surjective {A B} F :=
    ⟨⟨F.hom.series, Q.isHom_classicalMaps_iff.1 (isHom_hom
      (h₀ := Q.isEnveloping_classicalMaps A.str) (h₀' := Q.isEnveloping_classicalMaps B.str) F)⟩,
        ext_hom (F := _) (G := F) rfl⟩

variable {k}

/-- Every co-Poisson deformation with classical structure maps comes from a QUE algebra. -/
theorem exists_queFunctor_obj_eq {g : Type v} [LieRing g] [LieAlgebra k g]
    {D : HopfMaps (envObj k g)}
    (hD : HopfMaps.IsClassical.{max u v} D (constantPart ℚ) Polynomial.X) (h₀ : D.IsEnveloping) :
    ∃ A : QUEAlgCat.{u, v} k, (Q.queFunctor k).obj A = ofMaps hD h₀ := by
  obtain ⟨A, rfl⟩ := Q.exists_classicalMaps_eq hD h₀
  exact ⟨{ lie := g, str := A }, rfl⟩

end Quantisation

end FurtherTheorems.EtingofKazhdan
