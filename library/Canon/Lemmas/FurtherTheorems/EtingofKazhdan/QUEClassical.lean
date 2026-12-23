/-
The co-Poisson Hopf monoid of a QUE algebra.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.MilnorMoore
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.ModelHom
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.QUEModel

/-!
# The co-Poisson Hopf monoid of a QUE algebra

A quantisation of the universal co-Poisson Hopf monoid assigns a cocommutative Hopf monoid with a
co-Poisson bracket to every quantized universal enveloping algebra, on the same module `U(g)⟦ħ⟧`.
It reduces to `U(g)` modulo `ħ`, and morphisms of QUE algebras are the same as morphisms of these.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.queMaps`: the structure maps of a QUE algebra.
* `FurtherTheorems.EtingofKazhdan.Quantisation.classicalMaps`: the structure maps of the co-Poisson
  Hopf monoid.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory
open FormalHom (SeriesModule)
open FormalHom.SeriesModule (envObj)
open FormalLinearMap (seriesComp seriesConst seriesTensor)
open UniversalEnvelopingAlgebra
open scoped TensorProduct Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace FurtherTheorems.EtingofKazhdan

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g] (A : QUEAlgebra k g)

/-- The structure maps of a QUE algebra, with the measure of the failure of cocommutativity. -/
@[simps]
def queMaps : HopfMaps (envObj k g) where
  mul := queMul A
  one := queOne A
  comul := queComul A
  counit := queCounit A
  antipode := queAntipode A
  antipodeInv := (isIso_queAntipode A).out.choose
  cobracket := queDefect A

/-- The counit of a QUE algebra modulo `ħ`. -/
theorem queCounit_zero (a : UniversalEnvelopingAlgebra k g) :
    ((queCounit A).series 0 a).down = A.counit 0 a := by
  rw [queCounit, FormalLinearMap.seriesConst_seriesComp]
  rfl

/-- The structure maps of a QUE algebra satisfy the laws of the universal deformed Hopf monoid. -/
theorem isModel_queMaps {k₀ : Type} [CommRing k₀] [Algebra k₀ k] :
    HopfMaps.IsModel.{max u v} (queMaps A) (RingHom.id k₀[X]) Polynomial.X := by
  have h := (queModel A k₀).isModel_maps
  exact h

section Equiv

variable {V V' W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
  [AddCommGroup W] [Module k W] (e : V ≃ₗ[k] V')

/-- Sequences of linear maps may be compared after an isomorphism of the source. -/
theorem seriesComp_equiv_inj {a b : ℕ → V' →ₗ[k] W} :
    seriesComp a (seriesConst e.toLinearMap) = seriesComp b (seriesConst e.toLinearMap) ↔
      a = b := by
  rw [FormalLinearMap.seriesComp_seriesConst, FormalLinearMap.seriesComp_seriesConst]
  refine ⟨fun H => funext fun n => LinearMap.ext fun x => ?_, fun H => by rw [H]⟩
  simpa using LinearMap.congr_fun (congrFun H n) (e.symm x)

/-- Sequences of linear maps may be compared after an isomorphism of the target. -/
theorem equiv_seriesComp_inj {a b : ℕ → W →ₗ[k] V} :
    seriesComp (seriesConst e.toLinearMap) a = seriesComp (seriesConst e.toLinearMap) b ↔
      a = b := by
  rw [FormalLinearMap.seriesConst_seriesComp, FormalLinearMap.seriesConst_seriesComp]
  refine ⟨fun H => funext fun n => LinearMap.ext fun x => ?_, fun H => by rw [H]⟩
  exact e.injective (LinearMap.congr_fun (congrFun H n) x)

/-- An isomorphism of the source after its inverse. -/
theorem seriesComp_seriesConst_symm (a : ℕ → V →ₗ[k] W) :
    seriesComp (seriesComp a (seriesConst e.symm.toLinearMap)) (seriesConst e.toLinearMap) = a := by
  rw [FormalLinearMap.seriesComp_seriesConst, FormalLinearMap.seriesComp_seriesConst]
  exact funext fun n => LinearMap.ext fun x => congrArg (a n) (e.symm_apply_apply x)

/-- An isomorphism of the target before its inverse. -/
theorem seriesConst_symm_seriesComp (a : ℕ → W →ₗ[k] V) :
    seriesComp (seriesConst e.symm.toLinearMap) (seriesComp (seriesConst e.toLinearMap) a) = a := by
  rw [FormalLinearMap.seriesConst_seriesComp, FormalLinearMap.seriesConst_seriesComp]
  exact funext fun n => LinearMap.ext fun x => e.symm_apply_apply (a n x)

end Equiv

/-- A morphism of QUE algebras is a morphism of their structure maps. -/
theorem isHom_queMaps_iff {g' : Type v} [LieRing g'] [LieAlgebra k g'] {A : QUEAlgebra k g}
    {A' : QUEAlgebra k g'} {f : envObj k g ⟶ envObj k g'} [Algebra ℚ k] :
    (queMaps A).IsHom (queMaps A') f ↔ A.IsHom A' f.series := by
  have hmul : queMul A ≫ f = (f ⊗ₘ f) ≫ queMul A' ↔
      seriesComp f.series A.mul = seriesComp A'.mul (seriesTensor f.series f.series) := by
    rw [← SeriesModule.series_tensorHom]
    exact ⟨congrArg SeriesModule.Hom.series, fun H => SeriesModule.hom_ext H⟩
  have hcomul : queComul A ≫ (f ⊗ₘ f) = f ≫ queComul A' ↔
      seriesComp (seriesTensor f.series f.series) A.comul = seriesComp A'.comul f.series := by
    rw [← SeriesModule.series_tensorHom]
    exact ⟨congrArg SeriesModule.Hom.series, fun H => SeriesModule.hom_ext H⟩
  have hone : queOne A ≫ f = queOne A' ↔ seriesComp f.series A.unit = A'.unit := by
    rw [← seriesComp_equiv_inj (ULift.moduleEquiv : ULift.{v} k ≃ₗ[k] k),
      FormalLinearMap.seriesComp_assoc]
    exact ⟨congrArg SeriesModule.Hom.series, fun H => SeriesModule.hom_ext H⟩
  have hcounit : queCounit A = f ≫ queCounit A' ↔ seriesComp A'.counit f.series = A.counit := by
    rw [eq_comm, ← equiv_seriesComp_inj (ULift.moduleEquiv : ULift.{v} k ≃ₗ[k] k).symm,
      ← FormalLinearMap.seriesComp_assoc]
    exact ⟨congrArg SeriesModule.Hom.series, fun H => SeriesModule.hom_ext H⟩
  refine ⟨fun H => ⟨hmul.1 H.mul, hone.1 H.one, hcomul.1 H.comul, hcounit.1 H.counit⟩, fun H => ?_⟩
  exact (isModel_queMaps (k₀ := ℚ) A).isHom (isModel_queMaps A') eq_zero_of_polynomial_X_smul
    (hmul.2 H.map_mul) (hone.2 H.map_unit) (hcomul.2 H.map_comul) (hcounit.2 H.map_counit)

/-- The constant terms of structure maps on `U(g)⟦ħ⟧` are the structure maps of `U(g)`. -/
structure HopfMaps.IsEnveloping (D : HopfMaps (envObj k g)) : Prop where
  mul : D.mul.series 0 = LinearMap.mul' k (UniversalEnvelopingAlgebra k g)
  one : D.one.series 0 (ULift.up 1) = (1 : UniversalEnvelopingAlgebra k g)
  comul : D.comul.series 0 = (hopfAlgebra.comul k g).toLinearMap
  counit : ∀ a, (D.counit.series 0 a).down = hopfAlgebra.counit k g a

/-- The constant terms of the structure maps of a QUE algebra are those of the enveloping
algebra. -/
theorem isEnveloping_queMaps : (queMaps A).IsEnveloping where
  mul := A.mul_zero
  one := by
    change seriesComp A.unit (seriesConst _) 0 (ULift.up 1) = 1
    rw [FormalLinearMap.seriesComp_seriesConst]
    change A.unit 0 1 = 1
    rw [A.unit_zero]
    exact map_one (algebraMap k (UniversalEnvelopingAlgebra k g))
  comul := by
    refine A.comul_zero.trans (congrArg AlgHom.toLinearMap (hopfAlgebra.algHom_ext k g fun x => ?_))
    rw [hopfAlgebra.comul_ι, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  counit a := (queCounit_zero A a).trans (LinearMap.congr_fun A.counit_zero a)

namespace Quantisation

variable (Q : Quantisation.{max u v} ℚ) {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g]
  [LieAlgebra k g] (A : QUEAlgebra k g)

/-- The structure maps of the co-Poisson Hopf monoid of a QUE algebra. -/
def classicalMaps : HopfMaps (envObj k g) :=
  Q.dequantise (homComplete_seriesModule ℚ k) (queMaps A)

/-- They satisfy the laws of a co-Poisson Hopf monoid. -/
theorem isClassical_classicalMaps :
    HopfMaps.IsClassical.{max u v} (Q.classicalMaps A) (constantPart ℚ) Polynomial.X :=
  Q.isClassical_dequantise _ (isModel_queMaps A)

/-- **Morphisms of QUE algebras are morphisms of their co-Poisson Hopf monoids.** -/
theorem isHom_classicalMaps_iff {g' : Type v} [LieRing g'] [LieAlgebra k g'] {A : QUEAlgebra k g}
    {A' : QUEAlgebra k g'} {f : envObj k g ⟶ envObj k g'} :
    (Q.classicalMaps A).IsHom (Q.classicalMaps A') f ↔ A.IsHom A' f.series := by
  refine ⟨fun H => ?_, fun H => Q.isHom_dequantise _ (isModel_queMaps A) (isModel_queMaps A')
    (isHom_queMaps_iff.2 H)⟩
  have h := Q.isHom_quantise (homComplete_seriesModule ℚ k) (Q.isClassical_classicalMaps A)
    (Q.isClassical_classicalMaps A') H
  rw [classicalMaps, classicalMaps, Q.quantise_dequantise _ (isModel_queMaps A),
    Q.quantise_dequantise _ (isModel_queMaps A')] at h
  exact isHom_queMaps_iff.1 h

/-- Modulo `ħ` they are the structure maps of the QUE algebra. -/
theorem series_zero_classicalMaps {a b : Word} (t : HopfTerm.{max u v} ℚ[X] a b) :
    ((Q.classicalMaps A).eval (RingHom.id ℚ[X]) t).series 0 =
      ((queMaps A).eval (RingHom.id ℚ[X]) t).series 0 := by
  obtain ⟨f, hf⟩ := Q.exists_eval_quantise_eq (homComplete_seriesModule ℚ k)
    (Q.isClassical_classicalMaps A) t
  have h := Q.quantise_dequantise (homComplete_seriesModule ℚ k) (isModel_queMaps A)
  rw [classicalMaps, h] at hf
  have h' := series_X_pow_smul (k₀ := ℚ) 1 0 f
  rw [pow_one, if_neg (by omega)] at h'
  rw [hf, SeriesModule.series_add, Pi.add_apply, h', add_zero]
  rfl

/-- The co-Poisson Hopf monoid of a QUE algebra reduces to `U(g)` modulo `ħ`. -/
theorem isEnveloping_classicalMaps : (Q.classicalMaps A).IsEnveloping where
  mul := (Q.series_zero_classicalMaps A .mul).trans (isEnveloping_queMaps A).mul
  one := (LinearMap.congr_fun (Q.series_zero_classicalMaps A .one) _).trans
    (isEnveloping_queMaps A).one
  comul := (Q.series_zero_classicalMaps A .comul).trans (isEnveloping_queMaps A).comul
  counit a := (congrArg (fun f => (f a).down) (Q.series_zero_classicalMaps A .counit)).trans
    ((isEnveloping_queMaps A).counit a)

/-- **Every co-Poisson Hopf monoid on `U(g)⟦ħ⟧` that reduces to `U(g)` comes from a QUE
algebra.** -/
theorem exists_classicalMaps_eq {D : HopfMaps (envObj k g)}
    (hD : HopfMaps.IsClassical.{max u v} D (constantPart ℚ) Polynomial.X) (h₀ : D.IsEnveloping) :
    ∃ A : QUEAlgebra k g, Q.classicalMaps A = D := by
  let hC := homComplete_seriesModule.{u, v} ℚ k
  have hE := Q.isModel_quantise hC hD
  have hzero : ∀ {a b : Word} (t : HopfTerm.{max u v} ℚ[X] a b),
      ((Q.quantise hC D).eval (RingHom.id ℚ[X]) t).series 0 =
        (D.eval (RingHom.id ℚ[X]) t).series 0 := fun t => by
    obtain ⟨f, hf⟩ := Q.exists_eval_quantise_eq hC hD t
    have h' := series_X_pow_smul (k₀ := ℚ) 1 0 f
    rw [pow_one, if_neg (by omega)] at h'
    rw [hf, SeriesModule.series_add, Pi.add_apply, h', add_zero]
  let _ := hE.hopfObj
  obtain ⟨A, h₁, h₂, h₃, h₄⟩ := FormalHom.SeriesModule.exists_queAlgebra_of_bimonObj k g
    ((hzero .mul).trans h₀.mul) ((congrArg (fun f => f (ULift.up 1)) (hzero .one)).trans h₀.one)
    ((hzero .comul).trans h₀.comul)
    (fun a => (congrArg (fun f => ULift.down (f a)) (hzero .counit)).trans (h₀.counit a))
  refine ⟨A, ?_⟩
  have hmul : queMul A = (Q.quantise hC D).mul := SeriesModule.hom_ext h₁
  have hcomul : queComul A = (Q.quantise hC D).comul := SeriesModule.hom_ext h₃
  have hone : queOne A = (Q.quantise hC D).one := SeriesModule.hom_ext <| by
    change seriesComp A.unit _ = _
    rw [h₂, SeriesModule.scalarUnit, ← FormalLinearMap.seriesConst_eq_const]
    exact seriesComp_seriesConst_symm _ _
  have hcounit : queCounit A = (Q.quantise hC D).counit := SeriesModule.hom_ext <| by
    change seriesComp _ A.counit = _
    rw [h₄, SeriesModule.scalarCounit, ← FormalLinearMap.seriesConst_eq_const]
    exact seriesConst_symm_seriesComp _ _
  have H : (queMaps A).IsHom (Q.quantise hC D) (𝟙 (envObj k g)) :=
    (isModel_queMaps (k₀ := ℚ) A).isHom hE eq_zero_of_polynomial_X_smul
      (by simp [hmul]) (by simp [hone]) (by simp [hcomul]) (by simp [hcounit])
  have hA : queMaps A = Q.quantise hC D := HopfMaps.ext hmul hone hcomul hcounit
    (by simpa using H.antipode) (by simpa using H.antipodeInv) (by simpa using H.cobracket)
  rw [classicalMaps, hA, Q.dequantise_quantise hC hD]

end Quantisation

end FurtherTheorems.EtingofKazhdan
