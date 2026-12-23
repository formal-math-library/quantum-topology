/-
Weight representations over formal power series as official topologically free modules.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalLift
import Canon.Lemmas.Links2.Proofs.SeriesModule.Action
import Canon.Lemmas.Links2.Proofs.WeightDeformation.Trivialisation
import Canon.Published2.DrinfeldDeformation.Module

/-!
# The deformation of weight representations

The proofs deform a weight representation at parameter one into one of the quantum group over formal
power series: `E i` and `F i` act as their images in `U(g)[[h]]`. Officially the quantum group acts
on a module `V[[h]]` through the isomorphism with `U(g)[[h]]`.

## Main definitions

* `Published2.Links.WeightDeformation.quantumFunctor`: weight representations as official modules
  over the quantum group.
* `Published2.Links.WeightDeformation.classicalFunctor`: weight representations at parameter one as
  official modules over `U(g)[[h]]`.
* `Published2.Links.WeightDeformation.deformEquivalenceIso`: the equivalence of the proofs is the
  official one.

## Main statements

* `Published2.Links.WeightDeformation.quantumAction_parameterEquiv`: the action of the quantum group
  is the one of the official universal property.
* `Published2.Links.WeightDeformation.deform_ofAction`: the deformed representation is the official
  one.
-/

noncomputable section

open CategoryTheory PowerSeries Canon.FormalQuantumGroup
open Canon (WeightRepresentation adicEval)
open Hadic (FormalSeries TopologicallyFreeModule)
open QuantumGroup (CartanDatum UhB)

namespace Published2.Links.WeightDeformation

universe u v w

attribute [local instance] WeightRepresentation.endAlgebra
  WeightRepresentation.endAlgebra_isScalarTower FormalUh.isAdicComplete_of_free

variable {k : Type u} [Field k] [Algebra ℚ k] {I : Type w} {C : CartanDatum I} {d : I → kˣ}
  {t : k⟦X⟧} (ht : ∀ i, C.d i • t = PowerSeries.C (half d i)) {Y : Type v} [AddCommGroup Y]
  {R : Canon.RootDatum C.toOther Y}

section Quantum

/-- A parameter of the weight representations has a logarithm as in the official quantum group. -/
theorem exists_parameter {q' : k⟦X⟧ˣ} (hq : ∀ i, q' ^ C.toOther.d i = q d i) :
    ∃ t : k⟦X⟧, ∀ i, C.d i • t = PowerSeries.C (half d i) := by
  have h0 : constantCoeff (q' : k⟦X⟧) ≠ 0 := (q'.isUnit.map constantCoeff).ne_zero
  refine ⟨PowerSeries.C (coeff 1 (q' : k⟦X⟧) / constantCoeff (q' : k⟦X⟧)), fun i => ?_⟩
  have h : (q' : k⟦X⟧) ^ C.d i = rescale (half d i) (exp k) :=
    (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val (hq i))
  have h1 := congrArg (coeff 0) h
  have h2 := congrArg (coeff 1) h
  rw [coeff_rescale, coeff_exp] at h1 h2
  rw [coeff_one_pow] at h2
  rw [coeff_zero_eq_constantCoeff_apply, map_pow] at h1
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (C.d_pos i).ne'
  rw [hn] at h1 h2 ⊢
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    div_one, map_one, mul_one, Nat.succ_sub_one, pow_succ] at h1 h2
  rw [← map_nsmul, ← h2, nsmul_eq_mul]
  congr 1
  field_simp
  linear_combination (-(n.succ : k) * coeff 1 (q' : k⟦X⟧)) * h1

variable {q' : k⟦X⟧ˣ} (hq : ∀ i, q' ^ C.toOther.d i = q d i) (W : WeightRepresentation R q')

/-- The action of the official quantum group on a weight representation, by the universal
property. -/
def quantumAction : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ W.space :=
  UhUniversal.lift C t (FormalUh.satisfiesRelations W.symbolAction ht fun _ h =>
    W.adicEval_symbolAction_rel hq h)

/-- **The action of the quantum group on a weight representation** in the proofs
(`Canon.FormalQuantumGroup.EnvelopingTrivialisation.formalAction`) is the official one of the
universal property (`Published2.UhUniversal.lift`), for every parameter. -/
theorem quantumAction_parameterEquiv (x : Canon.FormalQuantumGroup C.toOther.a d) :
    quantumAction ht hq W (FormalUh.parameterEquiv ht x) =
      EnvelopingTrivialisation.formalAction hq W x :=
  FormalUh.lift_equiv W.symbolAction ht _ x

variable {W} {W' : WeightRepresentation R q'}

/-- A morphism commutes with the action of the quantum group. -/
theorem quantumAction_natural (f : W ⟶ W') (a : UhB k C t) :
    f.toLinearMap ∘ₗ quantumAction ht hq W a = quantumAction ht hq W' a ∘ₗ f.toLinearMap := by
  obtain ⟨y, rfl⟩ := (FormalUh.parameterEquiv ht).surjective a
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal C.toOther.a d).ringCon) y
  have h (W : WeightRepresentation R q') : quantumAction ht hq W (FormalUh.parameterEquiv ht
      (Canon.FormalQuantumGroup.mk C.toOther.a d u)) = adicEval W.symbolAction u :=
    quantumAction_parameterEquiv ht hq W _
  exact (congrArg (f.toLinearMap ∘ₗ ·) (h W)).trans <|
    (Canon.adicEval_intertwine W.symbolAction W'.symbolAction f.toLinearMap
      (WeightRepresentation.symbolAction_natural f) u).trans
        (congrArg (· ∘ₗ f.toLinearMap) (h W')).symm

/-- The weight representations as official topologically free modules over the quantum group. -/
def quantumFunctor : WeightRepresentation R q' ⥤ TopologicallyFreeModule k (UhB k C t) where
  obj W := SeriesModule.ofAction (SeriesModule.coordinates k W.space) (quantumAction ht hq W)
  map f := SeriesModule.mapHom _ _ _ _ f.toLinearMap (quantumAction_natural ht hq f)
  map_id _ := SeriesModule.mapHom_id _ _
  map_comp f g := SeriesModule.mapHom_comp _ _ _ _ _ _ f.toLinearMap g.toLinearMap _ _ _

end Quantum

variable [DecidableEq I]

section Classical

variable (V : WeightRepresentation R (1 : k⟦X⟧ˣ))

/-- The action of the formal series over the enveloping algebra on a weight representation at
parameter one. -/
def classicalAction :
    FormalSeries (UniversalEnvelopingAlgebra k (C.toOther.lieAlgebra k)) →ₐ[k⟦X⟧]
      Module.End k⟦X⟧ V.space where
  toRingHom := (adicEval V.envelopingAction).toRingHom.comp FormalSeries.toPowerSeries.toRingHom
  commutes' r := by
    change adicEval V.envelopingAction (scalarSeries r) = _
    rw [Canon.adicEval_scalarSeries, Algebra.algebraMap_eq_smul_one]

omit [Algebra ℚ k] in
/-- The enveloping algebra acts coefficient by coefficient. -/
theorem classicalAction_apply
    (x : FormalSeries (UniversalEnvelopingAlgebra k (C.toOther.lieAlgebra k))) :
    classicalAction V x = adicEval V.envelopingAction (FormalSeries.toPowerSeries x) :=
  rfl

omit [Algebra ℚ k] in
variable {V} in
/-- A morphism commutes with the action of the enveloping algebra. -/
theorem classicalAction_natural {V' : WeightRepresentation R (1 : k⟦X⟧ˣ)} (f : V ⟶ V')
    (x : FormalSeries (UniversalEnvelopingAlgebra k (C.toOther.lieAlgebra k))) :
    f.toLinearMap ∘ₗ classicalAction V x = classicalAction V' x ∘ₗ f.toLinearMap :=
  Canon.adicEval_intertwine V.envelopingAction V'.envelopingAction f.toLinearMap
    (WeightRepresentation.envelopingAction_natural f) x

variable (R) in
/-- The weight representations at parameter one as official topologically free modules over the
formal series over the enveloping algebra. -/
def classicalFunctor : WeightRepresentation R (1 : k⟦X⟧ˣ) ⥤ TopologicallyFreeModule k
    (FormalSeries (UniversalEnvelopingAlgebra k (C.toOther.lieAlgebra k))) where
  obj V := SeriesModule.ofAction (SeriesModule.coordinates k V.space) (classicalAction V)
  map f := SeriesModule.mapHom _ _ _ _ f.toLinearMap (classicalAction_natural f)
  map_id _ := SeriesModule.mapHom_id _ _
  map_comp f g := SeriesModule.mapHom_comp _ _ _ _ _ _ f.toLinearMap g.toLinearMap _ _ _

end Classical

section Deform

variable {q' : k⟦X⟧ˣ} (hq : ∀ i, q' ^ C.toOther.d i = q d i)
  (τ : EnvelopingTrivialisation C.toOther d) (hD : C.toOther.IsFiniteType)
  (V : WeightRepresentation R (1 : k⟦X⟧ˣ))

/-- The quantum group acts on the deformed representation through the trivialisation. -/
theorem quantumAction_deform : quantumAction ht hq (τ.deform V hD hq) =
    (classicalAction V).comp (toOfficial ht τ).toAlgHom := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (FormalUh.parameterEquiv ht).surjective x
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal C.toOther.a d).ringCon) y
  have h : toOfficial ht τ (FormalUh.parameterEquiv ht
      (Canon.FormalQuantumGroup.mk C.toOther.a d u)) =
      FormalSeries.toPowerSeries.symm (Canon.HAdic.extend τ.series u) :=
    (toOfficial_parameterEquiv ht τ _).trans (congrArg _ (τ.equiv_mk u))
  refine (quantumAction_parameterEquiv ht hq _ _).trans
    (Eq.trans ?_ (congrArg (classicalAction V) h).symm)
  change adicEval (τ.deform V hD hq).symbolAction u = adicEval V.envelopingAction _
  rw [τ.symbolAction_deform]
  exact τ.adicEval_symbols V u

/-- **The deformation of a weight representation** through a trivialisation in the proofs
(`Canon.FormalQuantumGroup.EnvelopingTrivialisation.deform`) is the official one
(`Published2.DrinfeldDeformation.deform`): for every identification of the space with a module
`V[[h]]` the two are the same topologically free module over the quantum group. -/
theorem deform_ofAction {V₀ : Type u} [AddCommGroup V₀] [Module k V₀] [Module.Free k V₀]
    (e : V.space ≃ₗ[k⟦X⟧] FormalHom.Series V₀) :
    DrinfeldDeformation.deform (toOfficial ht τ) (SeriesModule.ofAction e (classicalAction V)) =
      SeriesModule.ofAction (M := (τ.deform V hD hq).space) e
        (quantumAction ht hq (τ.deform V hD hq)) :=
  (congrArg (SeriesModule.ofAction e) (quantumAction_deform ht hq τ hD V)).symm

/-- **The deformation is the official equivalence of categories**: the equivalence of the proofs
(`Canon.FormalQuantumGroup.EnvelopingTrivialisation.deformEquivalence`) corresponds to the official
one (`Published2.DrinfeldDeformation.deformEquivalence`) by the identities of the modules
`V[[h]]`. -/
def deformEquivalenceIso :
    classicalFunctor R ⋙ (DrinfeldDeformation.deformEquivalence (toOfficial ht τ)).functor ≅
      (τ.deformEquivalence hD hq).functor ⋙ quantumFunctor ht hq :=
  NatIso.ofComponents
    (fun V => SeriesModule.restrictIso (SeriesModule.coordinates k V.space) (classicalAction V)
      (toOfficial ht τ).toAlgHom (quantumAction_deform ht hq τ hD V).symm)
    fun {V V'} f => SeriesModule.restrict_mapHom (SeriesModule.coordinates k V.space)
      (SeriesModule.coordinates k V'.space) (toOfficial ht τ).toAlgHom
      (quantumAction_deform ht hq τ hD V).symm (quantumAction_deform ht hq τ hD V').symm
      f.toLinearMap (classicalAction_natural f)
      (quantumAction_natural ht hq ((τ.deformEquivalence hD hq).functor.map f))

end Deform

end Published2.Links.WeightDeformation

end
