/-
Trivialisations of the quantum group over formal power series, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalModuleTensor
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.WeightFunctor
import Canon.Published2.DrinfeldDeformation.Trivialisation

/-!
# Trivialisations of the quantum group

The proofs take an isomorphism of the quantum group over formal power series with `U(g)[[h]]` that
fixes the Cartan generators.

## Main definitions

* `Published2.Links.WeightDeformation.trivialisationEquiv`: these isomorphisms are the official
  ones.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open Canon.FormalQuantumGroup.Classical (serreGen)
open CartanMatrix (Generators)
open Hadic (FormalSeries)
open QuantumGroup (CartanDatum UhB)
open Published2.DrinfeldDeformation (FixesCartan)

namespace Published2.Links.WeightDeformation

universe u w

variable {k : Type u} [Field k] [Algebra ℚ k] {I : Type w} [DecidableEq I] {C : CartanDatum I}
  {d : I → kˣ} {t : k⟦X⟧} (ht : ∀ i, C.d i • t = PowerSeries.C (half d i))

/-- The isomorphism of the proofs as an official one. -/
def toOfficial (τ : EnvelopingTrivialisation C.toOther d) : UhB k C t ≃ₐ[k⟦X⟧]
    FormalSeries (UniversalEnvelopingAlgebra k (C.toOther.lieAlgebra k)) :=
  (FormalUh.parameterEquiv ht).symm.trans <|
    AlgEquiv.ofRingEquiv (f := τ.equiv.toRingEquiv.trans FormalSeries.toPowerSeries.symm)
      fun _ => (τ.equiv_mk _).trans (Canon.HAdic.extend_scalarSeries _ _)

/-- The value of the official isomorphism. -/
theorem toOfficial_parameterEquiv (τ : EnvelopingTrivialisation C.toOther d)
    (x : Canon.FormalQuantumGroup C.toOther.a d) :
    toOfficial ht τ (FormalUh.parameterEquiv ht x) =
      FormalSeries.toPowerSeries.symm (τ.equiv x) :=
  congrArg (fun y => FormalSeries.toPowerSeries.symm (τ.equiv y)) (AlgEquiv.symm_apply_apply _ x)

/-- The official isomorphism fixes the Cartan generators. -/
theorem fixesCartan_toOfficial (τ : EnvelopingTrivialisation C.toOther d) :
    FixesCartan (toOfficial ht τ) fun i => serreGen C.toOther k (.H i) := fun i => by
  rw [← FormalUh.parameterEquiv_H ht]
  refine (congrArg _ (toOfficial_parameterEquiv ht τ _)).trans ?_
  rw [RingEquiv.apply_symm_apply]
  exact (τ.equiv_mk _).trans ((Canon.HAdic.extend_apply_C _ _).trans (τ.series_H i))

variable (ψ : UhB k C t ≃ₐ[k⟦X⟧]
  FormalSeries (UniversalEnvelopingAlgebra k (C.toOther.lieAlgebra k)))

/-- The values of an official isomorphism on the quantum group of the proofs. -/
def valueEquiv : Canon.FormalQuantumGroup C.toOther.a d ≃ₐ[k]
    PowerSeries (UniversalEnvelopingAlgebra k (C.toOther.lieAlgebra k)) :=
  AlgEquiv.ofRingEquiv (f := (FormalUh.parameterEquiv ht).toRingEquiv.trans
    (ψ.toRingEquiv.trans FormalSeries.toPowerSeries)) fun c => by
      have h : algebraMap k (Canon.FormalQuantumGroup C.toOther.a d) c =
          algebraMap k⟦X⟧ (Canon.FormalQuantumGroup C.toOther.a d) (PowerSeries.C c) := by
        rw [← AlgHom.commutes (Canon.FormalQuantumGroup.mk C.toOther.a d),
          PowerSeries.algebraMap_apply]
        exact FormalUh.mk_C_algebraMap c
      rw [h]
      change FormalSeries.toPowerSeries (ψ (FormalUh.parameterEquiv ht
        (algebraMap k⟦X⟧ _ (PowerSeries.C c)))) = _
      rw [AlgEquiv.commutes, AlgEquiv.commutes, PowerSeries.algebraMap_apply]
      exact PowerSeries.map_C
        (algebraMap k (UniversalEnvelopingAlgebra k (C.toOther.lieAlgebra k))) c

/-- The values of an official isomorphism on the symbols. -/
def symbolSeries :
    Free I k →ₐ[k] PowerSeries (UniversalEnvelopingAlgebra k (C.toOther.lieAlgebra k)) :=
  (valueEquiv ht ψ).toAlgHom.comp ((Canon.FormalQuantumGroup.mk C.toOther.a d).comp
    (Canon.constSeries k (Free I k)))

/-- An official isomorphism is continuous: on series it is the extension of its values on the
symbols. -/
theorem valueEquiv_mk (u : PowerSeries (Free I k)) :
    valueEquiv ht ψ (Canon.FormalQuantumGroup.mk C.toOther.a d u) =
      Canon.HAdic.extend (symbolSeries ht ψ) u := by
  refine FormalSeries.toPowerSeries.symm.injective ?_
  refine congrFun (congrArg DFunLike.coe (Hadic.ringHom_ext_of_C (X : k⟦X⟧)
    (FormalSeries.toPowerSeries.symm.toRingHom.comp ((valueEquiv ht ψ).toRingEquiv.toRingHom.comp
      (Canon.FormalQuantumGroup.mk C.toOther.a d).toRingHom))
    (FormalSeries.toPowerSeries.symm.toRingHom.comp
      (Canon.HAdic.extend (symbolSeries ht ψ)).toRingHom) ?_ ?_ fun x => ?_)) u
  · change FormalSeries.toPowerSeries.symm (FormalSeries.toPowerSeries
      (ψ (FormalUh.parameterEquiv ht (Canon.FormalQuantumGroup.mk C.toOther.a d X)))) = _
    rw [FormalUh.mk_X, map_smul, map_one, map_smul, map_one, RingEquiv.symm_apply_apply]
  · change FormalSeries.toPowerSeries.symm (Canon.HAdic.extend (symbolSeries ht ψ) X) = _
    rw [Canon.HAdic.extend_X]
    exact FormalUh.toPowerSeries_symm_X
  · change _ = FormalSeries.toPowerSeries.symm
      (Canon.HAdic.extend (symbolSeries ht ψ) (PowerSeries.C x))
    rw [Canon.HAdic.extend_apply_C]
    rfl

/-- An official isomorphism that fixes the Cartan generators as one of the proofs. -/
def ofOfficial (h : FixesCartan ψ fun i => serreGen C.toOther k (.H i)) :
    EnvelopingTrivialisation C.toOther d where
  series := symbolSeries ht ψ
  equiv := valueEquiv ht ψ
  equiv_mk := valueEquiv_mk ht ψ
  series_H i := by
    refine Eq.trans ?_ (h i)
    rw [← FormalUh.parameterEquiv_H ht]
    rfl

/-- **Trivialisations of the quantum group**: the isomorphisms of the quantum group over formal
power series with `U(g)[[h]]` that fix the Cartan generators in the proofs
(`Canon.FormalQuantumGroup.EnvelopingTrivialisation`) are the official ones
(`Published2.DrinfeldDeformation.FixesCartan`), for every Cartan datum and every parameter. -/
def trivialisationEquiv : EnvelopingTrivialisation C.toOther d ≃
    {ψ : UhB k C t ≃ₐ[k⟦X⟧]
        FormalSeries (UniversalEnvelopingAlgebra k (C.toOther.lieAlgebra k)) //
      FixesCartan ψ fun i => serreGen C.toOther k (.H i)} where
  toFun τ := ⟨toOfficial ht τ, fixesCartan_toOfficial ht τ⟩
  invFun ψ := ofOfficial ht ψ.1 ψ.2
  left_inv τ := by
    have h : valueEquiv ht (toOfficial ht τ) = τ.equiv := AlgEquiv.ext fun x =>
      congrArg FormalSeries.toPowerSeries (toOfficial_parameterEquiv ht τ x)
    have hs : symbolSeries ht (toOfficial ht τ) = τ.series := AlgHom.ext fun x =>
      (AlgEquiv.congr_fun h _).trans ((τ.equiv_mk _).trans (Canon.HAdic.extend_apply_C _ x))
    obtain ⟨s, e, _, _⟩ := τ
    exact (EnvelopingTrivialisation.mk.injEq ..).mpr ⟨hs, h⟩
  right_inv ψ := Subtype.ext <| AlgEquiv.ext fun x => by
    obtain ⟨y, rfl⟩ := (FormalUh.parameterEquiv ht).surjective x
    exact toOfficial_parameterEquiv ht _ y

end Published2.Links.WeightDeformation

end
