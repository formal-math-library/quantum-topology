/-
The functor of primitive elements modulo `ħ`.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.PrimitiveFunctor

/-!
# The functor of primitive elements modulo `ħ`

The Lie bialgebra of primitive elements of a co-Poisson deformation of `U(g)` is a Lie bialgebra
over `k⟦ħ⟧` that reduces to `g` modulo `ħ`, with the cobracket of the co-Poisson bracket.

## Main results

* `FurtherTheorems.EtingofKazhdan.CoPoissonEnv.lieEquiv_lie`,
  `FurtherTheorems.EtingofKazhdan.CoPoissonEnv.cobracket_lieEquiv`: the Lie bialgebra modulo `ħ`.
* `FurtherTheorems.EtingofKazhdan.CoPoissonEnv.map_zero`: the morphisms modulo `ħ`.
-/

universe u v

open CategoryTheory MonoidalCategory
open FormalHom (SeriesModule)
open FormalHom.SeriesModule (envObj)
open scoped ComonObj MonObj TensorProduct

namespace FurtherTheorems.EtingofKazhdan.CoPoissonEnv

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] {A B : CoPoissonEnv.{u, v} k}

/-- The inclusion of the primitive elements is injective modulo `ħ`. -/
theorem incl_series_injective : Function.Injective (A.primitivePart.incl.series 0) := by
  have h := congrArg (fun f => f.series 0) A.primitivePart.incl_proj
  rw [series_comp_zero] at h
  exact Function.LeftInverse.injective (g := A.primitivePart.proj.series 0) fun x =>
    LinearMap.congr_fun h x

omit [CharZero k] in
/-- The commutator modulo `ħ`. -/
theorem commutator_zero (x y : A.lie) : (commutator (envObj k A.lie)).series 0
    (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k y) =
      UniversalEnvelopingAlgebra.ι k ⁅x, y⁆ := by
  rw [commutator, SeriesModule.series_sub, Pi.sub_apply, series_comp_zero,
    A.isEnvelopingModH.mul, LieHom.map_lie]
  rfl

variable (A) in
/-- The space of primitive elements modulo `ħ`. -/
def lieEquiv : A.lie ≃ₗ[k] ((primitiveFunctor.{u, v} k).obj A).carrier :=
  LinearEquiv.refl k A.lie

/-- The bracket of the primitive elements reduces to that of `g` modulo `ħ`. -/
theorem lieEquiv_lie (x y : A.lie) : A.lieEquiv ⁅x, y⁆ =
    ((primitiveFunctor.{u, v} k).obj A).bracket 0 (A.lieEquiv x) (A.lieEquiv y) := by
  have h := congrArg (fun f => f.series 0 (ULift.up x ⊗ₜ[k] ULift.up y))
    A.primitivePart.bracket_incl
  rw [series_comp_zero, series_comp_zero, series_tensorHom_zero, LinearMap.comp_apply,
    LinearMap.comp_apply, TensorProduct.map_tmul, A.incl_series_zero (ULift.up x),
    A.incl_series_zero (ULift.up y)] at h
  exact congrArg ULift.down (incl_series_injective
    (h.trans ((commutator_zero x y).trans (A.incl_series_zero (ULift.up _)).symm))).symm

/-- The cobracket of the primitive elements modulo `ħ`. -/
theorem cobracket_lieEquiv (x : A.lie) :
    TensorProduct.map (UniversalEnvelopingAlgebra.ι k).toLinearMap
        (UniversalEnvelopingAlgebra.ι k).toLinearMap
        (TensorProduct.map A.lieEquiv.symm.toLinearMap A.lieEquiv.symm.toLinearMap
          (((primitiveFunctor.{u, v} k).obj A).cobracket 0 (A.lieEquiv x))) =
      (CoPoissonObj.cobracket (B := envObj k A.lie)).series 0
        (UniversalEnvelopingAlgebra.ι k x) := by
  have h := congrArg (fun f => f.series 0 (ULift.up x)) A.primitivePart.cobracket_incl
  rw [series_comp_zero, series_comp_zero, series_tensorHom_zero, LinearMap.comp_apply,
    LinearMap.comp_apply, A.incl_series_zero (ULift.up x)] at h
  rw [← h]
  have h' : ∀ t : ULift.{u} A.lie ⊗[k] ULift.{u} A.lie,
      TensorProduct.map (UniversalEnvelopingAlgebra.ι k).toLinearMap
        (UniversalEnvelopingAlgebra.ι k).toLinearMap
        (TensorProduct.map ULift.moduleEquiv.toLinearMap ULift.moduleEquiv.toLinearMap t) =
      TensorProduct.map (A.primitivePart.incl.series 0) (A.primitivePart.incl.series 0) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact congrArg₂ (· ⊗ₜ ·) (A.incl_series_zero a).symm (A.incl_series_zero b).symm
    | add s t hs ht => simp only [_root_.map_add, hs, ht]
  refine Eq.trans ?_ (h' _)
  refine congrArg (TensorProduct.map _ _) ?_
  exact LinearMap.congr_fun TensorProduct.map_id _

/-- The restriction of a morphism to the primitive elements, modulo `ħ`. -/
theorem map_zero (F : A ⟶ B) (x : A.lie) :
    F.hom.series 0 (UniversalEnvelopingAlgebra.ι k x) =
      UniversalEnvelopingAlgebra.ι k
        (B.lieEquiv.symm (((primitiveFunctor.{u, v} k).map F).1 0 (A.lieEquiv x))) := by
  have := F.isBimonHom
  have h := congrArg (fun f => f.series 0 (ULift.up x))
    (A.primitivePart.map_incl B.primitivePart F.hom)
  rw [series_comp_zero, series_comp_zero, LinearMap.comp_apply, LinearMap.comp_apply,
    A.incl_series_zero (ULift.up x)] at h
  exact h.symm.trans (B.incl_series_zero _)

end FurtherTheorems.EtingofKazhdan.CoPoissonEnv
