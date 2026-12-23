/-
A Deligne tensor product of separable tensor categories is separable.
-/
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.DrinfeldCenter.RegularSeparable
import Canon.Lemmas.FusionFieldTheory.Separable.CentralSection
import Canon.Lemmas.TensorCat.Dual.CenterCoendProd
import Canon.Lemmas.TensorCat.Dual.DeligneSemisimple
import Canon.Lemmas.TensorCat.Dual.Generation
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Canon.Lemmas.TensorCat.TCSep.CenterAverage
import Canon.TensorCat.TC.Product

/-!
# Products of separable tensor categories

Let `E` be a Deligne tensor product of tensor categories `C` and `D` with semisimple underlying
categories over a perfect field. Averaging data of `C` and of `D` give one of `C × D`, and
averaging along `(c, d) ↦ c ⊠ d` makes every morphism of the Drinfeld centre of `E` von Neumann
regular: every object of `E` is a quotient, hence a retract, of some `c ⊠ d`.

* `FusionFieldTheory.Separable.exists_comp_comp_eq_product`: the regularity.
* `FusionFieldTheory.Separable.isSeparable_product`: so a Deligne tensor product of separable
  tensor categories is separable.
-/

universe w

open CategoryTheory MonoidalCategory TensorCat

namespace FusionFieldTheory.Separable

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, w, w + 1} k}

/-- With averaging data on both factors, the morphisms of the Drinfeld centre of a Deligne
tensor product of semisimple tensor categories are von Neumann regular. -/
theorem exists_comp_comp_eq_product [PerfectField k] (T : FinTensorCat.Product C D E)
    [IsSemisimple C.carrier] [IsSemisimple D.carrier]
    (D₁ : AveragingDatum C.carrier) (h₁ : D₁.IsAdditivelyPresented)
    (D₂ : AveragingDatum D.carrier) (h₂ : D₂.IsAdditivelyPresented)
    {X Y : DrinfeldCenter E.carrier} (φ : X ⟶ Y) : ∃ ψ : Y ⟶ X, φ ≫ ψ ≫ φ = φ := by
  obtain ⟨A, hA⟩ := AveragingDatum.exists_prod D₁ h₁ D₂ h₂
  have hdual : ∀ U : C.carrier × D.carrier, ∃ U', Nonempty (ExactPairing U U') := by
    obtain ⟨r₁⟩ := C.rigid
    obtain ⟨r₂⟩ := D.rigid
    exact fun U => ⟨(U.1ᘁ, U.2ᘁ), ⟨exactPairingProd U.1 U.1ᘁ U.2 U.2ᘁ⟩⟩
  have : Limits.HasKernels E.carrier := IsLocallyFinite.hasKernels k E.carrier
  have : IsSemisimple E.carrier := T.isDeligneTensorProduct.isSemisimple
  have hbil := T.isDeligneTensorProduct.isRightExactBilinear
  refine DrinfeldCenter.exists_comp_comp_eq_of_averagingDatum_functor T.functor A hdual
    (fun G _ => hA _ _ (fun d => ?_) fun c => ?_) (fun e => ?_)
    (fun f => exists_comp_comp_eq_of_isSemisimple k f) φ
  · have := (hbil.2 d).1
    exact (inferInstance :
      (((Functor.curry.obj T.functor).flip.obj d) ⋙ G).Additive)
  · have := (hbil.1 c).1
    exact (inferInstance : (((Functor.curry.obj T.functor).obj c) ⋙ G).Additive)
  · obtain ⟨c, d, π, hπ⟩ := T.isDeligneTensorProduct.exists_epi e
    have := IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k π
    exact ⟨(c, d), section_ π, π, IsSplitEpi.id π⟩

/-- A Deligne tensor product of separable tensor categories is separable. -/
theorem isSeparable_product (T : FinTensorCat.Product C D E) (hC : IsSeparable k C.carrier)
    (hD : IsSeparable k D.carrier) : IsSeparable k E.carrier := by
  have : PerfectField k := hC.1
  have : IsSemisimple C.carrier := hC.2.1.toIsSemisimple
  have : IsSemisimple D.carrier := hD.2.1.toIsSemisimple
  obtain ⟨D₁, h₁⟩ := exists_averagingDatum hC
  obtain ⟨D₂, h₂⟩ := exists_averagingDatum hD
  have hE : IsMultifusion k E.carrier :=
    { E.isFiniteAbelian, T.isDeligneTensorProduct.isSemisimple with
      rigid := E.rigid
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance }
  exact hE.isSeparable_of_regular_center fun φ => exists_comp_comp_eq_product T D₁ h₁ D₂ h₂ φ

end FusionFieldTheory.Separable
