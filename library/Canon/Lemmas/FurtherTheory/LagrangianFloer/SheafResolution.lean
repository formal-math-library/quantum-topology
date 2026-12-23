/-
The direct image of the resolution of a sheaf.
-/
import Canon.Lemmas.ClassicalLanglands.RightDerivedDegreeZero
import Canon.Lemmas.FurtherTheory.LagrangianFloer.DirectImage

/-!
# The direct image of the resolution of a sheaf

In degree zero the derived direct image of a sheaf is its direct image.

## Main results

* `FurtherTheory.LagrangianFloer.quasiIsoAt_directImage_toResolution`
-/

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {k : Type} [CommRing k] {U V : TopCat.{0}} (g : V ⟶ U)

/-- In degree zero the direct image of the resolution of a sheaf is that of the sheaf. -/
theorem quasiIsoAt_directImage_toResolution (S : V.Sheaf (ModuleCat.{0} k)) :
    QuasiIsoAt ((directImageFunctor k g).map
      ((toResolution k V).app ((CochainComplex.singleFunctor _ 0).obj S))) 0 := by
  let K := (CochainComplex.singleFunctor (V.Sheaf (ModuleCat.{0} k)) 0).obj S
  have : K.IsStrictlyGE 0 := inferInstanceAs
    (CochainComplex.IsStrictlyGE ((CochainComplex.singleFunctor _ 0).obj S) 0)
  obtain ⟨J, j, hj, hJ, hJa⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K := K) 0
  have := CochainComplex.isKInjective_of_injective J 0
  obtain ⟨-, hJ', _, -⟩ := resolution_spec k J
  obtain ⟨-, hK, _, -⟩ := resolution_spec k K
  have h₁ : QuasiIso ((toResolution k V).app K ≫ (resolution k V).map j) :=
    (toResolution k V).naturality j ▸ quasiIso_comp (hφ := hj) (hφ' := hJ') _ _
  have := quasiIso_of_comp_left (hφ := hK) ((toResolution k V).app K) ((resolution k V).map j)
  have h₂ := quasiIso_directImage_map g ((resolution k V).map j)
  have h₃ := (TopCat.Sheaf.pushforward (ModuleCat.{0} k) g).quasiIsoAt_zero_map S j
  have h₄ := quasiIso_directImage_map g (I := J) ((toResolution k V).app J)
  have e : (directImageFunctor k g).map ((toResolution k V).app K) ≫
      (directImageFunctor k g).map ((resolution k V).map j) =
        (directImageFunctor k g).map j ≫ (directImageFunctor k g).map ((toResolution k V).app J) :=
    ((directImageFunctor k g).map_comp _ _).symm.trans
      ((congrArg (directImageFunctor k g).map ((toResolution k V).naturality j).symm).trans
        ((directImageFunctor k g).map_comp _ _))
  exact quasiIsoAt_of_comp_right (hφ' := h₂.quasiIsoAt 0)
    (hφφ' := e ▸ quasiIsoAt_comp (hφ := h₃) (hφ' := h₄.quasiIsoAt 0) _ _ 0) _ _ 0

end FurtherTheory.LagrangianFloer

end
