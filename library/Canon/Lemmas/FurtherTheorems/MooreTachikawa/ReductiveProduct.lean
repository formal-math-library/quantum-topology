/-
A product of reductive complex groups is reductive.
-/
import Canon.Lemmas.AffineGroup.Cohomological.EquivariantModule
import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.Hopf.ReductiveLinearlyReductive
import Canon.Lemmas.SatakeTheory.Existence.Haar.InjectiveComodules
import Canon.Lemmas.SatakeCategory.DualGroup.Reductive

/-!
# Products of reductive groups

A normalised integral makes all comodules injective, hence semisimple.  Reductive complex groups
have one, the comodules of a product of two groups with semisimple comodules are semisimple, and a
linearly reductive group is reductive.

## Main results

* `FurtherTheorems.MooreTachikawa.isReductive_tensorProduct`: the product is reductive.
-/

noncomputable section

open TensorProduct CategoryTheory HopfAlgebra

namespace FurtherTheorems.MooreTachikawa

/-- Over a field every comodule is injective when there is a normalised integral. -/
theorem injective_of_isNormalizedIntegral {k H : Type} [Field k] [CommRing H]
    [HopfAlgebra k H] {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (M : Comod.{0, 0, 0} k H) : Injective M := by
  refine RightComodule.EquivariantModule.injective (P := RightComodule.trivialAlgebra k H k)
    ⟨M, fun a m ↦ ?_⟩ (SatakeTheory.isTotalIntegral_comp_antipode hμ)
  rw [map_smul, RightComodule.trivialAlgebra_coact]
  induction M.coact m using TensorProduct.induction_on with
  | zero => simp
  | tmul x h => simp [TensorProduct.smul_tmul']
  | add x y hx hy => rw [smul_add, map_add, hx, hy]

/-- With a normalised integral all comodules are semisimple. -/
theorem isActSemisimple_of_isNormalizedIntegral {k H : Type} [Field k] [CommRing H]
    [HopfAlgebra k H] {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (M : FDComod k H) : FDComod.IsActSemisimple M := by
  refine FDComod.isActSemisimple_of_forall_exists_idempotent M fun W hW ↦ ?_
  let N := FDComod.ofStable M W hW
  have := injective_of_isNormalizedIntegral hμ N.toComod
  let i : N.toComod ⟶ M.toComod :=
    ⟨(FDComod.ofStableι M W hW).1, (FDComod.ofStableι M W hW).2⟩
  have : Mono i := (Comod.forget k H).mono_of_mono_map
    ((ModuleCat.mono_iff_injective _).mpr (Subtype.val_injective (p := (· ∈ W))))
  let r : M.toComod ⟶ N.toComod := Injective.factorThru (𝟙 _) i
  have hr : i ≫ r = 𝟙 _ := Injective.comp_factorThru _ _
  refine ⟨Comod.Hom.toLinearMap (r ≫ i), ?_, fun φ ↦ ?_, ?_⟩
  · rw [← Comod.toLinearMap_comp, Category.assoc, ← Category.assoc i, hr, Category.id_comp]
  · exact FDComod.act_comm φ (M := M) (N := M) ⟨(r ≫ i).1, (r ≫ i).2⟩
  · refine le_antisymm ?_ fun w hw ↦ ⟨w, ?_⟩
    · rintro _ ⟨v, rfl⟩
      exact (Comod.Hom.toLinearMap r v : W).2
    · exact congrArg (Subtype.val (p := (· ∈ W)))
        (LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap hr) (⟨w, hw⟩ : W))

/-- The product of two reductive complex groups is reductive. -/
theorem isReductive_tensorProduct {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B]
    [HopfAlgebra ℂ B] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B] (hA : IsReductive ℂ A)
    (hB : IsReductive ℂ B) : IsReductive ℂ (A ⊗[ℂ] B) := by
  have : Nontrivial A := (Bialgebra.counitAlgHom ℂ A).toRingHom.domain_nontrivial
  have : Nontrivial B := (Bialgebra.counitAlgHom ℂ B).toRingHom.domain_nontrivial
  have : Algebra.FiniteType ℂ (A ⊗[ℂ] B) := .trans (S := A) inferInstance inferInstance
  obtain ⟨μ, hμ⟩ := RightComodule.exists_isNormalizedIntegral hA.hasStableComplements
  obtain ⟨ν, hν⟩ := RightComodule.exists_isNormalizedIntegral hB.hasStableComplements
  exact SatakeCategory.isReductive_of_isActSemisimple
    (FDComod.isActSemisimple_externalTensor (isActSemisimple_of_isNormalizedIntegral hμ)
      (isActSemisimple_of_isNormalizedIntegral hν))

end FurtherTheorems.MooreTachikawa
