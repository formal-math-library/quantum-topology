import Canon.DefectTQFT.AGS.MappingClassAction
import Canon.Lemmas.FurtherTheory.AGS.MarkedProjection
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.TensorCat.FusionSystem

/-!
# The moduli algebra of the sphere with two marked points

There is at most one state, up to multiples, on the sphere with two marked points, so its moduli
algebra consists of numbers.

## Main results

* `DefectTQFT.AGS.surjective_algebraMap_of_two_points`: every element of the moduli algebra is a
  number.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidedCategory TensorCat MonObj Module
open _root_.AGS FurtherTheory.AGS

namespace DefectTQFT.AGS

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint]
  {θ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} {K : Fin 2 → TensorCat.SimpleClass C} {𝔸 : Type*}
  [Semiring 𝔸] [Algebra ℂ 𝔸] {π : (𝟙_ C ⟶ (graphAlgebra F 0 2).X) →ₗ[ℂ] 𝔸}

/-- **The moduli algebra of the sphere with two marked points** consists of numbers. -/
theorem surjective_algebraMap_of_two_points (hπ : IsModuliProjection ℂ θ F 0 K π) :
    Function.Surjective (algebraMap ℂ 𝔸) := by
  classical
  obtain ⟨h, -, κ, M, hκ, hM, ⟨hs, -, h1, hk⟩, -⟩ := hπ
  generalize K ∘ Fin.rev = K at *
  have := h.1.1
  have : Finite (TensorCat.SimpleClass C) := h.2.1
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  have := TensorCat.IsLocallyFinite.hasFiniteBiproducts ℂ C
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨act, ha⟩ := exists_markedAction h F 0 2
  obtain ⟨-, -, π', -, -, h1', hk'⟩ :=
    ha.isCornerAlgebra_markedProjection h hκ hM K (LinearEquiv.refl ℂ _)
  have := IsLocallyFinite.finite_hom (k := ℂ) (𝟙_ C) (labelSpace F 0 K)
  have hV : finrank ℂ (𝟙_ C ⟶ labelSpace F 0 K) ≤ 1 := by
    obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
    have h := SimpleClass.fusionCoeff_unit_of_split ℂ (fun X _ f =>
      exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end ℂ X).2 f)
        (K 0) (K 1)
    rw [TensorCat.fusionCoeff,
      (Linear.homCongr ℂ e (whiskerRightIso (λ_ (K 0).out).symm (K 1).out)).finrank_eq] at h
    refine h.trans_le ?_
    split_ifs <;> simp
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hV
  intro y
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨c, hc⟩ := hv (π' x v)
  have hx : π' x = c • 1 := LinearMap.ext fun w => by
    obtain ⟨a, rfl⟩ := hv w
    rw [map_smul, ← hc, smul_comm]
    rfl
  have e : π (x - c • markedProjection ℂ κ F 0 K M) = 0 := by
    rw [hk, ← hk', map_sub, map_smul, h1', hx, sub_self]
  refine ⟨c, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, ← h1, ← map_smul, ← sub_add_cancel x (c • _), map_add, e,
    zero_add]

end DefectTQFT.AGS
