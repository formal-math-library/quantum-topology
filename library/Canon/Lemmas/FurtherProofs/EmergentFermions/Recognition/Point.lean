/-
Monoidal 2-categories whose point particles are those of a fermion.
-/
import Canon.HigherFusion.FusionTwo.EmergentFermions.PointParticles
import Canon.Lemmas.HigherFusion.FusionTwo.UnitSwapChoice
import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Fermion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Simples.Fermion

/-!
# The point particle of a fermion

If the point particles of a monoidal 2-category are the representations of a fermionic supergroup
of order two, then they are the unit and a fermion, which passes itself with the sign `-1`.

## Main result

* `FurtherProofs.EmergentFermions.exists_isFermion_of_hasPointParticles`
-/

universe w₁ v₁ u₁

open CategoryTheory Bicategory MonoidalCategory TensorCat HigherFusion
open Functor.LaxMonoidal

namespace FurtherProofs.EmergentFermions

/-- The fermion among the representations of a supergroup of order two. -/
private theorem exists_representation {S : FiniteSupergroup.{0}} (hS : S.parity ≠ 1)
    (h₂ : Nat.card S.carrier = 2) : ∃ ψ : FDRep ℂ S.carrier, Simple ψ ∧
      IsEmpty (ψ ≅ 𝟙_ (FDRep ℂ S.carrier)) ∧ Nonempty (ψ ⊗ ψ ≅ 𝟙_ (FDRep ℂ S.carrier)) ∧
        (∀ X, Nonempty (X ≅ ψ) →
          FDRep.superBraiding S.parity S.parity_mem_center X X = -𝟙 (X ⊗ X)) ∧
        ∀ X, Simple X → Nonempty (X ≅ 𝟙_ (FDRep ℂ S.carrier)) ∨ Nonempty (X ≅ ψ) := by
  have : Fact (S.parity ∈ Subgroup.center S.carrier) := ⟨S.parity_mem_center⟩
  have : Fact (S.parity ^ 2 = 1) := ⟨(pow_two _).trans S.parity_mul_self⟩
  have := fdRep_isFusion ℂ S.carrier
  let b : BraidedCategory (FDRep ℂ S.carrier) :=
    (FDRep.Super.instSymmetricCategory (k := ℂ) (G := S.carrier) (u := S.parity)).toBraidedCategory
  have hb (X Y : FDRep ℂ S.carrier) : (b.braiding X Y).hom =
    FDRep.superBraiding S.parity S.parity_mem_center X Y := rfl
  obtain ⟨-, ψ, h1, h3, h4, h5, h6⟩ := @exists_fermion ℂ _ _ _ (FDRep ℂ S.carrier) _ _ _ _ b this S
    h₂ hS CategoryTheory.Equivalence.refl (inferInstanceAs (𝟭 (FDRep ℂ S.carrier)).Monoidal)
      (inferInstanceAs ((𝟭 (FDRep ℂ S.carrier)).Linear ℂ)) fun X Y =>
        (Category.id_comp _).trans (Category.comp_id _).symm
  refine ⟨ψ, h1, h3, h4, fun X ⟨i⟩ => ?_, h6⟩
  have h7 := @BraidedCategory.braiding_naturality (FDRep ℂ S.carrier) _ _ b _ _ _ _ i.hom i.hom
  have h8 := (congrArg ((i.hom ⊗ₘ i.hom) ≫ ·) h5).symm.trans h7
  refine ((cancel_mono (i.hom ⊗ₘ i.hom)).1 (Eq.trans ?_ h8)).symm
  rw [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp]
  exact congrArg Neg.neg (Category.comp_id _).symm

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}

/-- **A monoidal 2-category with the point particles of a fermion has a fermion.** -/
theorem exists_isFermion_of_hasPointParticles {S : FiniteSupergroup.{0}}
    (h : HasPointParticles ℂ MD S) (hS : S.parity ≠ 1) (h₂ : Nat.card S.carrier = 2) :
    ∃ Ψ : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit, IsFermion Ψ ∧
      ∀ θ, (MD.tensorUnit.endSwap θ Ψ Ψ).hom = -𝟙 (Ψ ≫ Ψ) := by
  obtain ⟨θ, e, _, hl, he⟩ := h
  let _ : Preadditive (EndMonoidal MD.tensorUnit.unit) :=
    inferInstanceAs (Preadditive (MD.tensorUnit.unit ⟶ MD.tensorUnit.unit))
  let _ : Linear ℂ (EndMonoidal MD.tensorUnit.unit) :=
    inferInstanceAs (Linear ℂ (MD.tensorUnit.unit ⟶ MD.tensorUnit.unit))
  obtain ⟨ψ, h1, h3, ⟨h4⟩, h5, h6⟩ := exists_representation hS h₂
  have : Simple (𝟙_ (FDRep ℂ S.carrier)) := (fdRep_isFusion ℂ S.carrier).simple_unit
  let F := e.functor
  let c : F.obj (e.inverse.obj ψ) ≅ ψ := e.counitIso.app ψ
  let u : 𝟙_ (FDRep ℂ S.carrier) ≅ F.obj (𝟙_ (EndMonoidal MD.tensorUnit.unit)) :=
    Functor.Monoidal.εIso F
  have hs {X Y : EndMonoidal MD.tensorUnit.unit} (i : F.obj X ≅ F.obj Y) : Nonempty (X ≅ Y) :=
    ⟨F.preimageIso i⟩
  have h7 : Simple (𝟙_ (EndMonoidal MD.tensorUnit.unit)) :=
    have : Simple (F.obj (𝟙_ (EndMonoidal MD.tensorUnit.unit))) := Simple.of_iso u.symm
    Functor.simple_of_simple_obj F _
  have h8 : Simple (e.inverse.obj ψ) := simple_obj e.inverse ψ
  refine ⟨e.inverse.obj ψ, ⟨h7, h8, ⟨fun i => h3.false (c.symm ≪≫ F.mapIso i ≪≫ u.symm)⟩,
    hs ((Functor.Monoidal.μIso F _ _).symm ≪≫ (c ⊗ᵢ c) ≪≫ h4 ≪≫ u), fun f hf => ?_⟩, fun θ' => ?_⟩
  · have : Simple (F.obj f) := simple_obj F f
    exact (h6 (F.obj f) this).imp (fun ⟨i⟩ => hs (i ≪≫ u)) fun ⟨i⟩ => hs (i ≪≫ c.symm)
  · rw [UnitBraiding.endSwap_eq_endSwap MD.tensorUnit θ θ']
    have h9 := he (e.inverse.obj ψ) (e.inverse.obj ψ)
    rw [h5 _ ⟨c⟩] at h9
    refine F.map_injective ((cancel_epi (μ F (e.inverse.obj ψ) (e.inverse.obj ψ))).1 (h9.trans ?_))
    have h10 : -𝟙 (e.inverse.obj ψ ⊗ e.inverse.obj ψ) = (-1 : ℂ) • 𝟙 _ := by
      rw [neg_smul, one_smul]
    refine Eq.trans ?_ (congrArg (_ ≫ F.map ·) h10.symm)
    rw [Functor.map_smul, F.map_id, Linear.comp_smul, Category.comp_id, Preadditive.neg_comp,
      Category.id_comp, neg_smul, one_smul]

end FurtherProofs.EmergentFermions
