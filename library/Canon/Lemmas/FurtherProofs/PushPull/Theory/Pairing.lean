/-
The circle is its own dual in a two-dimensional theory.
-/
import Canon.Lemmas.Bordism.CirclePairing
import Canon.Lemmas.Bordism.TorusSum
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeGenus

/-!
# The cylinder with two outgoing ends

The sphere with two outgoing circles is a disc followed by the reversed pair of pants.  In a
two-dimensional theory it makes the value on the circle its own dual, with the trace pairing.

## Main results

* `BordismB.TQFT.exists_exactPairing_circle`: this duality.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe u

noncomputable section

namespace BordismB

/-- The genus of a bordism of a given type. -/
theorem genus_eq_of_isOfType {M N : ClosedOrientedManifold 1} (W : BordismB M N) {g b : ℕ}
    (hW : Surface.IsOfType W.carrier g b 0) (c : ConnectedComponents W.carrier) : genus W c = g :=
  have := hW.connectedSpace
  (isOfType_carrier_of_connectedSpace W c).genus_unique hW

/-- The sphere with two outgoing circles is a disc followed by the reversed pair of pants. -/
theorem mk_disc_comp_mk_copants_eq
    (W : BordismB (𝟙_ (ClosedOrientedManifold 1)) (circle ⊗ circle))
    (hW : Surface.IsOfType W.carrier 0 2 0) :
    @CategoryStruct.comp (ClosedOrientedManifold 1) _ (𝟙_ _) circle (circle ⊗ circle) (Hom.mk disc)
      (Hom.mk copants) = Hom.mk W := by
  have hc := Hom.compCount_comp_eq_one compCount_mk_disc isInSurjective_mk_copants
  have hg := Hom.genusSum_comp (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle)
    (Hom.mk copants : circle ⟶ circle ⊗ circle)
  rw [hc, compCount_mk_disc, compCount_mk_copants, genusSum_mk_disc, genusSum_mk_copants,
    card_circles_circle] at hg
  generalize @CategoryStruct.comp (ClosedOrientedManifold 1) _ (𝟙_ _) circle (circle ⊗ circle)
    (Hom.mk disc) (Hom.mk copants) = f at hc hg
  obtain ⟨W', rfl⟩ := Hom.exists_rep f
  have := hW.connectedSpace
  have := connectedSpace_of_compCount_mk W' hc
  refine Hom.mk_eq_mk_iff.2 (equiv_of_genus_eq W' W fun c c' => ?_)
  rw [genus_eq_of_isOfType W hW, genus_eq_genusSum]
  omega

variable {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))

/-- The other copairing law on the circle. -/
theorem TQFT.rid_lTensor_circleComul_circleUnit_tmul (a : Z.obj circle) :
    TensorProduct.rid k (Z.obj circle) ((Z.circleCounit ∘ₗ Z.circleMul).lTensor (Z.obj circle)
      (TensorProduct.assoc k (Z.obj circle) (Z.obj circle) (Z.obj circle)
        (Z.circleComul (Z.circleUnit 1) ⊗ₜ a))) = a := by
  have h1 := LinearMap.congr_fun Z.circleComul_comp_circleMul_eq_lTensor (Z.circleUnit 1 ⊗ₜ a)
  have h2 := LinearMap.congr_fun Z.circleMul_comp_rTensor_circleUnit ((1 : k) ⊗ₜ a)
  have h3 := LinearMap.congr_fun Z.lTensor_circleCounit_comp_circleComul a
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, one_smul] at h1 h2 h3
  rw [h2] at h1
  rw [LinearMap.lTensor_comp, LinearMap.comp_apply, ← h1, h3]
  simp

/-- **The circle is its own dual.** -/
theorem TQFT.exists_exactPairing_circle
    (W : BordismB (𝟙_ (ClosedOrientedManifold 1)) (circle ⊗ circle))
    (hW : Surface.IsOfType W.carrier 0 2 0) :
    let A := Z.obj circle
    let ω : 𝟙_ (ModuleCat.{u} k) ⟶ A ⊗ A :=
      ε Z.toFunctor ≫ Z.map (Hom.mk W) ≫ δ Z.toFunctor circle circle
    ω.hom = Z.circleComul.comp Z.circleUnit ∧
      ∃ P : ExactPairing A A, P.coevaluation' = ω ∧
        P.evaluation' = ModuleCat.homEquiv.symm (Z.circleCounit.comp Z.circleMul) := by
  intro A ω
  have hω : ω.hom = Z.circleComul.comp Z.circleUnit := by
    rw [← Z.hom_map_mk_disc_comp_mk_copants, mk_disc_comp_mk_copants_eq W hW]
  have h1 := LinearMap.congr_fun hω (1 : k)
  refine ⟨hω, ⟨ω, ModuleCat.homEquiv.symm (Z.circleCounit.comp Z.circleMul), ?_, ?_⟩, rfl, rfl⟩
  · refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext fun a => LinearMap.ext_ring ?_))
    refine (TensorProduct.lid k (Z.obj circle)).injective ?_
    refine Eq.trans (congrArg (fun x => TensorProduct.lid k (Z.obj circle)
      ((Z.circleCounit ∘ₗ Z.circleMul).rTensor (Z.obj circle)
        ((TensorProduct.assoc k (Z.obj circle) (Z.obj circle) (Z.obj circle)).symm (a ⊗ₜ x)))) h1)
      ((Z.lid_rTensor_tmul_circleComul_circleUnit a).trans ?_)
    exact ((one_smul k ((1 : k) • a)).trans (one_smul k a)).symm
  · refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext_ring (LinearMap.ext fun a => ?_)))
    refine (TensorProduct.rid k (Z.obj circle)).injective ?_
    refine Eq.trans (congrArg (fun x => TensorProduct.rid k (Z.obj circle)
      ((Z.circleCounit ∘ₗ Z.circleMul).lTensor (Z.obj circle)
        (TensorProduct.assoc k (Z.obj circle) (Z.obj circle) (Z.obj circle) (x ⊗ₜ a)))) h1)
      ((Z.rid_lTensor_circleComul_circleUnit_tmul a).trans ?_)
    exact ((one_smul k ((1 : k) • a)).trans (one_smul k a)).symm

end BordismB
