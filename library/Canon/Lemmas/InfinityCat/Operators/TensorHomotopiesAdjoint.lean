import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.DualPairAdjunction
import Canon.Lemmas.InfinityCat.Operators.TensorHomotopies
import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Tensoring with a dualisable object has a right adjoint

An endomorphism exhibited by homotopies as tensoring with `b` is naturally equivalent to the
value of a tensor product at `b`, so it has a right adjoint when `b` has a dual.

## Main results

* `InfinityCat.Operators.TensorHomotopies.areNaturallyEquivalent`
* `InfinityCat.Operators.TensorHomotopies.exists_rightAdjoint`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

open SymmetricMonoidalInfinityCategory

namespace Operators.TensorHomotopies

variable {C : SymmetricMonoidalInfinityCategory.{u}} {φ : C.underlyingQCat ⟶ C.underlyingQCat}
  {b : (underlying C.proj : SSet.{u}) _⦋0⦌} (th : TensorHomotopies C φ b)
  {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
    (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T)

include th hT

/-- The endomorphism is naturally equivalent to the value of a tensor product at `b`. -/
theorem areNaturallyEquivalent :
    AreNaturallyEquivalent φ.hom (lift (𝟙 _) (SSet.const b) ≫ T) := by
  obtain ⟨F, G, hF, hG, hFG⟩ := hT
  have hC := C.isSymmetricMonoidal.isCoCartesianFibration
  have hs : th.start.hom ≫ C.proj = SSet.const (NFin.pt 2) := by
    rw [← th.ι₀_first, Category.assoc, th.first_proj, ι₀_snd_assoc, const_comp,
      yonedaEquiv_symm_app_vertex_zero, (NFin.rho.{u} 2 0).src_eq]
  let σ : (underlying C.proj : SSet.{u}) ⟶ (fibre C.proj (NFin.pt 2) : SSet.{u}) :=
    Subcomplex.lift th.start.hom (range_le_fibre _ _ _ hs)
  have hσ : σ ≫ (fibre C.proj (NFin.pt 2)).ι = th.start.hom := Subcomplex.lift_ι _ _
  have h₀ : AreNaturallyEquivalent (σ ≫ G 0) (𝟙 _) :=
    (hG 0).areNaturallyEquivalent_comp_of_transformation hC
      ⟨th.first_proj, th.coCartesian_first⟩ (th.ι₀_first.trans hσ.symm)
      (th.ι₁_first.trans (Category.id_comp _).symm)
  have h₁ : AreNaturallyEquivalent (σ ≫ G 1) (SSet.const b) :=
    (hG 1).areNaturallyEquivalent_comp_of_transformation hC
      ⟨th.second_proj, th.coCartesian_second⟩ (th.ι₀_second.trans hσ.symm)
      (th.ι₁_second.trans (const_comp b (fibre C.proj (NFin.pt 1)).ι).symm)
  have h₂ : AreNaturallyEquivalent (σ ≫ F) φ.hom :=
    hF.areNaturallyEquivalent_comp_of_transformation hC
      ⟨th.product_proj, th.coCartesian_product⟩ (th.ι₀_product.trans hσ.symm) th.ι₁_product
  refine (h₂.symm.trans (hFG.comp_left σ)).trans ?_
  have hpair := (AreNaturallyEquivalent.prod_lift h₀ h₁).comp_right T
  rwa [← comp_lift, Category.assoc] at hpair

/-- **Tensoring with a dualisable object has a right adjoint.** -/
theorem exists_rightAdjoint
    (hb : ∃ d, Nonempty (ExactPairing (colourAt C b) d)) :
    ∃ G : C.underlyingQCat ⟶ C.underlyingQCat, Nonempty (InfinityCat.Adjunction φ G) := by
  obtain ⟨d, ⟨p⟩⟩ := hb
  let U := underlyingToColours C
  obtain ⟨d', hd'⟩ := Truncated.HomotopyCategory.mk_surjective (U.objPreimage d)
  let i : objColour d' ≅ d := eqToIso (congrArg U.obj hd') ≪≫ U.objObjPreimageIso d
  let : ExactPairing (objColour b) d := p
  let : ExactPairing (objColour b) (objColour d') := exactPairingCongrRight i
  let : ExactPairing (objColour d') (objColour b) := BraidedCategory.exactPairing_swap _ _
  obtain ⟨adj⟩ := exists_adjunction_of_exactPairing hT b d'
  let A := (underlying C.proj : SSet.{u})
  have : Quasicategory A := quasicategory_fibre_proj C _
  obtain ⟨i₁⟩ := nonempty_diagramColour_tensor_iso (C := C) hT (𝟙 A) (SSet.const b)
  obtain ⟨i₂⟩ := nonempty_diagramColour_tensor_iso (C := C) hT (SSet.const b) (𝟙 A)
  have hswap : AreNaturallyEquivalent (lift (𝟙 A) (SSet.const b) ≫ T)
      (lift (SSet.const b) (𝟙 A) ≫ T) :=
    nonempty_diagramColour_iso_iff.1 ⟨i₁.symm ≪≫
      BraidedCategory.braiding (diagramColour (𝟙 A)) (diagramColour (SSet.const b)) ≪≫ i₂⟩
  refine exists_rightAdjoint_of_equivalence φ adj (ΦC := 𝟙 C.underlyingQCat)
    (ΦD := 𝟙 C.underlyingQCat) (isEquivalence_of_isIso (𝟙 A)) (isEquivalence_of_isIso (𝟙 A)) ?_
  change AreNaturallyEquivalent (φ.hom ≫ 𝟙 A) (𝟙 A ≫ lift (SSet.const b) (𝟙 A) ≫ T)
  rw [Category.comp_id, Category.id_comp]
  exact (th.areNaturallyEquivalent hT).trans hswap

end Operators.TensorHomotopies

end InfinityCat
