/-
Super vector spaces are the representations of a group of order two.
-/
import Canon.HigherFusion.FusionTwo.Classification.Parity
import Canon.Lemmas.Checks.TannakianPart
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.SuperTannakian
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.Parity
import Canon.Lemmas.FurtherProofs.EmergentFermions.Supergroup.Fermionic
import Canon.Lemmas.TensorCat.GroupTheoretical.SuperTannakian
import Canon.Lemmas.TensorCat.WittGroup.SuperVecEmbedding

/-!
# Super vector spaces as representations

Over an algebraically closed field of characteristic zero, the category of super vector spaces is
the category of representations of a group of order two, with the exchange of tensor factors signed
by the generator. The parity of super vector spaces is the action of the generator.

## Main results

* `FurtherProofs.EmergentFermions.isParity_superVec`
* `FurtherProofs.EmergentFermions.exists_superVec_equivalence`
-/

open CategoryTheory MonoidalCategory TensorCat HigherFusion Functor.LaxMonoidal

universe u

namespace FurtherProofs.EmergentFermions

variable (k : Type u) [Field k]

/-- The parity of super vector spaces is `-1` on the odd line. -/
theorem isParity_superVec :
    IsParity fun V : (SuperVec k).1 => (HigherFusion.parity k).toIdInvolution.app V where
  natural f := (HigherFusion.parity k).toIdInvolution.naturality f
  unit := (HigherFusion.parity k).unit
  simple V _ hV := by
    obtain ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ := SuperVec.iso_unit_or_fermionLine_of_simple V
    · exact hV.elim i
    · have h1 : (HigherFusion.parity k).toIdInvolution.app (SuperVec.fermionLine k) = -𝟙 _ :=
        parityMap_odd k
      rw [← cancel_mono i.hom]
      refine ((HigherFusion.parity k).toIdInvolution.naturality i.hom).symm.trans ?_
      rw [h1]
      simp

variable [IsAlgClosed k] [CharZero k]

/-- **Super vector spaces are the representations of a group of order two**, with the exchange of
tensor factors signed by its generator. -/
theorem exists_superVec_equivalence : ∃ (H : Type u) (_ : Group H) (_ : Finite H) (v : H)
    (hv : v ∈ Subgroup.center H), v * v = 1 ∧ v ≠ 1 ∧ (∀ h, h = 1 ∨ h = v) ∧
      ∃ (e : (SuperVec k).1 ≌ FDRep k H) (_ : e.functor.Monoidal), e.functor.Linear k ∧
        (∀ X Y, μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
          FDRep.superBraiding v hv (e.functor.obj X) (e.functor.obj Y) ≫ μ e.functor Y X) ∧
        ∀ X, e.functor.map ((HigherFusion.parity k).toIdInvolution.app X) =
          FDRep.parity v hv (e.functor.obj X) := by
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  obtain ⟨H, _, _, v, hv, hv2, e, _, hl, he⟩ := isSupergroupRep_of_symmetric k
    (E := (SuperVec k).1) fun X Y => SymmetricCategory.symmetry X Y
  have : e.symm.functor.Additive := Functor.additive_of_preserves_binary_products _
  have : e.functor.Additive := inferInstanceAs e.symm.inverse.Additive
  have := fdRep_isFusion k H
  have h2 : Nat.card H = 2 := by
    have h := FPdimCat_eq_of_isTensorEquivalent k
      ⟨e.functor, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩
    rw [Checks.TannakianPart.FPdimCat_fdRep k H] at h
    have h' : FPdimCat k (SuperVec k).1 = 2 := (VecG.FPdimCat_eq k _).trans (by simp)
    exact_mod_cast h.symm.trans h'
  have : Simple (SuperVec.fermionLine k) := VecG.single_simple _
  have h1 : v ≠ 1 := fun h =>
    not_isTannakian_of_braiding_eq_neg (C := (SuperVec k).1) two_ne_zero (SuperVec.fermionLine k)
      (id_nonzero _) (VecG.braiding_single_sVec k) ((eq_one_iff_isTannakian hv2 e he).1 h)
  have hH (h : H) : h = 1 ∨ h = v := by
    obtain ⟨w, -, hw⟩ := (Nat.card_eq_two_iff' (1 : H)).1 h2
    exact or_iff_not_imp_left.2 fun h3 => (hw h h3).trans (hw v h1).symm
  refine ⟨H, inferInstance, inferInstance, v, hv, (pow_two v).symm.trans hv2, h1, hH, e, ‹_›, hl,
    he, fun X => ?_⟩
  have : NeZero (Nat.card H : k) := ⟨by simp [h2]⟩
  exact (isParity_superVec k).map_eq (isParity_parity hv hH) k e.functor X

end FurtherProofs.EmergentFermions
