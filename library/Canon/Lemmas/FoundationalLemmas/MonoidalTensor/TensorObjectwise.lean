import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.FoundationalLemmas.MonoidalTensor.Objectwise
import Canon.Lemmas.FoundationalLemmas.UnitAndTensor
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.SymmetricMonoidalOf

/-!
# Equivalent values do not make a tensor product of a symmetric monoidal infinity-category

For the types with an involution without fixed point and disjoint union, over the pointed
finite sets, the disjoint union followed by the orbits times two points has, object by object,
the values of a tensor product and is not a tensor product.

## Main results

* `FoundationalLemmas.MonoidalTensor.exists_invertibleEdges_not_isTensorProduct`.
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open FoundationalLemmas.GoodTypes

namespace FoundationalLemmas.MonoidalTensor

/-- In the symmetric monoidal infinity-category of the types with an involution without fixed
point with disjoint union, some map has values equivalent to those of a tensor product, object
by object, and is not a tensor product. -/
theorem exists_invertibleEdges_not_isTensorProduct :
    ∃ (C : SymmetricMonoidalInfinityCategory.{1})
      (T T' : (underlying C.proj : SSet.{1}) ⊗ (underlying C.proj : SSet.{1}) ⟶
        (underlying C.proj : SSet.{1})),
      C.IsTensorProduct T ∧
        (∀ x, ∃ e : Edge (T.app (op ⦋0⦌) x) (T'.app (op ⦋0⦌) x), IsInvertibleEdge e) ∧
        ¬ C.IsTensorProduct T' := by
  have hC := InvolFam.isSymmetricMonoidal_proj
  have hq := hC.isCoCartesianFibration
  let u := InvolFam.underlyingIso.symm
  let P := (u ⊗ᵢ u) ≪≫ (nerveProdIso FreeInvol FreeInvol).symm
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (NFin.fold.{1} 2)
  choose G hG using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
    (NFin.rho.{1} 2 i)
  obtain ⟨ΦF, ⟨aF⟩, rfl⟩ := InvolFam.exists_iso_sigma_of_isAssociatedFunctor _ hF
  choose Φ a hΦ using fun i => InvolFam.exists_iso_eval_of_isAssociatedFunctor _ i (hG i)
  let Γ : FreeInvol × FreeInvol ⥤ (Fin 2 → FreeInvol) :=
    Functor.pi' ![CategoryTheory.Prod.fst _ _, CategoryTheory.Prod.snd _ _]
  obtain ⟨c⟩ := FreeInvol.nonempty_comp_sigma_iso (i₀ := (0 : Fin 2)) (i₁ := 1) (by decide)
    (fun i => by fin_cases i <;> simp) Γ (Iso.refl _) (Iso.refl _)
  obtain ⟨θ⟩ : Nonempty (ΦF ≅ Functor.prod' (Φ 0) (Φ 1) ⋙ FreeInvol.sum) := by
    have η : ∀ i, Nonempty (Pi.eval (fun _ => FreeInvol) i ≅
        Functor.prod' (Φ 0) (Φ 1) ⋙ Γ ⋙ Pi.eval (fun _ : Fin 2 => FreeInvol) i) := fun i => by
      fin_cases i
      · exact ⟨(a 0).some.symm⟩
      · exact ⟨(a 1).some.symm⟩
    let e : 𝟭 _ ≅ Functor.prod' (Φ 0) (Φ 1) ⋙ Γ :=
      NatIso.ofComponents (fun X => Pi.isoMk fun i => (η i).some.app X) fun f => funext fun i =>
        (η i).some.hom.naturality f
    exact ⟨aF ≪≫ Functor.isoWhiskerRight e (InvolFam.sigmaFunctor 2) ≪≫
      Functor.isoWhiskerLeft (Functor.prod' (Φ 0) (Φ 1)) c⟩
  have hT : (SymmetricMonoidalInfinityCategory.of InvolFam.proj).IsTensorProduct
      (P.hom ≫ nerveMap FreeInvol.sum ≫ u.inv) := by
    refine ⟨_, G, hF, hG, ?_⟩
    rw [hΦ 0, hΦ 1]
    have h := ((CoherentNerve.areNaturallyEquivalent_nerveMap θ).comp_left
      (InvolFam.fibreIso 2).inv).comp_right u.inv
    have hl : lift ((InvolFam.fibreIso 2).inv ≫ nerveMap (Φ 0) ≫ InvolFam.underlyingIso.hom)
        ((InvolFam.fibreIso 2).inv ≫ nerveMap (Φ 1) ≫ InvolFam.underlyingIso.hom) ≫ P.hom =
        (InvolFam.fibreIso 2).inv ≫ nerveMap (Functor.prod' (Φ 0) (Φ 1)) := by
      simp only [P, u, Iso.trans_hom, tensorIso_hom, Iso.symm_hom, lift_map_assoc,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [← comp_lift, Category.assoc]
      rfl
    rw [← Category.assoc (lift _ _) P.hom, hl]
    simpa [nerveMap_comp', u] using h
  refine ⟨_, _, P.hom ≫ nerveMap (FreeInvol.sum ⋙ splitOrbits) ≫ u.inv, hT, fun x => ?_,
    fun hT' => ?_⟩
  · suffices ∀ z : (nerve (FreeInvol × FreeInvol)) _⦋0⦌,
        ∃ e : Edge (u.inv.app (op ⦋0⦌) ((nerveMap FreeInvol.sum).app (op ⦋0⦌) z))
          (u.inv.app (op ⦋0⦌) ((nerveMap (FreeInvol.sum ⋙ splitOrbits)).app (op ⦋0⦌) z)),
          IsInvertibleEdge e from this (P.hom.app (op ⦋0⦌) x)
    intro z
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective z
    erw [nerveMap_app_mk₀, nerveMap_app_mk₀]
    obtain ⟨i⟩ := nonempty_splitOrbits_iso (FreeInvol.sum.obj y)
    exact ⟨(nerve.edgeMk i.hom).map u.inv, (isInvertibleEdge_edgeMk_of_isIso i.hom).map u.inv⟩
  · have h := ((areNaturallyEquivalent_of_isTensorProduct hT hT').comp_left P.inv).comp_right u.hom
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at h
    exact not_nonempty_sum_iso_comp_splitOrbits (nonempty_iso_of_areNaturallyEquivalent_nerveMap h)

end FoundationalLemmas.MonoidalTensor
