import Canon.Lemmas.DerivedGeometry.InvertibleSheaf
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.TransportPair
import Canon.Lemmas.LanglandsStatement.TensorWith

/-!
# Inverses for tensoring with a sheaf

A dualisable sheaf whose values at the dg points are isomorphic to those of the structure sheaf
has a sheaf whose product with it is the structure sheaf.

## Main results

* `LanglandsStatement.exists_isTensorWith_structureSheaf_of_forall`: the inverse.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]

/-- **A dualisable sheaf with values isomorphic to those of the structure sheaf has an inverse
for tensoring.** -/
theorem exists_isTensorWith_structureSheaf_of_forall
    (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (hv : ∀ v : (DGAlgebra k) _⦋0⦌, IsSymmetricMonoidal (modProj v)) {Z : Prestack k}
    {x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} (hx : IsDualisable (Prestack.qcohProj Z) x)
    (h : ∀ y, Nonempty (hoObj ((InfinityCat.underlyingMap (Prestack.evaluation Z y)
        (Prestack.evaluation_proj Z y)).app _ x) ≅
      hoObj ((InfinityCat.underlyingMap (Prestack.evaluation Z y)
        (Prestack.evaluation_proj Z y)).app _ (Prestack.structureSheaf Z)))) :
    ∃ x', IsTensorWith x' (SSet.const x : Δ[0] ⟶ Prestack.QCoh Z)
      (SSet.const (Prestack.structureSheaf Z)) := by
  have hZ := Prestack.isSymmetricMonoidal_qcohProj hq Z
  have := hZ.isCoCartesianFibration.1
  have : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, Prestack.qcohProj Z, hZ⟩
  have : Quasicategory (underlying C.proj : SSet.{u + 1}) := ‹_›
  obtain ⟨x', ⟨i⟩⟩ := Prestack.exists_tensorInverse_of_forall hq hv hx h
  obtain ⟨T, hT⟩ := exists_tensorProduct C
  obtain ⟨F, G, hF, hG, hFT⟩ := id hT
  obtain ⟨W, hW⟩ := hZ.exists_family_of_members (G := G) hG
    ![(SSet.const x : Δ[0] ⟶ Prestack.QCoh Z), SSet.const x']
  obtain ⟨w, rfl⟩ := exists_eq_const W
  refine ⟨x', SSet.const w, F, G 0, G 1, hF, hG 0, hG 1, hW 0, hW 1, ?_⟩
  let pt : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨i₀⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent (hW 0) pt
  obtain ⟨i₁⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent (hW 1) pt
  obtain ⟨iF⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hFT w
  obtain ⟨iT⟩ := nonempty_tensor_objColour_iso hT (G 0) (G 1) w
  have := isEquivalence_underlyingToColours C
  let U := underlyingToColours C
  have hc : ∀ (v : (fibre C.proj (NFin.pt 2) : SSet.{u + 1}) _⦋0⦌)
      (P : (fibre C.proj (NFin.pt 2) : SSet.{u + 1}) ⟶ underlying C.proj),
      hoObj (((SSet.const v : Δ[0] ⟶ _) ≫ P).app _ pt) = hoObj (P.app _ v) := fun v P => by
    rw [NatTrans.comp_app_apply, const_app_zero]
  let a : hoObj (F.app _ w) ≅ hoObj (Prestack.structureSheaf Z) :=
    U.preimageIso (U.mapIso iF ≪≫ iT.symm ≪≫
      (U.mapIso (eqToIso (hc w (G 0)).symm ≪≫ i₀ ≪≫ eqToIso (congrArg hoObj
          (const_app_zero x pt))) ⊗ᵢ
        U.mapIso (eqToIso (hc w (G 1)).symm ≪≫ i₁ ≪≫ eqToIso (congrArg hoObj
          (const_app_zero x' pt)))) ≪≫ i)
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := (Prestack.QCoh Z : SSet.{u + 1})) a.hom
  rw [const_comp]
  exact areNaturallyEquivalent_const_of_edge e
    ((isInvertibleEdge_iff_isIso_class e).2 (he ▸ inferInstance))

end LanglandsStatement

end
