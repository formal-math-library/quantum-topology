/-
The unit cells of a monoidal homomorphism from the cells under the middle 2-unitors.
-/
import Canon.Lemmas.Bicategory.CompositeHomomorphismHTA2
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy.Natural
import Canon.Lemmas.FurtherNotions.FusionTwo.UnitUnique
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit.MiddleCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit.UnitFactor

/-!
# Unit cells from a comparison of tensor products

Let `F` be a homomorphism between monoidal bicategories with a comparison `χ` of tensor products
and natural associativity cells, such that `F 1` is equivalent to the unit. There is an equivalence
`ι : 1 ⟶ F 1` with a right unit cell at the unit. Together with the cells under the middle
2-unitors it determines natural left unit cells, and these determine natural right unit cells.

* `CategoryTheory.Bicategory.TensorComparison.exists_rightEdge_iso`: the equivalence `ι`.
* `CategoryTheory.Bicategory.TensorComparison.MiddleTriangle`: the relation of the unit cells.
* `CategoryTheory.Bicategory.TensorComparison.exists_leftUnitCell`, `exists_rightUnitCell`: the
  unit cells.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory FurtherNotions.UnitUnique
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.TensorComparison

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {F : M ⥤ᵖ M'}

section Identity

/-- The naturality square of a right unitor at an identity. -/
theorem rNat_unitSquare (U : TensorUnit S) (A : M) :
    LegsComm (U.rNat (𝟙 A)) (Bicategory.unitSquare (U.rApp A)) (S.tensorIdIso A U.unit).hom
      (𝟙 (𝟙 A)) := by
  simpa [LegsComm, idNat, Bicategory.unitSquare] using
    Checks.MonoidalBicategory.legsComm_rNat_id (U := U) A

variable (χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F) (ι : U'.unit ⟶ F.obj U.unit)

/-- The naturality square of `χ` at identities. -/
theorem χNat_unitSquare (A B : M) :
    LegsComm (χNat χ (𝟙 A) (𝟙 B)) (Bicategory.unitSquare (χApp χ A B))
      (S'.tensorHomIso (F.mapId A) (F.mapId B) ≪≫ S'.tensorIdIso _ _).hom
      (F.map₂Iso (S.tensorIdIso A B) ≪≫ F.mapId _).hom := by
  unfold LegsComm
  simp only [Bicategory.unitSquare, Iso.trans_hom, Iso.symm_hom]
  exact (χ.naturality_id (A, B)).symm

/-- The naturality square of `1 ⊗ ι, χ, F r` at an identity. -/
theorem rightEdgeNat_unitSquare (A : M) :
    LegsComm (rightEdgeNat χ ι (𝟙 A)) (Bicategory.unitSquare (rightEdge χ ι A))
      (S'.tensorHomIso (F.mapId A) (Iso.refl (𝟙 U'.unit)) ≪≫ S'.tensorIdIso _ _).hom
      (F.mapId A).hom := by
  have h₀ : LegsComm (S'.tensorNat (idNat (F.map (𝟙 A))) (F.idOver ι))
      (Bicategory.unitSquare (S'.tensorHom (𝟙 (F.obj A)) ι))
      (S'.tensorHomIso (F.mapId A) (Iso.refl (𝟙 U'.unit)) ≪≫ S'.tensorIdIso _ _).hom
      (S'.tensorHomIso (F.mapId A) (F.mapId U.unit) ≪≫ S'.tensorIdIso _ _).hom := by
    have e : idNat (𝟙 (F.obj A)) = Bicategory.unitSquare (𝟙 (F.obj A)) := by
      ext
      simp [idNat, Bicategory.unitSquare, unitors_equal, unitors_inv_equal]
    have k₀ : LegsComm (idNat (F.map (𝟙 A))) (Bicategory.unitSquare (𝟙 (F.obj A)))
        (F.mapId A).hom (F.mapId A).hom := e ▸ LegsComm.idNat _
    have k : LegsComm (F.idOver ι) (Bicategory.unitSquare ι) (𝟙 (𝟙 U'.unit))
        (F.mapId U.unit).hom := by
      simp [LegsComm, Bicategory.unitSquare, Pseudofunctor.idOver]
    exact LegsComm.comp (S'.tensorNat_legs k₀ k)
      (mapSquare_unitSquare S'.tensor
        (𝟙 (F.obj A) ×ₘ ι : (F.obj A, U'.unit) ⟶ (F.obj A, F.obj U.unit)))
  have h₁ : LegsComm (F.mapSquare (U.rNat (𝟙 A))) (Bicategory.unitSquare (F.map (U.rApp A)))
      (F.map₂Iso (S.tensorIdIso A U.unit) ≪≫ F.mapId _).hom (F.mapId A).hom := by
    simpa using (F.mapSquare_legsComm (rNat_unitSquare U A)).comp
      (mapSquare_unitSquare F (U.rApp A))
  have h := h₀.pasteNat ((χNat_unitSquare χ A U.unit).pasteNat h₁)
  rwa [pasteNat_unitSquare, pasteNat_unitSquare] at h

/-- Every 2-cell from `1 ⊗ ι, χ, F r` to a right unitor is natural at an identity. -/
theorem rightEdge_squareComm_id {A : M} (δ : rightEdge χ ι A ⟶ U'.rApp (F.obj A)) :
    SquareComm (rightEdgeNat χ ι (𝟙 A)) (U'.rNat (F.map (𝟙 A))) δ δ := by
  have h : LegsComm (U'.rNat (F.map (𝟙 A))) (U'.rNat (𝟙 (F.obj A)))
      (S'.tensorHomIso (F.mapId A) (Iso.refl (𝟙 U'.unit))).hom (F.mapId A).hom :=
    U'.rightUnitor.hom.naturality_naturality (F.mapId A).hom
  refine SquareComm.of_legsComm_iso
    (S'.tensorHomIso (F.mapId A) (Iso.refl (𝟙 U'.unit)) ≪≫ S'.tensorIdIso _ _).symm
    (F.mapId A).symm (LegsComm.inv _ _ (rightEdgeNat_unitSquare χ ι A))
    (LegsComm.inv _ _ ((h.comp (rNat_unitSquare U' (F.obj A))).trans (by simp))) ?_
  simp [SquareComm, Bicategory.unitSquare]

end Identity

/-- There is an equivalence `ι` such that `1 ⊗ ι, χ, F r` at the unit is a right unitor. -/
theorem exists_rightEdge_iso (χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F)
    {x : U'.unit ⟶ F.obj U.unit} (hx : Bicategory.IsEquivalence x)
    (hχ : Bicategory.IsEquivalence (χApp χ U.unit U.unit)) :
    ∃ ι : U'.unit ⟶ F.obj U.unit, Bicategory.IsEquivalence ι ∧
      Nonempty (rightEdge χ ι U.unit ≅ U'.rApp (F.obj U.unit)) := by
  let T : M' ⥤ᵖ M' := (Bicategory.Prod.sectR (F.obj U.unit) M').toPseudofunctor.comp S'.tensor
  have hT : ∀ a b, (T.mapFunctor a b).IsEquivalence := U'.isEquivalence_tensorLeft hx
  obtain ⟨q, ⟨η⟩, ⟨ε⟩⟩ := hχ.comp (isEquivalence_map F (isEquivalence_rApp U U.unit))
  let i : S'.tensorHom (𝟙 (F.obj U.unit)) ((T.mapFunctor _ _).objPreimage (U'.rApp _ ≫ q)) ≅
      U'.rApp _ ≫ q :=
    (T.mapFunctor _ _).objObjPreimageIso _
  exact ⟨_, T.isEquivalence_of_over (IsEquivalence.id _) (IsEquivalence.id _)
    ((isEquivalence_rApp U' _).comp ⟨_, ⟨ε.symm⟩, ⟨η.symm⟩⟩) (ρ_ _ ≪≫ i.symm ≪≫ (λ_ _).symm),
    ⟨whiskerRightIso i _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ ε ≪≫ ρ_ _⟩⟩

variable {χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F} {ι : U'.unit ⟶ F.obj U.unit}
  (ω : ∀ A B C, AssocCell χ A B C) (hχ : ∀ A B, Bicategory.IsEquivalence (χApp χ A B))
  (ν : TwoUnitors U) (ν' : TwoUnitors U')

/-- A left and a right unit cell make up the middle 2-unitor of the target together with the cell
under that of the source. -/
def MiddleTriangle {A B : M} (γ : U'.lApp (F.obj B) ≅ leftEdge χ ι B)
    (δ : rightEdge χ ι A ≅ U'.rApp (F.obj A)) : Prop :=
  whiskerLeftIso (S'.assocApp (F.obj A) U'.unit (F.obj B))
      (S'.tensorHomIso (Iso.refl (𝟙 (F.obj A))) γ) ≪≫
      middleCell ι ω hχ ν A B ≪≫ S'.tensorHomIso δ (Iso.refl (𝟙 (F.obj B))) =
    ν'.middleApp (F.obj A) (F.obj B)

variable {ω} (hι : Bicategory.IsEquivalence ι)
include hι

/-- The right unit cells are determined by the left unit cell at the unit. -/
theorem MiddleTriangle.unique {A : M} {γ : U'.lApp (F.obj U.unit) ≅ leftEdge χ ι U.unit}
    {δ δ' : rightEdge χ ι A ≅ U'.rApp (F.obj A)} (h : MiddleTriangle ω hχ ν ν' γ δ)
    (h' : MiddleTriangle ω hχ ν ν' γ δ') : δ = δ' := by
  have := U'.isEquivalence_tensorRight hι (S'.tensorObj (F.obj A) U'.unit) (F.obj A)
  have e := congrArg Iso.hom (h.trans h'.symm)
  simp only [Iso.trans_hom, cancel_epi] at e
  exact Iso.ext ((((Bicategory.Prod.sectL M' (F.obj U.unit)).toPseudofunctor.comp
    S'.tensor).mapFunctor _ _).map_injective e)

variable (hω : AssocCellNatural χ ω)
include hω

/-- A right unit cell at the unit gives natural left unit cells. -/
theorem exists_leftUnitCell (δ₀ : rightEdge χ ι U.unit ≅ U'.rApp (F.obj U.unit)) :
    ∃ γ : ∀ B, U'.lApp (F.obj B) ≅ leftEdge χ ι B,
      (∀ {B B' : M} (g : B ⟶ B'), SquareComm (U'.lNat (F.map g)) (leftEdgeNat χ ι g) (γ B).hom
        (γ B').hom) ∧ ∀ B, MiddleTriangle ω hχ ν ν' (γ B) δ₀ := by
  choose γ hγ using fun B => U'.exists_tensorLeft_iso hι
    (isEquivalence_assocApp (F.obj U.unit) U'.unit (F.obj B))
    (ν'.middleApp (F.obj U.unit) (F.obj B) ≪≫
      (S'.tensorHomIso δ₀ (Iso.refl (𝟙 (F.obj B)))).symm ≪≫ (middleCell ι ω hχ ν U.unit B).symm)
  refine ⟨γ, fun {B B'} g => ?_, fun B => Iso.ext ?_⟩
  · obtain ⟨r, -, ⟨ε⟩⟩ := isEquivalence_assocApp (S := S') (F.obj U.unit) U'.unit (F.obj B)
    refine U'.squareComm_of_tensorLeft hι (F.mapId U.unit) (SquareComm.of_whiskerLeft
      (S'.assocNat (F.map (𝟙 U.unit)) (𝟙 U'.unit) (F.map g)) ε ?_)
    rw [hγ, hγ]
    exact SquareComm.comp (ν'.middle_naturality (F.map (𝟙 U.unit)) (F.map g))
      ((SquareComm.inv _ _ (S'.tensorNat_squareComm (rightEdge_squareComm_id χ ι δ₀.hom)
        (SquareComm.refl _))).comp
        (SquareComm.inv _ _ (middleCell_squareComm ι ω hχ ν hω (𝟙 U.unit) g)))
  · have h := hγ B
    simp only [Iso.trans_hom, Iso.symm_hom] at h
    rw [← Category.assoc, Iso.eq_comp_inv, Iso.eq_comp_inv] at h
    rw [← h]
    simp [TensorAssociator.tensorHomIso]

/-- A natural left unit cell at the unit gives natural right unit cells. -/
theorem exists_rightUnitCell (γ₀ : U'.lApp (F.obj U.unit) ≅ leftEdge χ ι U.unit)
    (hγ₀ : SquareComm (U'.lNat (F.map (𝟙 U.unit))) (leftEdgeNat χ ι (𝟙 U.unit)) γ₀.hom γ₀.hom) :
    ∃ δ : ∀ A, rightEdge χ ι A ≅ U'.rApp (F.obj A),
      (∀ {A A' : M} (f : A ⟶ A'), SquareComm (rightEdgeNat χ ι f) (U'.rNat (F.map f)) (δ A).hom
        (δ A').hom) ∧ ∀ A, MiddleTriangle ω hχ ν ν' γ₀ (δ A) := by
  choose δ hδ using fun A => U'.exists_tensorRight_iso hι ((middleCell ι ω hχ ν A U.unit).symm ≪≫
    (whiskerLeftIso (S'.assocApp (F.obj A) U'.unit (F.obj U.unit))
      (S'.tensorHomIso (Iso.refl (𝟙 (F.obj A))) γ₀)).symm ≪≫
      ν'.middleApp (F.obj A) (F.obj U.unit))
  refine ⟨δ, fun {A A'} f => U'.squareComm_of_tensorRight hι (F.mapId U.unit) ?_,
    fun A => Iso.ext ?_⟩
  · rw [hδ, hδ]
    exact (SquareComm.inv _ _ (middleCell_squareComm ι ω hχ ν hω f (𝟙 U.unit))).comp
      ((SquareComm.inv _ _ ((S'.tensorNat_squareComm (SquareComm.refl _) hγ₀).whiskerLeft _)).comp
        (ν'.middle_naturality (F.map f) (F.map (𝟙 U.unit))))
  · have h := hδ A
    simp only [Iso.trans_hom, Iso.symm_hom] at h
    rw [Iso.eq_inv_comp, Iso.eq_inv_comp] at h
    exact h

end CategoryTheory.Bicategory.TensorComparison
