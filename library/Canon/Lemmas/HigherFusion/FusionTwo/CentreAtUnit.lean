import Canon.HigherFusion.FusionTwo.SyllepticCentre.Unit.Syllepsis

/-!
# Objects of the sylleptic centre at the unit object

The trivialisation of the double braiding of an object `x` of the sylleptic centre is natural and
compatible with tensor products. We show that it is then compatible with the unit object `I` as
well: the trivialisation of `β_{x,I} ≫ β_{I,x}` consists of the canonical 2-morphisms
`β_{x,I} ≫ l_x ≅ r_x` and `β_{I,x} ≫ r_x ≅ l_x`.

## Main results

* `Supplements.SyllepticCentre.trivialisation_unit`: compatibility with the unit object.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Supplements

variable {M : Type u} [Bicategory.{w, v} M]

namespace UnitCentre

section Triangles

variable {a s t : M}

/-- The unit triangle over an edge is the unit triangle. -/
theorem overEdge_idNat (p : a ⟶ s) (h : s ⟶ t) :
    overEdge (idNat p).symm (λ_ h) = λ_ (p ≫ h) := by
  ext
  simp only [overEdge, triPost, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

/-- Unit triangles are carried to unit triangles. -/
theorem carries_leftUnitor {p p' : a ⟶ t} (j : p ≅ p') : Carries (λ_ p) (λ_ p') j j := by
  simp [Carries]

end Triangles

variable {S : TensorAssociator M} {β : Braiding S} {H : Hexagonators β} {U : TensorUnit S}
  {ν : TwoUnitors U}

/-- Let a trivialisation of the double braiding of `x` be natural along the right unitor of the unit
`I` and compatible with the tensor product `I ⊗ I`. If at `I` it consists of the canonical
2-morphism of `β_{I,x}` and of a 2-morphism of `β_{x,I}`, then the latter is canonical too. -/
theorem IsLeft.isRight {x : M} {τ : ∀ y, β.bApp x y ≫ β.bApp y x ≅ 𝟙 (S.tensorObj x y)}
    {u : β.bApp U.unit x ≫ U.rApp x ≅ U.lApp x} (hu : IsLeft H ν u)
    {v : β.bApp x U.unit ≫ U.lApp x ≅ U.rApp x}
    (hv : Respects (triComp v u) (λ_ (U.rApp x)) (τ U.unit).hom)
    (hn : CommutesWith (doubleBraiding β) (p := (x, S.tensorObj U.unit U.unit)) (p' := (x, U.unit))
      (τ _) (τ _) (𝟙 x ×ₘ U.rApp U.unit))
    (ht : trivialiseTensor τ U.unit U.unit = trivialiseFactors H τ U.unit U.unit) :
    IsRight H ν v := by
  have e : ((doubleBraiding β).naturality (a := (x, S.tensorObj U.unit U.unit)) (b := (x, U.unit))
      (𝟙 x ×ₘ U.rApp U.unit)).hom =
      (pasteNat (β.bNat (𝟙 x) (U.rApp U.unit)) (β.bNat (U.rApp U.unit) (𝟙 x))).hom := by
    simp [doubleBraiding, pasteNat]
    rfl
  unfold CommutesWith at hn
  rw [e] at hn
  let r := S.tensorHom (𝟙 x) (U.rApp U.unit)
  have hn' : (pasteNat (β.bNat (𝟙 x) (U.rApp U.unit)) (β.bNat (U.rApp U.unit) (𝟙 x))).hom ≫
      (τ (S.tensorObj U.unit U.unit)).hom ▷ r ≫ (λ_ r).hom = r ◁ (τ U.unit).hom ≫ (ρ_ r).hom := hn
  have hs : SquareComm (pasteNat (β.bNat (𝟙 x) (U.rApp U.unit)) (β.bNat (U.rApp U.unit) (𝟙 x)))
      (idNat r) (τ (S.tensorObj U.unit U.unit)).hom (τ U.unit).hom := by
    unfold SquareComm
    rw [← cancel_mono (λ_ r).hom, Category.assoc, Category.assoc, hn']
    simp [idNat, r]
  have h₁ := respects_of_squareComm hs hv
  rw [overEdge_pasteNat, overEdge_idNat] at h₁
  let A := triPost (ν.rightApp x U.unit) (U.rApp x)
  let C := triPost (ν.middleApp U.unit x) (U.lApp x)
  let D := overEdge (U.rNat (β.bApp x U.unit)) v
  let E := triPost (ν.rightApp U.unit x) (U.lApp x)
  let F := triPost (tensorTri S (λ_ (𝟙 U.unit)) v) (U.lApp x)
  have hS := respects_overEdge u hu
  simp only [overEdge_triPost] at hS
  simp only [overEdge_triComp, invTri_triPost] at hS
  obtain ⟨ψ, hψ⟩ := exists_triComp_right (isEquivalence_assocApp S x U.unit U.unit) A
    (whiskerRightIso (H.hexR x U.unit U.unit) _ ≪≫ triComp D (triComp E F))
  obtain ⟨k, rfl⟩ := exists_triComp_left C ψ
  have hR : Respects (triComp A (triComp k C)) (triComp D (triComp E F))
      (H.hexR x U.unit U.unit).hom := by
    rw [hψ]
    simp [Respects]
  have hl := (respects_leftCounit U.unit hv).post (U.lApp x)
  have hr := (respects_rightCounit hv U.unit).post (U.rApp x)
  rw [triPost_triComp, triPost_leftUnitor] at hl hr
  have h₂ := Slice.Hom₂.respects (whole (cell₂₀ h₁)
    (cell₂₀ (respects_unit (assocE S x U.unit U.unit) A).inverse))
  have h₃ := Slice.Hom₂.respects (factors (cell₀₂ (respects_unit (assocE S U.unit U.unit x) C))
    (cell₃₃ hR) (cell₃₃ hS) (cell₂₀ hl)
    (cell₂₀ (respects_unit (assocE S U.unit x U.unit) E).inverse)
    (cell₂₀ (hr.of_carries ((carries_rNat U _).comp (carries_rNat U _)) (carries_leftUnitor _))))
  obtain rfl := triComp_left_injective (triComp_left_injective (triComp_right_injective
    (isEquivalence_assocApp S x U.unit U.unit) (source_eq h₂ h₃ ht)))
  refine respects_of_overEdge (h' := U.lApp x) (isEquivalence_app U.leftUnitor x) (k := v) ?_
  simp only [overEdge_triPost]
  simp only [overEdge_triComp, triPost_triComp]
  exact hR

end UnitCentre

open UnitCentre

variable {MB : MonoidalBicategory M} {Br : BraidedMonoidalBicategory MB.toTensorAssociator
  MB.pentagonator MB.associahedron (monoidalUnit MB).toTensorUnit (monoidalUnit MB).twoUnitors}

/-- An object of the sylleptic centre is compatible with the unit object `I`: its trivialisation of
`β_{x,I} ≫ β_{I,x}`, followed by the right unitor `r_x`, is the composite of the canonical
2-morphisms `β_{x,I} ≫ l_x ≅ r_x` and `β_{I,x} ≫ r_x ≅ l_x`. -/
theorem SyllepticCentre.trivialisation_unit (X : HigherFusion.SyllepticCentre Br)
    {u : Br.braiding.bApp MB.tensorUnit.unit X.obj ≫ MB.tensorUnit.rApp X.obj ≅
      MB.tensorUnit.lApp X.obj} (hu : IsLeft Br.hexagonators MB.twoUnitors u)
    {v : Br.braiding.bApp X.obj MB.tensorUnit.unit ≫ MB.tensorUnit.lApp X.obj ≅
      MB.tensorUnit.rApp X.obj} (hv : IsRight Br.hexagonators MB.twoUnitors v) :
    whiskerRightIso (X.trivialisation MB.tensorUnit.unit) (MB.tensorUnit.rApp X.obj) ≪≫
        λ_ (MB.tensorUnit.rApp X.obj) =
      α_ _ _ _ ≪≫ whiskerLeftIso (Br.braiding.bApp X.obj MB.tensorUnit.unit) u ≪≫ v := by
  obtain ⟨v', h⟩ := exists_triComp_left u
    (whiskerRightIso (X.trivialisation MB.tensorUnit.unit) (MB.tensorUnit.rApp X.obj) ≪≫ λ_ _)
  have h' : IsRight Br.hexagonators MB.twoUnitors v' :=
    hu.isRight (τ := X.trivialisation) (congrArg Iso.hom h).symm (X.natural _) (X.tensor _ _)
  rw [← h, h'.unique hv]
  rfl

end Supplements
