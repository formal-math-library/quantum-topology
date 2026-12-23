import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit.UnitFactor

/-!
# Transformations that respect tensor products

Let `θ` be a transformation between monoidal homomorphisms with natural cells comparing tensor
products that satisfy (MBTA1). If the component of `θ` at the unit is an equivalence, there is a
unit cell with which `θ` is a monoidal transformation.

The cell is the one for which the right unit squares at the unit close a cube; the other unit axioms
follow.

## Main results

* `CategoryTheory.TensorUnit.exists_tensorNat_left`: a square tensored with an
  equivalence between objects equivalent to the unit comes from a square.
* `CategoryTheory.Bicategory.MonoidalTransformationData.exists_monoidalTransformation`: the
  monoidal transformation.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory TensorComparison
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- An invertible cell between composites with an equivalence on the right is a whiskering. -/
theorem IsEquivalence.exists_whiskerRight {a b c : C} {z : b ⟶ c} (hz : IsEquivalence z)
    {f g : a ⟶ b} (Φ : f ≫ z ≅ g ≫ z) : ∃ σ : f ≅ g, whiskerRightIso σ z = Φ := by
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := hz
  have : (postcomp a z).IsEquivalence :=
    ((Bicategory.Equivalence.mkOfAdjointifyCounit η ε).postcompEquivalence a).isEquivalence_functor
  exact ⟨(postcomp a z).preimageIso Φ, Iso.ext ((postcomp a z).map_preimage Φ.hom)⟩

/-- An invertible cell between composites with an equivalence on the left is a whiskering. -/
theorem IsEquivalence.exists_whiskerLeft {a b c : C} {z : a ⟶ b} (hz : IsEquivalence z)
    {f g : b ⟶ c} (Φ : z ≫ f ≅ z ≫ g) : ∃ σ : f ≅ g, whiskerLeftIso z σ = Φ := by
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := hz
  have : (precomp c z).IsEquivalence :=
    ((Bicategory.Equivalence.mkOfAdjointifyCounit η ε).precompEquivalence c).isEquivalence_functor
  exact ⟨(precomp c z).preimageIso Φ, Iso.ext ((precomp c z).map_preimage Φ.hom)⟩

variable {a b c a' b' c' : C} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {x : a ⟶ b} {x' : a' ⟶ b'}
  {y : b ⟶ c} {y' : b' ⟶ c'}

/-- Every square is a pasting with a given one along an equivalence on the right. -/
theorem exists_pasteNat_right (hy : IsEquivalence y') (m : v ≫ y' ≅ y ≫ w)
    (W : u ≫ x' ≫ y' ≅ (x ≫ y) ≫ w) : ∃ n : u ≫ x' ≅ x ≫ v, pasteNat n m = W := by
  obtain ⟨n, hn⟩ := hy.exists_whiskerRight (f := u ≫ x') (g := x ≫ v)
    (α_ _ _ _ ≪≫ W ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso x m.symm ≪≫ (α_ _ _ _).symm)
  refine ⟨n, Iso.ext ?_⟩
  simp [pasteNat, hn]

/-- Every square is a pasting with a given one along an equivalence on the left. -/
theorem exists_pasteNat_left (hx : IsEquivalence x) (n : u ≫ x' ≅ x ≫ v)
    (W : u ≫ x' ≫ y' ≅ (x ≫ y) ≫ w) : ∃ m : v ≫ y' ≅ y ≫ w, pasteNat n m = W := by
  obtain ⟨m, hm⟩ := hx.exists_whiskerLeft (f := v ≫ y') (g := y ≫ w)
    ((α_ _ _ _).symm ≪≫ whiskerRightIso n.symm y' ≪≫ α_ _ _ _ ≪≫ W ≪≫ α_ _ _ _)
  refine ⟨m, Iso.ext ?_⟩
  simp [pasteNat, hm]

end Plain

variable {M : Type u₁} [Bicategory.{w₁, v₁} M]

/-- Every square between tensors with an equivalence of objects equivalent to the unit comes from a
square. -/
theorem _root_.CategoryTheory.TensorUnit.exists_tensorNat_left {S : TensorAssociator M}
    (U : TensorUnit S) {P P' : M}
    {p : P ⟶ P'} (hp : IsEquivalence p) {z : U.unit ⟶ P'} (hz : IsEquivalence z) {a b a' b' : M}
    {u : a ⟶ a'} {x' : a' ⟶ b'} {x : a ⟶ b} {v : b ⟶ b'}
    (W : S.tensorHom p u ≫ S.tensorHom (𝟙 P') x' ≅ S.tensorHom (𝟙 P) x ≫ S.tensorHom p v) :
    ∃ n : u ≫ x' ≅ x ≫ v, S.tensorNat (idNat p) n = W := by
  let κ (f : a ⟶ b') : S.tensorHom p (𝟙 a) ≫ S.tensorHom (𝟙 P') f ≅ S.tensorHom p f :=
    tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (ρ_ p) (λ_ f)
  let W' : S.tensorHom p (u ≫ x') ≅ S.tensorHom p (x ≫ v) :=
    S.tensorHomIso (ρ_ p).symm (Iso.refl _) ≪≫ (tensorator S.tensor _ _ _ _).symm ≪≫ W ≪≫
      tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (λ_ p) (Iso.refl _)
  obtain ⟨n, hn⟩ := U.exists_tensorLeft_iso hz
    (SymBicatGeneral.isEquivalence_tensorHom S hp (IsEquivalence.id a))
    (κ (u ≫ x') ≪≫ W' ≪≫ (κ (x ≫ v)).symm)
  have hκ : S.tensorHom p (𝟙 a) ◁ S.tensor.map₂ (𝟙 (𝟙 P') ×ₘ n.hom) ≫ (κ (x ≫ v)).hom =
      (κ (u ≫ x')).hom ≫ (S.tensorHomIso (Iso.refl p) n).hom := by
    simp only [κ, Iso.trans_hom, TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_hom,
      Iso.prod_hom, Iso.refl_hom]
    rw [← Category.assoc, MonoidalHomomorphismData.whiskerLeft_tensorator, Category.assoc,
      Category.assoc, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
    congr 2
    exact Prod.ext (by simp) (by simp)
  have h : (S.tensorHomIso (Iso.refl p) n).hom = W'.hom := by
    rw [← cancel_epi (κ (u ≫ x')).hom, ← hκ, hn]
    simp
  have e : (S.tensorHomIso (idNat p) n).hom = (S.tensorHomIso (ρ_ p) (Iso.refl _)).hom ≫
      (S.tensorHomIso (Iso.refl p) n).hom ≫ (S.tensorHomIso (λ_ p).symm (Iso.refl _)).hom := by
    simp only [TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom, ← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp [idNat]) (by simp)
  have e₁ : (S.tensorHomIso (ρ_ p) (Iso.refl (u ≫ x'))).hom ≫
      (S.tensorHomIso (ρ_ p).symm (Iso.refl (u ≫ x'))).hom = 𝟙 _ :=
    (S.tensorHomIso (ρ_ p) (Iso.refl (u ≫ x'))).hom_inv_id
  have e₂ : (S.tensorHomIso (λ_ p) (Iso.refl (x ≫ v))).hom ≫
      (S.tensorHomIso (λ_ p).symm (Iso.refl (x ≫ v))).hom = 𝟙 _ :=
    (S.tensorHomIso (λ_ p) (Iso.refl (x ≫ v))).hom_inv_id
  refine ⟨n, Iso.ext ?_⟩
  simp only [TensorAssociator.tensorNat, Iso.trans_hom, e, h, W', Category.assoc]
  simp [reassoc_of% e₁, reassoc_of% e₂]

namespace MonoidalTransformationData

variable {M' : Type u₂} [Bicategory.{w₂, v₂} M']

section

variable {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S}
  {U' : TensorUnit S'} {H₁ H₂ : MonoidalHomomorphismData U U'}

/-- There is a unit cell for which the mates of the right unit squares at the unit close a cube. -/
theorem exists_unitMod (θ : H₁.toPseudofunctor ⟶ H₂.toPseudofunctor)
    (hθ : IsEquivalence (θ.app U.unit)) (q : ∀ A B, TensorModCell H₁.χ.hom H₂.χ.hom θ A B) :
    ∃ e : UnitModCell H₁.ι.hom H₂.ι.hom θ,
      SquareComm (pasteNat (U'.rInvNat (θ.app U.unit))
          (pasteNat (S'.tensorNat (idNat (θ.app U.unit)) (e ≪≫ (λ_ _).symm).symm)
            (q U.unit U.unit)))
        (pasteNat (idNat (θ.app U.unit)) (θ.naturality (U.rInvApp U.unit)).symm)
        (H₁.δSquare U.unit).hom (H₂.δSquare U.unit).hom := by
  obtain ⟨X₁, h₁⟩ := exists_pasteNat_left ⟨_, ⟨(U'.rCounitIso _).symm⟩, ⟨U'.rUnitIso _⟩⟩
    (U'.rInvNat (θ.app U.unit))
    (conjSquare (pasteNat (idNat (θ.app U.unit)) (θ.naturality (U.rInvApp U.unit)).symm)
      (H₁.δSquare U.unit).symm (H₂.δSquare U.unit).symm)
  obtain ⟨X₂, rfl⟩ := exists_pasteNat_right
    (TensorComparison.isEquivalence_app H₂.χ (U.unit, U.unit)).1 (q U.unit U.unit) X₁
  obtain ⟨X₃, rfl⟩ := U'.exists_tensorNat_left hθ ⟨H₂.ι.inv, ⟨H₂.ι.unit⟩, ⟨H₂.ι.counit⟩⟩ X₂
  have e : ((X₃.symm ≪≫ λ_ H₂.ι.hom) ≪≫ (λ_ H₂.ι.hom).symm).symm = X₃ := by ext; simp
  have h := SquareComm.inv _ _ (conjSquare_squareComm
    (pasteNat (idNat (θ.app U.unit)) (θ.naturality (U.rInvApp U.unit)).symm)
    (H₁.δSquare U.unit).symm (H₂.δSquare U.unit).symm)
  rw [← h₁] at h
  exact ⟨X₃.symm ≪≫ λ_ _, e.symm ▸ h⟩

end

variable {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}

/-- (MBTA1) and the cube of the right unit squares at the unit give the left unit cube. -/
theorem leftUnitCube_of_unit {H₁ H₂ : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
    (θ : MonoidalTransformationData H₁ H₂) (h₁ : H₁.HTA2 MB MB') (h₂ : H₂.HTA2 MB MB')
    (hω : θ.AssocCube)
    (hδ : SquareComm (pasteNat (MB'.tensorUnit.rInvNat (θ.app MB.tensorUnit.unit))
        (θ.endFace (θ.idFace MB.tensorUnit.unit) θ.unitFace))
      (pasteNat (θ.idFace MB.tensorUnit.unit)
        (θ.naturality (MB.tensorUnit.rInvApp MB.tensorUnit.unit)).symm)
      (H₁.δSquare MB.tensorUnit.unit).hom (H₂.δSquare MB.tensorUnit.unit).hom) :
    θ.LeftUnitCube := by
  rw [leftUnitCube_iff]
  intro C
  let I := MB.tensorUnit.unit
  let U' := MB'.tensorUnit
  have hf : SquareComm (pasteNat (MB'.tensorNat (U'.rInvNat (θ.app I)) (idNat (θ.app C)))
        (θ.endFace (θ.endFace (θ.idFace I) θ.unitFace) (θ.idFace C)))
      (pasteNat (θ.tensorMod I C)
        (θ.naturality (MB.tensorHom (MB.tensorUnit.rInvApp I) (𝟙 C))).symm)
      (H₁.unitFirst I C).hom (H₂.unitFirst I C).hom :=
    (θ.tensorSquareCube hδ (θ.idSquareCube C)).congr_cube (eR := Iso.refl _) (eR' := Iso.refl _)
      (SquareComm.refl _) (θ.unitEnd_squareComm I C) (conjSquare_squareComm _ _ _)
      (conjSquare_squareComm _ _ _)
  have h := SquareComm.of_stack_right (MB'.assocCounitIso (H₁.obj I) U'.unit (H₁.obj C))
    (θ.ωAtCube hω (θ.idFace I) θ.unitFace (θ.idFace C))
    (SquareComm.of_stack_right
      (MB'.tensorRightInverse (U'.rUnitIso (H₁.obj I)) (λ_ (𝟙 (H₁.obj C)))) hf
      (θ.unitTotalCube h₁ h₂ I C))
  have ht : SquareComm
      (pasteNat (MB'.tensorNat (idNat (θ.app I)) (U'.lNat (θ.app C)))
        (θ.endFace (θ.idFace I) (θ.idFace C)))
      (pasteNat (θ.endFace (θ.idFace I) (θ.endFace θ.unitFace (θ.idFace C)))
        (θ.naturality (MB.tensorHom (𝟙 I) (MB.tensorUnit.lApp C))).symm)
      (H₁.tensorSquare (H₁.idSquare I) (H₁.γSquare C)).hom
      (H₂.tensorSquare (H₂.idSquare I) (H₂.γSquare C)).hom :=
    h.congr_cube (eR := (H₁.unitEnd I C).symm) (eR' := (H₂.unitEnd I C).symm)
      (eL := (Iso.refl _).symm) (eL' := (Iso.refl _).symm)
      (SquareComm.inv _ _ (θ.unitEnd_squareComm I C))
      (SquareComm.inv (Iso.refl _) (Iso.refl _) (SquareComm.refl _))
      (SquareComm.inv _ _ (conjSquare_squareComm _ _ _))
      (SquareComm.inv _ _ (conjSquare_squareComm _ _ _))
  have e := θ.map₂_eq_of_tensorSquareCube ht
  have e₁ := θ.idSquareCube I
  unfold SquareComm at e₁ ⊢
  rw [← e₁] at e
  exact U'.tensor_cancel_left (x := H₁.ι.hom)
    (whiskerLeftIso (θ.app I) (H₂.idSquare I) ≪≫
      pasteNat (θ.idFace I) (θ.naturality (𝟙 I)).symm)
    (whiskerLeftIso _ (whiskerLeftIso _ (λ_ _) ≪≫ ρ_ _) ≪≫ θ.unitMod) H₂.ι.unit.symm e

/-- **A transformation that respects tensor products is monoidal** if its component at the unit is
an equivalence. -/
theorem exists_monoidalTransformation {H₁ H₂ : MonoidalHomomorphism MB MB'}
    (θ : H₁.toPseudofunctor ⟶ H₂.toPseudofunctor)
    (hθ : IsEquivalence (θ.app MB.tensorUnit.unit))
    (q : ∀ A B, TensorModCell H₁.χ.hom H₂.χ.hom θ A B) (hq : TensorModNatural θ q)
    (hω : ∀ e, AssocCube (H₁ := H₁.toMonoidalHomomorphismData)
      (H₂ := H₂.toMonoidalHomomorphismData) ⟨θ, q, hq, e⟩) :
    ∃ t : MonoidalTransformation H₁ H₂, t.toStrongTrans = θ := by
  obtain ⟨e, he⟩ := exists_unitMod (H₁ := H₁.toMonoidalHomomorphismData)
    (H₂ := H₂.toMonoidalHomomorphismData) θ hθ q
  let t : MonoidalTransformationData H₁.toMonoidalHomomorphismData
      H₂.toMonoidalHomomorphismData := ⟨θ, q, hq, e⟩
  have h₁ : t.MBTA1 := t.mbta1_iff_assocCube.2 (hω e)
  have h₂ : t.MBTA2 :=
    t.mbta2_iff_leftUnitCube.2 (t.leftUnitCube_of_unit H₁.hta2 H₂.hta2 (hω e) he)
  exact ⟨{ t with mbta1 := h₁, mbta2 := h₂, mbta3 := t.mbta3_of_mbta2 H₁.hta2 H₂.hta2 h₁ h₂ }, rfl⟩

end MonoidalTransformationData

end CategoryTheory.Bicategory
