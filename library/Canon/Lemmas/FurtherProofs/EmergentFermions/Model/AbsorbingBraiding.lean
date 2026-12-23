import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.IsomorphicImages
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitPulled
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.CompositeValues
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PresentationHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Reading
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.StrictPair
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.StrictValues

/-!
# Half-braidings of the unit that absorb themselves

In the delooping of normalised data a half-braiding of the unit that absorbs itself is strict. So
the half-braiding of the unit of a presented 2-category is the image of a strict one.

## Main results

* `FurtherProofs.EmergentFermions.FermionDatum.exists_strictCells_iso`
* `FurtherProofs.EmergentFermions.isImage_unitBraided`
-/

universe x w v u v₀ u₀

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

open StepDelooping HigherFusion FermionDelooping

/-- Two passages of the unit, one after the other. -/
theorem unit_pass_twice {M : Type u₀} [Category.{v₀} M] [MonoidalCategory M] {Y : M}
    (w : 𝟙_ M ⊗ Y ⟶ Y ⊗ 𝟙_ M) :
    (λ_ (𝟙_ M)).inv ▷ Y ≫ (α_ _ _ _).hom ≫ 𝟙_ M ◁ w ≫ (α_ _ _ _).inv ≫ w ▷ 𝟙_ M ≫
      (α_ _ _ _).hom ≫ Y ◁ (λ_ (𝟙_ M)).hom = w ≫ (ρ_ Y).hom ≫ (λ_ Y).inv ≫ w := by
  obtain ⟨ν, rfl⟩ : ∃ ν : Y ⟶ Y, w = (λ_ Y).hom ≫ ν ≫ (ρ_ Y).inv :=
    ⟨(λ_ Y).inv ≫ w ≫ (ρ_ Y).hom, by simp⟩
  monoidal

variable {M : Type u₀} [Category.{v₀} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}

namespace FermionDelooping

variable {K : Type x} [Group K] {c : CentralInvolution K} {P : LineCrossing F}
  {x : AssociatorCochain c}

theorem isRead_strictCells {u : K} (hu : x.IsTrivialAt u) {A B : FermionDelooping F c} (f : A ⟶ B) :
    IsRead ((strictCells P hu).squares f) (λ_ (Hom.obj f) ≪≫ (ρ_ (Hom.obj f)).symm) := by
  refine ⟨Iso.refl _, Iso.refl _, FermionLines.HasValue.id _, FermionLines.HasValue.id _, ?_⟩
  change _ ◁ 𝟙 (𝟙_ M) ≫ (α_ (𝟙_ M) (Hom.obj f) (𝟙_ M)).hom =
    (1 : ℂ) • (thread (λ_ (Hom.obj f) ≪≫ (ρ_ (Hom.obj f)).symm)).hom ≫ 𝟙 (𝟙_ M) ▷ _
  simp only [thread, one_smul, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight,
    Iso.trans_hom, Iso.symm_hom]
  monoidal

/-- The reading of a square of a half-braiding of the unit that absorbs itself. -/
theorem smul_eq_of_cellNatural [InverseLines P x] (hx : x.IsNormal)
    {h : BraidFamily (tensorAssociator P x) ⟨1⟩} [∀ A, IsLine (h A)]
    {n : FamilySquares (tensorAssociator P x) h}
    {f : (tensorAssociator P x).tensorObj ⟨1⟩ ⟨1⟩ ⟶ ⟨1⟩} [IsLine f] (hf : IsLine.charge f = 0)
    {γ : CellOver (tensorAssociator P x) (tensorFamily h h) h f}
    (hγ : CellNatural (tensorFamilySquares n n) n γ) {a : FermionDelooping F c → ℂˣ}
    (ha : ∀ A, Value (γ A).hom (a A)) {A B : FermionDelooping F c} (g : A ⟶ B)
    {w : 𝟙_ M ⊗ Hom.obj g ≅ Hom.obj g ⊗ 𝟙_ M} (hw : IsRead (n g) w) :
    (a B : ℂ) • w.hom = (a A : ℂ) • (λ_ (Hom.obj g)).hom ≫ (ρ_ (Hom.obj g)).inv := by
  have h₁ (A : FermionDelooping F c) := hx.one_left 1 A.elt
  have h₂ (A : FermionDelooping F c) := hx.one_left A.elt 1
  have h₃ (A : FermionDelooping F c) := hx.one_middle A.elt 1
  have hn : IsRead (tensorFamilySquares n n g) _ :=
    IsRead.conj ((IsRead.assocNat (𝟙 _) (𝟙 _) g (h₁ A) (h₁ B) (hx.twist_one_left _)).pasteNat
      (((IsRead.idNat (𝟙 _)).tensorNat hw).pasteNat ((IsRead.assocInvNat (𝟙 _) g (𝟙 _) (h₂ A)
        (h₂ B) (hx.twist_one_left _)).pasteNat ((hw.tensorNat (IsRead.idNat (𝟙 _))).pasteNat
          (IsRead.assocNat g (𝟙 _) (𝟙 _) (h₃ A) (h₃ B) (hx.twist_one_right _)))))) _ _
  have h₄ := (IsRead.squareComm_iff ((IsRead.interchange_left f g hf).pasteNat hw)
    (hn.pasteNat (IsRead.interchange_right g f hf)) (ha A) (ha B)).1 (hγ g)
  have h₅ : (a B : ℂ) • w.hom ≫ (ρ_ (Hom.obj g)).hom ≫ (λ_ (Hom.obj g)).inv ≫ w.hom =
      (a A : ℂ) • w.hom := by
    rw [← unit_pass_twice]
    refine Eq.trans (congrArg ((a B : ℂ) • ·) ?_)
      (h₄.trans (congrArg ((a A : ℂ) • ·) (Category.id_comp _)))
    change _ = (((λ_ (𝟙_ M)).inv ⊗ₘ 𝟙 (Hom.obj g)) ≫ ((α_ (𝟙_ M) (𝟙_ M) (Hom.obj g)).hom ≫
      (𝟙 (𝟙_ M) ⊗ₘ w.hom) ≫ (α_ (𝟙_ M) (Hom.obj g) (𝟙_ M)).inv ≫ (w.hom ⊗ₘ 𝟙 (𝟙_ M)) ≫
        (α_ (Hom.obj g) (𝟙_ M) (𝟙_ M)).hom) ≫ (𝟙 (Hom.obj g) ⊗ₘ (λ_ (𝟙_ M)).hom)) ≫ 𝟙 _
    simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, Category.assoc,
      Category.comp_id]
  simpa using congrArg (fun t => (λ_ (Hom.obj g)).hom ≫ (ρ_ (Hom.obj g)).inv ≫ w.inv ≫ t) h₅

end FermionDelooping

namespace FermionDatum

variable [TensorCat.IsFusion ℂ M] {P : LineCrossing F} {d : FermionDatum}

/-- **A half-braiding of the unit that absorbs itself is strict.** -/
theorem exists_strictCells_iso [InverseLines P d.cochain] (hF : F.IsIsing) (hd : d.IsNormal)
    {X : BraidingCells (tensorAssociator P d.cochain) ⟨1⟩}
    (hX : ∀ A, Bicategory.IsEquivalence (X.app A))
    {γ : CellOver (tensorAssociator P d.cochain) (tensorFamily X.app X.app) X.app
      (strictMul P (one_mul 1))}
    (hγ : CellNatural (tensorFamilySquares X.squares X.squares) X.squares γ)
    (hγ' : CellMonoidal (tensorMonoidality (d.pentagonator P) X.monoidality X.monoidality)
      X.monoidality γ) :
    let hu := hd.cochain.isTrivialAt_one
    let Y := strictCells P hu
    ∃ ρ : ∀ A, Y.app A ≅ X.app A, (∀ ⦃A B⦄ (g : A ⟶ B),
      Bicategory.SquareComm (Y.squares g) (X.squares g) (ρ A).hom (ρ B).hom) ∧
        (∀ A B, BraidsPaste (Y.monoidality A B) (X.monoidality A B) (ρ A) (ρ B)
          (ρ ((tensorAssociator P d.cochain).tensorObj A B))) ∧
        ∀ A, Bicategory.whiskerLeft _ (ρ A).hom ≫ (γ A).hom =
          (strictMulCell P hu hu hu (one_mul 1) A).hom ≫
            Bicategory.whiskerRight (tensorFamilyIso ρ ρ A).hom _ := by
  intro hu Y
  have := TensorCat.IsFusion.simple_unit ℂ M
  have h₀ : ¬ IsZero (𝟙_ M) := Simple.not_isZero _
  let _ (A) : IsLine (X.app A) := (nonempty_isLine hF d.ne_one (hX A)).some
  have hc (A) : IsLine.charge (X.app A) = 0 := by
    simpa [charge_tensorFamily, hd.cochain.one_left, hd.cochain.one_middle,
      hd.cochain.one_right, CharTwo.add_self_eq_zero] using (Value.exists_units (γ A)).1
  choose g hg using fun A => (Value.exists_units (γ A)).2
  choose m hm using fun A B => (Value.exists_units (X.monoidality A B)).2
  choose e he using fun A => IsUnitOf.exists_isUnitOf (hc A)
  let ρ (A) : Y.app A ≅ X.app A := homIso (scaleIso (g A) (e A))
  have hρ (A) : Value (ρ A).hom (g A) := .congr ((he A).smul (g A)) (mul_one _)
  refine ⟨ρ, fun A B i => ?_, fun A B => ?_, fun A => ?_⟩
  · obtain ⟨w, hw⟩ := IsRead.exists_isRead (n := X.squares i) (hc A) (hc B)
    exact (IsRead.squareComm_iff (isRead_strictCells _ i) hw (hρ A) (hρ B)).2
      (smul_eq_of_cellNatural hd.cochain rfl hγ hg i hw)
  · refine (Value.eq_iff h₀ ((((hρ _).whiskerRight _).whiskerLeft _).comp (hm A B))
      ((value_monoidality _ A B).comp (((Value.tensorHomIso P _ (hρ A) (.id _)).whiskerRight _).comp
        (((Value.tensorHomIso P _ (.id _) (hρ B)).whiskerLeft _).whiskerLeft _)))).2 ?_
    simp only [one_mul, mul_one]
    exact (congrArg Units.val (value_mul_value_eq hd hc rfl hγ' (g := fun k => g ⟨k⟩)
      (fun A => hg A) (m := fun k l => m ⟨k⟩ ⟨l⟩) (fun A B => hm A B) A.elt B.elt)).symm
  · refine (Value.eq_iff h₀ (((hρ A).whiskerLeft _).comp (hg A)) ((value_lineIso _ 1).comp
      (Value.whiskerRight (.whiskerLeft _ (.comp (.whiskerRight (.tensorHomIso P _ (.id _) (hρ A)) _)
        (.whiskerLeft _ (.whiskerLeft _ (.whiskerRight (.tensorHomIso P _ (hρ A) (.id _))
          _))))) _))).2 ?_
    simp

end FermionDatum

section Presentation

variable [TensorCat.IsFusion ℂ M] (hF : F.IsIsing) {P : LineCrossing F} {d : FermionDatum}
  (hd : d.IsNormal) {D : Type u} [Bicategory.{w, v} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : Bicategory.MonoidalBicategory D} (p : d.Presentation P MD)
  (U : CentreUnit MD)

include hF

/-- **The half-braiding of the unit of a presented 2-category is the image of a strict one**, and so
are the cells of its square. -/
theorem exists_imageData_unitBraided [InverseLines P d.cochain] :
    let hu := hd.cochain.isTrivialAt_one
    let H := p.homomorphism.toMonoidalHomomorphismData
    ∃ (E : (strictCells P hu).ImageData H U.braiding.cells)
      (n : MD.tensorUnit.lApp MD.tensorUnit.unit ≫ E.hom ≅
        H.tensorEnd E.hom E.hom ≫ H.map (strictMul P (one_mul 1))),
      CellsOver (tensorBraidSquares E.squares E.squares) E.squares n
        (strictMulCell P hu hu hu (one_mul 1)) (U.left U.braiding) := by
  intro hu H
  have : ∀ a b, (p.homomorphism.mapFunctor a b).IsEquivalence := p.isEquivalence_mapFunctor
  let S := tensorAssociator P d.cochain
  let o : FermionDelooping F d.involution := ⟨1⟩
  let l : S.tensorObj o o ⟶ o := (d.monoidal P).tensorUnit.lApp o
  let r : S.tensorObj o o ⟶ o := (FermionDelooping.tensorUnit P d.cochain).rApp o
  obtain ⟨m⟩ : Nonempty (S.assocApp o o o ≫ S.tensorHom (𝟙 o) l ≅ S.tensorHom r (𝟙 o)) :=
    nonempty_middleCell_monoidalOfUnit (d.associahedron P)
      (FermionDelooping.tensorUnit P d.cochain)
  obtain ⟨_⟩ : Nonempty (IsLine l) := nonempty_isLine hF d.ne_one
    (Bicategory.isEquivalence_app (d.monoidal P).tensorUnit.leftUnitor o)
  let _ : IsLine r := ⟨0, F.unit⟩
  have hl : IsLine.charge l = 0 := by
    simpa [S, o, hd.cochain.one_left, show IsLine.charge r = 0 from rfl] using
      (Value.exists_units m).1
  obtain ⟨X, E, n, γ, hγ, hγ', hc⟩ := exists_unitCell_pull p.homomorphism U
    (f := strictMul P (one_mul 1)) (lineIso (f := l) (g := strictMul P (one_mul 1)) hl 1)
  obtain ⟨ρ, hρ, hρ', hρc⟩ := FermionDatum.exists_strictCells_iso hF hd (X := X.cells)
    (isEquivalence_braid X) (γ := γ) hγ hγ'
  exact ⟨⟨E.hom, E.isEquivalence, isoSquares ρ E.squares, squaresNatural_isoSquares E.natural hρ,
    squaresMonoidal_isoSquares E.monoidal hρ'⟩, n,
    cellsOver_of_iso (fun _ _ i => overCell_tensorFamilyIso ρ ρ E.squares E.squares i)
      (fun _ _ i => overCell_isoSquares ρ E.squares i) hc hρc⟩

/-- **The half-braiding of the unit of a presented 2-category is the image of a strict one.** -/
theorem isImage_unitBraided : (strictCells P hd.cochain.isTrivialAt_one).IsImage
    p.homomorphism.toMonoidalHomomorphismData U.braiding.cells := by
  obtain ⟨_⟩ := nonempty_inverseLines P d.cochain
  obtain ⟨E, -⟩ := exists_imageData_unitBraided hF hd p U
  exact ⟨E.hom, E.squares, E.isEquivalence, E.natural, E.monoidal⟩

end Presentation

end FurtherProofs.EmergentFermions
