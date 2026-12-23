/-
Joining the actions of two objects passes composites of endofunctors.
-/
import Canon.Lemmas.Bicategory.InverseMate
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.Composites
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.Evaluation.Assoc
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.InverseExchange
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PairComparison

/-!
# Joining two actions is associative over the endofunctors

Let `M` be a module 2-category over `C`. That the action of `a ⊗ b` is the action of `b` followed by
that of `a` commutes with the endofunctors of `M`, and with a composite of two endofunctors as with
the factors in succession: the squares are inverse to those that join two exchanges.

* `FurtherProofs.EmergentFermions.isInverseSquare_pairPass`: the inverse squares.
* `FurtherProofs.EmergentFermions.pairPassComparison_assoc`: the comparison is associative.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A square with both pairs of ends inverted carries the units of the composites to each other. -/
theorem core_pairUnits {o₀ o₁ o₂ o₃ : Q} {A₀ : o₁ ⟶ o₀} {R₀ : o₀ ⟶ o₁} {A₁ : o₂ ⟶ o₃}
    {R₁ : o₃ ⟶ o₂} {P : o₁ ⟶ o₂} {P' : o₂ ⟶ o₁} {K : o₀ ⟶ o₃} {K' : o₃ ⟶ o₀} {ηA₀ : 𝟙 o₁ ≅ A₀ ≫ R₀}
    {ηA₁ : 𝟙 o₂ ≅ A₁ ≫ R₁} {ηP : 𝟙 o₁ ≅ P ≫ P'} {ηK : 𝟙 o₀ ≅ K ≫ K'} {ω : P ≫ A₁ ≅ A₀ ≫ K}
    {L : R₀ ≫ P ≅ K ≫ R₁} {W : R₁ ≫ P' ≅ K' ≫ R₀} (h : IsInverseSquare ηA₀ ηA₁ ω L.symm)
    (h' : IsInverseSquare ηK ηP L W) :
    InverseCells (pasteUnit ηA₀ ηK) (pasteUnit ηP ηA₁) ω.inv W.inv := by
  unfold IsInverseSquare SquareComm at h h'
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at h h'
  have e : (λ_ R₀).inv ≫ ηK.hom ▷ R₀ = (ρ_ R₀).inv ≫ R₀ ◁ ηP.hom ≫ (α_ _ _ _).inv ≫
      L.hom ▷ P' ≫ (α_ _ _ _).hom ≫ K ◁ W.hom ≫ (α_ _ _ _).inv := by
    rw [h']
    simp
  have e' : ηA₀.hom ▷ P ≫ (α_ _ _ _).hom ≫ A₀ ◁ L.hom = (λ_ P).hom ≫ (ρ_ P).inv ≫
      P ◁ ηA₁.hom ≫ (α_ _ _ _).inv ≫ ω.hom ▷ R₁ ≫ (α_ _ _ _).hom := by
    rw [← cancel_mono (A₀ ◁ L.inv), ← cancel_mono (α_ A₀ R₀ P).inv]
    simp [h]
  simp only [InverseCells, pasteUnit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ ηA₀.hom ⊗≫ A₀ ◁ ((λ_ R₀).inv ≫ ηK.hom ▷ R₀) ⊗≫ ω.inv ▷ (K' ≫ R₀) ⊗≫
          (P ≫ A₁) ◁ W.inv := by bicategory
    _ = 𝟙 _ ⊗≫ (ηA₀.hom ▷ 𝟙 o₁ ≫ (A₀ ≫ R₀) ◁ ηP.hom) ⊗≫ A₀ ◁ L.hom ▷ P' ⊗≫ (A₀ ≫ K) ◁ W.hom ⊗≫
          ω.inv ▷ (K' ≫ R₀) ⊗≫ (P ≫ A₁) ◁ W.inv := by rw [e]; bicategory
    _ = 𝟙 _ ⊗≫ ηP.hom ⊗≫ (ηA₀.hom ▷ P ≫ (α_ _ _ _).hom ≫ A₀ ◁ L.hom) ▷ P' ⊗≫
          (A₀ ≫ K) ◁ W.hom ⊗≫ ω.inv ▷ (K' ≫ R₀) ⊗≫ (P ≫ A₁) ◁ W.inv := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ηP.hom ⊗≫ P ◁ ηA₁.hom ▷ P' ⊗≫ (ω.hom ▷ (R₁ ≫ P') ≫ (A₀ ≫ K) ◁ W.hom) ⊗≫
          ω.inv ▷ (K' ≫ R₀) ⊗≫ (P ≫ A₁) ◁ W.inv := by rw [e']; bicategory
    _ = 𝟙 _ ⊗≫ ηP.hom ⊗≫ P ◁ ηA₁.hom ▷ P' ⊗≫ (P ≫ A₁) ◁ W.hom ⊗≫
          (ω.hom ≫ ω.inv) ▷ (K' ≫ R₀) ⊗≫ (P ≫ A₁) ◁ W.inv := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ηP.hom ⊗≫ P ◁ ηA₁.hom ▷ P' ⊗≫ (P ≫ A₁) ◁ (W.hom ≫ W.inv) := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The isomorphism of the inverses of two composites inverts a square with both pairs of ends
inverted. -/
theorem isInverseSquare_inverseCell {o₀ o₁ o₂ o₃ : Q} {A₀ : o₁ ⟶ o₀} {R₀ : o₀ ⟶ o₁} {A₁ : o₂ ⟶ o₃}
    {R₁ : o₃ ⟶ o₂} {P : o₁ ⟶ o₂} {P' : o₂ ⟶ o₁} {K : o₀ ⟶ o₃} {K' : o₃ ⟶ o₀} {ηA₀ : 𝟙 o₁ ≅ A₀ ≫ R₀}
    {ηA₁ : 𝟙 o₂ ≅ A₁ ≫ R₁} {ηP : 𝟙 o₁ ≅ P ≫ P'} {ηK : 𝟙 o₀ ≅ K ≫ K'} {ω : P ≫ A₁ ≅ A₀ ≫ K}
    {L : R₀ ≫ P ≅ K ≫ R₁} {X₁ : o₂ ⟶ o₃} {Y₁ : o₃ ⟶ o₂} {ηE : 𝟙 o₂ ≅ X₁ ≫ Y₁} (e : X₁ ≅ A₁)
    (f : Y₁ ≅ R₁) (he : InverseCells ηE ηA₁ e.hom f.hom) (hK : Bicategory.IsEquivalence K)
    (hx : Bicategory.IsEquivalence (P ≫ X₁)) (h : IsInverseSquare ηA₀ ηA₁ ω L.symm) :
    IsInverseSquare ηK ηP L (whiskerRightIso f.symm P' ≪≫ (inverseCell hx (pasteUnit ηP ηE)
      (pasteUnit ηA₀ ηK) (ω.symm ≪≫ whiskerLeftIso P e.symm)).symm) := by
  obtain ⟨W, hW⟩ := IsInverseSquare.exists_of_isEquivalence hK ηK ηP L
  have h₁ := (core_pairUnits h hW).comp (he.inv.pasteSecond ηP)
  have h₂ := h₁.unique hx (φ := ω.symm ≪≫ whiskerLeftIso P e.symm)
    (inverseCells_inverseCell hx (pasteUnit ηP ηE) (pasteUnit ηA₀ ηK) _)
  have h₃ : W.symm ≪≫ whiskerRightIso f.symm P' = inverseCell hx (pasteUnit ηP ηE)
      (pasteUnit ηA₀ ηK) (ω.symm ≪≫ whiskerLeftIso P e.symm) := Iso.ext h₂
  rw [← h₃]
  convert hW using 1
  ext
  simp

/-- The unit of two exchanges, each with a composite. -/
theorem core_pairSplit {p₀ p₁ p₂ q₁ q₂ q₃ : Q} {f : p₀ ⟶ p₁} {f' : p₁ ⟶ p₀} {g : p₁ ⟶ p₂}
    {g' : p₂ ⟶ p₁} {h : p₁ ⟶ q₁} {h' : q₁ ⟶ p₁} {i : p₂ ⟶ q₂} {i' : q₂ ⟶ p₂} {j : q₁ ⟶ q₂}
    {j' : q₂ ⟶ q₁} {l : q₂ ⟶ q₃} {l' : q₃ ⟶ q₂} {X₁ : p₀ ⟶ p₂} {Y₁ : p₂ ⟶ p₀} {X₂ : q₁ ⟶ q₃}
    {Y₂ : q₃ ⟶ q₁} {c : q₃ ⟶ p₂} {ηf : 𝟙 p₀ ≅ f ≫ f'} {ηg : 𝟙 p₁ ≅ g ≫ g'} {ηh : 𝟙 p₁ ≅ h ≫ h'}
    {ηi : 𝟙 p₂ ≅ i ≫ i'} {ηj : 𝟙 q₁ ≅ j ≫ j'} {ηl : 𝟙 q₂ ≅ l ≫ l'} {V₁ : 𝟙 p₀ ≅ X₁ ≫ Y₁}
    {V₂ : 𝟙 q₁ ≅ X₂ ≫ Y₂} {W : 𝟙 p₂ ≅ (i ≫ l) ≫ c} {N : g ≫ i ≅ h ≫ j} {ν : j' ≫ h' ≅ i' ≫ g'}
    {a₁ : X₁ ≅ f ≫ g} {b₁ : Y₁ ≅ g' ≫ f'} {a₂ : X₂ ≅ j ≫ l} {b₂ : Y₂ ≅ l' ≫ j'} {z : c ≅ l' ≫ i'}
    (hN : InverseCells (pasteUnit ηg ηi) (pasteUnit ηh ηj) N.hom ν.inv)
    (h₁ : InverseCells V₁ (pasteUnit ηf ηg) a₁.hom b₁.hom)
    (h₂ : InverseCells V₂ (pasteUnit ηj ηl) a₂.hom b₂.hom)
    (hW : InverseCells W (pasteUnit ηi ηl) (𝟙 _) z.hom) :
    InverseCells (pasteUnit V₁ W) (pasteUnit (pasteUnit ηf ηh) V₂)
      (whiskerLeftIso (f ≫ h) a₂ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso f ((α_ _ _ _).symm ≪≫ whiskerRightIso N.symm l ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso a₁.symm (i ≫ l)).inv
        (whiskerRightIso z _ ≪≫ whiskerLeftIso (l' ≫ i') b₁ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso l' ((α_ _ _ _).symm ≪≫ whiskerRightIso ν.symm _ ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso b₂.symm _).hom := by
  have hα {x y t o : Q} {s : x ⟶ y} {s' : y ⟶ x} {r : y ⟶ t} {r' : t ⟶ y} {e : t ⟶ o} {e' : o ⟶ t}
      (ηs : 𝟙 x ≅ s ≫ s') (ηr : 𝟙 y ≅ r ≫ r') (ηe : 𝟙 t ≅ e ≫ e') :=
    InverseCells.inv (φ := α_ _ _ _) (ψ := (α_ _ _ _).symm) (InverseCells.assoc ηs ηr ηe)
  refine ((((hW.pasteSecond V₁).comp (h₁.pasteFirst _)).comp (InverseCells.assoc ηf ηg _)).comp
    ((((hα ηg ηi ηl).comp (hN.pasteFirst ηl)).comp (InverseCells.assoc ηh ηj ηl)).pasteSecond
      ηf)).comp ((hα ηf ηh _).comp (h₂.inv.pasteSecond _)) |>.of_eq ?_ ?_
  · simp
  · simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_inv]
    bicategory

/-- A 2-morphism of inverses that carries one unit to the other corresponds to an identity. -/
theorem core_inverseCellsId {a b : Q} {x : a ⟶ b} {y y' : b ⟶ a} {η : 𝟙 a ≅ x ≫ y}
    {η' : 𝟙 a ≅ x ≫ y'} {ψ : y ⟶ y'} (h : η.hom ≫ x ◁ ψ = η'.hom) : InverseCells η η' (𝟙 x) ψ := by
  simpa [InverseCells] using h

/-- The image of a unit next to a pasted one. -/
theorem core_mapUnitPaste {D : Type u₁} [Bicategory.{w₁, v₁} D] (T : D ⥤ᵖ Q) {b c d : D}
    {z₂ : b ⟶ c} {w₂ : c ⟶ b} {z₃ : c ⟶ d} {w₃ : d ⟶ c} {x : d ⟶ b} {η₂ : 𝟙 b ≅ z₂ ≫ w₂}
    {η₃ : 𝟙 c ≅ z₃ ≫ w₃} {V : 𝟙 b ≅ (z₂ ≫ z₃) ≫ x} {y : x ≅ w₃ ≫ w₂}
    (h : InverseCells V (pasteUnit η₂ η₃) (𝟙 _) y.hom)
    {μ : T.map z₂ ≫ T.map z₃ ≅ T.map (z₂ ≫ z₃)} (hμ : (T.mapComp z₂ z₃).symm = μ) :
    InverseCells (T.mapUnitIso V) (pasteUnit (T.mapUnitIso η₂) (T.mapUnitIso η₃)) μ.symm.hom
      (T.map₂Iso y ≪≫ T.mapComp w₃ w₂).hom := by
  subst hμ
  exact ((h.map T).comp (mapUnitIso_pasteUnit T η₂ η₃)).of_eq
    ((congrArg (· ≫ _) (T.map₂_id _)).trans (Category.id_comp _)) rfl

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (F G : LinearModuleEnd k A) (a b : C) (m : M)

/-- The associativity cell and its mate are inverse. -/
theorem isInverseSquare_liftCell :
    IsInverseSquare (A.assocUnit a b (F.1.obj m))
      (F.1.toPseudofunctor.mapUnitIso (A.assocUnit a b m)) (F.1.ω a b m)
      (liftCell F.1 a b m).symm := by
  obtain ⟨Z, hZ⟩ := IsInverseSquare.exists_of_isEquivalence (A.isEquivalence_assocApp a b _)
    (A.assocUnit a b (F.1.obj m)) (F.1.toPseudofunctor.mapUnitIso (A.assocUnit a b m)) (F.1.ω a b m)
  have h : Z.symm = liftCell F.1 a b m := IsInverseSquare.symm_eq_mateSquare hZ
    (actCounit A a b (F.1.obj m)) (actAdjunction A a b (F.1.obj m)).right_triangle
  exact h ▸ hZ

/-- The exchange with two successive actions is an equivalence. -/
theorem isEquivalence_pairEnd : Bicategory.IsEquivalence
    (A.actHom (𝟙 a) (F.1.χApp b m) ≫ F.1.χApp a (A.actObj b m)) :=
  IsEquivalence.comp (Bicategory.isEquivalence_map (A.actBy a) (F.1.isEquivalence_χApp b m))
    (F.1.isEquivalence_χApp a _)

/-- **Joining two actions inverts the cell that joins two exchanges.** -/
theorem isInverseSquare_pairPass :
    IsInverseSquare
      (pasteUnit ((A.actBy a).mapUnitIso (backUnit F b m)) (backUnit F a (A.actObj b m)))
      (backUnit F (MC.tensorObj a b) m) (liftCell F.1 a b m)
      (whiskerRightIso (ρ_ _).symm _ ≪≫ (pairPassComparison F a b m).symm) :=
  isInverseSquare_inverseCell (Q := M)
    (ρ_ (F.1.map (A.assocApp a b m))) (ρ_ (F.1.map (A.assoc.inv.app ((a, b), m))))
    (evalModule_mapUnitIso F _ (A.assocUnit a b m)) (isEquivalence_pairEnd F a b m)
    (isEquivalence_pairSource F a b m) (isInverseSquare_liftCell F a b m)

/-- The exchanges of an endofunctor with an action, at a unit and at its image. -/
theorem inverseCells_exchangeNat {x y : M} {l : x ⟶ y} {r : y ⟶ x} (η : 𝟙 x ≅ l ≫ r) :
    InverseCells
      (pasteUnit ((A.actBy a).mapUnitIso (F.1.toPseudofunctor.mapUnitIso η)) (backUnit F a y))
      (pasteUnit (backUnit F a x) (F.1.toPseudofunctor.mapUnitIso ((A.actBy a).mapUnitIso η)))
      (F.1.χNat (𝟙 a) l).hom (exchangeNat (actPassFunctor k A a) F r).inv :=
  core_pairUnits (Q := M) (ModuleTwoFunctor.isInverseSquare_χNat F.1 a η)
    (isInverseSquare_backSquare F (𝟙 a) r)

/-- The exchange of an action with a composite of endofunctors corresponds to an identity. -/
theorem inverseCells_exchangeSplit :
    InverseCells (backUnit ((OppEnd.monoidal k A).tensorObj F G) a m)
    (pasteUnit (backUnit F a (G.1.obj m)) (F.1.toPseudofunctor.mapUnitIso (backUnit G a m)))
    (𝟙 _) (exchangeSplit (actPassFunctor k A a) F G m).hom :=
  core_inverseCellsId (Q := M) (backUnit_exchangeSplit F G m a)

/-- The unit of the exchange of a composite of endofunctors with two actions. -/
theorem inverseCells_pairSplit :
    InverseCells
      (pasteUnit ((A.actBy a).mapUnitIso (backUnit ((OppEnd.monoidal k A).tensorObj F G) b m))
        (backUnit ((OppEnd.monoidal k A).tensorObj F G) a (A.actObj b m)))
      (pasteUnit (pasteUnit ((A.actBy a).mapUnitIso (backUnit F b (G.1.obj m)))
          (backUnit F a (A.actObj b (G.1.obj m))))
        (F.1.toPseudofunctor.mapUnitIso (pasteUnit ((A.actBy a).mapUnitIso (backUnit G b m))
          (backUnit G a (A.actObj b m)))))
      (compMerge G.1 F.1 a b m).inv
      (exchangeSplit ((actPassFunctor k A b).comp (actPassFunctor k A a)) F G m).hom := by
  rw [exchangeSplit_composite]
  exact core_pairSplit (Q := M)
    (a₁ := (A.mergeRight a (F.1.χApp b (G.1.obj m)) (F.1.map (G.1.χApp b m))).symm)
    (inverseCells_exchangeNat F a (backUnit G b m))
    (core_mapUnitPaste (Q := M) (A.actBy a) (inverseCells_exchangeSplit F G b m)
      (A.actBy_mapComp a (F.1.χApp b (G.1.obj m)) (F.1.map (G.1.χApp b m))))
    (mapUnitIso_pasteUnit F.1.toPseudofunctor _ _)
    (inverseCells_exchangeSplit F G a (A.actObj b m))

/-- **Joining two actions passes composites of endofunctors as their factors.** -/
theorem pairPassComparison_assoc (a b : C) : ComparisonAssoc
    (F := (actPassFunctor k A b).comp (actPassFunctor k A a))
    (G := actPassFunctor k A (MC.tensorObj a b)) (t := pairTrans A a b)
    (fun F m => pairPassComparison F a b m) :=
  (comparisonAssoc_iff (P := (actPassFunctor k A b).comp (actPassFunctor k A a))
    (Q := actPassFunctor k A (MC.tensorObj a b)) (t := pairTrans A a b)
    (fun F m => pairPassComparison F a b m)).2 fun G H m =>
  core_changeEnds (Q := M) (isInverseSquare_pairPass ((OppEnd.monoidal k A).tensorObj G H) a b m)
    ((isInverseSquare_pairPass G a b (H.1.obj m)).paste
      ((isInverseSquare_pairPass H a b m).map G.1.toPseudofunctor))
    (IsEquivalence.comp (isEquivalence_pairEnd G a b (H.1.obj m))
      (Bicategory.isEquivalence_map G.1.toPseudofunctor (isEquivalence_pairEnd H a b m)))
    (compMerge H.1 G.1 a b m).symm (Iso.refl _)
    (exchangeSplit ((actPassFunctor k A b).comp (actPassFunctor k A a)) G H m)
    (exchangeSplit (actPassFunctor k A (MC.tensorObj a b)) G H m)
    (inverseCells_pairSplit G H a b m) (inverseCells_exchangeSplit G H (MC.tensorObj a b) m)
    (SquareComm.inv (compMerge H.1 G.1 a b m) (Iso.refl _) (liftCell_comp H.1 G.1 a b m))

end FurtherProofs.EmergentFermions

end
