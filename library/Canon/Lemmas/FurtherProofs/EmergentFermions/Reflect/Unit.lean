import Canon.Lemmas.FurtherProofs.EmergentFermions.Reflect.Associator

/-!
# Units pass back along a local equivalence

Let `P` be a homomorphism from a bicategory with an associative tensor product to a monoidal
bicategory, with an equivalence `χ` between `P x ⊗ P y` and `P (x ⊗ y)`, and let `u` be an object
whose image is equivalent to the unit. If `P` is an equivalence on every category of 1-morphisms,
then `u` has a left and a right unitor over those of the unit.

## Main definitions

* `FurtherProofs.EmergentFermions.unitLeft`, `FurtherProofs.EmergentFermions.unitRight`: the
  comparison of units beside an identity.

## Main results

* `FurtherProofs.EmergentFermions.exists_unitOver`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Pseudofunctor StrongTrans TensorComparison
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]

section Pairs

variable (P : A ⥤ᵖ D) {d : D} {u : A} (ι : d ⟶ P.obj u)

/-- A 1-morphism `ι` from `d` to `P u` beside the identity of `P`, as a transformation from
`x ↦ (d, P x)` to `x ↦ (P u, P x)`. -/
def unitLeft : P.comp (Bicategory.Prod.sectR d D).toPseudofunctor ⟶
    (Bicategory.Prod.sectR u A).toPseudofunctor.comp (P.prod P) where
  app x := (ι ×ₘ 𝟙 (P.obj x) : (d, P.obj x) ⟶ (P.obj u, P.obj x))
  naturality f := Iso.prod (P.idOver ι) (idNat (P.map f))
  naturality_naturality η := Prod.ext
    (show 𝟙 (𝟙 d) ▷ ι ≫ (P.idOver ι).hom = (P.idOver ι).hom ≫ ι ◁ P.map₂ (𝟙 (𝟙 u)) by simp [idOver])
    ((compIdTrans P).naturality_naturality η)
  naturality_id x := Prod.ext
    (show (P.idOver ι).hom ≫ ι ◁ (P.map₂ (𝟙 (𝟙 u)) ≫ (P.mapId u).hom) =
      (𝟙 (𝟙 d) ≫ 𝟙 (𝟙 d)) ▷ ι ≫ (λ_ ι).hom ≫ (ρ_ ι).inv by simp [idOver])
    ((compIdTrans P).naturality_id x)
  naturality_comp f g := Prod.ext
    (show (P.idOver ι).hom ≫ ι ◁ (P.map₂ (ρ_ (𝟙 u)).inv ≫ (P.mapComp (𝟙 u) (𝟙 u)).hom) =
      (𝟙 (𝟙 d) ≫ (ρ_ (𝟙 d)).inv) ▷ ι ≫ (α_ _ _ _).hom ≫ 𝟙 d ◁ (P.idOver ι).hom ≫
        (α_ _ _ _).inv ≫ (P.idOver ι).hom ▷ P.map (𝟙 u) ≫ (α_ _ _ _).hom by
      have h : P.map₂ (ρ_ (𝟙 u)).inv ≫ (P.mapComp (𝟙 u) (𝟙 u)).hom =
          (λ_ (P.map (𝟙 u))).inv ≫ (P.mapId u).inv ▷ P.map (𝟙 u) := by
        rw [mapComp_id_left_hom, ← unitors_inv_equal, ← PrelaxFunctor.map₂_comp_assoc,
          Iso.inv_hom_id, PrelaxFunctor.map₂_id, Category.id_comp]
      rw [h]
      simp only [idOver, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
      bicategory)
    ((compIdTrans P).naturality_comp f g)

/-- A 1-morphism `ι` from `d` to `P u` beside the identity of `P`, as a transformation from
`x ↦ (P x, d)` to `x ↦ (P x, P u)`. -/
def unitRight : P.comp (Bicategory.Prod.sectL D d).toPseudofunctor ⟶
    (Bicategory.Prod.sectL A u).toPseudofunctor.comp (P.prod P) where
  app x := (𝟙 (P.obj x) ×ₘ ι : (P.obj x, d) ⟶ (P.obj x, P.obj u))
  naturality f := Iso.prod (idNat (P.map f)) (P.idOver ι)
  naturality_naturality η := Prod.ext
    (congrArg _root_.Prod.snd ((unitLeft P ι).naturality_naturality η))
    (congrArg _root_.Prod.fst ((unitLeft P ι).naturality_naturality η))
  naturality_id x := Prod.ext (congrArg _root_.Prod.snd ((unitLeft P ι).naturality_id x))
    (congrArg _root_.Prod.fst ((unitLeft P ι).naturality_id x))
  naturality_comp f g := Prod.ext
    (congrArg _root_.Prod.snd ((unitLeft P ι).naturality_comp f g))
    (show (P.idOver ι).hom ≫ ι ◁ (P.map₂ (λ_ (𝟙 u)).inv ≫ (P.mapComp (𝟙 u) (𝟙 u)).hom) =
      (𝟙 (𝟙 d) ≫ (λ_ (𝟙 d)).inv) ▷ ι ≫ (α_ _ _ _).hom ≫ 𝟙 d ◁ (P.idOver ι).hom ≫
        (α_ _ _ _).inv ≫ (P.idOver ι).hom ▷ P.map (𝟙 u) ≫ (α_ _ _ _).hom by
      rw [unitors_inv_equal, unitors_inv_equal]
      exact congrArg _root_.Prod.fst ((unitLeft P ι).naturality_comp f g))

end Pairs

open Checks.MonoidalBicategory in
/-- **A unit with its unitors passes back**, without laws. -/
theorem exists_unitOver {SA : TensorAssociator A} {SD : TensorAssociator D} (U : TensorUnit SD)
    (P : A ⥤ᵖ D) [∀ a b : A, (P.mapFunctor a b).IsEquivalence]
    (χ : Bicategory.Equivalence ((P.prod P).comp SD.tensor) (SA.tensor.comp P))
    (u : A) (ι : Bicategory.Equivalence U.unit (P.obj u)) :
    ∃ (l : Bicategory.Equivalence ((Bicategory.Prod.sectR u A).toPseudofunctor.comp SA.tensor)
        (Pseudofunctor.id A))
      (r : Bicategory.Equivalence ((Bicategory.Prod.sectL A u).toPseudofunctor.comp SA.tensor)
        (Pseudofunctor.id A))
      (γ : ∀ x, LeftUnitCell (U := ⟨u, l, r⟩) (U' := U) χ.hom ι.hom x)
      (δ : ∀ x, RightUnitCell (U := ⟨u, l, r⟩) (U' := U) χ.hom ι.hom x),
      LeftUnitCellNatural (U := ⟨u, l, r⟩) (U' := U) χ.hom ι.hom γ ∧
        RightUnitCellNatural (U := ⟨u, l, r⟩) (U' := U) χ.hom ι.hom δ := by
  have hι : Bicategory.IsEquivalence ι.hom := ⟨ι.inv, ⟨ι.unit⟩, ⟨ι.counit⟩⟩
  have hχ (X : A × A) : Bicategory.IsEquivalence (χ.hom.app X) := (isEquivalence_app χ X).1
  let E₁ := assocSource (assocTarget (postWhisker (unitLeft P ι.hom) SD.tensor))
  let E₂ := assocTarget' (preWhisker (Bicategory.Prod.sectR u A).toPseudofunctor χ.hom)
  let θ : P.comp ((Bicategory.Prod.sectR U.unit D).toPseudofunctor.comp SD.tensor) ⟶
      (Pseudofunctor.id A).comp P :=
    recast (preWhisker P U.leftUnitor.hom) rfl ((comp_id P).trans (id_comp P).symm)
      (fun x => U.lApp (P.obj x)) (fun f => U.lNat (P.map f)) HEq.rfl HEq.rfl
  obtain ⟨l, ⟨m⟩⟩ := exists_equivalenceBetweenEnds P (E₁ ≫ E₂)
    (fun x => (isEquivalence_map SD.tensor
      (isEquivalence_prod hι (isEquivalence_id _))).comp (hχ _))
    θ fun x => (isEquivalence_app U.leftUnitor _).1
  let m' := (Bicategory.associator E₁ E₂ (postWhisker l.hom P)).symm ≪≫ m
  let F₁ := assocSource (assocTarget (postWhisker (unitRight P ι.hom) SD.tensor))
  let F₂ := assocTarget' (preWhisker (Bicategory.Prod.sectL A u).toPseudofunctor χ.hom)
  let ζ : P.comp ((Bicategory.Prod.sectL D U.unit).toPseudofunctor.comp SD.tensor) ⟶
      (Pseudofunctor.id A).comp P :=
    recast (preWhisker P U.rightUnitor.hom) rfl ((comp_id P).trans (id_comp P).symm)
      (fun x => U.rApp (P.obj x)) (fun f => U.rNat (P.map f)) HEq.rfl HEq.rfl
  obtain ⟨r, ⟨n⟩⟩ := exists_equivalenceBetweenEnds P (F₁ ≫ F₂)
    (fun x => (isEquivalence_map SD.tensor
      (isEquivalence_prod (isEquivalence_id _) hι)).comp (hχ _))
    ζ fun x => (isEquivalence_app U.rightUnitor _).1
  let n' := (Bicategory.associator F₁ F₂ (postWhisker r.hom P)).symm ≪≫ n
  exact ⟨l, r, MonoidalBicategory.modIso m'.symm, MonoidalBicategory.modIso n',
    fun f => m'.inv.as.naturality f, fun f => n'.hom.as.naturality f⟩

end FurtherProofs.EmergentFermions

end
