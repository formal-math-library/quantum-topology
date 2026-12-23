/-
The exchange of the action of an object with composites of endofunctors.
-/
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairTrans
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionPassCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationAssociahedron
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationReading
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeComposite
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.InverseCells

/-!
# Passing composites of three endofunctors

The 1-morphism `F (G (c ▷ m)) ⟶ c ▷ F (G m)` splits into those of `F` and `G`. For three
endofunctors both ways to split agree, since on the inverse 1-morphisms both are associativity.

* `FurtherProofs.EmergentFermions.backSplit`: the splitting.
* `FurtherProofs.EmergentFermions.backRegroup`: the exchange at an associator.
* `FurtherProofs.EmergentFermions.backSplit_cocycle`: both ways to split agree.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.ModuleTwoFunctor (assocχIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {R : Type u₁} [Bicategory.{w₁, v₁} R] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A unit next to identities corresponds to the unit. -/
theorem core_actByUnit (G : R ⥤ᵖ Q) {a b : R} {l : a ⟶ b} {r : b ⟶ a} (η : 𝟙 a ≅ l ≫ r)
    {i : G.map (𝟙 a) ≫ 𝟙 _ ≅ 𝟙 (G.obj a)} (hi : i.hom = (ρ_ _).hom ≫ (G.mapId a).hom)
    {μ : (G.map l ≫ 𝟙 _) ≫ G.map r ≫ 𝟙 _ ≅ G.map (l ≫ r) ≫ 𝟙 _}
    (hμ : μ.hom = (ρ_ (G.map l)).hom ▷ (G.map r ≫ 𝟙 _) ≫ G.map l ◁ (ρ_ _).hom ≫
      (G.mapComp l r).inv ≫ (ρ_ _).inv)
    {θ : 𝟙 (G.obj a) ≅ (G.map l ≫ 𝟙 _) ≫ G.map r ≫ 𝟙 _}
    (hθ : θ.hom = i.inv ≫ (G.map₂ η.hom ▷ 𝟙 _ ≫ G.map (l ≫ r) ◁ 𝟙 (𝟙 _)) ≫ μ.inv) :
    InverseCells θ (G.mapUnitIso η) (ρ_ _).hom (ρ_ _).hom := by
  have hi' : i = ρ_ _ ≪≫ G.mapId a := Iso.ext hi
  have hμ' : μ = whiskerRightIso (ρ_ (G.map l)) _ ≪≫ whiskerLeftIso (G.map l) (ρ_ _) ≪≫
      (G.mapComp l r).symm ≪≫ (ρ_ _).symm := Iso.ext hμ
  subst hi' hμ'
  unfold InverseCells
  rw [hθ]
  simp [Pseudofunctor.mapUnitIso]

/-- A cell between identities is padded from the comparison it reads as. -/
theorem core_padded {o p q : Q} {y : o ⟶ p} {t : p ⟶ p} (i : t ≅ 𝟙 p) {z z' : o ⟶ q} {w : q ⟶ p}
    (r : z ≅ z') (Z : y ≫ t ≅ 𝟙 o ≫ z ≫ w) : Z = whiskerLeftIso y i ≪≫ ρ_ y ≪≫ ((ρ_ y).symm ≪≫
      whiskerLeftIso y i.symm ≪≫ Z ≪≫ λ_ _ ≪≫ whiskerRightIso r w) ≪≫
        (λ_ _ ≪≫ whiskerRightIso r w).symm := by
  ext
  simp

/-- The comparison read from the inverse of a square between identities. -/
theorem core_inversePadded {o p q : Q} {x₁ : p ⟶ q} {x₂ x₂' : q ⟶ o} {y : o ⟶ p} {t : p ⟶ p}
    (i : t ≅ 𝟙 p) {z z' : o ⟶ q} {w : q ⟶ p} (r : z ≅ z') (r' : x₂ ≅ x₂') {η : 𝟙 p ≅ (x₁ ≫ x₂') ≫ y}
    {η₂ : 𝟙 p ≅ (x₁ ≫ x₂) ≫ z ≫ w} {η₃ : 𝟙 p ≅ (x₁ ≫ x₂') ≫ z' ≫ w}
    {Z : y ≫ t ≅ 𝟙 o ≫ z ≫ w}
    (h : IsInverseSquare η η₂ (whiskerRightIso i _ ≪≫ λ_ _ ≪≫ whiskerLeftIso x₁ r' ≪≫ (ρ_ _).symm)
      Z.symm) (h' : InverseCells η₂ η₃ (x₁ ◁ r'.hom) (r.hom ▷ w)) :
    InverseCells η η₃ (𝟙 _) ((ρ_ y).symm ≪≫ whiskerLeftIso y i.symm ≪≫ Z ≪≫ λ_ _ ≪≫
      whiskerRightIso r w).hom := by
  have h₁ := InverseCells.of_isInverseSquare h (φ := whiskerLeftIso x₁ r')
    (ψ := (λ_ _).symm ≪≫ Z.symm ≪≫ whiskerLeftIso y i ≪≫ ρ_ y) i (Iso.refl _)
    (by simp [LegsComm]) (by simp [LegsComm])
  exact (h₁.inv.comp h').of_eq (by simp) (by simp)

/-- The comparison of the sides of a square between trivialised 1-morphisms. -/
def sidesIso {o p : Q} {e e' : o ⟶ p} {u u' : o ⟶ o} {v : p ⟶ p} (n : u ≫ e' ≅ e ≫ v) (α : u ≅ u')
    (s : u' ≅ 𝟙 o) (t : v ≅ 𝟙 p) : e ≅ e' :=
  (ρ_ e).symm ≪≫ whiskerLeftIso e t.symm ≪≫ n.symm ≪≫ whiskerRightIso (α ≪≫ s) e' ≪≫ λ_ e'

/-- The square drops to the comparison of its sides. -/
theorem legsComm_sidesIso {o p : Q} {e e' : o ⟶ p} {u u' : o ⟶ o} {v : p ⟶ p} (n : u ≫ e' ≅ e ≫ v)
    (α : u ≅ u') (s : u' ≅ 𝟙 o) (t : v ≅ 𝟙 p) :
    LegsComm n (λ_ e' ≪≫ (sidesIso n α s t).symm ≪≫ (ρ_ e).symm) (α ≪≫ s).hom t.hom := by
  simp [LegsComm, sidesIso]

/-- The inverse of the comparison of a changed 1-morphism with itself. -/
theorem core_changedIdentity {o p : Q} {χ χ' : o ⟶ p} (φ : χ' ≅ χ) {i : o ⟶ o} (e : i ≅ 𝟙 o) :
    LegsComm (whiskerRightIso φ.symm (𝟙 p) ≪≫ ρ_ χ' ≪≫ (λ_ χ').symm ≪≫
      whiskerRightIso e.symm χ').symm (λ_ χ' ≪≫ φ ≪≫ (ρ_ χ).symm) e.hom (𝟙 _) := by
  simp [LegsComm]

/-- The identity square pasted with a square between identities. -/
theorem legsComm_unitSquare_sqVPaste_left {o p : Q} {χ χ' : o ⟶ p} (φ : χ' ≅ χ) :
    LegsComm (sqVPaste (unitSquare χ) (λ_ χ' ≪≫ φ ≪≫ (ρ_ χ).symm)) (λ_ χ' ≪≫ φ ≪≫ (ρ_ χ).symm)
      (λ_ (𝟙 o)).hom (λ_ (𝟙 p)).hom := by
  simp only [LegsComm, sqVPaste, unitSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- Both ways to compare a composite of three 1-morphisms with inverses agree. -/
theorem core_splitCocycle (P : R ⥤ᵖ Q) {o : Q} {b₀ b₁ b₂ : R} {xF : o ⟶ P.obj b₀}
    {yF : P.obj b₀ ⟶ o} {ηF : 𝟙 o ≅ xF ≫ yF} {xG : b₀ ⟶ b₁} {yG : b₁ ⟶ b₀} {ηG : 𝟙 b₀ ≅ xG ≫ yG}
    {xH : b₁ ⟶ b₂} {yH : b₂ ⟶ b₁} {ηH : 𝟙 b₁ ≅ xH ≫ yH} {y₀ y₁ : P.obj b₂ ⟶ o} {y₂ : b₂ ⟶ b₀}
    {y₃ : P.obj b₁ ⟶ o}
    {η₀ : 𝟙 o ≅ ((xF ≫ P.map xG) ≫ P.map xH) ≫ y₀} {η₁ : 𝟙 o ≅ (xF ≫ P.map (xG ≫ xH)) ≫ y₁}
    {η₂ : 𝟙 b₀ ≅ (xG ≫ xH) ≫ y₂} {η₃ : 𝟙 o ≅ (xF ≫ P.map xG) ≫ y₃} {r : y₀ ⟶ y₁}
    {s₀ : y₀ ⟶ P.map yH ≫ y₃} {s₁ : y₁ ⟶ P.map y₂ ≫ yF} {s₂ : y₂ ⟶ yH ≫ yG}
    {s₃ : y₃ ⟶ P.map yG ≫ yF}
    (hr : InverseCells η₀ η₁ (whiskerLeftIso xF (P.mapComp xG xH) ≪≫ (α_ _ _ _).symm).inv r)
    (h₀ : InverseCells η₀ (pasteUnit η₃ (P.mapUnitIso ηH)) (𝟙 _) s₀)
    (h₁ : InverseCells η₁ (pasteUnit ηF (P.mapUnitIso η₂)) (𝟙 _) s₁)
    (h₂ : InverseCells η₂ (pasteUnit ηG ηH) (𝟙 _) s₂)
    (h₃ : InverseCells η₃ (pasteUnit ηF (P.mapUnitIso ηG)) (𝟙 _) s₃)
    (hx : Bicategory.IsEquivalence ((xF ≫ P.map xG) ≫ P.map xH)) :
    r ≫ s₁ ≫ (P.map₂ s₂ ≫ (P.mapComp yH yG).hom) ▷ yF = s₀ ≫ P.map yH ◁ s₃ ≫ (α_ _ _ _).inv := by
  have h₄ : InverseCells _ _ _ _ := mapUnitIso_pasteUnit P ηG ηH
  have hL := hr.comp (h₁.comp (InverseCells.pasteSecond ηF ((h₂.map P).comp h₄)))
  have hR := h₀.comp ((h₃.pasteFirst _).comp (InverseCells.assoc _ _ _))
  refine InverseCells.unique (φ := α_ xF (P.map xG) (P.map xH)) (hx.of_iso (α_ _ _ _))
    (hL.of_eq ?_ rfl) (hR.of_eq ?_ rfl)
  · simp
  · simp

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (F G H : LinearModuleEnd k A) (c : C) (m : M)

/-- The unit acted on by an endofunctor. -/
theorem inverseCells_actBy {m m' : M} {l : m ⟶ m'} {r : m' ⟶ m} (η : 𝟙 m ≅ l ≫ r) :
    InverseCells (((evalModule k A).actBy F).mapUnitIso η) (F.1.toPseudofunctor.mapUnitIso η)
      (ρ_ (F.1.map l)).hom (ρ_ (F.1.map r)).hom :=
  core_actByUnit (R := M) (Q := M) F.1.toPseudofunctor η
    (i := (evalModule k A).actIdIso F m) (evalData_actIdIso_hom k A)
    (evalModule_mergeRight F l r) ((evalModule k A).actBy_mapUnitIso_hom F η)

/-- The comparison of the exchanges with a composite of endofunctors. -/
def backSplit :
    backApp ((OppEnd.monoidal k A).tensorObj F G) c m ≅
      F.1.map (backApp G c m) ≫ backApp F c (G.1.obj m) :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ ((A.actBy c).mapId _).symm ≪≫ actPassCell c F G m ≪≫ λ_ _ ≪≫
    whiskerRightIso (ρ_ _) _

/-- The associativity cells are padded from the splitting. -/
theorem actPassCell_eq : actPassCell c F G m =
    whiskerLeftIso _ ((A.actBy c).mapId _) ≪≫ ρ_ _ ≪≫ backSplit F G c m ≪≫
      (λ_ _ ≪≫ whiskerRightIso (ρ_ _) _).symm :=
  core_padded (Q := M) _ _ _

/-- The splitting corresponds to an identity. -/
theorem inverseCells_backSplit :
    InverseCells (backUnit ((OppEnd.monoidal k A).tensorObj F G) c m)
      (pasteUnit (backUnit F c (G.1.obj m)) (F.1.toPseudofunctor.mapUnitIso (backUnit G c m)))
      (𝟙 _) (backSplit F G c m).hom :=
  core_inversePadded (Q := M) ((A.actBy c).mapId _) (ρ_ _) (ρ_ _)
    (isInverseSquare_inverseSquare
      (((OppEnd.monoidal k A).tensorObj F G).1.isEquivalence_χApp c m) _ _ _)
    (InverseCells.pasteSecond _ (inverseCells_actBy F (backUnit G c m)))

/-- The exchange at an associator regroups the endofunctors. -/
theorem legsComm_passActNat_assoc :
    LegsComm (passActNat ((OppEnd.monoidal k A).assocApp F G H) (𝟙 c) (𝟙 m))
      (λ_ _ ≪≫ assocχIso H.1 G.1 F.1 c m ≪≫ (ρ_ _).symm)
      (A.act.map₂ (𝟙 (𝟙 c) ×ₘ ((ρ_ _).hom ≫ (((OppEnd.monoidal k A).tensorObj
        ((OppEnd.monoidal k A).tensorObj F G) H).1.mapId m).hom)) ≫ (A.actIdIso c _).hom)
      ((((OppEnd.monoidal k A).tensorObj ((OppEnd.monoidal k A).tensorObj F G) H).1.map₂
        (A.actIdIso c m).hom ▷ 𝟙 _ ≫ _ ◁ 𝟙 _) ≫ (ρ_ _).hom ≫ (((OppEnd.monoidal k A).tensorObj
        ((OppEnd.monoidal k A).tensorObj F G) H).1.mapId (A.actObj c m)).hom) := by
  let T := (OppEnd.monoidal k A).tensorObj ((OppEnd.monoidal k A).tensorObj F G) H
  let θ := (OppEnd.monoidal k A).assocApp F G H
  have h₁ : LegsComm (T.1.χNat (𝟙 c) (𝟙 m)) (unitSquare (T.1.χApp c m))
      (A.act.map₂ (𝟙 (𝟙 c) ×ₘ (T.1.mapId m).hom) ≫ (A.actIdIso c (T.1.obj m)).hom)
      (T.1.map₂ (A.actIdIso c m).hom ≫ (T.1.mapId (A.actObj c m)).hom) :=
    (ModuleTwoFunctor.χNat_id T.1 c m).symm
  have h₂ : LegsComm (θ.hom.comparison c m).symm
      (λ_ _ ≪≫ assocχIso H.1 G.1 F.1 c m ≪≫ (ρ_ _).symm) (A.actIdIso c _).hom (𝟙 _) :=
    core_changedIdentity (Q := M) _ _
  exact ((legsComm_passActNat θ (𝟙 c) (𝟙 m)).comp
    ((h₁.sqVPaste h₂).comp (legsComm_unitSquare_sqVPaste_left _))).of_eq
      (actSplit_id A c (T.1.mapId m).hom).symm (core_compareId (Q := M) _ _)

/-- Regrouping three endofunctors in the exchange. -/
def backRegroup :
    backApp ((OppEnd.monoidal k A).tensorObj ((OppEnd.monoidal k A).tensorObj F G) H) c m ≅
      backApp ((OppEnd.monoidal k A).tensorObj F ((OppEnd.monoidal k A).tensorObj G H)) c m :=
  sidesIso (Q := M) (backNat ((OppEnd.monoidal k A).assocApp F G H) (𝟙 c) (𝟙 m))
    ((evalData k A).actHomIso (Iso.refl ((OppEnd.monoidal k A).assocApp F G H))
      ((A.actBy c).mapId m))
    (evalTriv k A ((OppEnd.monoidal k A).tensorObj ((OppEnd.monoidal k A).tensorObj F G) H)
      (A.actObj c m))
    (trivMap (A.actBy c) (evalTriv k A ((OppEnd.monoidal k A).tensorObj
      ((OppEnd.monoidal k A).tensorObj F G) H) m))

/-- Regrouping corresponds to regrouping. -/
theorem inverseCells_backRegroup :
    InverseCells
      (backUnit ((OppEnd.monoidal k A).tensorObj ((OppEnd.monoidal k A).tensorObj F G) H) c m)
      (backUnit ((OppEnd.monoidal k A).tensorObj F ((OppEnd.monoidal k A).tensorObj G H)) c m)
      (assocχIso H.1 G.1 F.1 c m).inv (backRegroup F G H c m).hom := by
  let T := (OppEnd.monoidal k A).tensorObj ((OppEnd.monoidal k A).tensorObj F G) H
  refine InverseCells.inv (Q := M) (φ := assocχIso H.1 G.1 F.1 c m)
    (ψ := (backRegroup F G H c m).symm) (InverseCells.of_isInverseSquare (Q := M)
      (isInverseSquare_backNat ((OppEnd.monoidal k A).assocApp F G H) (𝟙 c) (𝟙 m))
      (trivMap (A.actBy c) (evalTriv k A T m))
      ((evalData k A).actHomIso (Iso.refl ((OppEnd.monoidal k A).assocApp F G H))
        ((A.actBy c).mapId m) ≪≫ evalTriv k A T (A.actObj c m))
      ((legsComm_passActNat_assoc F G H c m).of_eq ?_ ?_) (legsComm_sidesIso (Q := M) _ _ _ _))
  · exact congrArg₂ (fun i j => A.act.map₂ (𝟙 (𝟙 c) ×ₘ i) ≫ j)
      (congrArg Iso.hom (core_evalTriv (R := M) (Q := M) T.1.toPseudofunctor m)).symm
      (actBy_mapId A c _).symm
  · exact congrArg₂ (fun i j => (T.1.map₂ i ▷ 𝟙 _ ≫ _ ◁ 𝟙 _) ≫ j) (actBy_mapId A c m).symm
      (congrArg Iso.hom (core_evalTriv (R := M) (Q := M) T.1.toPseudofunctor _)).symm

/-- **Both ways to pass a composite of three endofunctors agree.** -/
theorem backSplit_cocycle :
    (backRegroup F G H c m).hom ≫
        (backSplit F ((OppEnd.monoidal k A).tensorObj G H) c m).hom ≫
        (F.1.map₂ (backSplit G H c m).hom ≫ (F.1.mapComp _ _).hom) ▷
          backApp F c (G.1.obj (H.1.obj m)) =
      (backSplit ((OppEnd.monoidal k A).tensorObj F G) H c m).hom ≫
        _ ◁ (backSplit F G c (H.1.obj m)).hom ≫ (α_ _ _ _).inv := by
  have h₀ := inverseCells_backSplit ((OppEnd.monoidal k A).tensorObj F G) H c m
  have e : ((OppEnd.monoidal k A).tensorObj F G).1.toPseudofunctor.mapUnitIso (backUnit H c m) =
      F.1.toPseudofunctor.mapUnitIso (G.1.toPseudofunctor.mapUnitIso (backUnit H c m)) :=
    Pseudofunctor.mapUnitIso_comp _ _ _
  rw [e] at h₀
  exact core_splitCocycle (R := M) (Q := M) F.1.toPseudofunctor (inverseCells_backRegroup F G H c m)
    h₀ (inverseCells_backSplit F ((OppEnd.monoidal k A).tensorObj G H) c m)
    (inverseCells_backSplit G H c m) (inverseCells_backSplit F G c (H.1.obj m))
    (((OppEnd.monoidal k A).tensorObj
      ((OppEnd.monoidal k A).tensorObj F G) H).1.isEquivalence_χApp c m)

end FurtherProofs.EmergentFermions

end
