/-
A half-braided endofunctor and a module 2-functor over the endofunctors are exchanged naturally.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeFunctor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.FunctorExchangeCocycle

/-!
# The exchange of half-braided endofunctors with module 2-functors

A half-braided endofunctor `X` of a module 2-category and a module 2-functor `Y` over the
endofunctors are exchanged by the transformation `exchange Y X.obj`. The half-braiding of `X` with
an endofunctor `G` makes it comparable with the actions of `G`. The comparison is natural.

* `FurtherProofs.EmergentFermions.passComparison`: the comparison.
* `FurtherProofs.EmergentFermions.passComparison_natural`: it is natural.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Pseudofunctor (OverCell overCell_compOver_compOver_iff)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₁} [Bicategory.{w₁, v₁} E] {F : D ⥤ᵖ E}

/-- Composites of squares lie over one another if and only if the squares form a cube. -/
theorem core_overSquare_iff {z z₁ z₂ z' : E} {X X₁ X₂ X' : D} {e : z ⟶ F.obj X}
    {e₁ : z₁ ⟶ F.obj X₁} {e₂ : z₂ ⟶ F.obj X₂} {e' : z' ⟶ F.obj X'} {u₁ : z ⟶ z₁} {v₁ : z₁ ⟶ z'}
    {v₂ : z ⟶ z₂} {u₂ : z₂ ⟶ z'} {p₁ : X ⟶ X₁} {r₁ : X₁ ⟶ X'} {r₂ : X ⟶ X₂} {p₂ : X₂ ⟶ X'}
    {n₁ : u₁ ≫ e₁ ≅ e ≫ F.map p₁} {q₁ : v₁ ≫ e' ≅ e₁ ≫ F.map r₁} {q₂ : v₂ ≫ e₂ ≅ e ≫ F.map r₂}
    {n₂ : u₂ ≫ e' ≅ e₂ ≫ F.map p₂} {τ : u₁ ≫ v₁ ≅ v₂ ≫ u₂} {σ : p₁ ≫ r₁ ≅ r₂ ≫ p₂} :
    F.OverCell (F.compOver n₁ q₁) (F.compOver q₂ n₂) τ.hom σ.hom ↔
      SquareComm (CategoryTheory.Bicategory.pasteNat n₁ (F.mapSquare σ))
        (CategoryTheory.Bicategory.pasteNat τ n₂) q₂.inv q₁.inv := by
  have h₁ : τ.hom ▷ e' ≫ (sqVPaste q₂ n₂).hom = (α_ _ _ _).hom ≫
      ((CategoryTheory.Bicategory.pasteNat τ n₂).hom ≫ q₂.hom ▷ F.map p₂) ≫ (α_ _ _ _).hom := by
    simp [sqVPaste, CategoryTheory.Bicategory.pasteNat]
  have h₂ : (sqVPaste n₁ q₁).hom ≫
        e ◁ ((F.mapComp _ _).inv ≫ F.map₂ σ.hom ≫ (F.mapComp _ _).hom) = (α_ _ _ _).hom ≫
      (u₁ ◁ q₁.hom ≫ (CategoryTheory.Bicategory.pasteNat n₁ (F.mapSquare σ)).hom) ≫
        (α_ _ _ _).hom := by
    simp [sqVPaste, CategoryTheory.Bicategory.pasteNat, Pseudofunctor.mapSquare]
  rw [overCell_compOver_compOver_iff, LegsComm, SquareComm, h₁, h₂, cancel_epi, cancel_mono,
    ← whiskerRightIso_hom, ← Iso.eq_comp_inv, ← whiskerLeftIso_hom, Category.assoc,
    ← Iso.inv_comp_eq]
  rfl

/-- Rebracketing an identity on an identity and dropping the units. -/
theorem core_assocTriv {a b : D} (h : a ⟶ b) {j : F.map (𝟙 b) ≫ 𝟙 (F.obj b) ⟶ 𝟙 (F.obj b)}
    (hj : j = (ρ_ _).hom ≫ (F.mapId b).hom) :
    (((α_ (F.map h) (F.map (𝟙 b)) (𝟙 _)).inv ≫ (F.mapComp h (𝟙 b)).inv ▷ 𝟙 _) ≫ (ρ_ _).hom) ≫
        F.map₂ (ρ_ h).hom = (F.map h ◁ j ≫ (ρ_ _).hom) ≫ 𝟙 _ := by
  subst hj
  rw [Pseudofunctor.map₂_right_unitor]
  calc
    _ = 𝟙 _ ⊗≫ ((F.mapComp h (𝟙 b)).inv ≫ (F.mapComp h (𝟙 b)).hom) ⊗≫ F.map h ◁ (F.mapId b).hom ⊗≫
          𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- An identity beside a cell is left out. -/
theorem core_idBeside {a b c : E} {f : a ⟶ b} {g g' : b ⟶ c} {h : a ⟶ c} {i : f ⟶ f} (hi : i = 𝟙 f)
    (η : g ⟶ g') (r : f ≫ g' ⟶ h) : (i ▷ g ≫ f ◁ η) ≫ r = f ◁ η ≫ r := by
  subst hi
  simp

variable {a b c d b' c' : E} {e : a ⟶ b} {l : a ⟶ c} {r : c ⟶ b} {v : a ⟶ d} {p : b ⟶ b'}
  {e' : d ⟶ b'} {l' : d ⟶ c'} {r' : c' ⟶ b'}

/-- A square between composites, inverted. -/
abbrev invertSquare (q : v ≫ l' ≫ r' ≅ (l ≫ r) ≫ p) : l ≫ r ≫ p ≅ (v ≫ l') ≫ r' :=
  (α_ _ _ _).symm ≪≫ q.symm ≪≫ (α_ _ _ _).symm

/-- The inverse of a square whose ends are split. -/
theorem core_invertConj (q : v ≫ e' ≅ e ≫ p) (s : e ≅ l ≫ r) (t : e' ≅ l' ≫ r') :
    invertSquare (Bicategory.conjSquare q s t) = (α_ _ _ _).symm ≪≫ whiskerRightIso s.symm p ≪≫
      q.symm ≪≫ whiskerLeftIso v t ≪≫ (α_ _ _ _).symm := by
  ext
  simp [Bicategory.conjSquare]

/-- The inverse of a comparison cell is the inverse of a square. -/
theorem core_passInverse (q : v ≫ e' ≅ e ≫ p) (s : e ≅ l ≫ r) (t : e' ≅ l' ≫ r') :
    whiskerRightIso (ρ_ l).symm (r ≫ p) ≪≫ (α_ _ _ _ ≪≫ whiskerLeftIso v t.symm ≪≫ q ≪≫
        whiskerRightIso s p ≪≫ α_ _ _ _ ≪≫ whiskerRightIso (ρ_ l).symm (r ≫ p)).symm =
      invertSquare (Bicategory.conjSquare q s t) := by
  ext
  simp [Bicategory.conjSquare]

/-- The inverse of a square whose ends are split is natural if the square and the splittings
are. -/
theorem squareComm_invertConj {q : v ≫ e' ≅ e ≫ p} {s : e ≅ l ≫ r} {t : e' ≅ l' ≫ r'}
    {a₁ b₁ c₁ d₁ b₁' c₁' : E} {e₁ : a₁ ⟶ b₁} {l₁ : a₁ ⟶ c₁} {r₁ : c₁ ⟶ b₁} {v₁ : a₁ ⟶ d₁}
    {p₁ : b₁ ⟶ b₁'} {e₁' : d₁ ⟶ b₁'} {l₁' : d₁ ⟶ c₁'} {r₁' : c₁' ⟶ b₁'} {q₁ : v₁ ≫ e₁' ≅ e₁ ≫ p₁}
    {s₁ : e₁ ≅ l₁ ≫ r₁} {t₁ : e₁' ≅ l₁' ≫ r₁'} {ka : a ⟶ a₁} {kb : b ⟶ b₁} {kc : c ⟶ c₁}
    {kd : d ⟶ d₁} {kb' : b' ⟶ b₁'} {kc' : c' ⟶ c₁'} {n₁ : ka ≫ e₁ ≅ e ≫ kb} {S : kb ≫ p₁ ≅ p ≫ kb'}
    {T : ka ≫ v₁ ≅ v ≫ kd} {n₂ : kd ≫ e₁' ≅ e' ≫ kb'} {A₁ : ka ≫ l₁ ≅ l ≫ kc}
    {A₂ : kc ≫ r₁ ≅ r ≫ kb} {B₁ : kd ≫ l₁' ≅ l' ≫ kc'} {B₂ : kc' ≫ r₁' ≅ r' ≫ kb'}
    (h : SquareComm (CategoryTheory.Bicategory.pasteNat n₁ S)
      (CategoryTheory.Bicategory.pasteNat T n₂) q.inv q₁.inv)
    (hs : SquareComm n₁ (CategoryTheory.Bicategory.pasteNat A₁ A₂) s.hom s₁.hom)
    (ht : SquareComm n₂ (CategoryTheory.Bicategory.pasteNat B₁ B₂) t.hom t₁.hom) :
    SquareComm (CategoryTheory.Bicategory.pasteNat A₁ (CategoryTheory.Bicategory.pasteNat A₂ S))
      (CategoryTheory.Bicategory.pasteNat (CategoryTheory.Bicategory.pasteNat T B₁) B₂)
      (invertSquare (Bicategory.conjSquare q s t)).hom
      (invertSquare (Bicategory.conjSquare q₁ s₁ t₁)).hom := by
  rw [core_invertConj, core_invertConj]
  exact (SquareComm.associator_inv A₁ A₂ S).comp (((SquareComm.inv s s₁ hs).whiskerRight S).comp
    (h.comp ((ht.whiskerLeft T).comp (SquareComm.associator_inv T B₁ B₂))))

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)
open FarTopology.Fusion.OppEnd (core_legsConj)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

section Exchange

variable (Y : ModuleTwoFunctor (evalModule k A) (evalModule k A)) {G G' H : LinearModuleEnd k A}

/-- The images of two squares, one over the other, lie over one another. -/
theorem overCell_exchangeImage (G : LinearModuleEnd k A) {z z' a a' : M} {e : z ⟶ Y.obj a}
    {e' : z' ⟶ Y.obj a'} {u u₂ : z ⟶ z'} {p p₂ : a ⟶ a'} {n : u ≫ e' ≅ e ≫ Y.map p}
    {n₂ : u₂ ≫ e' ≅ e ≫ Y.map p₂} {s : u ⟶ u₂} {t : p ⟶ p₂}
    (h : Y.toPseudofunctor.OverCell n n₂ s t) :
    Y.toPseudofunctor.OverCell (exchangeImage Y G n) (exchangeImage Y G n₂) (G.1.map₂ s)
      (G.1.map₂ t) :=
  LegsComm.pasteNat (G.1.toPseudofunctor.mapSquare_legsComm h) (exchangeNat_map₂ Y G t)

/-- The exchange with a composite of two endofunctors is natural in the object. -/
theorem exchangeSplit_naturality (G H : LinearModuleEnd k A) {m m' : M} (x : m ⟶ m') :
    SquareComm (exchangeNat Y ((OppEnd.monoidal k A).tensorObj G H) x)
      (exchangeImage Y G (exchangeNat Y H x)) (exchangeSplit Y G H m).hom
      (exchangeSplit Y G H m').hom := by
  let T := OppEnd.monoidal k A
  have h₁ := (readsOver_χNat_tensor Y (𝟙 G) (𝟙 H) x).trans (F := Y.toPseudofunctor)
    (readsOver_actSquare_id Y G (Y.χNat (𝟙 H) x))
  have h₂ := (overCell_χNat_map₂ Y (T.tensorIdIso G H).hom (𝟙 x)).comp (F := Y.toPseudofunctor)
    (overCell_exchangeNat Y (T.tensorObj G H) x)
  have e : ∀ {m m' : M} (x : m ⟶ m'), (T.tensorObj G H).1.map₂ (𝟙 x) = 𝟙 _ := fun x ↦
    (T.tensorObj G H).1.map₂_id x
  exact (readsOver_iff_squareComm (F := Y.toPseudofunctor)).1 (h₁.congr_sides
    (F := Y.toPseudofunctor)
    (r := whiskerLeftIso ((T.tensorObj G H).1.map (Y.map x))
      (cellIso k A (T.tensorIdIso G H) (Y.obj m')) ≪≫ ρ_ _)
    (r' := whiskerLeftIso ((T.tensorObj G H).1.map x)
      (cellIso k A (T.tensorIdIso G H) m') ≪≫ ρ_ _)
    (s := G.1.map₂Iso (ρ_ _)) (s' := G.1.map₂Iso (ρ_ _))
    (h₂.of_eq (core_idBeside (E := M) ((congrArg (T.tensorObj G H).1.map₂ (Y.map₂_id x)).trans
      (e _)) _ _) (congrArg Y.map₂ (core_idBeside (E := M) (e x) _ _)))
    (overCell_exchangeImage Y G (overCell_exchangeNat Y H x))
    (core_assocTriv (F := G.1.toPseudofunctor) (H.1.map (Y.map x))
      (OppEnd.cellApp_tensorIdIso k A G H (Y.obj m')))
    (core_assocTriv (F := G.1.toPseudofunctor) (H.1.map x)
      (OppEnd.cellApp_tensorIdIso k A G H m')))

/-- The exchange square of a transformation of the outer one of two endofunctors. -/
def exchangeRight (θ : G ⟶ G') (F : LinearModuleEnd k A) (m : M) :
    θ.hom.trans.app (F.1.obj (Y.obj m)) ≫ Y.χApp ((OppEnd.monoidal k A).tensorObj G' F) m ≅
      Y.χApp ((OppEnd.monoidal k A).tensorObj G F) m ≫ Y.map (θ.hom.trans.app (F.1.obj m)) :=
  whiskerRightIso (OppEnd.readRight k A θ F (Y.obj m)).symm _ ≪≫
    exchangeSquare Y ((OppEnd.monoidal k A).tensorHom θ (𝟙 F)) m ≪≫
      whiskerLeftIso _ (Y.map₂Iso (OppEnd.readRight k A θ F m))

/-- The exchange square of a transformation of the inner one of two endofunctors. -/
def exchangeLeft (F : LinearModuleEnd k A) (θ : G ⟶ G') (m : M) :
    F.1.map (θ.hom.trans.app (Y.obj m)) ≫ Y.χApp ((OppEnd.monoidal k A).tensorObj F G') m ≅
      Y.χApp ((OppEnd.monoidal k A).tensorObj F G) m ≫ Y.map (F.1.map (θ.hom.trans.app m)) :=
  whiskerRightIso (OppEnd.readLeft k A F θ (Y.obj m)).symm _ ≪≫
    exchangeSquare Y ((OppEnd.monoidal k A).tensorHom (𝟙 F) θ) m ≪≫
      whiskerLeftIso _ (Y.map₂Iso (OppEnd.readLeft k A F θ m))

/-- The square of the tensor product with an identity lies over that of the outer endofunctor. -/
theorem overCell_exchangeRight (θ : G ⟶ G') (F : LinearModuleEnd k A) (m : M) :
    Y.toPseudofunctor.OverCell (exchangeSquare Y ((OppEnd.monoidal k A).tensorHom θ (𝟙 F)) m)
      (exchangeRight Y θ F m) (OppEnd.readRight k A θ F (Y.obj m)).hom
      (OppEnd.readRight k A θ F m).hom :=
  core_legsConj _ (Y.map₂Iso _) _

/-- The square of the tensor product with an identity lies over that of the inner endofunctor. -/
theorem overCell_exchangeLeft (F : LinearModuleEnd k A) (θ : G ⟶ G') (m : M) :
    Y.toPseudofunctor.OverCell (exchangeSquare Y ((OppEnd.monoidal k A).tensorHom (𝟙 F) θ) m)
      (exchangeLeft Y F θ m) (OppEnd.readLeft k A F θ (Y.obj m)).hom
      (OppEnd.readLeft k A F θ m).hom :=
  core_legsConj _ (Y.map₂Iso _) _

/-- The exchange with a composite is natural in the outer endofunctor. -/
theorem exchangeSplit_right (θ : G ⟶ G') (F : LinearModuleEnd k A) (m : M) :
    SquareComm (exchangeRight Y θ F m) (exchangeAt Y θ (Y.χApp F m)) (exchangeSplit Y G F m).hom
      (exchangeSplit Y G' F m).hom :=
  (readsOver_iff_squareComm (F := Y.toPseudofunctor)).1
    ((readsOver_exchangeSquare_right Y θ F m).congr_sides (F := Y.toPseudofunctor)
      (overCell_exchangeRight Y θ F m) (s := Iso.refl _) (s' := Iso.refl _) (OverCell.refl _)
      rfl rfl)

/-- The exchange with a composite is natural in the inner endofunctor. -/
theorem exchangeSplit_left (F : LinearModuleEnd k A) (θ : G ⟶ G') (m : M) :
    SquareComm (exchangeLeft Y F θ m) (exchangeImage Y F (exchangeSquare Y θ m))
      (exchangeSplit Y F G m).hom (exchangeSplit Y F G' m).hom :=
  (readsOver_iff_squareComm (F := Y.toPseudofunctor)).1
    ((readsOver_exchangeSquare_left Y F θ m).congr_sides (F := Y.toPseudofunctor)
      (overCell_exchangeLeft Y F θ m) (s := Iso.refl _) (s' := Iso.refl _) (OverCell.refl _)
      rfl rfl)

/-- Exchange squares lie over a 2-morphism between composites of two transformations. -/
theorem overCell_exchangeSquare_comp {G₁ : LinearModuleEnd k A} {θ : G ⟶ G'} {θ' : G' ⟶ H}
    {φ : G ⟶ G₁} {φ' : G₁ ⟶ H} (δ : θ ≫ θ' ⟶ φ ≫ φ') (m : M) :
    Y.toPseudofunctor.OverCell
      (Y.toPseudofunctor.compOver (exchangeSquare Y θ m) (exchangeSquare Y θ' m))
      (Y.toPseudofunctor.compOver (exchangeSquare Y φ m) (exchangeSquare Y φ' m))
      (cellApp k A δ (Y.obj m)) (cellApp k A δ m) := by
  have h := exchangeSquare_map₂ Y δ m
  rwa [exchangeSquare_comp, exchangeSquare_comp] at h

/-- The square of a 1-morphism by which an endofunctor passes another one, exchanged with a module
2-functor. -/
def exchangedSquare {P : LinearModuleEnd k A} (t : (LinearModuleEnd.monoidal k A).tensorObj P G ⟶
      (LinearModuleEnd.monoidal k A).tensorObj G P) (m : M) :
    t.hom.trans.app (Y.obj m) ≫ P.1.map (Y.χApp G m) ≫ Y.χApp P (G.1.obj m) ≅
      (G.1.map (Y.χApp P m) ≫ Y.χApp G (P.1.obj m)) ≫ Y.map (t.hom.trans.app m) :=
  Bicategory.conjSquare (exchangeSquare Y t m) (exchangeSplit Y G P m) (exchangeSplit Y P G m)

end Exchange

variable (X : HalfBraided (LinearModuleEnd.monoidal k A))
  (Y : ModuleTwoFunctor (evalModule k A) (evalModule k A)) {G G' : LinearModuleEnd k A}

/-- The square of the half-braiding with an endofunctor, exchanged with a module 2-functor. -/
abbrev passedSquare (G : LinearModuleEnd k A) (m : M) :
    sharpApp X G (Y.obj m) ≫ X.obj.1.map (Y.χApp G m) ≫ Y.χApp X.obj (G.1.obj m) ≅
      (G.1.map (Y.χApp X.obj m) ≫ Y.χApp G (X.obj.1.obj m)) ≫ Y.map (sharpApp X G m) :=
  exchangedSquare Y (X.braiding.app G) m

/-- The comparison by which the exchange of a half-braided endofunctor with a module 2-functor is
a module transformation. -/
def passComparison (G : LinearModuleEnd k A) (m : M) :
    (Y.comp (sharpFunctor X)).χApp G m ≫ (exchange Y X.obj).app ((evalModule k A).actObj G m) ≅
      (evalModule k A).actHom (𝟙 G) ((exchange Y X.obj).app m) ≫
        ((sharpFunctor X).comp Y).χApp G m :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (exchangeSplit Y X.obj G m).symm ≪≫
    exchangeSquare Y (X.braiding.app G) m ≪≫
    whiskerRightIso (exchangeSplit Y G X.obj m) _ ≪≫ α_ _ _ _ ≪≫
    whiskerRightIso (ρ_ _).symm _

/-- The square read from the comparison is the inverse of the exchanged square. -/
theorem comparisonSquare_passComparison (G : LinearModuleEnd k A) (m : M) :
    comparisonSquare (P := Y.comp (sharpFunctor X)) (Q := (sharpFunctor X).comp Y)
      (t := exchange Y X.obj) (passComparison X Y) G m = invertSquare (E := M)
        (passedSquare X Y G m) :=
  core_passInverse (E := M) _ _ _

/-- The square of the comparison is natural in the object. -/
theorem passedSquare_naturality (G : LinearModuleEnd k A) {m m' : M} (x : m ⟶ m') :
    SquareComm (CategoryTheory.Bicategory.pasteNat
        (G.1.toPseudofunctor.mapSquare (exchangeNat Y X.obj x))
        (exchangeNat ((sharpFunctor X).comp Y) G x))
      (CategoryTheory.Bicategory.pasteNat (exchangeNat (Y.comp (sharpFunctor X)) G x)
        (exchangeNat Y X.obj (G.1.map x)))
      (invertSquare (E := M) (passedSquare X Y G m)).hom
      (invertSquare (E := M) (passedSquare X Y G m')).hom := by
  have h₁ := exchangeNat_composite (sharpFunctor X) Y G x
  have h₂ := exchangeNat_composite Y (sharpFunctor X) G x
  rw [exchangeNat_sharpFunctor] at h₁ h₂
  rw [h₁, h₂]
  exact squareComm_invertConj (E := M) ((core_overSquare_iff (F := Y.toPseudofunctor)).1
    (exchangeSquare_naturality Y (X.braiding.app G) x)) (exchangeSplit_naturality Y G X.obj x)
      (exchangeSplit_naturality Y X.obj G x)

/-- The exchange squares of a transformation lie over the naturality of the half-braiding. -/
theorem overCell_sharpSquare (θ : G ⟶ G') (m : M) :
    Y.toPseudofunctor.OverCell (Y.toPseudofunctor.compOver (exchangeRight Y θ X.obj m)
        (exchangeSquare Y (X.braiding.app G') m))
      (Y.toPseudofunctor.compOver (exchangeSquare Y (X.braiding.app G) m)
        (exchangeLeft Y X.obj θ m))
      (sharpSquare X θ (Y.obj m)).hom (sharpSquare X θ m).hom :=
  overCell_of_reads (F := Y.toPseudofunctor)
    (overCell_exchangeSquare_comp Y (X.braiding.squares θ).hom m)
    (r := whiskerRightIso (OppEnd.readRight k A θ X.obj (Y.obj m)) _)
    (r' := whiskerRightIso (OppEnd.readRight k A θ X.obj m) _)
    ((overCell_exchangeRight Y θ X.obj m).whiskerRight (F := Y.toPseudofunctor) _)
    (d := whiskerLeftIso _ (OppEnd.readLeft k A X.obj θ (Y.obj m)))
    (d' := whiskerLeftIso _ (OppEnd.readLeft k A X.obj θ m))
    ((overCell_exchangeLeft Y X.obj θ m).whiskerLeft (F := Y.toPseudofunctor) _)
    (legsComm_sharpSquare X θ (Y.obj m)).symm (legsComm_sharpSquare X θ m).symm

/-- The square of the comparison is natural in the endofunctor. -/
theorem passedSquare_square (θ : G ⟶ G') (m : M) :
    SquareComm (CategoryTheory.Bicategory.pasteNat
        (θ.hom.trans.naturality (Y.χApp X.obj m)).symm
        (exchangeSquare ((sharpFunctor X).comp Y) θ m))
      (CategoryTheory.Bicategory.pasteNat (exchangeSquare (Y.comp (sharpFunctor X)) θ m)
        (exchangeNat Y X.obj (θ.hom.trans.app m)))
      (invertSquare (E := M) (passedSquare X Y G m)).hom
      (invertSquare (E := M) (passedSquare X Y G' m)).hom := by
  have h₁ := exchangeSquare_composite (sharpFunctor X) Y θ m
  have h₂ := exchangeSquare_composite Y (sharpFunctor X) θ m
  rw [exchangeSquare_sharpFunctor] at h₁ h₂
  rw [h₁, h₂]
  exact squareComm_invertConj (E := M) ((core_overSquare_iff (F := Y.toPseudofunctor)).1
    (overCell_sharpSquare X Y θ m)) (exchangeSplit_right Y θ X.obj m)
      (exchangeSplit_left Y X.obj θ m)

/-- **The exchange with a half-braided endofunctor is naturally comparable with the actions.** -/
theorem passComparison_natural : ComparisonNatural (F := Y.comp (sharpFunctor X))
    (G := (sharpFunctor X).comp Y) (t := exchange Y X.obj) (passComparison X Y) := by
  refine (comparisonNatural_iff (P := Y.comp (sharpFunctor X)) (Q := (sharpFunctor X).comp Y)
    (t := exchange Y X.obj) (passComparison X Y)).2 ⟨fun G m m' x ↦ ?_, fun θ m ↦ ?_⟩
  · rw [comparisonSquare_passComparison, comparisonSquare_passComparison]
    exact passedSquare_naturality X Y G x
  · rw [comparisonSquare_passComparison, comparisonSquare_passComparison]
    exact passedSquare_square X Y θ m

end FurtherProofs.EmergentFermions

end
