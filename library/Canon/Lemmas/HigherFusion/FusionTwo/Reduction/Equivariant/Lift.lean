/-
Squares whose top is an image under a pseudofunctor.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ModificationAt
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Ways

/-!
# Squares over a pseudofunctor

A square `u ≫ x' ≅ L x ≫ v` lifts `x` along a pseudofunctor `L`.  Such squares paste over
composites, have images under a pseudofunctor `T` that commutes with `L` up to a strong
transformation, and carry the two ways of merging three cells to each other.

* `HigherFusion.Reduction.liftPaste`, `HigherFusion.Reduction.liftMap`: the operations.
* `HigherFusion.Reduction.wayFirst_lift`, `HigherFusion.Reduction.waySecond_lift`: lifts of the
  cells lift the composites.
-/

universe w w' v v' u u'

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C] (L : B ⥤ᵖ C)

/-- Lifts of two composable 1-morphisms paste to a lift of the composite. -/
def liftPaste {X Y Z : B} {x : X ⟶ Y} {y : Y ⟶ Z} {p p₁ p₂ : C} {u : L.obj X ⟶ p}
    {v : L.obj Y ⟶ p₁} {t : L.obj Z ⟶ p₂} {x' : p ⟶ p₁} {y' : p₁ ⟶ p₂}
    (n : u ≫ x' ≅ L.map x ≫ v) (n' : v ≫ y' ≅ L.map y ≫ t) :
    u ≫ x' ≫ y' ≅ L.map (x ≫ y) ≫ t :=
  pasteNat n n' ≪≫ whiskerRightIso (L.mapComp x y).symm t

section Calculus

variable {X Y Z W : B} {p q r o : C} {u : L.obj X ⟶ p} {v : L.obj Y ⟶ q} {t : L.obj Z ⟶ r}
  {z : L.obj W ⟶ o}

/-- The comparison of `L` commutes with the pasting and the lift. -/
theorem pasteNat_liftPaste {x : X ⟶ Y} {y : Y ⟶ Z} {x' : p ⟶ q} {y' : q ⟶ r}
    (n : u ≫ x' ≅ L.map x ≫ v) (n' : v ≫ y' ≅ L.map y ≫ t) :
    SquareComm (pasteNat n n') (liftPaste L n n') (L.mapComp x y).inv (𝟙 (x' ≫ y')) := by
  simp [SquareComm, liftPaste]

/-- The inverse comparison of `L` commutes with the lift and the pasting. -/
theorem liftPaste_pasteNat {x : X ⟶ Y} {y : Y ⟶ Z} {x' : p ⟶ q} {y' : q ⟶ r}
    (n : u ≫ x' ≅ L.map x ≫ v) (n' : v ≫ y' ≅ L.map y ≫ t) :
    SquareComm (liftPaste L n n') (pasteNat n n') (L.mapComp x y).hom (𝟙 (x' ≫ y')) :=
  SquareComm.inv (L.mapComp x y).symm (Iso.refl (x' ≫ y')) (pasteNat_liftPaste L n n')

/-- 2-cells between legs that commute with two lifts commute with the pasted lift. -/
theorem liftPaste_legs {x : X ⟶ Y} {y : Y ⟶ Z} {x' : p ⟶ q} {y' : q ⟶ r}
    {u₀ : L.obj X ⟶ p} {v₀ : L.obj Y ⟶ q} {t₀ : L.obj Z ⟶ r} {n : u ≫ x' ≅ L.map x ≫ v}
    {n' : v ≫ y' ≅ L.map y ≫ t} {n₀ : u₀ ≫ x' ≅ L.map x ≫ v₀}
    {n₀' : v₀ ≫ y' ≅ L.map y ≫ t₀} {i : u ⟶ u₀} {j : v ⟶ v₀} {l : t ⟶ t₀}
    (h : LegsComm n n₀ i j) (h' : LegsComm n' n₀' j l) :
    LegsComm (liftPaste L n n') (liftPaste L n₀ n₀') i l := by
  have e : i ▷ (x' ≫ y') ≫ (pasteNat n₀ n₀').hom = (pasteNat n n').hom ≫ _ := sqPaste2_legs h h'
  unfold LegsComm
  simp only [liftPaste, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [reassoc_of% e, whisker_exchange]

variable {x x₂ : X ⟶ Y} {x' x₂' : p ⟶ q} {n : u ≫ x' ≅ L.map x ≫ v}
  {n₂ : u ≫ x₂' ≅ L.map x₂ ≫ v} {σ : x ⟶ x₂} {σ' : x' ⟶ x₂'}

/-- Lifted 2-cells compose. -/
theorem lift_comp {x₃ : X ⟶ Y} {x₃' : p ⟶ q} {n₃ : u ≫ x₃' ≅ L.map x₃ ≫ v} {τ : x₂ ⟶ x₃}
    {τ' : x₂' ⟶ x₃'} (h : SquareComm n n₂ (L.map₂ σ) σ')
    (h' : SquareComm n₂ n₃ (L.map₂ τ) τ') :
    SquareComm n n₃ (L.map₂ (σ ≫ τ)) (σ' ≫ τ') := by
  rw [L.map₂_comp]
  exact h.comp h'

/-- Lifted 2-cells whisker on the right. -/
theorem lift_whiskerRight (h : SquareComm n n₂ (L.map₂ σ) σ') {y : Y ⟶ Z} {y' : q ⟶ r}
    (m : v ≫ y' ≅ L.map y ≫ t) :
    SquareComm (liftPaste L n m) (liftPaste L n₂ m) (L.map₂ (σ ▷ y)) (σ' ▷ y') := by
  have e := (liftPaste_pasteNat L n m).comp ((h.whiskerRight m).comp (pasteNat_liftPaste L n₂ m))
  simpa [L.map₂_whisker_right] using e

/-- Lifted 2-cells whisker on the left. -/
theorem lift_whiskerLeft {y : Z ⟶ X} {y' : r ⟶ p} (m : t ≫ y' ≅ L.map y ≫ u)
    (h : SquareComm n n₂ (L.map₂ σ) σ') :
    SquareComm (liftPaste L m n) (liftPaste L m n₂) (L.map₂ (y ◁ σ)) (y' ◁ σ') := by
  have e := (liftPaste_pasteNat L m n).comp ((h.whiskerLeft m).comp (pasteNat_liftPaste L m n₂))
  simpa [L.map₂_whisker_left] using e

/-- The associators are lifted. -/
theorem lift_associator_hom {y : Y ⟶ Z} {y' : q ⟶ r} {c : Z ⟶ W} {c' : r ⟶ o}
    (n : u ≫ x' ≅ L.map x ≫ v) (m : v ≫ y' ≅ L.map y ≫ t) (k : t ≫ c' ≅ L.map c ≫ z) :
    SquareComm (liftPaste L (liftPaste L n m) k) (liftPaste L n (liftPaste L m k))
      (L.map₂ (α_ x y c).hom) (α_ x' y' c').hom := by
  have e := (liftPaste_pasteNat L (liftPaste L n m) k).comp
    (((liftPaste_pasteNat L n m).whiskerRight k).comp
      ((SquareComm.associator_hom n m k).comp
        (((pasteNat_liftPaste L m k).whiskerLeft n).comp
          (pasteNat_liftPaste L n (liftPaste L m k)))))
  simpa [L.map₂_associator] using e

/-- The inverse associators are lifted. -/
theorem lift_associator_inv {y : Y ⟶ Z} {y' : q ⟶ r} {c : Z ⟶ W} {c' : r ⟶ o}
    (n : u ≫ x' ≅ L.map x ≫ v) (m : v ≫ y' ≅ L.map y ≫ t) (k : t ≫ c' ≅ L.map c ≫ z) :
    SquareComm (liftPaste L n (liftPaste L m k)) (liftPaste L (liftPaste L n m) k)
      (L.map₂ (α_ x y c).inv) (α_ x' y' c').inv :=
  SquareComm.inv (L.map₂Iso (α_ x y c)) (α_ x' y' c') (lift_associator_hom L n m k)

end Calculus

section Image

variable {B₁ : Type u} [Bicategory.{w, v} B₁] {C₁ : Type u'} [Bicategory.{w', v'} C₁]
  {L₁ : B₁ ⥤ᵖ C₁} {T : B ⥤ᵖ B₁} {T' : C ⥤ᵖ C₁} (χ : T.comp L₁ ⟶ L.comp T')

/-- The image of a lift. -/
def liftMap {X Y : B} {x : X ⟶ Y} {p q : C} {u : L.obj X ⟶ p} {v : L.obj Y ⟶ q} {x' : p ⟶ q}
    (n : u ≫ x' ≅ L.map x ≫ v) :
    (χ.app X ≫ T'.map u) ≫ T'.map x' ≅ L₁.map (T.map x) ≫ (χ.app Y ≫ T'.map v) :=
  sqVPaste (χ.naturality x).symm (T'.mapSquare n)

variable {L} {X Y Z : B} {p q r : C} {u : L.obj X ⟶ p} {v : L.obj Y ⟶ q} {t : L.obj Z ⟶ r}

/-- Lifted 2-cells have lifted images. -/
theorem liftMap_map₂ {x x₂ : X ⟶ Y} {x' x₂' : p ⟶ q} {n : u ≫ x' ≅ L.map x ≫ v}
    {n₂ : u ≫ x₂' ≅ L.map x₂ ≫ v} {σ : x ⟶ x₂} {σ' : x' ⟶ x₂'}
    (h : SquareComm n n₂ (L.map₂ σ) σ') :
    SquareComm (liftMap L χ n) (liftMap L χ n₂) (L₁.map₂ (T.map₂ σ)) (T'.map₂ σ') :=
  (χ.naturality_symm_map₂ σ).sqVPaste (SquareComm.map T' h)

/-- The comparison of `T` is lifted. -/
theorem liftMap_liftPaste {x : X ⟶ Y} {y : Y ⟶ Z} {x' : p ⟶ q} {y' : q ⟶ r}
    (n : u ≫ x' ≅ L.map x ≫ v) (m : v ≫ y' ≅ L.map y ≫ t) :
    SquareComm (liftMap L χ (liftPaste L n m))
      (liftPaste L₁ (liftMap L χ n) (liftMap L χ m))
      (L₁.map₂ (T.mapComp x y).hom) (T'.mapComp x' y').hom := by
  have h₂ := (SquareComm.map T' (liftPaste_pasteNat L n m)).comp
    (SquareComm.mapComp_hom T' n m)
  rw [T'.map₂_id, Category.id_comp] at h₂
  have h := SquareComm.sqVPaste (χ.naturality_symm_mapComp x y) h₂
  have hp : SquareComm (liftMap L χ (liftPaste L n m))
      (pasteNat (liftMap L χ n) (liftMap L χ m)) ((T.comp L₁).mapComp x y).hom
      (T'.mapComp x' y').hom := by
    unfold liftMap
    erw [pasteNat_sqVPaste]
    exact h
  have e := hp.comp (pasteNat_liftPaste L₁ (liftMap L χ n) (liftMap L χ m))
  rw [show L₁.map₂ (T.mapComp x y).hom =
    ((T.comp L₁).mapComp x y).hom ≫ (L₁.mapComp (T.map x) (T.map y)).inv from
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans
      (Category.comp_id _))).symm]
  rw [Category.comp_id] at e
  exact e

end Image

section First

variable {B₁ : Type u} [Bicategory.{w, v} B₁] {C₁ : Type u'} [Bicategory.{w', v'} C₁]
  (L₁ : B₁ ⥤ᵖ C₁) {T : B ⥤ᵖ B₁} {T' : C ⥤ᵖ C₁} (χ : T.comp L₁ ⟶ L.comp T')
  {X X₁ X₂ X₃ : B} {W Y : B₁} {Q Q₁ Q₂ Q₃ : C} {W' Y' : C₁} {a : X ⟶ X₁} {b : X₁ ⟶ X₂}
  {c : X₂ ⟶ X₃} {e : X ⟶ X₃} {a' : Q ⟶ Q₁} {b' : Q₁ ⟶ Q₂} {c' : Q₂ ⟶ Q₃} {e' : Q ⟶ Q₃}
  {μ₁ : (a ≫ b) ≫ c ≅ e} {μ₁' : (a' ≫ b') ≫ c' ≅ e'} {e₀ : W ⟶ T.obj X}
  {r : T.obj X₃ ⟶ Y} {en : W ⟶ Y} {e₀' : W' ⟶ T'.obj Q} {r' : T'.obj Q₃ ⟶ Y'} {en' : W' ⟶ Y'}
  {μ₂ : (e₀ ≫ T.map e) ≫ r ≅ en} {μ₂' : (e₀' ≫ T'.map e') ≫ r' ≅ en'}
  {u : L.obj X ⟶ Q} {u₁ : L.obj X₁ ⟶ Q₁} {u₂ : L.obj X₂ ⟶ Q₂} {u₃ : L.obj X₃ ⟶ Q₃}
  {z : L₁.obj W ⟶ W'} {y : L₁.obj Y ⟶ Y'} {v₀ : L₁.obj (T.obj X) ⟶ T'.obj Q}
  {v₁ : L₁.obj (T.obj X₁) ⟶ T'.obj Q₁} {v₂ : L₁.obj (T.obj X₂) ⟶ T'.obj Q₂}
  {v₃ : L₁.obj (T.obj X₃) ⟶ T'.obj Q₃}
  {na : u ≫ a' ≅ L.map a ≫ u₁} {nb : u₁ ≫ b' ≅ L.map b ≫ u₂} {nc : u₂ ≫ c' ≅ L.map c ≫ u₃}
  {ne : u ≫ e' ≅ L.map e ≫ u₃} {ma : v₀ ≫ T'.map a' ≅ L₁.map (T.map a) ≫ v₁}
  {mb : v₁ ≫ T'.map b' ≅ L₁.map (T.map b) ≫ v₂} {mc : v₂ ≫ T'.map c' ≅ L₁.map (T.map c) ≫ v₃}
  {me : v₀ ≫ T'.map e' ≅ L₁.map (T.map e) ≫ v₃}
  {n₀ : z ≫ e₀' ≅ L₁.map e₀ ≫ v₀} {nr : v₃ ≫ r' ≅ L₁.map r ≫ y}
  {nn : z ≫ en' ≅ L₁.map en ≫ y} (s₀ : v₀ ≅ χ.app X ≫ T'.map u)
  (s₁ : v₁ ≅ χ.app X₁ ≫ T'.map u₁) (s₂ : v₂ ≅ χ.app X₂ ≫ T'.map u₂)
  (s₃ : v₃ ≅ χ.app X₃ ≫ T'.map u₃)

/-- Lifts of the two cells lift the merging of the inner pair first. -/
theorem wayFirst_lift (hma : LegsComm ma (liftMap L χ na) s₀.hom s₁.hom)
    (hmb : LegsComm mb (liftMap L χ nb) s₁.hom s₂.hom)
    (hmc : LegsComm mc (liftMap L χ nc) s₂.hom s₃.hom)
    (hme : LegsComm me (liftMap L χ ne) s₀.hom s₃.hom)
    (h₁ : SquareComm (liftPaste L (liftPaste L na nb) nc) ne (L.map₂ μ₁.hom) μ₁'.hom)
    (h₂ : SquareComm (liftPaste L₁ (liftPaste L₁ n₀ me) nr) nn (L₁.map₂ μ₂.hom) μ₂'.hom) :
    SquareComm (liftPaste L₁ (liftPaste L₁ n₀ (liftPaste L₁ (liftPaste L₁ ma mb) mc)) nr) nn
      (L₁.map₂ (wayFirst T μ₁ μ₂).hom) (wayFirst T' μ₁' μ₂').hom := by
  have hab := SquareComm.inv (L₁.map₂Iso (T.mapComp a b)) (T'.mapComp a' b')
    (liftMap_liftPaste χ na nb)
  have habc := SquareComm.inv (L₁.map₂Iso (T.mapComp (a ≫ b) c))
    (T'.mapComp (a' ≫ b') c') (liftMap_liftPaste χ (liftPaste L na nb) nc)
  have key := lift_comp L₁ (lift_whiskerRight L₁ hab (liftMap L χ nc))
    (lift_comp L₁ habc (liftMap_map₂ χ h₁))
  have hbase : SquareComm (liftPaste L₁ (liftPaste L₁ ma mb) mc) me
      (L₁.map₂ (whiskerRightIso (T.mapComp a b).symm (T.map c) ≪≫
        ((T.mapComp (a ≫ b) c).symm ≪≫ T.map₂Iso μ₁)).hom)
      (whiskerRightIso (T'.mapComp a' b').symm (T'.map c') ≪≫
        ((T'.mapComp (a' ≫ b') c').symm ≪≫ T'.map₂Iso μ₁')).hom :=
    SquareComm.of_split_legs (s := s₀.hom) (t := s₃.hom) (r := s₃.inv) s₃.hom_inv_id
      (liftPaste_legs L₁ (liftPaste_legs L₁ hma hmb) hmc) hme key
  exact lift_comp L₁ (lift_whiskerRight L₁ (lift_whiskerLeft L₁ n₀ hbase) nr) h₂

end First

section Second

variable {W P₀ P₁ P₂ P₃ Q Q₁ Y : B} {W' P₀' P₁' P₂' P₃' Q' Q₁' Y' : C}
  {e₀ : W ⟶ P₀} {a : P₀ ⟶ P₁} {b : P₁ ⟶ P₂} {c : P₂ ⟶ P₃} {r : P₃ ⟶ Y} {q₁ : P₂ ⟶ Q₁}
  {s : Q₁ ⟶ Y} {α : c ≫ r ≅ q₁ ≫ s} {q : P₁ ⟶ Q} {E : Q ⟶ Q₁} {N : b ≫ q₁ ≅ q ≫ E}
  {ev : W ⟶ Q} {μ₁ : (e₀ ≫ a) ≫ q ≅ ev} {en : W ⟶ Y} {μ₂ : (ev ≫ E) ≫ s ≅ en}
  {e₀' : W' ⟶ P₀'} {a' : P₀' ⟶ P₁'} {b' : P₁' ⟶ P₂'} {c' : P₂' ⟶ P₃'} {r' : P₃' ⟶ Y'}
  {q₁' : P₂' ⟶ Q₁'} {s' : Q₁' ⟶ Y'} {α' : c' ≫ r' ≅ q₁' ≫ s'} {q' : P₁' ⟶ Q'}
  {E' : Q' ⟶ Q₁'} {N' : b' ≫ q₁' ≅ q' ≫ E'} {ev' : W' ⟶ Q'}
  {μ₁' : (e₀' ≫ a') ≫ q' ≅ ev'} {en' : W' ⟶ Y'} {μ₂' : (ev' ≫ E') ≫ s' ≅ en'}
  {z : L.obj W ⟶ W'} {p₀ : L.obj P₀ ⟶ P₀'} {p₁ : L.obj P₁ ⟶ P₁'} {p₂ : L.obj P₂ ⟶ P₂'}
  {p₃ : L.obj P₃ ⟶ P₃'} {o : L.obj Q ⟶ Q'} {o₁ : L.obj Q₁ ⟶ Q₁'} {y : L.obj Y ⟶ Y'}
  {n₀ : z ≫ e₀' ≅ L.map e₀ ≫ p₀} {na : p₀ ≫ a' ≅ L.map a ≫ p₁}
  {nb : p₁ ≫ b' ≅ L.map b ≫ p₂} {nc : p₂ ≫ c' ≅ L.map c ≫ p₃} {nr : p₃ ≫ r' ≅ L.map r ≫ y}
  {nq₁ : p₂ ≫ q₁' ≅ L.map q₁ ≫ o₁} {ns : o₁ ≫ s' ≅ L.map s ≫ y}
  {nq : p₁ ≫ q' ≅ L.map q ≫ o} {nE : o ≫ E' ≅ L.map E ≫ o₁} {nv : z ≫ ev' ≅ L.map ev ≫ o}
  {nn : z ≫ en' ≅ L.map en ≫ y}

/-- Lifts of the four cells lift the merging through the associativity cell. -/
theorem waySecond_lift
    (hα : SquareComm (liftPaste L nc nr) (liftPaste L nq₁ ns) (L.map₂ α.hom) α'.hom)
    (hN : SquareComm (liftPaste L nb nq₁) (liftPaste L nq nE) (L.map₂ N.hom) N'.hom)
    (h₁ : SquareComm (liftPaste L (liftPaste L n₀ na) nq) nv (L.map₂ μ₁.hom) μ₁'.hom)
    (h₂ : SquareComm (liftPaste L (liftPaste L nv nE) ns) nn (L.map₂ μ₂.hom) μ₂'.hom) :
    SquareComm (liftPaste L (liftPaste L n₀ (liftPaste L (liftPaste L na nb) nc)) nr) nn
      (L.map₂ (waySecond α N μ₁ μ₂).hom) (waySecond α' N' μ₁' μ₂').hom :=
  lift_comp L (lift_associator_hom L _ _ _) <|
    lift_comp L (lift_whiskerLeft L _
      (lift_comp L (lift_associator_hom L _ _ _) (lift_associator_hom L _ _ _))) <|
    lift_comp L (lift_associator_inv L _ _ _) <|
    lift_comp L (lift_whiskerLeft L _
      (lift_comp L (lift_whiskerLeft L nb hα) <| lift_comp L (lift_associator_inv L _ _ _) <|
        lift_comp L (lift_whiskerRight L hN ns) (lift_associator_hom L _ _ _))) <|
    lift_comp L (lift_associator_inv L _ _ _) <| lift_comp L (lift_whiskerRight L h₁ _) <|
    lift_comp L (lift_associator_inv L _ _ _) h₂

end Second

end HigherFusion.Reduction
