/-
Squares between cones respect the merging cells.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Cone
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Endo
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Transfer

/-!
# Squares between cones

Squares over the projections and the 1-morphisms of two cones that carry the comparisons of the
projections into each other carry the merging cells into each other.  The same holds for squares
over a pseudofunctor that commutes with the weak action.

* `HigherFusion.Reduction.MergeData.Cone.μ_squareComm`: squares over a 1-morphism.
* `HigherFusion.Reduction.MergeData.Cone.μ_lift`: squares over an endomorphism of the action.
* `HigherFusion.Reduction.MergeData.Endo.lift_prodSquare`: the lifted square of a merged pair.
-/

universe w w' v v' u u'

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

section Cancel

variable {B : Type u} [Bicategory.{w, v} B] {a b a' b' o o' : B} {x y : a ⟶ b} {x' y' : a' ⟶ b'}
  {R : b ⟶ o} {R' : b' ⟶ o'} {u : a ⟶ a'} {e : b ⟶ b'} {t : o ⟶ o'}

/-- A family of squares after which 2-cells are determined detects commuting squares. -/
theorem squareComm_of_whiskerRight {n : u ≫ x' ≅ x ≫ e} {m : u ≫ y' ≅ y ≫ e} {σ : x ⟶ y}
    {σ' : x' ⟶ y'} (r : e ≫ R' ≅ R ≫ t)
    (h : SquareComm (pasteNat n r) (pasteNat m r) (σ ▷ R) (σ' ▷ R')) :
    (u ◁ σ' ≫ m.hom) ▷ R' = (n.hom ≫ σ ▷ e) ▷ R' := by
  unfold SquareComm at h
  calc _ = 𝟙 _ ⊗≫ (u ◁ (σ' ▷ R') ≫ (pasteNat m r).hom) ⊗≫ y ◁ r.inv ⊗≫ 𝟙 _ := by
        have hr : y ◁ r.hom ≫ y ◁ r.inv = 𝟙 _ := whiskerLeft_hom_inv _ _
        simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom]
        calc _ = 𝟙 _ ⊗≫ (u ◁ σ' ≫ m.hom) ▷ R' ⊗≫ (y ◁ r.hom ≫ y ◁ r.inv) ⊗≫ 𝟙 _ := by
              rw [hr]; bicategory
          _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ n.hom ▷ R' ⊗≫ (x ◁ r.hom ≫ σ ▷ (R ≫ t)) ⊗≫ y ◁ r.inv ⊗≫ 𝟙 _ := by
      rw [h]
      simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom]
      bicategory
    _ = 𝟙 _ ⊗≫ n.hom ▷ R' ⊗≫ σ ▷ (e ≫ R') ⊗≫ (y ◁ r.hom ≫ y ◁ r.inv) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [whiskerLeft_hom_inv]; bicategory

end Cancel

section CancelLift

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C] (L : B ⥤ᵖ C)
  {a b o : B} {x y : a ⟶ b} {R : b ⟶ o} {a' b' o' : C} {x' y' : a' ⟶ b'} {R' : b' ⟶ o'}
  {u : L.obj a ⟶ a'} {e : L.obj b ⟶ b'} {t : L.obj o ⟶ o'}

/-- A family of lifts after which 2-cells are determined detects lifted 2-cells. -/
theorem lift_of_whiskerRight {n : u ≫ x' ≅ L.map x ≫ e} {m : u ≫ y' ≅ L.map y ≫ e} {σ : x ⟶ y}
    {σ' : x' ⟶ y'} (r : e ≫ R' ≅ L.map R ≫ t)
    (h : SquareComm (liftPaste L n r) (liftPaste L m r) (L.map₂ (σ ▷ R)) (σ' ▷ R')) :
    (u ◁ σ' ≫ m.hom) ▷ R' = (n.hom ≫ L.map₂ σ ▷ e) ▷ R' := by
  refine squareComm_of_whiskerRight r ?_
  simpa [L.map₂_whisker_right] using
    (pasteNat_liftPaste L n r).comp (h.comp (liftPaste_pasteNat L m r))

/-- A lifted 2-cell, read as a commuting square over 1-morphisms with composite legs. -/
theorem squareComm_of_lift {X Y : B} {P₁ Q₀ Y' : C} {σ₁ : X ⟶ Y} {σ₂ : X ⟶ Y} {σ : σ₁ ⟶ σ₂}
    {χ : L.obj Y ⟶ Q₀} {G : Q₀ ⟶ Y'} {F : L.obj X ⟶ P₁} {x' y' : P₁ ⟶ Y'}
    {n : F ≫ x' ≅ L.map σ₁ ≫ χ ≫ G} {m : F ≫ y' ≅ L.map σ₂ ≫ χ ≫ G} {σ' : x' ⟶ y'}
    {p : L.obj X ⟶ Q₀} {N : F ≫ x' ≅ p ≫ G} {i : p ⟶ L.map σ₁ ≫ χ}
    (h : SquareComm n m (L.map₂ σ) σ')
    (e : n.hom = N.hom ≫ i ▷ G ≫ (α_ _ _ _).hom) :
    SquareComm N (m ≪≫ (α_ _ _ _).symm) (i ≫ L.map₂ σ ▷ χ) σ' := by
  unfold SquareComm at h ⊢
  rw [Iso.trans_hom, Iso.symm_hom, reassoc_of% h, e]
  simp

end CancelLift

section Source

variable {B : Type u} [Bicategory.{w, v} B] {W P₀ P₁ P₂ P₃ Q Q₁ Y W' P₀' P₁' P₂' P₃' Q' Q₁' Y' : B}
  {e₀ : W ⟶ P₀} {a : P₀ ⟶ P₁} {b : P₁ ⟶ P₂} {c : P₂ ⟶ P₃} {r : P₃ ⟶ Y} {q₁ : P₂ ⟶ Q₁}
  {s : Q₁ ⟶ Y} {α : c ≫ r ≅ q₁ ≫ s} {q : P₁ ⟶ Q} {E : Q ⟶ Q₁} {N : b ≫ q₁ ≅ q ≫ E}
  {e₀' : W' ⟶ P₀'} {a' : P₀' ⟶ P₁'} {b' : P₁' ⟶ P₂'} {c' : P₂' ⟶ P₃'} {r' : P₃' ⟶ Y'}
  {q₁' : P₂' ⟶ Q₁'} {s' : Q₁' ⟶ Y'} {α' : c' ≫ r' ≅ q₁' ≫ s'} {q' : P₁' ⟶ Q'}
  {E' : Q' ⟶ Q₁'} {N' : b' ≫ q₁' ≅ q' ≫ E'} {w : W ⟶ W'} {p₀ : P₀ ⟶ P₀'} {p₁ : P₁ ⟶ P₁'}
  {p₂ : P₂ ⟶ P₂'} {p₃ : P₃ ⟶ P₃'} {z : Q ⟶ Q'} {z₁ : Q₁ ⟶ Q₁'} {y : Y ⟶ Y'}
  {n₀ : w ≫ e₀' ≅ e₀ ≫ p₀} {na : p₀ ≫ a' ≅ a ≫ p₁} {nb : p₁ ≫ b' ≅ b ≫ p₂}
  {nc : p₂ ≫ c' ≅ c ≫ p₃} {nr : p₃ ≫ r' ≅ r ≫ y} {nq₁ : p₂ ≫ q₁' ≅ q₁ ≫ z₁}
  {ns : z₁ ≫ s' ≅ s ≫ y} {nq : p₁ ≫ q' ≅ q ≫ z} {nE : z ≫ E' ≅ E ≫ z₁}

/-- Squares that lift an associativity cell and a naturality cell lift what comes before the
mergings. -/
theorem waySource_squareComm (hα : SquareComm (pasteNat nc nr) (pasteNat nq₁ ns) α.hom α'.hom)
    (hN : SquareComm (pasteNat nb nq₁) (pasteNat nq nE) N.hom N'.hom) :
    SquareComm (pasteNat (pasteNat n₀ (pasteNat (pasteNat na nb) nc)) nr)
      (pasteNat (pasteNat (pasteNat n₀ na) nq) (pasteNat nE ns))
      (waySource e₀ a α N).hom (waySource e₀' a' α' N').hom :=
  (SquareComm.associator_hom _ _ _).comp <|
    (SquareComm.whiskerLeft _
      ((SquareComm.associator_hom _ _ _).comp (SquareComm.associator_hom _ _ _))).comp <|
    (SquareComm.associator_inv _ _ _).comp <|
    (SquareComm.whiskerLeft _
      ((hα.whiskerLeft nb).comp <| (SquareComm.associator_inv _ _ _).comp <|
        (hN.whiskerRight ns).comp (SquareComm.associator_hom _ _ _))).comp <|
    SquareComm.associator_inv _ _ _

end Source

section SourceLift

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C] (L : B ⥤ᵖ C)
  {W P₀ P₁ P₂ P₃ Q Q₁ Y : B} {W' P₀' P₁' P₂' P₃' Q' Q₁' Y' : C}
  {e₀ : W ⟶ P₀} {a : P₀ ⟶ P₁} {b : P₁ ⟶ P₂} {c : P₂ ⟶ P₃} {r : P₃ ⟶ Y} {q₁ : P₂ ⟶ Q₁}
  {s : Q₁ ⟶ Y} {α : c ≫ r ≅ q₁ ≫ s} {q : P₁ ⟶ Q} {E : Q ⟶ Q₁} {N : b ≫ q₁ ≅ q ≫ E}
  {e₀' : W' ⟶ P₀'} {a' : P₀' ⟶ P₁'} {b' : P₁' ⟶ P₂'} {c' : P₂' ⟶ P₃'} {r' : P₃' ⟶ Y'}
  {q₁' : P₂' ⟶ Q₁'} {s' : Q₁' ⟶ Y'} {α' : c' ≫ r' ≅ q₁' ≫ s'} {q' : P₁' ⟶ Q'}
  {E' : Q' ⟶ Q₁'} {N' : b' ≫ q₁' ≅ q' ≫ E'}
  {z : L.obj W ⟶ W'} {p₀ : L.obj P₀ ⟶ P₀'} {p₁ : L.obj P₁ ⟶ P₁'} {p₂ : L.obj P₂ ⟶ P₂'}
  {p₃ : L.obj P₃ ⟶ P₃'} {o : L.obj Q ⟶ Q'} {o₁ : L.obj Q₁ ⟶ Q₁'} {y : L.obj Y ⟶ Y'}
  {n₀ : z ≫ e₀' ≅ L.map e₀ ≫ p₀} {na : p₀ ≫ a' ≅ L.map a ≫ p₁}
  {nb : p₁ ≫ b' ≅ L.map b ≫ p₂} {nc : p₂ ≫ c' ≅ L.map c ≫ p₃} {nr : p₃ ≫ r' ≅ L.map r ≫ y}
  {nq₁ : p₂ ≫ q₁' ≅ L.map q₁ ≫ o₁} {ns : o₁ ≫ s' ≅ L.map s ≫ y}
  {nq : p₁ ≫ q' ≅ L.map q ≫ o} {nE : o ≫ E' ≅ L.map E ≫ o₁}

/-- Lifts of an associativity cell and a naturality cell lift what comes before the mergings. -/
theorem waySource_lift
    (hα : SquareComm (liftPaste L nc nr) (liftPaste L nq₁ ns) (L.map₂ α.hom) α'.hom)
    (hN : SquareComm (liftPaste L nb nq₁) (liftPaste L nq nE) (L.map₂ N.hom) N'.hom) :
    SquareComm (liftPaste L (liftPaste L n₀ (liftPaste L (liftPaste L na nb) nc)) nr)
      (liftPaste L (liftPaste L (liftPaste L n₀ na) nq) (liftPaste L nE ns))
      (L.map₂ (waySource e₀ a α N).hom) (waySource e₀' a' α' N').hom :=
  lift_comp L (lift_associator_hom L _ _ _) <|
    lift_comp L (lift_whiskerLeft L _
      (lift_comp L (lift_associator_hom L _ _ _) (lift_associator_hom L _ _ _))) <|
    lift_comp L (lift_associator_inv L _ _ _) <|
    lift_comp L (lift_whiskerLeft L _
      (lift_comp L (lift_whiskerLeft L nb hα) <| lift_comp L (lift_associator_inv L _ _ _) <|
        lift_comp L (lift_whiskerRight L hN ns) (lift_associator_hom L _ _ _))) <|
    lift_associator_inv L _ _ _

end SourceLift

section LiftMap

variable {M : Type u} [Bicategory.{w, v} M] (T : M ⥤ᵖ M) {A B Q A₁ B₁ : M} {y : A ⟶ B}
  {c : A₁ ⟶ T.obj A} {c' : B₁ ⟶ T.obj B} {z : A₁ ⟶ B₁}

/-- A square over the image of a composite out of an identity leg, pasted below one. -/
theorem sqVPaste_leftUnitor (σ : c ≫ T.map y ≅ z ≫ c') (v : B ⟶ Q) :
    (whiskerRightIso ((ρ_ c).symm ≪≫ whiskerLeftIso c (T.mapId A).symm) (T.map (y ≫ v)) ≪≫
        sqVPaste σ (T.mapSquare (λ_ (y ≫ v)))).hom =
      c ◁ (T.mapComp y v).hom ≫ (α_ c (T.map y) (T.map v)).inv ≫ σ.hom ▷ T.map v ≫
        (α_ z c' (T.map v)).hom := by
  have hu : (T.mapId _).inv ▷ T.map (y ≫ v) ≫ (T.mapComp (𝟙 _) (y ≫ v)).inv ≫
      T.map₂ (λ_ (y ≫ v)).hom = (λ_ _).hom := by
    rw [T.map₂_left_unitor]
    simp
  simp only [sqVPaste, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, whiskerLeft_comp, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ c ◁ ((T.mapId _).inv ▷ T.map (y ≫ v) ≫
        (T.mapComp (𝟙 _) (y ≫ v)).inv ≫ T.map₂ (λ_ (y ≫ v)).hom) ⊗≫
        c ◁ (T.mapComp y v).hom ⊗≫ σ.hom ▷ T.map v ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [hu]; bicategory

/-- A square over the image of a composite second leg, pasted below one. -/
theorem sqVPaste_comp_leg (σ : c ≫ T.map y ≅ z ≫ c') {P R : M} {u : A ⟶ P} {x' : P ⟶ Q}
    {v : B ⟶ R} {G : R ⟶ Q} (n : u ≫ x' ≅ y ≫ v ≫ G) :
    (sqVPaste σ (T.mapSquare n)).hom ≫
        z ◁ (c' ◁ (T.mapComp v G).hom ≫ (α_ c' (T.map v) (T.map G)).inv) =
      (α_ c (T.map u) (T.map x')).hom ≫ c ◁ ((T.mapSquare (n ≪≫ (α_ _ _ _).symm)).hom ≫
          (T.mapComp y v).hom ▷ T.map G ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ σ.hom ▷ (T.map v ≫ T.map G) ≫
        (α_ _ _ _).hom ≫ z ◁ (α_ c' (T.map v) (T.map G)).inv := by
  have ha : (T.mapComp y (v ≫ G)).hom ≫ T.map y ◁ (T.mapComp v G).hom =
      T.map₂ (α_ y v G).inv ≫ (T.mapComp (y ≫ v) G).hom ≫
        (T.mapComp y v).hom ▷ T.map G ≫ (α_ _ _ _).hom := by
    rw [← cancel_epi (T.map₂ (α_ y v G).hom), ← PrelaxFunctor.map₂_comp_assoc,
      Iso.hom_inv_id, T.map₂_id, Category.id_comp, T.map₂_associator]
    simp
  simp only [sqVPaste, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    Category.assoc]
  calc _ = 𝟙 _ ⊗≫ c ◁ ((T.mapComp u x').inv ≫ T.map₂ n.hom ≫
          (T.mapComp y (v ≫ G)).hom) ⊗≫
        (σ.hom ▷ T.map (v ≫ G) ≫ (z ≫ c') ◁ (T.mapComp v G).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ c ◁ ((T.mapComp u x').inv ≫ T.map₂ n.hom ≫
          (T.mapComp y (v ≫ G)).hom ≫ T.map y ◁ (T.mapComp v G).hom) ⊗≫
        σ.hom ▷ (T.map v ≫ T.map G) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [ha]; bicategory

/-- A merged pair of squares with composite legs, pasted below lifted cells, by the squares and
the lifted cells. -/
theorem lifted_mergedPair {A₀ P₀ R X Y X' P₁ : M} {u : A ⟶ P₀} {x' : P₀ ⟶ Q}
    {v : B ⟶ R} {G : R ⟶ Q} {e₀ : A₀ ⟶ A₁} {F : A₀ ⟶ P₁} {b₀ : P₁ ⟶ T.obj P₀}
    {w : A₀ ⟶ B₁} {m : T.obj R ⟶ X} {m' : T.obj Q ⟶ Y} {N₀ : X ⟶ Y} {r : B₁ ⟶ X'}
    {t : X' ⟶ X} {p : A₀ ⟶ X'} (n₁ : F ≫ b₀ ≅ e₀ ≫ c ≫ T.map u) (σ : c ≫ T.map y ≅ z ≫ c')
    (n₂ : u ≫ x' ≅ y ≫ v ≫ G) (κ : e₀ ≫ z ≅ w) (θ : (c' ≫ T.map v) ≫ m ≅ r ≫ t)
    (N : T.map G ≫ m' ≅ m ≫ N₀) (ρ : w ≫ r ≅ p) :
    (pasteNat (pasteNat n₁ (sqVPaste σ (T.mapSquare n₂)) ≪≫ whiskerRightIso κ _)
        (whiskerRightIso (whiskerLeftIso c' (T.mapComp v G) ≪≫ (α_ _ _ _).symm) m' ≪≫
          sqVPaste θ N) ≪≫ whiskerRightIso ρ _).hom =
      (pasteNat (pasteNat (n₁ ≪≫ (α_ _ _ _).symm) (T.mapSquare (n₂ ≪≫ (α_ _ _ _).symm))) N).hom ≫
        ((λ_ _).inv ≫ (pasteNat (pasteNat (λ_ (e₀ ≫ c))
            (whiskerRightIso ((ρ_ c).symm ≪≫ whiskerLeftIso c (T.mapId A).symm)
                (T.map (y ≫ v)) ≪≫ sqVPaste σ (T.mapSquare (λ_ (y ≫ v)))) ≪≫
              whiskerRightIso κ _) θ ≪≫ whiskerRightIso ρ _).hom) ▷ N₀ ≫ (α_ _ _ _).hom := by
  have h₁ := sqVPaste_leftUnitor T σ v
  have h₂ : (sqVPaste σ (T.mapSquare n₂)).hom ≫ z ◁ c' ◁ (T.mapComp v G).hom =
      (α_ c (T.map u) (T.map x')).hom ≫ c ◁ ((T.mapSquare (n₂ ≪≫ (α_ _ _ _).symm)).hom ≫
          (T.mapComp y v).hom ▷ T.map G ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ σ.hom ▷ (T.map v ≫ T.map G) ≫ (α_ _ _ _).hom := by
    refine (cancel_mono (z ◁ (α_ c' (T.map v) (T.map G)).inv)).1 ?_
    simpa [Category.assoc] using sqVPaste_comp_leg T σ n₂
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom] at h₁ ⊢
  rw [h₁]
  calc _ = 𝟙 _ ⊗≫ n₁.hom ▷ T.map x' ▷ m' ⊗≫ e₀ ◁ (sqVPaste σ (T.mapSquare n₂)).hom ▷ m' ⊗≫
        (κ.hom ▷ ((c' ≫ T.map (v ≫ G)) ≫ m') ≫
          w ◁ ((c' ◁ (T.mapComp v G).hom) ▷ m')) ⊗≫
        w ◁ (sqVPaste θ N).hom ⊗≫ ρ.hom ▷ (t ≫ N₀) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ n₁.hom ▷ T.map x' ▷ m' ⊗≫
        e₀ ◁ ((sqVPaste σ (T.mapSquare n₂)).hom ≫ z ◁ c' ◁ (T.mapComp v G).hom) ▷ m' ⊗≫
        κ.hom ▷ ((c' ≫ T.map v) ≫ T.map G ≫ m') ⊗≫ w ◁ (sqVPaste θ N).hom ⊗≫
        ρ.hom ▷ (t ≫ N₀) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ n₁.hom ▷ T.map x' ▷ m' ⊗≫
        e₀ ◁ c ◁ (T.mapSquare (n₂ ≪≫ (α_ _ _ _).symm)).hom ▷ m' ⊗≫
        (((e₀ ≫ c) ◁ (T.mapComp y v).hom ⊗≫ e₀ ◁ σ.hom ▷ T.map v ⊗≫
            κ.hom ▷ (c' ≫ T.map v)) ▷ (T.map G ≫ m') ≫
          (w ≫ c' ≫ T.map v) ◁ N.hom) ⊗≫
        w ◁ θ.hom ▷ N₀ ⊗≫ ρ.hom ▷ (t ≫ N₀) ⊗≫ 𝟙 _ := by
      rw [h₂]
      simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
        whiskerLeftIso_hom]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

end LiftMap

namespace MergeData

variable {K : Type} [Semigroup K] {M : Type u} [Bicategory.{w, v} M] {D : MergeData K M}

/-- The lifted square of a merged pair, in terms of the square of the merged pair. -/
theorem Endo.lift_prodSquare (E : D.Endo) (a b : Pointed D.T) (F : E.L.obj a.obj ⟶ b.obj)
    (np : ∀ g, F ≫ b.pt g ≅ E.L.map (a.pt g) ≫ ((E.χ g).app a.obj ≫ (D.T g).map F))
    {g h v : K} (q : g * h = v) :
    (liftPaste E.L (liftPaste E.L (np h) (liftMap E.L (E.χ h) (np g)))
        (whiskerRightIso (E.nestIso g h F) _ ≪≫
          sqVPaste (E.θ q a.obj) ((D.m q).naturality F))).hom =
      (D.prodSquare (X := E.pointedObj a) (Y := b) q
          ⟨F, fun i ↦ np i ≪≫ (α_ _ _ _).symm⟩).hom ≫
        ((λ_ _).inv ≫ (E.pathLift a q).hom) ▷ (D.T v).map F ≫ (α_ _ _ _).hom :=
  lifted_mergedPair (D.T h) (np h) ((E.χ h).naturality (a.pt g)).symm (np g)
    (E.L.mapComp _ _).symm (E.θ q a.obj) ((D.m q).naturality F) (E.L.mapComp _ _).symm

namespace Cone

/-- The merging cell after a projection. -/
theorem whiskerRightIso_μ {e : M} (S : D.Cone e) {f g h d v n : K} (p : f * g = d)
    (q : g * h = v) (r : d * h = n) (s : f * v = n) :
    whiskerRightIso (S.μ q) ((D.T v).map (S.π f) ≫ D.mApp s e) =
      (waySource (S.pt h) ((D.T h).map (S.pt g)) (D.α p q r s e)
          ((D.m q).naturality (S.π f))).symm ≪≫
        wayFirst (D.T h) (S.β p) (S.β r) ≪≫ (S.β s).symm ≪≫
          α_ (S.pt v) ((D.T v).map (S.π f)) (D.mApp s e) := by
  have key {x y z c a : S.obj ⟶ (D.T n).obj e} (A : x ≅ y) (W : y ≅ a) (b : c ≅ z) (i : c ≅ a)
      (F : x ≅ z) (hF : A ≪≫ W ≪≫ i.symm ≪≫ b = F) : W = A.symm ≪≫ F ≪≫ b.symm ≪≫ i := by
    subst hF
    exact Iso.ext (by simp)
  exact key _ _ _ _ _ ((waySecond_eq (D.α p q r s e) ((D.m q).naturality (S.π f)) (S.μ q)
    (S.β s)).symm.trans (S.waySecond_μ p q r s))

/-- **Squares between two cones respect the merging cells.** -/
theorem μ_squareComm {e e' : M} (φ : e ⟶ e') (S : D.Cone e) (S' : D.Cone e')
    (F : S.pointed ⟶ S'.pointed) (nπ : ∀ f, F.hom ≫ S'.π f ≅ S.π f ≫ (D.T f).map φ)
    (hβ : ∀ {f h u : K} (p : f * h = u), SquareComm
      (pasteNat (pasteNat (F.sq h) ((D.T h).mapSquare (nπ f))) ((D.m p).naturality φ)) (nπ u)
      (S.β p).hom (S'.β p).hom)
    {g h v : K} (q : g * h = v) :
    SquareComm (D.prodSquare q F) (F.sq v) (S.μ q).hom (S'.μ q).hom := by
  unfold SquareComm
  refine S'.eq_of_whiskerRight fun {f n} s ↦ ?_
  refine squareComm_of_whiskerRight
    (r := pasteNat ((D.T v).mapSquare (nπ f)) ((D.m s).naturality φ)) ?_
  have r₀ : (f * g) * h = n := (mul_assoc f g h).trans ((congrArg (f * ·) q).trans s)
  have hN : SquareComm
      (pasteNat ((D.T h).mapSquare ((D.T g).mapSquare (nπ f)))
        ((D.m q).naturality ((D.T f).map φ)))
      (pasteNat ((D.m q).naturality F.hom) ((D.T v).mapSquare (nπ f)))
      ((D.m q).naturality (S.π f)).hom ((D.m q).naturality (S'.π f)).hom := by
    rw [← Pseudofunctor.mapSquare_comp]
    exact (D.m q).naturality_squareComm (nπ f)
  have h₁ := waySource_squareComm (n₀ := F.sq h) (na := (D.T h).mapSquare (F.sq g))
    (squareComm_α D rfl q r₀ s φ) hN
  have h₂ := wayFirst_squareComm (D.T h) (hβ (f := f) (h := g) rfl) (hβ r₀)
  have h₃ := (SquareComm.inv _ _ h₁).comp (h₂.comp ((SquareComm.inv _ _ (hβ s)).comp
    (SquareComm.associator_hom _ _ _)))
  have e₁ := congrArg Iso.hom (S.whiskerRightIso_μ rfl q r₀ s)
  have e₂ := congrArg Iso.hom (S'.whiskerRightIso_μ rfl q r₀ s)
  exact (congr (congrArg (fun z ↦ SquareComm _ _ z) e₁) e₂).mpr h₃

/-- **Squares over an endomorphism of the action respect the merging cells.** -/
theorem μ_lift (E : D.Endo) {e : M} (S : D.Cone e) (S' : D.Cone (E.L.obj e))
    (F : E.L.obj S.obj ⟶ S'.obj)
    (np : ∀ g, F ≫ S'.pt g ≅ E.L.map (S.pt g) ≫ ((E.χ g).app S.obj ≫ (D.T g).map F))
    (nπ : ∀ f, F ≫ S'.π f ≅ E.L.map (S.π f) ≫ (E.χ f).app e)
    (hβ : ∀ {f h u : K} (p : f * h = u), SquareComm
      (liftPaste E.L (liftPaste E.L (np h) (liftMap E.L (E.χ h) (nπ f))) (E.θ p e)) (nπ u)
      (E.L.map₂ (S.β p).hom) (S'.β p).hom)
    {g h v : K} (q : g * h = v) :
    SquareComm
      (liftPaste E.L (liftPaste E.L (np h) (liftMap E.L (E.χ h) (np g)))
        (whiskerRightIso (E.nestIso g h F) _ ≪≫
          sqVPaste (E.θ q S.obj) ((D.m q).naturality F)))
      (np v) (E.L.map₂ (S.μ q).hom) (S'.μ q).hom := by
  unfold SquareComm
  refine S'.eq_of_whiskerRight fun {f n} s ↦ ?_
  refine lift_of_whiskerRight E.L
    (r := liftPaste E.L (liftMap E.L (E.χ v) (nπ f)) (E.θ s e)) ?_
  have r₀ : (f * g) * h = n := (mul_assoc f g h).trans ((congrArg (f * ·) q).trans s)
  have hN := SquareComm.of_split_legs (r := 𝟙 _) (Category.comp_id _)
    (liftPaste_legs E.L (E.nested_legs g h (nπ f))
      (LegsComm.trans_left (E.nestIso g h ((E.χ f).app e))
        (sqVPaste (E.θ q ((D.T f).obj e)) ((D.m q).naturality ((E.χ f).app e)))))
    (liftPaste_legs E.L
      (LegsComm.trans_left (E.nestIso g h F) (sqVPaste (E.θ q S.obj) ((D.m q).naturality F)))
      (LegsComm.refl (liftMap E.L (E.χ v) (nπ f))))
    (E.naturality_lift q (nπ f))
  have h₁ := waySource_lift E.L (n₀ := np h) (na := liftMap E.L (E.χ h) (np g))
    (E.θ_assoc rfl q r₀ s e) hN
  have h₂ := wayFirst_lift E.L E.L (E.χ h) (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (LegsComm.refl (liftMap E.L (E.χ h) (np g)))
    (LegsComm.refl (liftMap E.L (E.χ h) (liftMap E.L (E.χ g) (nπ f))))
    (LegsComm.refl (liftMap E.L (E.χ h) (E.θ rfl e)))
    (LegsComm.refl (liftMap E.L (E.χ h) (nπ (f * g)))) (hβ (f := f) (h := g) rfl) (hβ r₀)
  have h₃ := lift_comp E.L (SquareComm.inv (E.L.map₂Iso _) _ h₁) (lift_comp E.L h₂
    (lift_comp E.L (SquareComm.inv (E.L.map₂Iso _) _ (hβ s)) (lift_associator_hom E.L _ _ _)))
  have e₁ := congrArg Iso.hom (S.whiskerRightIso_μ rfl q r₀ s)
  have e₂ := congrArg Iso.hom (S'.whiskerRightIso_μ rfl q r₀ s)
  exact (congr (congrArg (fun z ↦ SquareComm _ _ (E.L.map₂ z)) e₁) e₂).mpr h₃

end Cone

end MergeData

end HigherFusion.Reduction
