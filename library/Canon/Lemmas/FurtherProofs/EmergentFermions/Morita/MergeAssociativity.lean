/-
Merging half-braided endofunctors of a module 2-category is associative.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionSquareTensor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.AssociatorCellReading
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.AssociatorSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangePseudofunctor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.MergeLift

/-!
# Merging is associative

Half-braided endofunctors of a module 2-category give module 2-functors over the endofunctors, and
the composite of two of these is merged into the tensor product in the other order. Three of them
can be merged in two ways. These agree up to the associators, since both exchange the action by the
half-braidings one after the other.

* `FurtherProofs.EmergentFermions.actionSquare_sharpAssoc`: the exchange of an associator.
* `FurtherProofs.EmergentFermions.mergeAssoc`: merging is associative.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- Squares with trivial sides compose. -/
theorem core_unitSquareComp (G : D ⥤ᵖ Q) {p : D} {b : Q} {u u' : p ⟶ p} {v v' : b ⟶ b}
    {q q' q'' : G.obj p ⟶ b} {r : u ≅ 𝟙 p} {r' : u' ≅ 𝟙 p} {t : v ≅ 𝟙 b} {t' : v' ≅ 𝟙 b}
    {n : G.map u ≫ q' ≅ q ≫ v} {n' : G.map u' ≫ q'' ≅ q' ≫ v'}
    {S : G.map (u ≫ u') ≫ q'' ≅ q ≫ v ≫ v'} {e : q' ≅ q} {e' : q'' ≅ q'}
    (hS : LegsComm S (sqVPaste n n') (G.mapComp u u').hom (𝟙 _))
    (h : LegsComm n (squareOfIso (G.mapId p) e) (G.map₂ r.hom) t.hom)
    (h' : LegsComm n' (squareOfIso (G.mapId p) e') (G.map₂ r'.hom) t'.hom) :
    LegsComm S (squareOfIso (G.mapId p) (e' ≪≫ e)) (G.map₂ (trivComp r r').hom)
      (trivComp t t').hom := by
  have h₀ : LegsComm (sqVPaste (squareOfIso (G.mapId p) e) (squareOfIso (G.mapId p) e'))
      (squareOfIso (G.mapId p) (e' ≪≫ e)) ((G.mapComp (𝟙 p) (𝟙 p)).inv ≫ G.map₂ (λ_ (𝟙 p)).hom)
      (λ_ (𝟙 b)).hom := by
    unfold LegsComm
    rw [G.map₂_left_unitor, Iso.inv_hom_id_assoc]
    simp only [squareOfIso, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]
    calc
      _ = 𝟙 _ ⊗≫ (G.mapId p).hom ▷ (G.map (𝟙 p) ≫ q'') ⊗≫ (G.mapId p).hom ▷ q'' ⊗≫ e'.hom ⊗≫
            e.hom ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (G.map (𝟙 p) ◁ ((G.mapId p).hom ▷ q'' ⊗≫ e'.hom) ≫ (G.mapId p).hom ▷ q') ⊗≫
            e.hom ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
      _ = _ := by bicategory
  refine (hS.comp ((h.sqVPaste h').comp h₀)).of_eq ?_ ?_
  · have e : (trivComp r r').hom = r.hom ▷ u' ≫ 𝟙 p ◁ r'.hom ≫ (λ_ (𝟙 p)).hom := by simp
    rw [e]
    simp only [G.map₂_comp, G.map₂_whisker_left, G.map₂_whisker_right, Category.assoc,
      Iso.inv_hom_id_assoc]
  · simp

/-- A cell that reads as an identity between trivial sides is a square with trivial sides. -/
theorem core_unitSquareOfReads {a b : Q} {u u₀ : a ⟶ a} {v : b ⟶ b} {q r E : a ⟶ b}
    {l : u ≅ u₀} {i : u₀ ≅ 𝟙 a} {t t' : v ≅ 𝟙 b} (ht : t' = t) {x : q ≅ E} {y : r ≅ E}
    (γ : u ≫ q ≅ r ≫ v)
    (h : Reads γ.hom (readComp (l ≪≫ i) x) (readComp y t') ((λ_ E).hom ≫ (ρ_ E).inv)) :
    whiskerRightIso l.symm q ≪≫ γ ≪≫ whiskerLeftIso r t = squareOfIso i (x ≪≫ y.symm) := by
  subst ht
  have e : r ◁ t'.hom ≫ y.hom ▷ 𝟙 b = (readComp y t').hom := by
    simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, whisker_exchange]
  ext
  unfold Reads at h
  rw [← cancel_mono (y.hom ▷ 𝟙 b)]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [e, h]
  simp [readComp, squareOfIso]

/-- A regrouped end does not change which sides commute. -/
theorem core_legsRegroup {a b a' b' : Q} {x y : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'}
    {v v₂ : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {s : u ⟶ u₂} {t : v ⟶ v₂}
    (h : LegsComm n m s t) (c : x ≅ y) :
    LegsComm (n ≪≫ whiskerRightIso c v) (m ≪≫ whiskerRightIso c v₂) s t := by
  unfold LegsComm at h ⊢
  simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [reassoc_of% h, whisker_exchange]

/-- A square with trivial sides and a regrouped end. -/
theorem core_unitSquareRegroup {a b : Q} {q r r' : a ⟶ b} {u : a ⟶ a} (i : u ≅ 𝟙 a) (e : q ≅ r)
    (c : r ≅ r') : squareOfIso i e ≪≫ whiskerRightIso c (𝟙 b) = squareOfIso i (e ≪≫ c) := by
  ext
  simp [squareOfIso]

/-- A square with trivial sides, between identities. -/
theorem core_unitSquareSelf (G : D ⥤ᵖ Q) {p : D} {b : Q} {q q' : G.obj p ⟶ b}
    {n : G.map (𝟙 p) ≫ q' ≅ q ≫ 𝟙 b} {e : q' ≅ q} (h : n = squareOfIso (G.mapId p) e) :
    LegsComm n (squareOfIso (G.mapId p) e) (G.map₂ (Iso.refl (𝟙 p)).hom) (Iso.refl (𝟙 b)).hom := by
  subst h
  exact (LegsComm.refl _).of_eq (G.map₂_id _).symm rfl

/-- A comparison of two bracketings, followed by one of them. -/
theorem core_bracketing {a b c d : Q} {z w : a ⟶ d} {s : a ⟶ b} {v v' : b ⟶ d} {f : b ⟶ c}
    {g : c ⟶ d} (x : z ≅ (s ≫ f) ≫ g) (y : w ≅ s ≫ v) (i : v ≅ v') (μ : v' ≅ f ≫ g) :
    (((x ≪≫ (y ≪≫ whiskerLeftIso s (i ≪≫ μ) ≪≫ (α_ s f g).symm).symm) ≪≫ y) ≪≫
      whiskerLeftIso s i) ≪≫ whiskerLeftIso s μ ≪≫ (α_ s f g).symm = x := by
  ext
  simp

/-- Naturality squares of trivial 1-morphisms compose. -/
theorem core_unitNatComp {o o' : Q} {x : o ⟶ o'} {f g : o ⟶ o} {f' g' : o' ⟶ o'}
    {n : x ≫ f' ≅ f ≫ x} {n' : x ≫ g' ≅ g ≫ x} {r : f ≅ 𝟙 o} {r' : f' ≅ 𝟙 o'} {t : g ≅ 𝟙 o}
    {t' : g' ≅ 𝟙 o'}
    (h : SquareComm n (idNat x) r.hom r'.hom) (h' : SquareComm n' (idNat x) t.hom t'.hom) :
    SquareComm (pasteNat n n') (idNat x) (trivComp r t).hom (trivComp r' t').hom :=
  (h.whiskerRight n').comp ((SquareComm.leftUnitor_hom n').comp h')

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))
  (P Q R : HalfBraided (LinearModuleEnd.monoidal k A)) (G : LinearModuleEnd k A) (m : M)

/-- The square of an associator of half-braided endofunctors compares the two bracketings. -/
theorem actionSquare_sharpAssoc :
    actionSquare (sharp.map (L.assocHom.app ((P, Q), R))).hom G m =
      squareOfIso (G.1.mapId (R.obj.1.obj (Q.obj.1.obj (P.obj.1.obj m))))
        ((readTensorBraiding P (L.tensor.obj (Q, R)) G m ≪≫
            whiskerRightIso (readTensorBraiding Q R G (P.obj.1.obj m))
              (R.obj.1.map (Q.obj.1.map (sharpApp P G m)))) ≪≫
          (readTensorBraiding (L.tensor.obj (P, Q)) R G m ≪≫
            whiskerLeftIso (sharpApp R G (Q.obj.1.obj (P.obj.1.obj m)))
              (R.obj.1.map₂Iso (readTensorBraiding P Q G m) ≪≫
                R.obj.1.mapComp (sharpApp Q G (P.obj.1.obj m)) (Q.obj.1.map (sharpApp P G m))) ≪≫
            (α_ _ _ _).symm).symm) := by
  refine (comparisonSquare_sharpComparison (L.assocHom.app ((P, Q), R)) G m).trans ?_
  exact core_unitSquareOfReads (Q := M) (Iso.trans_refl _)
    (cellIso k A (TwoHalfBraiding.Hom.cell (L.assocHom.app ((P, Q), R)) G) m)
    (reads_endAssociatorCell L P Q R G m)

/-- Merging the last two of three half-braided endofunctors and then the first, at an object. -/
def readMergeFirst :
    ((OppEnd.monoidal k (evalModule k A)).tensorHom (sharpMerge L Q R) (𝟙 (sharpObj P)) ≫
        sharpMerge L P (L.tensor.obj (Q, R))).hom.trans.app m ≅
      𝟙 (R.obj.1.obj (Q.obj.1.obj (P.obj.1.obj m))) :=
  trivComp (OppEnd.readRight k (evalModule k A) (sharpMerge L Q R) (sharpObj P) m) (Iso.refl _)

/-- Merging the first two of three half-braided endofunctors and then the last, at an object. -/
def readMergeLast :
    ((OppEnd.monoidal k (evalModule k A)).assocApp (sharpObj R) (sharpObj Q) (sharpObj P) ≫
        (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 (sharpObj R)) (sharpMerge L P Q) ≫
          sharpMerge L (L.tensor.obj (P, Q)) R ≫
            sharp.map (L.assocHom.app ((P, Q), R))).hom.trans.app m ≅
      𝟙 (R.obj.1.obj (Q.obj.1.obj (P.obj.1.obj m))) :=
  λ_ _ ≪≫ trivComp (OppEnd.readLeft k (evalModule k A) (sharpObj R) (sharpMerge L P Q) m ≪≫
    R.obj.1.mapId _) (trivComp (Iso.refl _) (Iso.refl _))

/-- Merging the last two and then the first is compatible with the exchange. -/
theorem legsComm_mergeFirst :
    LegsComm (actionSquare ((OppEnd.monoidal k (evalModule k A)).tensorHom (sharpMerge L Q R)
        (𝟙 (sharpObj P)) ≫ sharpMerge L P (L.tensor.obj (Q, R))).hom G m)
      (squareOfIso (G.1.mapId (R.obj.1.obj (Q.obj.1.obj (P.obj.1.obj m))))
        (readTensorBraiding P (L.tensor.obj (Q, R)) G m ≪≫
            whiskerRightIso (readTensorBraiding Q R G (P.obj.1.obj m))
              (R.obj.1.map (Q.obj.1.map (sharpApp P G m)))))
      (G.1.map₂ (readMergeFirst L P Q R m).hom) (readMergeFirst L P Q R (G.1.obj m)).hom := by
  exact core_unitSquareComp (D := M) (Q := M) G.1.toPseudofunctor
    (actionSquare_comp ((OppEnd.monoidal k (evalModule k A)).tensorHom (sharpMerge L Q R)
      (𝟙 (sharpObj P))).hom (sharpMerge L P (L.tensor.obj (Q, R))).hom G m)
    (legsComm_sharpMerge_right L R Q (sharpObj P) G m)
    (core_unitSquareSelf (D := M) (Q := M) G.1.toPseudofunctor
      (actionSquare_sharpMerge L P (L.tensor.obj (Q, R)) G m))

/-- Merging the first two and then the last is compatible with the exchange. -/
theorem legsComm_mergeLast :
    LegsComm (actionSquare ((OppEnd.monoidal k (evalModule k A)).assocApp (sharpObj R) (sharpObj Q)
        (sharpObj P) ≫
        (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 (sharpObj R)) (sharpMerge L P Q) ≫
          sharpMerge L (L.tensor.obj (P, Q)) R ≫
            sharp.map (L.assocHom.app ((P, Q), R))).hom G m)
      (squareOfIso (G.1.mapId (R.obj.1.obj (Q.obj.1.obj (P.obj.1.obj m))))
        (readTensorBraiding P (L.tensor.obj (Q, R)) G m ≪≫
            whiskerRightIso (readTensorBraiding Q R G (P.obj.1.obj m))
              (R.obj.1.map (Q.obj.1.map (sharpApp P G m)))))
      (G.1.map₂ (readMergeLast L P Q R m).hom) (readMergeLast L P Q R (G.1.obj m)).hom := by
  have h₁ := core_unitSquareComp (D := M) (Q := M) G.1.toPseudofunctor
    (actionSquare_comp (sharpMerge L (L.tensor.obj (P, Q)) R).hom
      (sharp.map (L.assocHom.app ((P, Q), R))).hom G m)
    (core_unitSquareSelf (D := M) (Q := M) G.1.toPseudofunctor
      (actionSquare_sharpMerge L (L.tensor.obj (P, Q)) R G m))
    (core_unitSquareSelf (D := M) (Q := M) G.1.toPseudofunctor
      (actionSquare_sharpAssoc L P Q R G m))
  have h₂ := core_unitSquareComp (D := M) (Q := M) G.1.toPseudofunctor
    (actionSquare_comp ((OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 (sharpObj R))
      (sharpMerge L P Q)).hom ((sharpMerge L (L.tensor.obj (P, Q)) R).hom ≫
      (sharp.map (L.assocHom.app ((P, Q), R))).hom) G m)
    (legsComm_sharpMerge_left L Q P (sharpObj R) G m) h₁
  have h₃ := actionSquare_assocInv_comp (sharpFunctor P) (sharpFunctor Q) (sharpFunctor R)
    (((OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 (sharpObj R))
      (sharpMerge L P Q)).hom ≫ (sharpMerge L (L.tensor.obj (P, Q)) R).hom ≫
      (sharp.map (L.assocHom.app ((P, Q), R))).hom) G m
  have h₄ := h₃.comp (core_legsRegroup (Q := M) h₂ _)
  refine core_legsCongr (Q := M) h₄ ?_ (G.1.map₂_comp _ _).symm rfl
  exact (core_unitSquareRegroup (Q := M) _ _ _).trans
    (congrArg (squareOfIso (E := M) _) (core_bracketing (Q := M) _ _ _ _))

/-- Merging the last two and then the first is natural in the object. -/
theorem squareComm_mergeFirst {m m' : M} (x : m ⟶ m') :
    SquareComm (((OppEnd.monoidal k (evalModule k A)).tensorHom (sharpMerge L Q R)
        (𝟙 (sharpObj P)) ≫ sharpMerge L P (L.tensor.obj (Q, R))).hom.trans.naturality x)
      (idNat (R.obj.1.map (Q.obj.1.map (P.obj.1.map x)))) (readMergeFirst L P Q R m).hom
      (readMergeFirst L P Q R m').hom :=
  core_unitNatComp (Q := M) (squareComm_readRight k (evalModule k A) (sharpMerge L Q R)
    (sharpObj P) x) (SquareComm.refl (B := M) _)

/-- Merging the first two and then the last is natural in the object. -/
theorem squareComm_mergeLast {m m' : M} (x : m ⟶ m') :
    SquareComm (((OppEnd.monoidal k (evalModule k A)).assocApp (sharpObj R) (sharpObj Q)
        (sharpObj P) ≫
        (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 (sharpObj R)) (sharpMerge L P Q) ≫
          sharpMerge L (L.tensor.obj (P, Q)) R ≫
            sharp.map (L.assocHom.app ((P, Q), R))).hom.trans.naturality x)
      (idNat (R.obj.1.map (Q.obj.1.map (P.obj.1.map x)))) (readMergeLast L P Q R m).hom
      (readMergeLast L P Q R m').hom :=
  (SquareComm.leftUnitor_hom (C := M) _).comp (core_unitNatComp (Q := M)
    ((squareComm_readLeft k (evalModule k A) (sharpObj R) (sharpMerge L P Q) x).comp
      (SquareComm.mapId_hom (C := M) (D := M) R.obj.1.toPseudofunctor
        (Q.obj.1.map (P.obj.1.map x))))
    (core_unitNatComp (Q := M) (t := Iso.refl _) (t' := Iso.refl _) (r := Iso.refl _)
      (r' := Iso.refl _) (SquareComm.refl (B := M) _) (SquareComm.refl (B := M) _)))

/-- **Merging is associative.** -/
def mergeAssoc :
    (OppEnd.monoidal k (evalModule k A)).tensorHom (sharpMerge L Q R) (𝟙 (sharpObj P)) ≫
        sharpMerge L P (L.tensor.obj (Q, R)) ≅
      (OppEnd.monoidal k (evalModule k A)).assocApp (sharpObj R) (sharpObj Q) (sharpObj P) ≫
        (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 (sharpObj R)) (sharpMerge L P Q) ≫
          sharpMerge L (L.tensor.obj (P, Q)) R ≫ sharp.map (L.assocHom.app ((P, Q), R)) :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk (Pseudofunctor.StrongTrans.isoMk
    (fun m ↦ readMergeFirst L P Q R m ≪≫ (readMergeLast L P Q R m).symm)
    fun x ↦ (squareComm_mergeFirst L P Q R x).comp (SquareComm.inv (C := M) _ _
      (squareComm_mergeLast L P Q R x)))
    ((isModuleModification_iff _).2 fun G m ↦ ((legsComm_mergeFirst L P Q R G m).comp
      (LegsComm.inv (B := M) (G.1.map₂Iso (readMergeLast L P Q R m))
        (readMergeLast L P Q R (G.1.obj m)) (legsComm_mergeLast L P Q R G m))).of_eq
          (G.1.map₂_comp _ _).symm rfl))

end FurtherProofs.EmergentFermions

end
