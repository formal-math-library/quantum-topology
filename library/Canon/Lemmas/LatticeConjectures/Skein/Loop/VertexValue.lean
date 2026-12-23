/-
The value of arches beside a coupon, layered lanes and caps, one layer above the other.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.LayeredLanes
import Canon.Lemmas.LatticeConjectures.Skein.Loop.PlanarArches

/-!
# The value of the layers at a vertex

Arches of two sheets beside a coupon, below layered lanes, below caps: the value is the coupon,
beside which the pair of cups of the two words is created, then the value of the lanes and that of
the caps.

## Main results

* `LatticeConjectures.Skein.presentedVal_tensor_eq`: cups beside a coupon are created beside it.
* `LatticeConjectures.Skein.presentedVal_layers`: the value of the three layers.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped CategoryTheory.Prod
open Functor.LaxMonoidal (ε)
open LatticeConjectures.Skein.LabelledLanes LatticeConjectures.Modular

universe w v u

noncomputable section

namespace LatticeConjectures.Skein

variable {ι : Type w}

/-- The bracketed row of a word: nested to the right, with a unit at the end. -/
def listTree : List ι → FreeMonoidalCategory ι
  | [] => .unit
  | a :: l => (FreeMonoidalCategory.of a).tensor (listTree l)

/-- The labels of the row of a word are the word. -/
theorem labels_listTree : ∀ l : List ι, labels (listTree l) = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (labels_listTree l)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (pt : ι → C × Bool)

/-- The two forms of the object of a signed colour agree. -/
theorem signedObj_eq (q : C × Bool) :
    TangleB.RibbonCat.signedObj q = RibbonDiagramB.signedObj q := by
  obtain ⟨X, _ | _⟩ := q <;> rfl

/-- The product of a word of signed points is the object of its row. -/
def treeIso : ∀ l : List ι,
    wordObj (fun a => TangleB.RibbonCat.signedObj (pt a)) l ≅ labelObj pt (listTree l)
  | [] => Iso.refl (𝟙_ C)
  | a :: l => eqToIso (signedObj_eq (pt a)) ⊗ᵢ treeIso l

/-- The rebracketing that puts a point in front of a split word. -/
theorem rowMap_id_tensor_assoc_inv {A B X Y : FreeMonoidalCategory (C × Bool)}
    (s : B ⟶ X ⊗ Y) :
    RibbonDiagramB.rowMap ((𝟙 A ⊗ₘ s) ≫ (α_ A X Y).inv) =
      (𝟙 (RibbonDiagramB.obj A) ⊗ₘ RibbonDiagramB.rowMap s :
        RibbonDiagramB.obj A ⊗ RibbonDiagramB.obj B ⟶
          RibbonDiagramB.obj A ⊗ (RibbonDiagramB.obj X ⊗ RibbonDiagramB.obj Y)) ≫
        (α_ _ _ _).inv := by
  rw [RibbonDiagramB.rowMap_comp, RibbonDiagramB.rowMap_tensor, RibbonDiagramB.rowMap_id]
  rfl

/-- Splitting a word is a rebracketing of its row. -/
theorem appendIso_comp_treeIso : ∀ l m : List ι,
    ∃ s : labelRow pt (listTree (l ++ m)) ⟶ labelRow pt ((listTree l).tensor (listTree m)),
      (treeIso pt (l ++ m)).hom ≫ RibbonDiagramB.rowMap s =
        (appendIso _ l m).hom ≫ ((treeIso pt l).hom ⊗ₘ (treeIso pt m).hom)
  | [], m => ⟨(λ_ (labelRow pt (listTree m))).inv, by
      change (treeIso pt m).hom ≫ (λ_ (labelObj pt (listTree m))).inv =
        (λ_ _).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (treeIso pt m).hom)
      rw [id_tensorHom, leftUnitor_inv_naturality]⟩
  | a :: l, m => by
      obtain ⟨s, hs⟩ := appendIso_comp_treeIso l m
      refine ⟨(𝟙 (labelRow pt (.of a)) ⊗ₘ s) ≫ (α_ (labelRow pt (.of a))
        (labelRow pt (listTree l)) (labelRow pt (listTree m))).inv, ?_⟩
      refine (congrArg ((treeIso pt (a :: l ++ m)).hom ≫ ·) (rowMap_id_tensor_assoc_inv s)).trans ?_
      have key : ∀ {A A' P R Q S X Y : C} (e : A' ⟶ A) (T : P ⟶ R) (r : R ⟶ X ⊗ Y)
          (p : P ⟶ Q ⊗ S) (x : Q ⟶ X) (y : S ⟶ Y), T ≫ r = p ≫ (x ⊗ₘ y) →
          (e ⊗ₘ T) ≫ (𝟙 A ⊗ₘ r) ≫ (α_ A X Y).inv =
            (A' ◁ p ≫ (α_ A' Q S).inv) ≫ ((e ⊗ₘ x) ⊗ₘ y) := by
        intros A A' P R Q S X Y e T r p x y h
        rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, h, Category.assoc,
          ← associator_inv_naturality, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          Category.id_comp]
      exact key _ _ _ _ _ _ hs

/-- The comparisons of the product of a word with its right nested products agree. -/
theorem tensorListIso_inv_eq : ∀ (l : List ι)
    (h : RibbonDiagramB.endObjs (labelRow pt (listTree l)) =
      (l.map pt).map TangleB.RibbonCat.signedObj),
    eqToHom (wordObj_eq_listObj TangleB.RibbonCat.signedObj pt l) ≫
        (tensorListIso TangleB.RibbonCat.signedObj (l.map pt)).inv =
      (treeIso pt l).hom ≫ (RibbonDiagramB.rowIso (labelRow pt (listTree l))).inv ≫
        eqToHom (congrArg tensorList h)
  | [], h => by
      exact ((Category.id_comp _).trans (Category.id_comp _).symm).trans
        (congrArg (_ ≫ ·) (Category.id_comp _).symm)
  | a :: l, h => by
      have hl : RibbonDiagramB.endObjs (labelRow pt (listTree l)) =
          (l.map pt).map TangleB.RibbonCat.signedObj := (List.cons.inj h).2
      have ih := tensorListIso_inv_eq l hl
      cases l with
      | nil =>
        have key : ∀ {X Y : C} (e : Y = X) (h : X = Y),
            𝟙 (Y ⊗ 𝟙_ C) ≫ (Y ◁ 𝟙 (𝟙_ C) ≫ (ρ_ Y).hom) =
              (eqToHom e ⊗ₘ 𝟙 (𝟙_ C)) ≫ ((𝟙 X ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ X).hom) ≫ eqToHom h := by
          rintro X _ rfl h
          simp
        exact key (signedObj_eq (pt a)) (signedObj_eq (pt a)).symm
      | cons b l =>
        have key : ∀ {X Y P Q R S S' : C} (e : Y = X) (el : P = Q) (t : Q ⟶ S) (T : P ⟶ R)
            (r : R ⟶ S') (hS : S' = S) (h : X ⊗ S' = Y ⊗ S),
            eqToHom el ≫ t = T ≫ r ≫ eqToHom hS →
            eqToHom (congrArg (Y ⊗ ·) el) ≫ (Y ◁ t ≫ 𝟙 _) =
              (eqToHom e ⊗ₘ T) ≫ ((𝟙 X ⊗ₘ r) ≫ 𝟙 _) ≫ eqToHom h := by
          intros X Y P Q R S S' e el t T r hS h ht
          subst e el hS
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at ht ⊢
          rw [ht, tensorHom_comp_tensorHom, Category.comp_id, id_tensorHom]
        exact key (signedObj_eq (pt a)) _ _ _ _ (congrArg tensorList hl) _ ih

/-- The rebracketing of a row and the comparison of the two products of a word agree. -/
theorem evalObjIso_inv_eq {B : Boundary C} {P : ι → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    {l : List ι} (hl : B.pointList = l.map P)
    (h : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      (labelRow (fun a => ((P a).2.2.1, (P a).2.2.2)) (listTree l)))
    (e : wordObj (fun a => TangleB.RibbonCat.signedObj ((P a).2.2.1, (P a).2.2.2)) l =
      Autonomous.listObj TangleB.RibbonCat.signedObj B.colWord) :
    eqToHom e ≫ B.evalObjIso.inv =
      (treeIso (fun a => ((P a).2.2.1, (P a).2.2.2)) l).hom ≫ (rowComparison B _ h).inv := by
  have hw : B.colWord = l.map fun a => ((P a).2.2.1, (P a).2.2.2) := by
    rw [Boundary.colWord, hl, List.map_map]
    rfl
  have key : ∀ (w : List (C × Bool)) (hw : w = B.colWord)
      (e' : Autonomous.listObj TangleB.RibbonCat.signedObj w =
        Autonomous.listObj TangleB.RibbonCat.signedObj B.colWord),
      eqToHom e' ≫ B.evalObjIso.inv =
        (tensorListIso TangleB.RibbonCat.signedObj w).inv ≫
          eqToHom (congrArg tensorList (hw ▸ B.map_ptObj_pointList.symm)) := by
    rintro _ rfl e'
    simp [Boundary.evalObjIso]
  have e₁ := wordObj_eq_listObj TangleB.RibbonCat.signedObj
    (fun a => ((P a).2.2.1, (P a).2.2.2)) l
  rw [← eqToHom_trans e₁ (e₁.symm.trans e), Category.assoc, key _ hw.symm, ← Category.assoc,
    tensorListIso_inv_eq _ l ((h.symm.trans B.map_ptObj_pointList).trans (by rw [hw]))]
  simp [rowComparison]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

omit [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The pair of cups, as one morphism to the product of the two sheets. -/
theorem ε_comp_map_pair {X Y : C} (f : 𝟙_ C ⟶ X) (g : 𝟙_ C ⟶ Y) :
    ε (tensor C) ≫ (tensor C).map (X := 𝟙_ (C × C)) (Y := (X, Y)) (f ×ₘ g) =
      (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) :=
  rfl

variable {pt}

/-- A diagram from nothing beside another gives the first value created beside the second. -/
theorem presentedVal_tensor_eq {BA BB : Boundary C} (hA : BA.IsCentred) (hB : BB.IsCentred)
    {DA : Diagram Boundary.empty BA} {DB : Diagram Boundary.empty BB}
    {H : Diagram (Boundary.empty.tensor Boundary.empty) (BA.tensor BB)} (hT : DA.IsTensor DB H)
    {WA WB : FreeMonoidalCategory ι}
    (eA : BA.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (labelRow pt WA))
    (eB : BB.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (labelRow pt WB))
    (eAB : (BA.tensor BB).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow pt (WA.tensor WB)))
    {u : 𝟙_ C ⟶ labelObj pt WA} {φ : 𝟙_ C ⟶ labelObj pt WB}
    (hu : DA.presentedVal hθ Boundary.isCentred_empty hA =
      eqToHom Boundary.evalObj_empty ≫ u ≫ (rowComparison BA _ eA).inv)
    (hφ : DB.presentedVal hθ Boundary.isCentred_empty hB =
      eqToHom Boundary.evalObj_empty ≫ φ ≫ (rowComparison BB _ eB).inv) :
    H.presentedVal hθ (Boundary.isCentred_empty.tensor Boundary.isCentred_empty) (hA.tensor hB) =
      eqToHom ((Boundary.evalObj_empty_tensor _).trans Boundary.evalObj_empty) ≫ φ ≫
        (λ_ (labelObj pt WB)).inv ≫ u ▷ labelObj pt WB ≫
          (rowComparison (BA.tensor BB) (labelRow pt (WA.tensor WB)) eAB).inv := by
  have : MonoidalLinear ℤ C :=
    ⟨fun X _ _ r f => (tensorLeft X).map_zsmul, fun r _ _ f X => (tensorRight X).map_zsmul⟩
  rw [hT.presentedVal_eq ℤ hθ Boundary.isCentred_empty hA Boundary.isCentred_empty hB, hu, hφ]
  have key : ∀ {E EE P Q PQ A B : C} (e : E = 𝟙_ C) (T : E ⊗ E ≅ EE) (et : EE = E)
      (T' : P ⊗ Q ≅ PQ) (a : P ≅ A) (b : Q ≅ B) (R : PQ ≅ A ⊗ B) (u : 𝟙_ C ⟶ A)
      (φ : 𝟙_ C ⟶ B) (e₀ : EE = 𝟙_ C),
      eqToHom e.symm ▷ E ≫ T.hom ≫ eqToHom et = (λ_ E).hom →
      T'.hom ≫ R.hom = (a.hom ⊗ₘ b.hom) →
      T.inv ≫ ((eqToHom e ≫ u ≫ a.inv) ⊗ₘ (eqToHom e ≫ φ ≫ b.inv)) ≫ T'.hom =
        eqToHom e₀ ≫ φ ≫ (λ_ B).inv ≫ u ▷ B ≫ R.inv := by
    intros E EE P Q PQ A B e T et T' a b R u φ e₀ hT0 hR
    subst e et
    simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id] at hT0 ⊢
    obtain rfl : T = λ_ (𝟙_ C) := Iso.ext hT0
    rw [(Iso.eq_comp_inv R).2 hR, tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Iso.inv_hom_id, Category.comp_id, Category.comp_id, tensorHom_def',
      Category.assoc, leftUnitor_inv_naturality_assoc]
  exact key _ _ (Boundary.evalObj_empty_tensor _) _ _ _ _ _ _ _
    (Boundary.evalObjTensor_empty_left _) (evalObjTensor_comp_rowComparison eA eB eAB)

/-- **The three layers.** Cups of two sheets beside a coupon `φ`, then layered lanes with the
value `f`, then a layer with the value `κ`. -/
theorem presentedVal_layers {k : ℕ} {BA BC X Z : Boundary C} (hA : BA.IsCentred)
    (hC : BC.IsCentred) (hX : X.IsCentred) (hZ : Z.IsCentred)
    {DA : Diagram Boundary.empty BA} {DC : Diagram Boundary.empty BC}
    {D₁ : Diagram (Boundary.empty.tensor Boundary.empty) (BA.tensor BC)}
    {D₂ : Diagram (BA.tensor BC) X} {D₃ : Diagram X Z}
    {D₁₂ : Diagram (Boundary.empty.tensor Boundary.empty) X}
    {H : Diagram (Boundary.empty.tensor Boundary.empty) Z}
    (h₁ : DA.IsTensor DC D₁) (h₁₂ : D₁.IsStack D₂ D₁₂) (h₃ : D₁₂.IsStack D₃ H)
    {PB PT WC W' : FreeMonoidalCategory ι}
    (eA : BA.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (labelRow pt (PB.tensor PT)))
    (eC : BC.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (labelRow pt WC))
    {nB : 𝟙_ C ⟶ labelObj pt PB} {nT : 𝟙_ C ⟶ labelObj pt PT} {φ : 𝟙_ C ⟶ labelObj pt WC}
    (hu : DA.presentedVal hθ Boundary.isCentred_empty hA = eqToHom Boundary.evalObj_empty ≫
      ((λ_ (𝟙_ C)).inv ≫ (nB ⊗ₘ nT)) ≫ (rowComparison BA _ eA).inv)
    (hφ : DC.presentedVal hθ Boundary.isCentred_empty hC =
      eqToHom Boundary.evalObj_empty ≫ φ ≫ (rowComparison BC _ eC).inv)
    {rank : ι → ℝ} {f : labelObj pt ((PB.tensor PT).tensor WC) ⟶ labelObj pt W'}
    (hf : IsLaneValue pt hθ rank ((PB.tensor PT).tensor WC) W' f)
    (hnd : ((labels ((PB.tensor PT).tensor WC)).map rank).Nodup) {L : Lanes k}
    {lab : Fin k → ι} (hL₀ : HasLabels L lab 0 ((PB.tensor PT).tensor WC))
    (hL₁ : HasLabels L lab 1 W') (hlay : L.Layered (rank ∘ lab))
    (hXp : (BA.tensor BC).pts = ((labelTracks pt L lab).boundary 0).pts)
    (hYp : X.pts = ((labelTracks pt L lab).boundary 1).pts)
    (hD₂ : D₂.figure = (labelTracks pt L lab).figure)
    (eX : X.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (labelRow pt W'))
    {κ : labelObj pt W' ⟶ Z.evalObj}
    (hκ : D₃.presentedVal hθ hX hZ = (rowComparison X _ eX).hom ≫ κ) :
    H.presentedVal hθ (Boundary.isCentred_empty.tensor Boundary.isCentred_empty) hZ =
      eqToHom ((Boundary.evalObj_empty_tensor _).trans Boundary.evalObj_empty) ≫ φ ≫
        create (q := (labelObj pt PB, labelObj pt PT)) (nB ×ₘ nT) (labelObj pt WC) ≫ f ≫ κ := by
  have eAC : (BA.tensor BC).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow pt ((PB.tensor PT).tensor WC)) := by
    rw [Boundary.map_ptObj_pointList_tensor, eA, eC]
    rfl
  have hE := (Boundary.isCentred_empty (C := C)).tensor Boundary.isCentred_empty
  rw [h₃.presentedVal_eq hθ hE hX hZ, h₁₂.presentedVal_eq hθ hE (hA.tensor hC) hX,
    presentedVal_tensor_eq hθ hA hC h₁ eA eC eAC hu hφ,
    hf.presentedVal_eq hnd hL₀ hL₁ hlay (hA.tensor hC) hX hXp hYp eAC eX hD₂, hκ, create,
    ε_comp_map_pair]
  simp only [Category.assoc]
  erw [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  rfl

end LatticeConjectures.Skein
