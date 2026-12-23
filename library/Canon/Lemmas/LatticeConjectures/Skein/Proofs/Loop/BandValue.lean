/-
The value of the caps of an edge on a word of points.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.BandDiagrams
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Words

/-!
# The value of the lanes of an edge on a word of points

The bottom row of a bent box is the product of the word of points that its lanes show and of the
word of their partners in the opposite order. Read in this way, the value of the diagram of the
lanes is the nested caps of the word.

## Main definitions

* `LatticeConjectures.Skein.rowPoints`: a row as the product of a word of points.

## Main results

* `LatticeConjectures.Skein.BendProfile.exists_capsDiagram_word`: the lanes of an edge, as a
  diagram whose value is the nested caps of any word of points with their signed colours.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Filter RibbonGraphB RibbonDiagramB
open LatticeConjectures.Modular
open scoped ContDiff

universe w v u t t'

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [RightRigidCategory C] in
/-- Splitting a word is splitting the product of its image. -/
theorem eqToHom_comp_appIso {α β : Type*} (o : β → C) (g : α → β) : ∀ (l m : List α)
    (e : wordObj (fun a => o (g a)) (l ++ m) = Autonomous.listObj o (l.map g ++ m.map g)),
    eqToHom e ≫ (Autonomous.appIso o (l.map g) (m.map g)).hom =
      (appendIso (fun a => o (g a)) l m).hom ≫
        (eqToHom (wordObj_eq_listObj o g l) ⊗ₘ eqToHom (wordObj_eq_listObj o g m))
  | [], m, e => by
    have key : ∀ {X Y : C} (h : X = Y),
        eqToHom h ≫ (λ_ Y).inv = (λ_ X).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ eqToHom h) := by
      rintro X _ rfl
      simp
    exact key (wordObj_eq_listObj o g m)
  | a :: l, m, e => by
    have e' : wordObj (fun a => o (g a)) (l ++ m) = Autonomous.listObj o (l.map g ++ m.map g) :=
      (wordObj_eq_listObj o g (l ++ m)).trans (congrArg _ List.map_append)
    have key : ∀ {A X X' P P' Q Q' : C} (hX : X = X') (hP : P = P') (hQ : Q = Q')
        (f : X' ⟶ P' ⊗ Q') (f' : X ⟶ P ⊗ Q) (hA : A ⊗ P = A ⊗ P'),
        eqToHom hX ≫ f = f' ≫ (eqToHom hP ⊗ₘ eqToHom hQ) →
        ∀ (h : A ⊗ X = A ⊗ X'), eqToHom h ≫ A ◁ f ≫ (α_ A P' Q').inv =
          (A ◁ f' ≫ (α_ A P Q).inv) ≫ (eqToHom hA ⊗ₘ eqToHom hQ) := by
      rintro A X _ P _ Q _ rfl rfl rfl f f' hA hf h
      simp only [eqToHom_refl, id_tensorHom_id, Category.comp_id, Category.id_comp] at hf ⊢
      rw [hf]
    exact key e' (wordObj_eq_listObj o g l) (wordObj_eq_listObj o g m) _ _ _
      (eqToHom_comp_appIso o g l m e') _

variable {M : Type t} (S : M → C) {α : Type*} {pt : α → M × Bool}

/-- Words that show the same signed colours have the same object. -/
theorem wordObj_signed_eq
    {S : M → C} {M' : Type*} {S' : M' → C} {α' : Type*} {pt' : α' → M' × Bool}
    {w : List α} {w' : List α'}
    (h : w.map (fun a => (S (pt a).1, (pt a).2)) = w'.map fun x => (S' (pt' x).1, (pt' x).2)) :
    wordObj (fun a => pointColour S (pt a)) w = wordObj (fun x => pointColour S' (pt' x)) w' :=
  (wordObj_eq_listObj TangleB.RibbonCat.signedObj (fun a => (S (pt a).1, (pt a).2)) w).trans
    ((congrArg (Autonomous.listObj TangleB.RibbonCat.signedObj) h).trans
      (wordObj_eq_listObj TangleB.RibbonCat.signedObj (fun x => (S' (pt' x).1, (pt' x).2)) w').symm)

/-- A row as the product of a word of points that shows its entries. -/
def rowPoints {X : FreeMonoidalCategory (C × Bool)} {w : List α}
    (h : ends X = w.map fun a => (S (pt a).1, (pt a).2)) :
    obj X ≅ wordObj (fun a => pointColour S (pt a)) w :=
  rowListIso X ≪≫ eqToIso ((congrArg (Autonomous.listObj TangleB.RibbonCat.signedObj) h).trans
    (wordObj_eq_listObj TangleB.RibbonCat.signedObj (fun a => (S (pt a).1, (pt a).2)) w).symm)

/-- The evaluation of a row, read on a word of points that shows it. -/
theorem rowEval_comp_rowPoints {X : FreeMonoidalCategory (C × Bool)} {w : List α}
    (h : ends X = w.map fun a => (S (pt a).1, (pt a).2))
    (e : Autonomous.listObj TangleB.RibbonCat.signedObj (boundary X).colWord =
      wordObj (fun a => pointColour S (pt a)) w) :
    (rowEval X).hom ≫ (rowPoints S h).hom = (boundary X).evalObjIso.hom ≫ eqToHom e := by
  rw [rowPoints, Iso.trans_hom, ← Category.assoc, ← evalObjIso_comp_castIso]
  simp [Autonomous.castIso]

/-- **The evaluation of two rows side by side, read on two words of points.** -/
theorem rowEval_tensor_comp_rowPoints {X Y : FreeMonoidalCategory (C × Bool)} {w w' : List α}
    (h : ends X = w.map fun a => (S (pt a).1, (pt a).2))
    (h' : ends Y = w'.map fun a => (S (pt a).1, (pt a).2))
    (e : Autonomous.listObj TangleB.RibbonCat.signedObj (boundary (X.tensor Y)).colWord =
      wordObj (fun a => pointColour S (pt a)) (w ++ w')) :
    (rowEval (X.tensor Y)).hom ≫
        ((rowPoints S h).hom ⊗ₘ (rowPoints S h').hom :
          obj X ⊗ obj Y ⟶ wordObj (fun a => pointColour S (pt a)) w ⊗
            wordObj (fun a => pointColour S (pt a)) w') =
      (boundary (X.tensor Y)).evalObjIso.hom ≫ eqToHom e ≫ (appendIso _ w w').hom := by
  have key : ∀ {EX EY E OX OY LX LY L W WX WY : C} (T : EX ⊗ EY ≅ E) (R : E ⟶ OX ⊗ OY)
      (RX : EX ⟶ OX) (RY : EY ⟶ OY) (pX : OX ⟶ WX) (pY : OY ⟶ WY) (I : E ⟶ L) (IX : EX ⟶ LX)
      (IY : EY ⟶ LY) (P : L ⟶ LX ⊗ LY) (qX : LX ⟶ WX) (qY : LY ⟶ WY) (p : L ⟶ W)
      (ap : W ⟶ WX ⊗ WY), T.hom ≫ R = RX ⊗ₘ RY → T.hom ≫ I ≫ P = IX ⊗ₘ IY →
      RX ≫ pX = IX ≫ qX → RY ≫ pY = IY ≫ qY → P ≫ (qX ⊗ₘ qY) = p ≫ ap →
      R ≫ (pX ⊗ₘ pY) = I ≫ p ≫ ap := by
    intro EX EY E OX OY LX LY L W WX WY T R RX RY pX pY I IX IY P qX qY p ap hR hI hX hY hP
    rw [← cancel_epi T.hom, reassoc_of% hR, tensorHom_comp_tensorHom, hX, hY, ← hP,
      ← tensorHom_comp_tensorHom, ← hI]
    simp only [Category.assoc]
  have hX : Autonomous.listObj TangleB.RibbonCat.signedObj (boundary X).colWord =
      wordObj (fun a => pointColour S (pt a)) w :=
    (congrArg _ ((colWord_boundary X).trans h)).trans (wordObj_eq_listObj _ _ w).symm
  have hY : Autonomous.listObj TangleB.RibbonCat.signedObj (boundary Y).colWord =
      wordObj (fun a => pointColour S (pt a)) w' :=
    (congrArg _ ((colWord_boundary Y).trans h')).trans (wordObj_eq_listObj _ _ w').symm
  have hsplit : ∀ {a b v : List (C × Bool)} (hv : v = a ++ b)
      (ha : a = w.map fun a => (S (pt a).1, (pt a).2))
      (hb : b = w'.map fun a => (S (pt a).1, (pt a).2))
      (p : Autonomous.listObj TangleB.RibbonCat.signedObj v =
        wordObj (fun a => pointColour S (pt a)) (w ++ w'))
      (q : Autonomous.listObj TangleB.RibbonCat.signedObj a =
        wordObj (fun a => pointColour S (pt a)) w)
      (r : Autonomous.listObj TangleB.RibbonCat.signedObj b =
        wordObj (fun a => pointColour S (pt a)) w'),
      ((Autonomous.castIso TangleB.RibbonCat.signedObj hv).hom ≫
          (Autonomous.appIso TangleB.RibbonCat.signedObj a b).hom) ≫ (eqToHom q ⊗ₘ eqToHom r) =
        eqToHom p ≫ (appendIso _ w w').hom := by
    intro a b v hv ha hb p q r
    subst hv ha hb
    have e₀ := eqToHom_comp_appIso TangleB.RibbonCat.signedObj
      (fun a => (S (pt a).1, (pt a).2)) w w' p.symm
    have key : ∀ {L W A B A' B' : C} (p : L = W) (q : A = A') (r : B = B') (f : L ⟶ A ⊗ B)
        (g : W ⟶ A' ⊗ B'), eqToHom p.symm ≫ f = g ≫ (eqToHom q.symm ⊗ₘ eqToHom r.symm) →
        (𝟙 L ≫ f) ≫ (eqToHom q ⊗ₘ eqToHom r) = eqToHom p ≫ g := by
      rintro L _ A B _ _ rfl rfl rfl f g e
      simp only [eqToHom_refl, id_tensorHom_id, Category.comp_id, Category.id_comp] at e ⊢
      exact e
    exact key p q r _ _ e₀
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ (evalObjTensor_comp_rowEval X Y)
    (Boundary.evalObjIso_tensor (boundary X) (boundary Y))
    (rowEval_comp_rowPoints S h hX) (rowEval_comp_rowPoints S h' hY)
    (hsplit (Boundary.colWord_tensor _ _) ((colWord_boundary X).trans h)
      ((colWord_boundary Y).trans h') e hX hY)

variable {S} [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {σ : α → α}

/-- The cap of two points depends only on their signed colour. -/
theorem capEval_heq_signed {M' : Type*} {S' : M' → C} {α' : Type*} {pt' : α' → M' × Bool}
    {σ' : α' → α'} (hσ : ∀ a, pt (σ a) = opposite (pt a))
    (hσ' : ∀ x, pt' (σ' x) = opposite (pt' x)) {a : α} {x : α'}
    (h : (S (pt a).1, (pt a).2) = (S' (pt' x).1, (pt' x).2)) :
    HEq (capEval (pointCap θ S) hσ a) (capEval (pointCap θ S') hσ' x) := by
  have key : ∀ (p q : M × Bool) (p' q' : M' × Bool) (e : q = opposite p) (e' : q' = opposite p'),
      (S p.1, p.2) = (S' p'.1, p'.2) →
      HEq (pointColour S p ◁ eqToHom (congrArg (pointColour S) e) ≫ pointCap θ S p)
        (pointColour S' p' ◁ eqToHom (congrArg (pointColour S') e') ≫ pointCap θ S' p') := by
    rintro ⟨s, b⟩ _ ⟨s', b'⟩ _ rfl rfl h
    obtain ⟨hs, hb⟩ := Prod.ext_iff.1 h
    dsimp only at hs hb
    subst hb
    simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    cases b
    · change HEq (ε_ (S s) (S s)ᘁ) (ε_ (S' s') (S' s')ᘁ)
      rw [hs]
    · change HEq (ModifiedTrace.twistedEvaluation θ (S s))
          (ModifiedTrace.twistedEvaluation θ (S' s'))
      rw [hs]
  exact key _ _ _ _ (hσ a) (hσ' x) h

/-- **Nested caps depend only on the signed colours of their points.** -/
theorem nestedEval_heq_signed {M' : Type*} {S' : M' → C} {α' : Type*} {pt' : α' → M' × Bool}
    {σ' : α' → α'} (hσ : ∀ a, pt (σ a) = opposite (pt a))
    (hσ' : ∀ x, pt' (σ' x) = opposite (pt' x)) : ∀ (w : List α) (w' : List α') (acc : List α)
    (acc' : List α'),
    w.map (fun a => (S (pt a).1, (pt a).2)) = w'.map (fun x => (S' (pt' x).1, (pt' x).2)) →
    acc.map (fun a => (S (pt a).1, (pt a).2)) = acc'.map (fun x => (S' (pt' x).1, (pt' x).2)) →
    HEq (nestedEval (pointCap θ S) hσ w acc) (nestedEval (pointCap θ S') hσ' w' acc')
  | [], [], acc, acc', _, ha => by
    have key : ∀ {X Y : C}, X = Y → HEq (λ_ X).hom (λ_ Y).hom := by
      rintro X _ rfl
      rfl
    exact key (wordObj_signed_eq ha)
  | a :: w, x :: w', acc, acc', hw, ha => by
    obtain ⟨h₁, h₂⟩ := List.cons.inj hw
    have hop : ∀ (p : M × Bool) (p' : M' × Bool), (S p.1, p.2) = (S' p'.1, p'.2) →
        (S (opposite p).1, (opposite p).2) = (S' (opposite p').1, (opposite p').2) := by
      rintro ⟨s, b⟩ ⟨s', b'⟩ h
      simp only [Prod.mk.injEq] at h
      simp [h.1, h.2]
    have hσa : (S (pt (σ a)).1, (pt (σ a)).2) = (S' (pt' (σ' x)).1, (pt' (σ' x)).2) := by
      rw [hσ, hσ']
      exact hop _ _ h₁
    have hacc : (σ a :: acc).map (fun a => (S (pt a).1, (pt a).2)) =
        (σ' x :: acc').map (fun x => (S' (pt' x).1, (pt' x).2)) := by
      rw [List.map_cons, List.map_cons, hσa, ha]
    have hr : ((w.map σ).reverseAux (σ a :: acc)).map (fun a => (S (pt a).1, (pt a).2)) =
        ((w'.map σ').reverseAux (σ' x :: acc')).map (fun x => (S' (pt' x).1, (pt' x).2)) := by
      have hm : (w.map σ).map (fun a => (S (pt a).1, (pt a).2)) =
          (w'.map σ').map (fun x => (S' (pt' x).1, (pt' x).2)) := by
        have := congrArg (List.map fun q : C × Bool => (q.1, !q.2)) h₂
        simpa [List.map_map, Function.comp_def, hσ, hσ', opposite] using this
      rw [List.reverseAux_eq, List.reverseAux_eq, List.map_append, List.map_append,
        List.map_reverse, List.map_reverse, hm, hacc]
    have step : ∀ {P P' Q Q' W W' R R' A A' : C} {K : W ⊗ R ⟶ Q ⊗ A} {K' : W' ⊗ R' ⟶ Q' ⊗ A'}
        {c : P ⊗ Q ⟶ 𝟙_ C} {c' : P' ⊗ Q' ⟶ 𝟙_ C}, P = P' → Q = Q' → W = W' → R = R' → A = A' →
        HEq K K' → HEq c c' →
        HEq ((α_ P W R).hom ≫ P ◁ K ≫ (α_ P Q A).inv ≫ c ▷ A ≫ (λ_ A).hom)
          ((α_ P' W' R').hom ≫ P' ◁ K' ≫ (α_ P' Q' A').inv ≫ c' ▷ A' ≫ (λ_ A').hom) := by
      rintro P _ Q _ W _ R _ A _ K K' c c' rfl rfl rfl rfl rfl hK hc
      cases hK
      cases hc
      rfl
    exact step (congrArg TangleB.RibbonCat.signedObj h₁) (congrArg TangleB.RibbonCat.signedObj hσa)
      (wordObj_signed_eq h₂) (wordObj_signed_eq hr) (wordObj_signed_eq ha)
      (nestedEval_heq_signed hσ hσ' w w' (σ a :: acc) (σ' x :: acc') h₂ hacc)
      (capEval_heq_signed hσ hσ' h₁)
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h

omit [BraidedCategory C] in
/-- Two readings of a row differ by the comparison of their words. -/
theorem rowPoints_eq_comp {M' : Type*} {S' : M' → C} {α' : Type*} {pt' : α' → M' × Bool}
    {X : FreeMonoidalCategory (C × Bool)} {w : List α} {w' : List α'}
    (h : ends X = w.map fun a => (S (pt a).1, (pt a).2))
    (h' : ends X = w'.map fun x => (S' (pt' x).1, (pt' x).2))
    (q : wordObj (fun a => pointColour S (pt a)) w =
      wordObj (fun x => pointColour S' (pt' x)) w') :
    (rowPoints S' h').hom = (rowPoints S h).hom ≫ eqToHom q := by
  simp only [rowPoints, Iso.trans_hom, eqToIso.hom, Category.assoc]
  exact congrArg ((rowListIso X).hom ≫ ·) (eqToHom_trans _ _).symm

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] in
/-- The right half of the row of a bent box shows the partners of a word in the opposite
order. -/
theorem ends_rev_row {n : ℕ} {a : Fin n → C × Bool} {w : List α}
    (hσ : ∀ a, pt (σ a) = opposite (pt a))
    (hw : List.ofFn a = w.map fun x => (S (pt x).1, (pt x).2)) :
    ends (listRow (List.ofFn fun j => ((a j.rev).1, !(a j.rev).2))) =
      ((w.map σ).reverse).map fun x => (S (pt x).1, (pt x).2) := by
  rw [ends_listRow, List.map_reverse, List.map_map,
    show ((fun x => (S (pt x).1, (pt x).2)) ∘ σ) =
      (fun q : C × Bool => (q.1, !q.2)) ∘ fun x => (S (pt x).1, (pt x).2) from funext fun x => by
        simp [hσ, opposite],
    ← List.map_map, ← hw, List.map_ofFn]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Function.comp_apply]
  congr <;> ext <;> simp [Fin.rev] <;> omega

namespace BendProfile

variable (B : BendProfile) {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ)
  [Preadditive C] [MonoidalPreadditive C]

/-- **The lanes of an edge as the nested caps of a word.** The diagram of the lanes has the
straight lanes as its figure in space. For every word of points that shows their signed colours,
its value is the nested caps of the word between the readings of the two halves of the row. -/
theorem exists_capsDiagram_word {n : ℕ} (hθ : TensorCat.IsRibbon θ) {u : Fin n → ℝ}
    (hu : StrictAnti u) (hB : B.HasLanes u) (a : Fin n → C × Bool) (e : E) :
    ∃ Λ : Diagram (boundary (bandRow a)) (boundary FreeMonoidalCategory.unit),
      Λ.figure.map (B.bendBox G e) =
        (⨆ i, curveFigureOn (Icc (19 / 512) (493 / 512)) (G.lanePoint e (u i))
          (G.laneFraming e (u i)) (outward (a i).2) (a i).1) ∧
      ∀ (hA : (boundary (bandRow a)).IsCentred)
        (hA' : (boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).IsCentred)
        {M' : Type t} (S' : M' → C) {α' : Type t'} {pt' : α' → M' × Bool} {σ' : α' → α'}
        (hσ' : ∀ x, pt' (σ' x) = opposite (pt' x)) (w : List α')
        (hw : List.ofFn a = w.map fun x => (S' (pt' x).1, (pt' x).2)),
        Λ.presentedVal hθ hA hA' = (rowEval (bandRow a)).hom ≫
          (((rowPoints S' ((ends_listRow _).trans hw)).hom ⊗ₘ
              (rowPoints S' (ends_rev_row hσ' hw)).hom) ≫
            nestedEval (pointCap θ S') hσ' w [] :
              obj (bandRow a) ⟶ obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))) ≫
          (rowEval FreeMonoidalCategory.unit).inv := by
  obtain ⟨Λ, hfig, hval⟩ := B.exists_capsDiagram G hθ hu hB a e
  refine ⟨Λ, hfig, fun hA hA' M' S' α' pt' σ' hσ' w hw => ?_⟩
  set pt₀ : Fin n × Bool → C × Bool := fun x => ((laneEnd a x).2.2.1, (laneEnd a x).2.2.2)
  have hσ₀ : ∀ x : Fin n × Bool, pt₀ (x.1, !x.2) = opposite (pt₀ x) := by
    rintro ⟨i, _ | _⟩ <;> simp [pt₀, laneEnd, opposite]
  have h₀ : List.ofFn a =
      (List.ofFn fun i : Fin n => (i, false)).map fun x => ((pt₀ x).1, (pt₀ x).2) := by
    rw [List.map_ofFn]
    rfl
  rw [hval hA hA' (capEval (pointCap θ (id : C → C)) hσ₀)
    fun x _ => exists_evaluation_eq_capEval (id : C → C) hσ₀ x]
  have hcaps := nestedCaps_eq_nestedEval (X := pointColour (id : C → C)) (fun x => (x.1, !x.2))
    (pointCap θ (id : C → C)) hσ₀ (List.ofFn fun i : Fin n => (i, false)) []
  have hhead := rowEval_tensor_comp_rowPoints (S := (id : C → C))
    ((ends_listRow (List.ofFn a)).trans h₀)
    (ends_rev_row (σ := fun x : Fin n × Bool => (x.1, !x.2)) hσ₀ h₀)
  have hunit : ∀ h, eqToHom h ≫ (boundary (FreeMonoidalCategory.unit :
      FreeMonoidalCategory (C × Bool))).evalObjIso.inv =
        (rowEval FreeMonoidalCategory.unit).inv := fun h => by
    have key : ∀ (l : List (C × Bool)) (hl : l = [])
        (p : 𝟙_ C = Autonomous.listObj TangleB.RibbonCat.signedObj l)
        (q : tensorList (l.map TangleB.RibbonCat.signedObj) =
          (boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).evalObj)
        (r : 𝟙_ C =
          (boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).evalObj),
        eqToHom p ≫ (tensorListIso TangleB.RibbonCat.signedObj l).inv ≫ eqToHom q =
          𝟙 _ ≫ eqToHom r := by
      rintro _ rfl p q r
      simp only [tensorListIso_nil, Iso.refl_inv]
      exact (congrArg (eqToHom p ≫ ·) (Category.id_comp _)).trans
        ((eqToHom_trans p q).trans (Category.id_comp _).symm)
    refine key _ (colWord_boundary _) h
      (congrArg tensorList (Boundary.map_ptObj_pointList _).symm) ?_
    rw [Boundary.evalObj, map_ptObj_pointList_boundary]
    rfl
  have key : ∀ {A L N O O' W₀ W₀' W W' P Q : C} (q : W₀ = W) (q' : W₀' = W') (ε : A ⟶ L)
      (c : L ⟶ N) (φ : N ⟶ P) (ap : N ⟶ W₀ ⊗ W₀') (f : W₀ ⊗ W₀' ⟶ P) (g : W ⊗ W' ⟶ P)
      (i : O ⟶ W₀) (i' : O' ⟶ W₀') (j : O ⟶ W) (j' : O' ⟶ W') (R : A ⟶ O ⊗ O')
      (J J' : P ⟶ Q), φ = ap ≫ f → R ≫ (i ⊗ₘ i') = ε ≫ c ≫ ap →
      j = i ≫ eqToHom q → j' = i' ≫ eqToHom q' → HEq f g → J = J' →
      ε ≫ c ≫ φ ≫ J = R ≫ ((j ⊗ₘ j') ≫ g) ≫ J' := by
    rintro A L N O O' W₀ W₀' _ _ P Q rfl rfl ε c φ ap f g i i' j j' R J J' rfl hR rfl rfl h rfl
    cases h
    simp only [eqToHom_refl, Category.comp_id, Category.assoc]
    rw [reassoc_of% hR]
  have hmap : List.map (fun x => ((pt₀ x).1, (pt₀ x).2)) (List.ofFn fun i : Fin n => (i, false)) =
      w.map fun x => (S' (pt' x).1, (pt' x).2) := h₀.symm.trans hw
  exact key (wordObj_signed_eq (S := (id : C → C)) hmap)
    (wordObj_signed_eq (S := (id : C → C))
      ((ends_rev_row hσ₀ h₀).symm.trans (ends_rev_row hσ' hw)))
    _ _ _ _ _ _ _ _ _ _ _ _ _ hcaps (hhead _) (rowPoints_eq_comp _ _ _) (rowPoints_eq_comp _ _ _)
    (nestedEval_heq_signed (θ := θ) (S := (id : C → C)) (S' := S')
      (σ := fun x : Fin n × Bool => (x.1, !x.2)) hσ₀ hσ'
      (List.ofFn fun i : Fin n => (i, false)) w [] [] hmap rfl)
    (hunit _)

end BendProfile

end LatticeConjectures.Skein
