/-
Rows read on words of points, side by side and through windows.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.CapRows
import Canon.Lemmas.LatticeConjectures.Skein.Loop.WordWindow
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.BandValue
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.EdgeSum
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.TopWindows
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.VertexSum

/-!
# Windows of rows

The reading of a row on a word of points does not change with the bracketing of the row, the
reading of two rows side by side consists of the two readings, and the reading of a row of
labels is its flattening followed by a window.

## Main results

* `LatticeConjectures.Skein.rowTransport_trans`,
  `LatticeConjectures.Skein.rowTransport_comp_rowPoints`: another bracketing.
* `LatticeConjectures.Skein.rowPoints_tensor`: two rows side by side.
* `LatticeConjectures.Skein.flatten_eq_rowPoints`: rows of labels.
* `LatticeConjectures.Skein.rowPoints_head`, `LatticeConjectures.Skein.rowPoints_tail`: a leg.
* `LatticeConjectures.Skein.rowTransport_comp_headWindow`,
  `LatticeConjectures.Skein.rowTransport_comp_tailWindow`: the windows at the ends of a band.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB

universe w v t t'

noncomputable section

namespace LatticeConjectures.Skein

open LatticeConjectures.Modular LabelledLanes

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type t} (S : M → C) {α : Type t'} {pt : α → M × Bool}

/-- **Another bracketing** of a row has the same reading. -/
theorem rowTransport_comp_rowPoints {X Y : FreeMonoidalCategory (C × Bool)} (e : ends X = ends Y)
    {w : List α} (h : ends Y = w.map fun a => (S (pt a).1, (pt a).2)) :
    (rowTransport e).hom ≫ (rowPoints S h).hom = (rowPoints S (e.trans h)).hom := by
  have key : ∀ {l l' : List (C × Bool)} {m m' : List C} {O O' P : C}
      (R : tensorList m ≅ O) (R' : tensorList m' ≅ O') (e : l = l') (hm : m = m')
      (hl : m = l.map TangleB.RibbonCat.signedObj) (hl' : m' = l'.map TangleB.RibbonCat.signedObj)
      (q : Autonomous.listObj TangleB.RibbonCat.signedObj l = P)
      (q' : Autonomous.listObj TangleB.RibbonCat.signedObj l' = P),
      (R.symm ≪≫ eqToIso (congrArg tensorList hm) ≪≫ R').hom ≫
          ((R'.symm ≪≫ eqToIso (congrArg tensorList hl') ≪≫
            tensorListIso TangleB.RibbonCat.signedObj l') ≪≫ eqToIso q').hom =
        ((R.symm ≪≫ eqToIso (congrArg tensorList hl) ≪≫
          tensorListIso TangleB.RibbonCat.signedObj l) ≪≫ eqToIso q).hom := by
    intro l l' m m' O O' P R R' e hm hl hl' q q'
    subst e hm q
    simp
  exact key (rowIso X) (rowIso Y) e (by rw [endObjs_eq_map, endObjs_eq_map, e]) (endObjs_eq_map' X)
    (endObjs_eq_map' Y) _ _

/-- The transports along rows with the same entries compose. -/
theorem rowTransport_trans {X Y Z : FreeMonoidalCategory (C × Bool)} (h : ends X = ends Y)
    (h' : ends Y = ends Z) :
    (rowTransport h).hom ≫ (rowTransport h').hom = (rowTransport (h.trans h')).hom := by
  simp [rowTransport]

/-- Equal rows are transported by the identification of their objects. -/
theorem rowTransport_comp_eqToHom {X Y Z : FreeMonoidalCategory (C × Bool)} (h : ends X = ends Y)
    (e : Y = Z) (e' : obj Y = obj Z) :
    (rowTransport h).hom ≫ eqToHom e' = (rowTransport (h.trans (congrArg ends e))).hom := by
  subst e
  simp

/-- The objects of three entries, the first two bracketed first, are rebracketed. -/
theorem rowIso_three (p q r : C × Bool) :
    (rowIso (((FreeMonoidalCategory.of p).tensor (.of q)).tensor (.of r))).hom =
      (α_ (RibbonDiagramB.signedObj p) (RibbonDiagramB.signedObj q)
        (RibbonDiagramB.signedObj r)).inv := by
  change ((whiskerLeftIso _ (Iso.refl _) ≪≫ (α_ _ _ _).symm) ≪≫
    ((Iso.refl _ ≪≫ (Iso.refl (RibbonDiagramB.signedObj p) ⊗ᵢ
      Iso.refl (RibbonDiagramB.signedObj q))) ⊗ᵢ
        Iso.refl (RibbonDiagramB.signedObj r))).hom = _
  simp

/-- **Two rows side by side** are read beside each other. -/
theorem rowPoints_tensor {X Y : FreeMonoidalCategory (C × Bool)} {w w' : List α}
    (h : ends X = w.map fun a => (S (pt a).1, (pt a).2))
    (h' : ends Y = w'.map fun a => (S (pt a).1, (pt a).2))
    (h'' : ends (X.tensor Y) = (w ++ w').map fun a => (S (pt a).1, (pt a).2)) :
    (rowPoints S h'').hom ≫ (appendIso _ w w').hom =
      ((rowPoints S h).hom ⊗ₘ (rowPoints S h').hom :
        obj X ⊗ obj Y ⟶ wordObj (fun a => pointColour S (pt a)) w ⊗
          wordObj (fun a => pointColour S (pt a)) w') := by
  have e : Autonomous.listObj TangleB.RibbonCat.signedObj (boundary (X.tensor Y)).colWord =
      wordObj (fun a => pointColour S (pt a)) (w ++ w') :=
    (congrArg _ ((colWord_boundary _).trans h'')).trans
      (wordObj_eq_listObj TangleB.RibbonCat.signedObj (fun a => (S (pt a).1, (pt a).2)) _).symm
  refine (cancel_epi (rowEval (X.tensor Y)).hom).1 ?_
  exact ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (rowEval_comp_rowPoints S h'' e)).trans (Category.assoc _ _ _))).trans
      (rowEval_tensor_comp_rowPoints S h h' e).symm

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A row of labels shows the word of its labels. -/
theorem ends_labelRow {V : Type*} {ι : Type*} {lab : ι → V × Bool} :
    ∀ W : FreeMonoidalCategory ι, ends (labelRow lab W) = (labels W).map lab
  | .of _ => rfl
  | .unit => rfl
  | .tensor X Y => (congrArg₂ (· ++ ·) (ends_labelRow X) (ends_labelRow Y)).trans
      List.map_append.symm

/-- **The flattening of a row of labels** is its reading on the word of its labels. -/
theorem flatten_eq_rowPoints : ∀ (W : FreeMonoidalCategory α)
    (h : ends (labelRow (fun a => (S (pt a).1, (pt a).2)) W) =
      (labels W).map fun a => (S (pt a).1, (pt a).2)),
    (flatten (fun a => (S (pt a).1, (pt a).2)) W).hom = (rowPoints S h).hom
  | .of a, h => by
    have key : ∀ {A A' B : C} (e : A = A') (f : A = B) (g : B ⊗ 𝟙_ C = A' ⊗ 𝟙_ C),
        (ρ_ A).inv ≫ (eqToHom e ⊗ₘ 𝟙 (𝟙_ C)) =
          (𝟙 A ≫ eqToHom f ≫ (ρ_ B).inv) ≫ eqToHom g := by
      rintro A _ _ rfl rfl g
      simp
    simp only [flatten, rowPoints, rowListIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
    erw [tensorListIso_singleton_hom]
    exact key (signedObj_eq _).symm (signedObj_eq _).symm rfl
  | .unit, h => by
    change 𝟙 (𝟙_ C) = (𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)) ≫ 𝟙 (𝟙_ C)
    simp
  | .tensor X Y, h => by
    refine Eq.trans ?_ ((Iso.eq_comp_inv _).2 (rowPoints_tensor S (ends_labelRow X)
      (ends_labelRow Y) h)).symm
    rw [← flatten_eq_rowPoints X (ends_labelRow X), ← flatten_eq_rowPoints Y (ends_labelRow Y)]
    rfl

/-- **A row of labels read through a window** is the reading on the word of the window. -/
theorem flatten_comp_wordWindow_eq_rowPoints {γ : Type t'} {pt' : γ → M × Bool}
    (W : FreeMonoidalCategory α) {l : List γ} (h : (labels W).map pt = l.map pt')
    (h' : ends (labelRow (fun a => (S (pt a).1, (pt a).2)) W) =
      l.map fun x => (S (pt' x).1, (pt' x).2)) :
    (flatten (fun a => (S (pt a).1, (pt a).2)) W).hom ≫ (wordWindow S h).hom =
      (rowPoints S h').hom := by
  have hw : ends (labelRow (fun a => (S (pt a).1, (pt a).2)) W) =
      (labels W).map fun a => (S (pt a).1, (pt a).2) := h'.trans (by
    have := congrArg (List.map fun p : M × Bool => (S p.1, p.2)) h
    simpa [List.map_map, Function.comp_def] using this.symm)
  rw [flatten_eq_rowPoints S W hw]
  exact (rowPoints_eq_comp (S := S) (S' := S) hw h' (wordObj_eq_of_map_eq S h)).symm

/-- A morphism of rows is their transport. -/
theorem rowMap_eq_rowTransport {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y)
    (h : ends X = ends Y) : rowMap s = (rowTransport h).hom := by
  rw [rowTransport, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
    ← rowIso_hom_comp_rowMap s, Iso.inv_hom_id_assoc]

/-- **Transport of two rows side by side.** -/
theorem rowTransport_tensor {X Y X' Y' : FreeMonoidalCategory (C × Bool)} (hX : ends X = ends X')
    (hY : ends Y = ends Y') (h : ends (X.tensor Y) = ends (X'.tensor Y')) :
    (rowTransport h).hom = ((rowTransport hX).hom ⊗ₘ (rowTransport hY).hom :
      obj X ⊗ obj Y ⟶ obj X' ⊗ obj Y') := by
  have hw : ∀ R : FreeMonoidalCategory (C × Bool),
      ends R = (ends R).map fun a : C × Bool => ((id : C → C) (id a).1, (id a).2) :=
    fun R => (List.map_id' _).symm
  have h₂ : ends (X'.tensor Y') =
      (ends X' ++ ends Y').map fun a : C × Bool => ((id : C → C) (id a).1, (id a).2) :=
    (List.map_id' _).symm
  refine (cancel_mono ((rowPoints (id : C → C) h₂).hom ≫ (appendIso _ _ _).hom)).1 ?_
  rw [← Category.assoc, rowTransport_comp_rowPoints,
    rowPoints_tensor (id : C → C) (hX.trans (hw X')) (hY.trans (hw Y'))]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (rowPoints_tensor (id : C → C) (hw X') (hw Y') h₂)).symm
  rw [← rowTransport_comp_rowPoints (id : C → C) hX (hw X'),
    ← rowTransport_comp_rowPoints (id : C → C) hY (hw Y')]
  exact (tensorHom_comp_tensorHom _ _ _ _).symm

/-- The row of one point is read as the point. -/
theorem rowPoints_of {q : C × Bool} {a : α}
    (h : ends (FreeMonoidalCategory.of q) = [a].map fun a => (S (pt a).1, (pt a).2)) :
    ∃ e, (rowPoints S h).hom ≫ (ρ_ (pointColour S (pt a))).hom =
      (eqToHom e : obj (FreeMonoidalCategory.of q) ⟶ pointColour S (pt a)) := by
  obtain rfl : q = (S (pt a).1, (pt a).2) := (List.cons.inj h).1
  have e : labelObj (fun a => (S (pt a).1, (pt a).2)) (FreeMonoidalCategory.of a) =
      pointColour S (pt a) := (signedObj_eq _).symm
  refine ⟨e, ?_⟩
  erw [← flatten_eq_rowPoints S (FreeMonoidalCategory.of a) h]
  have key : ∀ {A B : C} (e : A = B), ((ρ_ A).inv ≫ (eqToHom e ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ B).hom =
      eqToHom e := by
    rintro A _ rfl
    simp
  simp only [flatten]
  exact key e

/-- **A leg at a head**: its point first, then two words. -/
theorem rowPoints_head {q : C × Bool} {U U' : FreeMonoidalCategory (C × Bool)} {a : α}
    {lt lb : List α} (hU : ends U = lt.map fun a => (S (pt a).1, (pt a).2))
    (hU' : ends U' = lb.map fun a => (S (pt a).1, (pt a).2))
    (h : ends ((FreeMonoidalCategory.of q).tensor (U.tensor U')) =
      (a :: (lt ++ lb)).map fun a => (S (pt a).1, (pt a).2)) :
    ∃ e : obj (FreeMonoidalCategory.of q) = pointColour S (pt a),
      (rowPoints S h).hom ≫ pointColour S (pt a) ◁ (appendIso _ lt lb).hom =
        (eqToHom e ⊗ₘ ((rowPoints S hU).hom ⊗ₘ (rowPoints S hU').hom)) := by
  have hq : ends (FreeMonoidalCategory.of q) = [a].map fun a => (S (pt a).1, (pt a).2) :=
    congrArg (fun l => l.take 1) h
  have hm : ends (U.tensor U') = (lt ++ lb).map fun a => (S (pt a).1, (pt a).2) :=
    congrArg List.tail h
  obtain ⟨e, he⟩ := rowPoints_of S hq
  refine ⟨e, ?_⟩
  have hone : ∀ (m : List α), (appendIso (fun a => pointColour S (pt a)) [a] m).hom ≫
      (ρ_ _).hom ▷ _ = 𝟙 _ := fun m => by
    change (pointColour S (pt a) ◁ (λ_ (wordObj _ m)).inv ≫ (α_ _ _ _).inv) ≫
      (ρ_ (pointColour S (pt a))).hom ▷ wordObj _ m = 𝟙 (pointColour S (pt a) ⊗ wordObj _ m)
    monoidal
  have key : ∀ {O₁ O₂ A B B' : C} (r : O₁ ⊗ O₂ ⟶ A ⊗ B) (ap : A ⊗ B ⟶ (A ⊗ 𝟙_ C) ⊗ B)
      (f : O₁ ⟶ A ⊗ 𝟙_ C) (g : O₂ ⟶ B) (k : B ⟶ B') (f' : O₁ ⟶ A) (g' : O₂ ⟶ B'),
      r ≫ ap = (f ⊗ₘ g) → ap ≫ (ρ_ A).hom ▷ B = 𝟙 _ → f ≫ (ρ_ A).hom = f' → g ≫ k = g' →
      r ≫ A ◁ k = (f' ⊗ₘ g') := by
    intro O₁ O₂ A B B' r ap f g k f' g' hr hap hf hg
    rw [← hf, ← hg, ← Category.comp_id r, ← hap, reassoc_of% hr]
    simp [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id]
  exact key (rowPoints S h).hom _ (rowPoints S hq).hom (rowPoints S hm).hom _ _ _
    (rowPoints_tensor S hq hm h) (hone _) he (rowPoints_tensor S hU hU' hm)

/-- **A leg at a tail**: two words, then its point. -/
theorem rowPoints_tail {q : C × Bool} {U U' : FreeMonoidalCategory (C × Bool)} {a : α}
    {lb lt : List α} (hU : ends U = lb.map fun a => (S (pt a).1, (pt a).2))
    (hU' : ends U' = lt.map fun a => (S (pt a).1, (pt a).2))
    (h : ends ((U.tensor U').tensor (FreeMonoidalCategory.of q)) =
      (lb ++ (lt ++ [a])).map fun a => (S (pt a).1, (pt a).2)) :
    ∃ e : obj (FreeMonoidalCategory.of q) = pointColour S (pt a),
      (rowPoints S h).hom ≫ (labelSplit _ lb lt a).hom =
        (((rowPoints S hU).hom ⊗ₘ (rowPoints S hU').hom) ⊗ₘ eqToHom e) := by
  have h' : ends (U.tensor (U'.tensor (FreeMonoidalCategory.of q))) =
      (lb ++ (lt ++ [a])).map fun a => (S (pt a).1, (pt a).2) :=
    (List.append_assoc _ _ _).symm.trans h
  have hr : ends (U'.tensor (FreeMonoidalCategory.of q)) =
      (lt ++ [a]).map fun a => (S (pt a).1, (pt a).2) := by
    have := congrArg (fun l => l.drop lb.length) h'
    simpa [ends, hU] using this
  have hq : ends (FreeMonoidalCategory.of q) = [a].map fun a => (S (pt a).1, (pt a).2) := by
    have := congrArg (fun l => l.drop lt.length) hr
    simpa [ends, hU'] using this
  obtain ⟨e, he⟩ := rowPoints_of S hq
  refine ⟨e, ?_⟩
  have hα := (rowMap_eq_rowTransport
    (α_ U U' (FreeMonoidalCategory.of q)).hom (List.append_assoc _ _ _))
  rw [← rowTransport_comp_rowPoints S (List.append_assoc _ _ _) h', ← hα]
  have key : ∀ {O₁ O₂ O₃ W A B B' Z : C} (r : O₁ ⊗ (O₂ ⊗ O₃) ⟶ W) (ap : W ⟶ A ⊗ B)
      (ap' : B ⟶ B' ⊗ (Z ⊗ 𝟙_ C)) (f : O₁ ⟶ A) (g : O₂ ⊗ O₃ ⟶ B) (g₁ : O₂ ⟶ B')
      (g₂ : O₃ ⟶ Z ⊗ 𝟙_ C) (f₃ : O₃ ⟶ Z) (x : (O₁ ⊗ O₂) ⊗ O₃ ⟶ O₁ ⊗ (O₂ ⊗ O₃)),
      x = (α_ _ _ _).hom → r ≫ ap = (f ⊗ₘ g) → g ≫ ap' = (g₁ ⊗ₘ g₂) → g₂ ≫ (ρ_ Z).hom = f₃ →
      (x ≫ r) ≫ ap ≫ A ◁ (ap' ≫ B' ◁ (ρ_ Z).hom) ≫ (α_ A B' Z).inv =
        ((f ⊗ₘ g₁) ⊗ₘ f₃) := by
    intro O₁ O₂ O₃ W A B B' Z r ap ap' f g g₁ g₂ f₃ x hx hr hg hf
    rw [hx, Category.assoc, reassoc_of% hr, ← MonoidalCategory.id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, reassoc_of% hg,
      ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, hf,
      associator_inv_naturality, Iso.hom_inv_id_assoc]
  exact key (rowPoints S h').hom _ _ (rowPoints S hU).hom (rowPoints S hr).hom
    (rowPoints S hU').hom (rowPoints S hq).hom _ _ rfl (rowPoints_tensor S hU hr h')
    (rowPoints_tensor S hU' hq hr) he

/-- **The window of a word** reads its row on the word. -/
theorem rowWindow_eq_rowPoints {γ : Type t'} {pt' : γ → M × Bool} {l : List α} {l' : List γ}
    (h : l.map pt = l'.map pt')
    (h' : ends (labelRow (fun a => (S (pt a).1, (pt a).2)) (listTree l)) =
      l'.map fun x => (S (pt' x).1, (pt' x).2)) :
    (rowWindow S h).hom = (rowPoints S h').hom := by
  rw [rowWindow_eq_flatten S h,
    flatten_comp_wordWindow_eq_rowPoints S (listTree l) (by rw [labels_listTree, h]) h']

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Words with the same points have the same signed colours. -/
theorem map_signed_eq {A B : Type t'} {p : A → M × Bool} {p' : B → M × Bool} {l : List A}
    {l' : List B} (h : l.map p = l'.map p') :
    l.map (fun x => (S (p x).1, (p x).2)) = l'.map fun x => (S (p' x).1, (p' x).2) := by
  simpa [List.map_map, Function.comp_def] using
    congrArg (List.map fun q : M × Bool => (S q.1, q.2)) h

section Legs

variable {γ β : Type t'} {pt' : γ → M × Bool} {ptW : β → M × Bool} {σ' : γ → γ} {τ : β → β}
  (hτ : ∀ x, ptW (τ x) = opposite (ptW x)) (hσ' : ∀ x, pt' (σ' x) = opposite (pt' x))
  {w : Bool → List β} {lb lt : List γ} {g : γ} {a : M}

/-- **The window at the head of a band** on a row with the leg and the rows of two words. -/
theorem rowTransport_comp_headWindow (hb : lb.map pt' = (w false).map ptW)
    (ht : lt.map pt' = (w true).map ptW) (hg : pt' g = (a, true)) {la : α} {wT wB : List α}
    (hT : wT.map pt = ((w true).map τ).reverse.map ptW)
    (hB : wB.map pt = ((w false).map τ).reverse.map ptW) {X : FreeMonoidalCategory (C × Bool)}
    (hX : ends X = (((lb ++ (lt ++ [g])).map σ').reverse).map fun x => (S (pt' x).1, (pt' x).2))
    (h : ends (labelRow (fun a => (S (pt a).1, (pt a).2))
      ((FreeMonoidalCategory.of la).tensor ((listTree wT).tensor (listTree wB)))) = ends X) :
    ∃ e : labelObj (fun a => (S (pt a).1, (pt a).2)) (FreeMonoidalCategory.of la) = (S a)ᘁ,
      (rowTransport h).hom ≫ (rowPoints S hX).hom ≫ (headWindow S hτ hσ' hb ht hg).hom =
        (eqToHom e ⊗ₘ ((rowWindow S hT).hom ⊗ₘ (rowWindow S hB).hom)) := by
  have hpt : pt' (σ' g) = (a, false) := by simp [hσ', hg, opposite]
  have hmt : ((lt.map σ').reverse).map pt' = ((w true).map τ).reverse.map ptW := by
    rw [List.map_reverse, map_partner_eq hσ' hτ ht, ← List.map_reverse]
  have hmb : ((lb.map σ').reverse).map pt' = ((w false).map τ).reverse.map ptW := by
    rw [List.map_reverse, map_partner_eq hσ' hτ hb, ← List.map_reverse]
  have e₀ : ((lb ++ (lt ++ [g])).map σ').reverse =
      σ' g :: ((lt.map σ').reverse ++ (lb.map σ').reverse) := by simp
  have hU : ends (labelRow (fun a => (S (pt a).1, (pt a).2)) (listTree wT)) =
      ((lt.map σ').reverse).map fun x => (S (pt' x).1, (pt' x).2) := by
    rw [ends_labelRow, labels_listTree, map_signed_eq S (hT.trans hmt.symm)]
  have hU' : ends (labelRow (fun a => (S (pt a).1, (pt a).2)) (listTree wB)) =
      ((lb.map σ').reverse).map fun x => (S (pt' x).1, (pt' x).2) := by
    rw [ends_labelRow, labels_listTree, map_signed_eq S (hB.trans hmb.symm)]
  obtain ⟨e, he⟩ := rowPoints_head S (q := (S (pt la).1, (pt la).2)) hU hU'
    ((h.trans hX).trans (congrArg _ e₀))
  refine ⟨e.trans (congrArg (pointColour S) hpt), ?_⟩
  simp only [headWindow, partnerSplit, Iso.trans_hom, eqToIso.hom, tensorIso_hom,
    whiskerLeftIso_hom, Category.assoc]
  rw [← Category.assoc (rowTransport h).hom, rowTransport_comp_rowPoints,
    ← Category.assoc (rowPoints S _).hom, ← rowPoints_eq_comp (S := S) (S' := S)
      (h.trans hX) ((h.trans hX).trans (congrArg _ e₀)) (congrArg _ e₀)]
  erw [reassoc_of% he, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    eqToHom_trans e (congrArg (pointColour S) hpt)]
  refine congrArg (eqToHom _ ⊗ₘ ·) (congrArg₂ (· ⊗ₘ ·) ?_ ?_)
  · exact (rowPoints_eq_comp (S := S) (S' := S) hU (hU.trans (map_signed_eq S hmt))
      (wordObj_eq_of_map_eq S hmt)).symm.trans
      (rowWindow_eq_rowPoints S hT (hU.trans (map_signed_eq S hmt))).symm
  · exact (rowPoints_eq_comp (S := S) (S' := S) hU' (hU'.trans (map_signed_eq S hmb))
      (wordObj_eq_of_map_eq S hmb)).symm.trans
      (rowWindow_eq_rowPoints S hB (hU'.trans (map_signed_eq S hmb))).symm

/-- **The window at the tail of a band** on a row with the rows of two words and the leg. -/
theorem rowTransport_comp_tailWindow (hb : lb.map pt' = (w false).map ptW)
    (ht : lt.map pt' = (w true).map ptW) (hg : pt' g = (a, true)) {lc : α} {wB wT : List α}
    (hB : wB.map pt = (w false).map ptW) (hT : wT.map pt = (w true).map ptW)
    {X : FreeMonoidalCategory (C × Bool)}
    (hX : ends X = (lb ++ (lt ++ [g])).map fun x => (S (pt' x).1, (pt' x).2))
    (h : ends (labelRow (fun a => (S (pt a).1, (pt a).2))
      (((listTree wB).tensor (listTree wT)).tensor (FreeMonoidalCategory.of lc))) = ends X) :
    ∃ e : labelObj (fun a => (S (pt a).1, (pt a).2)) (FreeMonoidalCategory.of lc) = S a,
      (rowTransport h).hom ≫ (rowPoints S hX).hom ≫ (tailWindow S hb ht hg).hom =
        (((rowWindow S hB).hom ⊗ₘ (rowWindow S hT).hom) ⊗ₘ eqToHom e) := by
  have hU : ends (labelRow (fun a => (S (pt a).1, (pt a).2)) (listTree wB)) =
      lb.map fun x => (S (pt' x).1, (pt' x).2) := by
    rw [ends_labelRow, labels_listTree, map_signed_eq S (hB.trans hb.symm)]
  have hU' : ends (labelRow (fun a => (S (pt a).1, (pt a).2)) (listTree wT)) =
      lt.map fun x => (S (pt' x).1, (pt' x).2) := by
    rw [ends_labelRow, labels_listTree, map_signed_eq S (hT.trans ht.symm)]
  obtain ⟨e, he⟩ := rowPoints_tail S (q := (S (pt lc).1, (pt lc).2)) hU hU' (h.trans hX)
  refine ⟨e.trans (congrArg (pointColour S) hg), ?_⟩
  simp only [tailWindow, Iso.trans_hom, tensorIso_hom]
  rw [← Category.assoc (rowTransport h).hom, rowTransport_comp_rowPoints]
  erw [reassoc_of% he, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    eqToHom_trans e (congrArg (pointColour S) hg)]
  refine congrArg (· ⊗ₘ eqToHom _) (congrArg₂ (· ⊗ₘ ·) ?_ ?_)
  · exact (rowPoints_eq_comp (S := S) (S' := S) hU (hU.trans (map_signed_eq S hb))
      (wordObj_eq_of_map_eq S hb)).symm.trans
      (rowWindow_eq_rowPoints S hB (hU.trans (map_signed_eq S hb))).symm
  · exact (rowPoints_eq_comp (S := S) (S' := S) hU' (hU'.trans (map_signed_eq S ht))
      (wordObj_eq_of_map_eq S ht)).symm.trans
      (rowWindow_eq_rowPoints S hT (hU'.trans (map_signed_eq S ht))).symm

end Legs

end LatticeConjectures.Skein
