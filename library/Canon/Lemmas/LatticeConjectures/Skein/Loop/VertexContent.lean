import Canon.Lemmas.LatticeConjectures.Skein.Loop.CapRows
import Canon.Lemmas.LatticeConjectures.Skein.Loop.CornerLanes
import Canon.Lemmas.LatticeConjectures.Skein.Loop.VertexValue

/-!
# The value of the content of a vertex

Arches of the two sheets beside a coupon, lanes layered by bottom, middle and top, and caps of
neighbours in the three corners: the value is the coupon, the cups of the two words created beside
it, the lanes that turn the root to the last place and the rest of an open vertex.

## Main results

* `LatticeConjectures.Skein.presentedVal_cups_of_pointList`,
  `LatticeConjectures.Skein.presentedVal_caps_of_pointList`: the values of planar arches and
  planar caps between bracketed rows.
* `LatticeConjectures.Skein.exists_rootLanes_vertexBody_eq`: the open vertex with the root last is
  lanes followed by a row of caps.
-/

open CategoryTheory MonoidalCategory RibbonGraphB FusionTheory
open scoped CategoryTheory.Prod
open LatticeConjectures.Skein.LabelledLanes LatticeConjectures.Modular

universe w v u t

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

section Bridges

variable {ι : Type t} (P : ι → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) {σ : ι → ι}

/-- **Planar arches between bracketed rows.** Cups of the word of both sheets are the cups of the
two rows side by side. -/
theorem presentedVal_cups_of_pointList {B : Boundary C} (hB : B.IsCentred)
    {D : Diagram Boundary.empty B}
    {cup : ∀ a, 𝟙_ C ⟶ TangleB.RibbonCat.signedObj ((P a).2.2.1, (P a).2.2.2) ⊗
      TangleB.RibbonCat.signedObj ((P (σ a)).2.2.1, (P (σ a)).2.2.2)}
    {Xb Xt : FreeMonoidalCategory ι} (hl : B.pointList = (labels (Xb.tensor Xt)).map P)
    (hnd : (labels (Xb.tensor Xt)).Nodup) {f fB fT}
    (hf : IsCups (obj := fun a => TangleB.RibbonCat.signedObj ((P a).2.2.1, (P a).2.2.2))
      σ cup (labels (Xb.tensor Xt)) f)
    (hfB : IsCups (obj := fun a => TangleB.RibbonCat.signedObj ((P a).2.2.1, (P a).2.2.2))
      σ cup (labels Xb) fB)
    (hfT : IsCups (obj := fun a => TangleB.RibbonCat.signedObj ((P a).2.2.1, (P a).2.2.2))
      σ cup (labels Xt) fT)
    {e : wordObj (fun a => TangleB.RibbonCat.signedObj ((P a).2.2.1, (P a).2.2.2))
      (labels (Xb.tensor Xt)) = Autonomous.listObj TangleB.RibbonCat.signedObj B.colWord}
    (hD : D.presentedVal hθ Boundary.isCentred_empty hB =
      eqToHom Boundary.evalObj_empty ≫ f ≫ eqToHom e ≫ B.evalObjIso.inv)
    (h : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (labelRow
      (fun a => ((P a).2.2.1, (P a).2.2.2)) (Xb.tensor Xt))) :
    D.presentedVal hθ Boundary.isCentred_empty hB = eqToHom Boundary.evalObj_empty ≫
      ((λ_ (𝟙_ C)).inv ≫ (fB ≫ (flatten _ Xb).inv ⊗ₘ fT ≫ (flatten _ Xt).inv)) ≫
        (rowComparison B _ h).inv := by
  obtain rfl : LatticeConjectures.Modular.join fB fT = f := hf.unique hnd (hfB.join hfT)
  rw [hD, evalObjIso_inv_eq_flatten (Xb.tensor Xt) hl h e, join_eq, ← tensorHom_comp_tensorHom]
  congr 1
  have key : ∀ {A A' R R' Z Q S : C} (l : 𝟙_ C ⟶ Q) (g : Q ⟶ A ⊗ A') (ap : S ≅ A ⊗ A')
      (a : R ≅ A) (b : R' ≅ A') (r : R ⊗ R' ⟶ Z),
      (l ≫ g ≫ ap.inv) ≫ ((a ⊗ᵢ b) ≪≫ ap.symm).inv ≫ r =
        (l ≫ g ≫ (a.inv ⊗ₘ b.inv)) ≫ r := by
    intros
    simp
  exact key _ _ _ _ _ _

/-- **Planar caps between bracketed rows.** A row of caps of neighbours between the points of two
boundaries is the row of caps between bracketed rows with their labels. -/
theorem presentedVal_caps_of_pointList {A B : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred)
    {D : Diagram A B}
    {cap : ∀ a, TangleB.RibbonCat.signedObj ((P a).2.2.1, (P a).2.2.2) ⊗
      TangleB.RibbonCat.signedObj ((P (σ a)).2.2.1, (P (σ a)).2.2.2) ⟶ 𝟙_ C}
    (P' : ι → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) {W W' : FreeMonoidalCategory ι}
    (hl : A.pointList = (labels W).map P) (hnd : (labels W).Nodup)
    (hl' : B.pointList = (labels W').map P') {g}
    (hg : AdjacentCaps (obj := fun a => TangleB.RibbonCat.signedObj ((P a).2.2.1, (P a).2.2.2))
      σ cap (labels W) (labels W') g)
    {e : Autonomous.listObj TangleB.RibbonCat.signedObj A.colWord =
      wordObj (fun a => TangleB.RibbonCat.signedObj ((P a).2.2.1, (P a).2.2.2)) (labels W)}
    {e' : wordObj (fun a => TangleB.RibbonCat.signedObj ((P a).2.2.1, (P a).2.2.2)) (labels W') =
      Autonomous.listObj TangleB.RibbonCat.signedObj B.colWord}
    (hD : D.presentedVal hθ hA hB =
      A.evalObjIso.hom ≫ eqToHom e ≫ g ≫ eqToHom e' ≫ B.evalObjIso.inv)
    (hpt : ∀ a ∈ labels W', (P' a).2.2 = (P a).2.2)
    {κ : labelObj (fun a => ((P a).2.2.1, (P a).2.2.2)) W ⟶
      labelObj (fun a => ((P a).2.2.1, (P a).2.2.2)) W'}
    (hκ : IsCapValue (pt := fun a => ((P a).2.2.1, (P a).2.2.2)) σ cap W W' κ)
    (h : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (labelRow
      (fun a => ((P a).2.2.1, (P a).2.2.2)) W))
    (h' : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (labelRow
      (fun a => ((P a).2.2.1, (P a).2.2.2)) W')) :
    D.presentedVal hθ hA hB =
      (rowComparison A _ h).hom ≫ κ ≫ (rowComparison B _ h').inv := by
  obtain ⟨g', hg', rfl⟩ := hκ
  obtain rfl : g = g' := AdjacentCaps.unique hnd hg hg'
  have hA' := congrArg Iso.inv (Iso.ext (evalObjIso_inv_eq_flatten W hl h e.symm) :
    eqToIso e.symm ≪≫ A.evalObjIso.symm = (flatten _ W).symm ≪≫ (rowComparison A _ h).symm)
  have hB' := evalObjIso_inv_eq_flatten (B := B)
    (P := fun a => ((P' a).1, (P' a).2.1, (P a).2.2)) W'
    (hl'.trans (List.map_congr_left fun a ha => by rw [← hpt a ha])) h' e'
  have hA'' : A.evalObjIso.hom ≫ eqToHom e =
      (rowComparison A _ h).hom ≫ (flatten _ W).hom := hA'
  rw [hD, reassoc_of% hA'', hB']
  simp

end Bridges

variable {M : Type w} {α : Type t} {pt : α → M × Bool} {σ : α → α} (S : M → C) {rank : α → ℝ}
  (ev : ∀ p, pointColour S p ⊗ pointColour S (opposite p) ⟶ 𝟙_ C)
  (hσ : ∀ a, pt (σ a) = opposite (pt a)) (hinv : Function.Involutive σ)

/-- The pair of rows of the corner of a word: the word below, its partners above. -/
abbrev cornerPair (σ : α → α) (w : List α) : FreeMonoidalCategory α × FreeMonoidalCategory α :=
  (listTree w, listTree (w.map σ))

/-- The pairs of rows after the root of a vertex, in one pair. -/
abbrev restPair (σ : α → α) (A B : FreeMonoidalCategory α × FreeMonoidalCategory α)
    (w₀ w₁ w₂ : List α) : FreeMonoidalCategory α × FreeMonoidalCategory α :=
  sheetTensor (cornerPair σ w₀) (sheetTensor A (sheetTensor (cornerPair σ w₁)
    (sheetTensor B (cornerPair σ w₂))))

/-- The row above the lanes: the points of every corner next to their partners, the root last. -/
abbrev contentRow (pt : α → M × Bool) (σ : α → α)
    (R A B : FreeMonoidalCategory α × FreeMonoidalCategory α) (a b d : FreeMonoidalCategory α)
    (w₀ w₁ w₂ : List α) : FreeMonoidalCategory α :=
  (((listTree (rimWord pt σ w₀)).tensor (((A.1.tensor A.2).tensor a).tensor
    ((listTree (rimWord pt σ w₁)).tensor ((B.1.tensor B.2).tensor
      (b.tensor (listTree (rimWord pt σ w₂))))))).tensor d).tensor (R.2.tensor R.1)

/-- The row that is left by the caps. -/
abbrev outRow (R A B : FreeMonoidalCategory α × FreeMonoidalCategory α)
    (a b d : FreeMonoidalCategory α) : FreeMonoidalCategory α :=
  ((((A.1.tensor A.2).tensor a).tensor ((B.1.tensor B.2).tensor b)).tensor d).tensor
    (R.2.tensor R.1)

variable {R A B : FreeMonoidalCategory α × FreeMonoidalCategory α}
  {a b d : FreeMonoidalCategory α} {w₀ w₁ w₂ : List α}

/-- The rest of a vertex on rows of labels. -/
abbrev bodyValue (A B : FreeMonoidalCategory α × FreeMonoidalCategory α)
    (a b : FreeMonoidalCategory α) (w₀ w₁ w₂ : List α) :
    labelObj (pointLabel S pt) (((restPair σ A B w₀ w₁ w₂).1.tensor
        (restPair σ A B w₀ w₁ w₂).2).tensor (a.tensor b)) ⟶
      labelObj (pointLabel S pt) (((A.1.tensor A.2).tensor a).tensor
        ((B.1.tensor B.2).tensor b)) :=
  vertexBody (K₀ := sheetObj (pointLabel S pt) (cornerPair σ w₀))
    (K₁ := sheetObj (pointLabel S pt) (cornerPair σ w₁))
    (K₂ := sheetObj (pointLabel S pt) (cornerPair σ w₂)) (cornerFold S ev hσ w₀)
    (sheetObj (pointLabel S pt) A) (cornerFold S ev hσ w₁) (sheetObj (pointLabel S pt) B)
    (cornerFold S ev hσ w₂) (labelObj (pointLabel S pt) a) (labelObj (pointLabel S pt) b)

/-- The lanes with the root last and the rest of a vertex beside the dual of the input. -/
abbrev rootValue (R A B : FreeMonoidalCategory α × FreeMonoidalCategory α)
    (a b d : FreeMonoidalCategory α) (w₀ w₁ w₂ : List α) :
    labelObj (pointLabel S pt) ((((restPair σ A B w₀ w₁ w₂).1.tensor R.1).tensor
        ((restPair σ A B w₀ w₁ w₂).2.tensor R.2)).tensor ((a.tensor b).tensor d)) ⟶
      labelObj (pointLabel S pt) (outRow R A B a b d) :=
  rootLanes (sheetObj (pointLabel S pt) (restPair σ A B w₀ w₁ w₂))
      (sheetObj (pointLabel S pt) R) (labelObj (pointLabel S pt) ((a.tensor b).tensor d)) ≫
    (((α_ _ _ _).inv ≫ bodyValue S ev hσ A B a b w₀ w₁ w₂ ▷ _) ⊗ₘ 𝟙 _)

include hinv in
/-- **The open vertex with the root last** is a value of layered lanes followed by a row of caps
of neighbours in the corners. -/
theorem exists_rootLanes_vertexBody_eq (hR : IsSheeted rank R) (hA : IsSheeted rank A)
    (hB : IsSheeted rank B) (ha : IsMiddle rank a) (hb : IsMiddle rank b) (hd : IsMiddle rank d)
    (h₀ : ∀ x ∈ w₀, rank x < 0 ∧ 1 < rank (σ x)) (h₁ : ∀ x ∈ w₁, rank x < 0 ∧ 1 < rank (σ x))
    (h₂ : ∀ x ∈ w₂, rank x < 0 ∧ 1 < rank (σ x)) :
    ∃ F κ, IsLaneValue (pointLabel S pt) hθ rank
        ((((restPair σ A B w₀ w₁ w₂).1.tensor R.1).tensor
          ((restPair σ A B w₀ w₁ w₂).2.tensor R.2)).tensor ((a.tensor b).tensor d))
        (contentRow pt σ R A B a b d w₀ w₁ w₂) F ∧
      IsCapValue (pt := pointLabel S pt) σ (capEval ev hσ) (contentRow pt σ R A B a b d w₀ w₁ w₂)
        (outRow R A B a b d) κ ∧
      rootValue S ev hσ R A B a b d w₀ w₁ w₂ = F ≫ κ := by
  obtain ⟨f, g₀, g₁, g₂, hf, hg₀, hg₁, hg₂, e⟩ := exists_vertexBody_eq hθ S ev hσ hinv
    (A₁ := A) (B₁ := B) (a := a) (b := b) h₀ h₁ h₂ hA hB ha hb
  have hK : ∀ w : List α, (∀ x ∈ w, rank x < 0 ∧ 1 < rank (σ x)) →
      IsSheeted rank (cornerPair σ w) :=
    fun w h => ⟨fun x hx => (h x (labels_listTree w ▸ hx)).1, fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (labels_listTree (w.map σ) ▸ hx)
      exact (h y hy).2⟩
  have hM : IsMiddle rank ((a.tensor b).tensor d) := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact (List.mem_append.1 hx).elim (ha x) (hb x)
    · exact hd x hx
  have hQ : IsSheeted rank (restPair σ A B w₀ w₁ w₂) :=
    (hK w₀ h₀).tensor (hA.tensor ((hK w₁ h₁).tensor (hB.tensor (hK w₂ h₂))))
  have c₀ : IsCapValue (pt := pointLabel S pt) σ (capEval ev hσ) (listTree (rimWord pt σ w₀))
      .unit (rowCap S g₀) := isCapValue_of_listTree hg₀
  have c₁ : IsCapValue (pt := pointLabel S pt) σ (capEval ev hσ) (listTree (rimWord pt σ w₁))
      .unit (rowCap S g₁) := isCapValue_of_listTree hg₁
  have c₂ : IsCapValue (pt := pointLabel S pt) σ (capEval ev hσ) (listTree (rimWord pt σ w₂))
      .unit (rowCap S g₂) := isCapValue_of_listTree hg₂
  let row := labelRow (pointLabel S pt)
  have inner := ((c₁.tensor (((c₂.whiskerLeft b).comp_rowMap (X' := b) (List.append_nil _)
      (ρ_ (row b)).hom).whiskerLeft (B.1.tensor B.2))).comp_rowMap
        (X' := (B.1.tensor B.2).tensor b) rfl (λ_ (row ((B.1.tensor B.2).tensor b))).hom)
          |>.whiskerLeft ((A.1.tensor A.2).tensor a)
  have hG := ((((c₀.tensor inner).comp_rowMap
      (X' := ((A.1.tensor A.2).tensor a).tensor ((B.1.tensor B.2).tensor b)) rfl
      (λ_ (row (((A.1.tensor A.2).tensor a).tensor ((B.1.tensor B.2).tensor b)))).hom).whiskerRight
        d).tensor (isCapValue_id (R.2.tensor R.1)))
  refine ⟨_, _, (isLaneValue_rootLanes hθ hQ hR hM).comp
    (((isLaneValue_associatorInv hθ _ (a.tensor b) d).comp (hf.whiskerRight d)).tensor
      (isLaneValue_id hθ (R.2.tensor R.1))), hG, ?_⟩
  dsimp only [rootValue, bodyValue]
  rw [e]
  have key : ∀ {U V N D E P₀ P₁ P₂ A' B' b' : C} (u : U ⟶ V ⊗ E) (v : V ⟶ N ⊗ D)
      (f : N ⟶ P₀ ⊗ (A' ⊗ (P₁ ⊗ (B' ⊗ (b' ⊗ P₂))))) (k₀ : P₀ ⟶ 𝟙_ C) (k₁ : P₁ ⟶ 𝟙_ C)
      (k₂ : P₂ ⟶ 𝟙_ C),
      u ≫ ((v ≫ (f ≫ k₀ ▷ _ ≫ (λ_ _).hom ≫ A' ◁ (k₁ ▷ _ ≫ (λ_ _).hom ≫
          B' ◁ (b' ◁ k₂ ≫ (ρ_ b').hom))) ▷ D) ⊗ₘ 𝟙 E) =
        (u ≫ ((v ≫ f ▷ D) ⊗ₘ 𝟙 E)) ≫
          ((((k₀ ⊗ₘ A' ◁ ((k₁ ⊗ₘ B' ◁ (b' ◁ k₂ ≫ (ρ_ b').hom)) ≫ (λ_ _).hom)) ≫
            (λ_ _).hom) ▷ D) ⊗ₘ 𝟙 E) := by
    intros U V N D E P₀ P₁ P₂ A' B' b' u v f k₀ k₁ k₂
    have step : ∀ {P X W : C} (c : P ⟶ 𝟙_ C) (h : X ⟶ W),
        c ▷ X ≫ (λ_ X).hom ≫ h = (c ⊗ₘ h) ≫ (λ_ W).hom := fun c h => by
      rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality]
    simp only [step, Category.assoc, tensorHom_comp_tensorHom, Category.comp_id,
      comp_whiskerRight]
  exact key _ _ f _ _ _

end LatticeConjectures.Skein
