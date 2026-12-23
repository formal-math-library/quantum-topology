/-
The graph with one four-valent vertex made from an endomorphism of a product of two objects.
-/
import Canon.RelativeModular.Spherical.ModifiedSixJ
import Canon.Lemmas.ModifiedTrace.Pairwise.SixJInvariance

/-!
# The four-valent vertex of an endomorphism of `V ⊗ W`

An endomorphism `f` of `V ⊗ W` gives a closed graph with one four-valent vertex, a loop coloured
`V` and a loop coloured `W`. Cut open at `V` it denotes the right partial trace of `f`, and cut at
`W` the left one (`cutEnd_cutAtV`, `cutEnd_cutAtW`). So independence of the cut for graphs with
colours in a class of simple objects gives back ambidexterity on that class
(`ambidextrous_of_cutValue_eq_of_isColouredBy`).
-/

open CategoryTheory MonoidalCategory StringDiagram CategoryTheory.PivotalCategoryB

universe w v u

namespace FurtherTheory.FourValentGraph

noncomputable section

attribute [local instance] leftDualPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The vector of the four-valent vertex made from an endomorphism of `V ⊗ W`: its two outputs
stand and its two inputs are bent round to the right. -/
def vertexVector {V W : C} (f : V ⊗ W ⟶ V ⊗ W) : 𝟙_ C ⟶ rowObj (endRow id
    [(V, true), (W, true), (W, false), (V, false)]) :=
  η_ V (Vᘁ : C) ≫
    ((ρ_ V).inv ≫ V ◁ η_ W (Wᘁ : C) ≫ (α_ V W (Wᘁ : C)).inv ≫ f ▷ (Wᘁ : C) ≫
      (α_ V W (Wᘁ : C)).hom) ▷ (Vᘁ : C) ≫
    (α_ V (W ⊗ (Wᘁ : C)) (Vᘁ : C)).hom ≫ V ◁ (α_ W (Wᘁ : C) (Vᘁ : C)).hom

/-- The two caps that close the four ends of that vertex: the inner one, then the outer one. -/
def upper2 (V W : C) :
    drawingRow (graphCoupons C) [(V, true), (W, true), (W, false), (V, false)] ⟶
      drawingRow (graphCoupons C) [] :=
  (leftStrands [(V, true)]).map ((rightStrands [(V, false)]).map (capRight (graphCoupons C) W true))
    ≫ capRight (graphCoupons C) V true

/-- A cap running up on the left is the evaluation of the pivotal left duality. -/
theorem denote_capRight (V : C) : (denote (graphCoupons C)).map (capRight (graphCoupons C) V true) =
    ε_ (Vᘁ : C) V := by
  rw [denote_map_capRight_true, leftDualPairing_evaluation]
  rfl

/-- The morphism of the two caps. -/
theorem denote_upper2 (V W : C) : (denote (graphCoupons C)).map (upper2 V W) =
    V ◁ ((α_ W (Wᘁ : C) (Vᘁ : C)).inv ≫ ε_ (Wᘁ : C) W ▷ (Vᘁ : C) ≫ (λ_ (Vᘁ : C)).hom) ≫
      ε_ (Vᘁ : C) V := by
  unfold upper2
  erw [Functor.map_comp, denote_map_leftStrands, denote_map_rightStrands, denote_capRight,
    denote_capRight]
  change ((eqToHom rfl ≫ 𝟙 _) ≫ V ◁ ((eqToHom rfl ≫ (W ◁ 𝟙 _) ≫ (α_ W (Wᘁ : C) (Vᘁ : C)).inv) ≫
    ε_ (Wᘁ : C) W ▷ (Vᘁ : C) ≫ (λ_ (Vᘁ : C)).hom ≫ eqToHom rfl) ≫ 𝟙 _ ≫ eqToHom rfl) ≫
      ε_ (Vᘁ : C) V = _
  simp

/-- The graph of an endomorphism of `V ⊗ W`, marked on the strand of `V`. -/
def cutAtV {V W : C} (f : V ⊗ W ⟶ V ⊗ W) : MarkedDrawing C :=
  ⟨[], (V, true), [(W, true), (W, false), (V, false)],
    vertexLayer (graphCoupons C) [(V, true), (W, true), (W, false), (V, false)] (vertexVector f),
    upper2 V W⟩

/-- The same drawing marked on the strand of `W`. -/
def cutAtW {V W : C} (f : V ⊗ W ⟶ V ⊗ W) : MarkedDrawing C :=
  ⟨[(V, true)], (W, true), [(W, false), (V, false)],
    vertexLayer (graphCoupons C) [(V, true), (W, true), (W, false), (V, false)] (vertexVector f),
    upper2 V W⟩

/-- Closing the two bent inputs gives back the endomorphism. -/
theorem ptrRight_ends {V W : C} (f : V ⊗ W ⟶ V ⊗ W) :
    ptrRight ((Wᘁ : C) ⊗ (Vᘁ : C)) ((α_ V W _).hom ≫
      ((V ◁ ((α_ W (Wᘁ : C) (Vᘁ : C)).inv ≫ ε_ (Wᘁ : C) W ▷ (Vᘁ : C) ≫ (λ_ (Vᘁ : C)).hom) ≫
      ε_ (Vᘁ : C) V) ≫ vertexVector f) ≫ (α_ V W _).inv) = f := by
  rw [ptrRight_tensor]
  have h : (α_ (V ⊗ W) (Wᘁ : C) (Vᘁ : C)).hom ≫ ((α_ V W _).hom ≫
      ((V ◁ ((α_ W (Wᘁ : C) (Vᘁ : C)).inv ≫ ε_ (Wᘁ : C) W ▷ (Vᘁ : C) ≫ (λ_ (Vᘁ : C)).hom) ≫
      ε_ (Vᘁ : C) V) ≫ vertexVector f) ≫ (α_ V W _).inv) ≫ (α_ (V ⊗ W) (Wᘁ : C) (Vᘁ : C)).inv =
    ((α_ V W (Wᘁ : C)).hom ≫ V ◁ ε_ (Wᘁ : C) W ≫ (ρ_ V).hom) ▷ (Vᘁ : C) ≫ capCupRight V ≫
      ((ρ_ V).inv ≫ V ◁ η_ W (Wᘁ : C) ≫ (α_ V W (Wᘁ : C)).inv ≫ f ▷ (Wᘁ : C)) ▷ (Vᘁ : C) := by
    simp only [vertexVector, capCupRight]
    monoidal
  rw [h, ptrRight_natural, ptrRight_capCupRight, Category.id_comp]
  have h' : ((α_ V W (Wᘁ : C)).hom ≫ V ◁ ε_ (Wᘁ : C) W ≫ (ρ_ V).hom) ≫
      ((ρ_ V).inv ≫ V ◁ η_ W (Wᘁ : C) ≫ (α_ V W (Wᘁ : C)).inv ≫ f ▷ (Wᘁ : C)) =
      ((α_ V W (Wᘁ : C)).hom ≫ V ◁ capCupRight W ≫ (α_ V W (Wᘁ : C)).inv) ≫ f ▷ (Wᘁ : C) := by
    simp [capCupRight]
  rw [h', ptrRight_comp_right, ptrRight_whiskerLeft, ptrRight_capCupRight]
  simp

/-- The left partial trace over the unit object undoes the left unitor. -/
theorem ptrLeft_one {Y : C} (f : Y ⟶ Y) :
    ptrLeft (𝟙_ C) ((λ_ Y).hom ≫ f ≫ (λ_ Y).inv) = f := by
  refine (Pivotal.leftPartialTrace_eq_of_matesAgree (𝟙_ C) (𝟙_ C) _
    matesAgree_id_unit _).symm.trans ?_
  dsimp only [Pivotal.leftPartialTrace]
  change (λ_ Y).inv ≫ (ρ_ (𝟙_ C)).inv ▷ Y ≫ (α_ (𝟙_ C) (𝟙_ C) Y).hom ≫
    𝟙_ C ◁ ((λ_ Y).hom ≫ f ≫ (λ_ Y).inv) ≫ (α_ (𝟙_ C) (𝟙_ C) Y).inv ≫
      (ρ_ (𝟙_ C)).hom ▷ Y ≫ (λ_ Y).hom = f
  monoidal

/-- Cut at `V` the graph of `f` leaves the right partial trace of `f` over `W`. -/
theorem cutEnd_cutAtV {V W : C} (f : V ⊗ W ⟶ V ⊗ W) :
    (cutAtV f).cutEnd = ptrRight W f := by
  have hi : (cutAtV f).rowIso = (λ_ (V ⊗ (W ⊗ ((Wᘁ : C) ⊗ (Vᘁ : C))))).symm :=
    Iso.ext (show 𝟙 _ ≫ (λ_ _).inv ≫ 𝟙_ C ◁ 𝟙 _ = (λ_ _).inv by simp)
  dsimp only [MarkedDrawing.cutEnd]
  rw [hi, partialTraceMinus_eq_ptrLeft, partialTracePlus_eq_ptrRight]
  erw [ptrLeft_one]
  rw [show (denote (graphCoupons C)).map (cutAtV f).upper = _ from denote_upper2 V W,
    show (denote (graphCoupons C)).map (cutAtV f).lower = _ from denote_map_vertexLayer _ _]
  refine (ptrRight_tensor W ((Wᘁ : C) ⊗ (Vᘁ : C)) _).trans ?_
  exact congrArg (ptrRight W) (ptrRight_ends f)

/-- Cut at `W` the graph of `f` leaves the left partial trace of `f` over `V`. -/
theorem cutEnd_cutAtW {V W : C} (f : V ⊗ W ⟶ V ⊗ W) :
    (cutAtW f).cutEnd = ptrLeft V f := by
  have hi : (cutAtW f).rowIso = Iso.refl (V ⊗ (W ⊗ ((Wᘁ : C) ⊗ (Vᘁ : C)))) :=
    Iso.ext (show 𝟙 _ ≫ 𝟙 (V ⊗ (W ⊗ ((Wᘁ : C) ⊗ (Vᘁ : C)))) ≫
      V ◁ 𝟙 (W ⊗ ((Wᘁ : C) ⊗ (Vᘁ : C))) = 𝟙 _ by simp)
  dsimp only [MarkedDrawing.cutEnd]
  rw [hi, partialTraceMinus_eq_ptrLeft, partialTracePlus_eq_ptrRight]
  rw [show (denote (graphCoupons C)).map (cutAtW f).upper = _ from denote_upper2 V W,
    show (denote (graphCoupons C)).map (cutAtW f).lower = _ from denote_map_vertexLayer _ _]
  refine ((ptrLeft_ptrRight V ((Wᘁ : C) ⊗ (Vᘁ : C)) _).symm.trans ?_)
  refine congrArg (ptrLeft V) (Eq.trans ?_ (ptrRight_ends f))
  erw [Category.id_comp, Category.comp_id]
  rfl

omit [PivotalCategoryB C] in
/-- The graph of `f` has no colours but `V` and `W`. -/
theorem isColouredBy_cutAtV {A : ObjectProperty C} {V W : C} (hV : A V) (hW : A W)
    (f : V ⊗ W ⟶ V ⊗ W) : (cutAtV f).IsColouredBy A := by
  intro r g g' hfac e he
  by_contra hA
  have h : ModifiedTrace.HasColoredRow (fun c => ¬A c) ((cutAtV f).lower ≫ (cutAtV f).upper) :=
    ⟨r, g, g', hfac.symm, e, he, hA⟩
  dsimp only [cutAtV, upper2] at h
  erw [ModifiedTrace.hasColoredRow_comp, ModifiedTrace.hasColoredRow_vertexLayer,
    ModifiedTrace.hasColoredRow_comp, ModifiedTrace.hasColoredRow_leftStrands,
    ModifiedTrace.hasColoredRow_rightStrands, (ModifiedTrace.hasColoredRow_turn _ _).2.2.1,
    (ModifiedTrace.hasColoredRow_turn _ _).2.2.1] at h
  simp [ModifiedTrace.IsColoredRow, hV, hW] at h

/-- If the number `d(V)⟨T_V⟩` of every graph with colours in a class `A` of simple objects does not
depend on the cut, then `d` is ambidextrous on `A`: the two partial traces of every endomorphism
of `V ⊗ W` agree after weighting. -/
theorem ambidextrous_of_cutValue_eq_of_isColouredBy {k : Type w} [Field k] [Preadditive C]
    [Linear k C] {A : ObjectProperty C} {d : C → k} (hA : ∀ V, A V → ModifiedTrace.IsSimple k V)
    (h : ∀ P P' : MarkedDrawing C, A P.edge.1 → A P'.edge.1 → P.IsColouredBy A →
      P.SameGraph P' → P.cutValue k d = P'.cutValue k d)
    (V W : C) (hV : A V) (hW : A W) (f : V ⊗ W ⟶ V ⊗ W) (a b : k)
    (ha : TensorCat.partialTracePlus pivotalNatIso f = a • 𝟙 V)
    (hb : TensorCat.partialTraceMinus pivotalNatIso f = b • 𝟙 W) :
    d V * a = d W * b := by
  rw [partialTracePlus_eq_ptrRight] at ha
  rw [partialTraceMinus_eq_ptrLeft] at hb
  have h1 := h (cutAtV f) (cutAtW f) hV hW (isColouredBy_cutAtV hV hW f) rfl
  dsimp only [MarkedDrawing.cutValue] at h1
  rw [cutEnd_cutAtV, cutEnd_cutAtW, ha, hb] at h1
  change d V * TensorCat.endScalar k (a • 𝟙 V) = d W * TensorCat.endScalar k (b • 𝟙 W) at h1
  rwa [TensorCat.endScalar_smul_id k (hA V hV).id_ne_zero,
    TensorCat.endScalar_smul_id k (hA W hW).id_ne_zero] at h1

end

end FurtherTheory.FourValentGraph
