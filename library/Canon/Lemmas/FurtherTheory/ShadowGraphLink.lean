/-
The pairing of germs and the 6j-symbol as values of coloured graphs on the sphere.
-/
import Canon.CategoryTheory.Monoidal.Spherical.GraphEvaluation
import Canon.Lemmas.TensorCat.Shadow.Legs
import Canon.Lemmas.TensorCat.TwistPivotalTrace

/-!
# The theta graph and the tetrahedral graph

Drawings of the planar theta graph and of the planar tetrahedral graph in the calculus of coloured
graphs on the sphere, and the morphisms that they denote.

* `FurtherTheory.ShadowGraph.thetaDrawing`, `FurtherTheory.ShadowGraph.tetraDrawing`.
* `FurtherTheory.ShadowGraph.denote_thetaDrawing`: three nested caps.
* `FurtherTheory.ShadowGraph.denote_tetraDrawing`: the two merged pairs against four nested caps.
* `FurtherTheory.ShadowGraph.denote_capRight_twistPivotal`: with the pivotal structure of a twist
  the caps of a drawing are those of legs.
-/

noncomputable section

open CategoryTheory MonoidalCategory StringDiagram PivotalCategoryB TensorCat TensorCat.Shadow

universe w t v u

namespace FurtherTheory.ShadowGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {X : Type w} (K : X → SignedCoupon obj)

/-- The other end of an edge. -/
abbrev negEnd (e : L × Bool) : L × Bool :=
  (e.1, !e.2)

/-- The planar theta graph with the edges `x`, `y`, `z` from the left vertex to the right one. -/
def thetaDrawing (x y z : L × Bool) (φ : 𝟙_ C ⟶ rowObj (endRow obj [x, y, z]))
    (ψ : 𝟙_ C ⟶ rowObj (endRow obj [negEnd z, negEnd y, negEnd x])) :
    drawingRow K [] ⟶ drawingRow K [] :=
  vertexLayer K [x, y, z] φ ≫
    ((leftStrands [x, y, z]).map (vertexLayer K [negEnd z, negEnd y, negEnd x] ψ) :
      drawingRow K [x, y, z] ⟶ drawingRow K [x, y, z, negEnd z, negEnd y, negEnd x]) ≫
    ((leftStrands [x, y]).map ((rightStrands [negEnd y, negEnd x]).map
        (capRight K z.1 z.2)) :
      drawingRow K [x, y, z, negEnd z, negEnd y, negEnd x] ⟶
        drawingRow K [x, y, negEnd y, negEnd x]) ≫
    ((leftStrands [x]).map ((rightStrands [negEnd x]).map (capRight K y.1 y.2)) :
      drawingRow K [x, y, negEnd y, negEnd x] ⟶ drawingRow K [x, negEnd x]) ≫
    capRight K x.1 x.2

/-- The planar tetrahedral graph with the nodes `0, 1, 2` from left to right and `3` inside:
`a, b, c, d, e, f` are the edges `02, 03, 01, 13, 12, 23`. -/
def tetraDrawing (a b c d e f : L × Bool) (φ₀ : 𝟙_ C ⟶ rowObj (endRow obj [a, b, c]))
    (φ₁ : 𝟙_ C ⟶ rowObj (endRow obj [negEnd c, d, e]))
    (φ₂ : 𝟙_ C ⟶ rowObj (endRow obj [negEnd e, f, negEnd a]))
    (φ₃ : 𝟙_ C ⟶ rowObj (endRow obj [negEnd f, negEnd d, negEnd b])) :
    drawingRow K [] ⟶ drawingRow K [] :=
  vertexLayer K [a, b, c] φ₀ ≫
    ((leftStrands [a, b, c]).map (vertexLayer K [negEnd c, d, e] φ₁) :
      drawingRow K [a, b, c] ⟶ drawingRow K [a, b, c, negEnd c, d, e]) ≫
    ((leftStrands [a, b]).map ((rightStrands [d, e]).map (capRight K c.1 c.2)) :
      drawingRow K [a, b, c, negEnd c, d, e] ⟶ drawingRow K [a, b, d, e]) ≫
    ((leftStrands [a, b, d, e]).map (vertexLayer K [negEnd e, f, negEnd a] φ₂) :
      drawingRow K [a, b, d, e] ⟶ drawingRow K [a, b, d, e, negEnd e, f, negEnd a]) ≫
    ((leftStrands [a, b, d, e, negEnd e, f]).map ((rightStrands [negEnd a]).map
        (vertexLayer K [negEnd f, negEnd d, negEnd b] φ₃)) :
      drawingRow K [a, b, d, e, negEnd e, f, negEnd a] ⟶
        drawingRow K [a, b, d, e, negEnd e, f, negEnd f, negEnd d, negEnd b, negEnd a]) ≫
    ((leftStrands [a, b, d, e, negEnd e]).map
        ((rightStrands [negEnd d, negEnd b, negEnd a]).map (capRight K f.1 f.2)) :
      drawingRow K [a, b, d, e, negEnd e, f, negEnd f, negEnd d, negEnd b, negEnd a] ⟶
        drawingRow K [a, b, d, e, negEnd e, negEnd d, negEnd b, negEnd a]) ≫
    ((leftStrands [a, b, d]).map ((rightStrands [negEnd d, negEnd b, negEnd a]).map
        (capRight K e.1 e.2)) :
      drawingRow K [a, b, d, e, negEnd e, negEnd d, negEnd b, negEnd a] ⟶
        drawingRow K [a, b, d, negEnd d, negEnd b, negEnd a]) ≫
    ((leftStrands [a, b]).map ((rightStrands [negEnd b, negEnd a]).map (capRight K d.1 d.2)) :
      drawingRow K [a, b, d, negEnd d, negEnd b, negEnd a] ⟶
        drawingRow K [a, b, negEnd b, negEnd a]) ≫
    ((leftStrands [a]).map ((rightStrands [negEnd a]).map (capRight K b.1 b.2)) :
      drawingRow K [a, b, negEnd b, negEnd a] ⟶ drawingRow K [a, negEnd a]) ≫
    capRight K a.1 a.2

variable [PivotalCategoryB C]

/-- The cap that a drawing puts on an edge. -/
def capOf (e : L × Bool) : signedEnd obj e ⊗ signedEnd obj (negEnd e) ⟶ 𝟙_ C :=
  (denote K).map (capRight K e.1 e.2)

/-- Strands on the left of a row, the strands listed: 1. -/
theorem leftObjIso_1 (s : L × Bool) (o : Drawings K) :
    leftObjIso (K := K) [s] o =
      rowAppend (endRow obj [s]) ((flattenDrawing K).obj o) :=
  Iso.ext (Category.id_comp _)

/-- Strands on the left of a row, the strands listed: 2. -/
theorem leftObjIso_2 (s t : L × Bool) (o : Drawings K) :
    leftObjIso (K := K) [s, t] o =
      rowAppend (endRow obj [s, t]) ((flattenDrawing K).obj o) :=
  Iso.ext (Category.id_comp _)

/-- Strands on the left of a row, the strands listed: 3. -/
theorem leftObjIso_3 (s t u : L × Bool) (o : Drawings K) :
    leftObjIso (K := K) [s, t, u] o =
      rowAppend (endRow obj [s, t, u]) ((flattenDrawing K).obj o) :=
  Iso.ext (Category.id_comp _)

/-- Strands on the left of a row, the strands listed: 4. -/
theorem leftObjIso_4 (s t u v : L × Bool) (o : Drawings K) :
    leftObjIso (K := K) [s, t, u, v] o =
      rowAppend (endRow obj [s, t, u, v]) ((flattenDrawing K).obj o) :=
  Iso.ext (Category.id_comp _)

/-- Strands on the left of a row, the strands listed: 5. -/
theorem leftObjIso_5 (s t u v w : L × Bool) (o : Drawings K) :
    leftObjIso (K := K) [s, t, u, v, w] o =
      rowAppend (endRow obj [s, t, u, v, w]) ((flattenDrawing K).obj o) :=
  Iso.ext (Category.id_comp _)

/-- Strands on the left of a row, the strands listed: 6. -/
theorem leftObjIso_6 (s t u v w q : L × Bool) (o : Drawings K) :
    leftObjIso (K := K) [s, t, u, v, w, q] o =
      rowAppend (endRow obj [s, t, u, v, w, q]) ((flattenDrawing K).obj o) :=
  Iso.ext (Category.id_comp _)

/-- Strands on the right of the two ends of a cap. -/
theorem rightObjIso_pair (l : List (L × Bool)) (e : L × Bool) :
    rightObjIso (K := K) l (drawingRow K [e, negEnd e]) =
      rowAppend (endRow obj [e, negEnd e]) (endRow obj l) :=
  Iso.ext (Category.id_comp _)

/-- Strands on the right of three strands. -/
theorem rightObjIso_triple (l : List (L × Bool)) (u v w : L × Bool) :
    rightObjIso (K := K) l (drawingRow K [u, v, w]) =
      rowAppend (endRow obj [u, v, w]) (endRow obj l) :=
  Iso.ext (Category.id_comp _)

/-- Strands on the right of no strand. -/
theorem rightObjIso_nil (l : List (L × Bool)) :
    rightObjIso (K := K) l (drawingRow K []) = rowAppend ([] : List C) (endRow obj l) :=
  Iso.ext (Category.id_comp _)

/-- The cap of an edge. -/
theorem capRight_eq_capOf (e : L × Bool) :
    (denote K).map (capRight K e.1 e.2) = capOf K e :=
  rfl

/-- The theta graph denotes the pairing against three nested caps. -/
theorem denote_thetaDrawing (x y z : L × Bool) (φ : 𝟙_ C ⟶ rowObj (endRow obj [x, y, z]))
    (ψ : 𝟙_ C ⟶ rowObj (endRow obj [negEnd z, negEnd y, negEnd x])) :
    (denote K).map (thetaDrawing K x y z φ ψ) =
      pairVectors (tripleCap (capOf K x) (capOf K y) (capOf K z)) φ ψ := by
  refine ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (denote_map_vertexLayer _ φ)
    ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
      ((denote_map_leftStrands [x, y, z] _).trans
        (congrArg (fun s => _ ≫ _ ◁ s ≫ _) (denote_map_vertexLayer _ ψ)))
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
        ((denote_map_leftStrands [x, y] _).trans (congrArg (fun s => _ ≫ _ ◁ s ≫ _)
          ((denote_map_rightStrands [negEnd y, negEnd x] _).trans
              (congrArg (fun s => _ ≫ s ▷ _ ≫ _) (capRight_eq_capOf K z)))))
        ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
          ((denote_map_leftStrands [x] _).trans (congrArg (fun s => _ ≫ _ ◁ s ≫ _)
            ((denote_map_rightStrands [negEnd x] _).trans
                (congrArg (fun s => _ ≫ s ▷ _ ≫ _) (capRight_eq_capOf K y)))))
          (capRight_eq_capOf K x))))))))).trans ?_
  erw [leftObjIso_3, leftObjIso_3, leftObjIso_2, leftObjIso_2, leftObjIso_1, leftObjIso_1,
    rightObjIso_pair, rightObjIso_pair, rightObjIso_nil, rightObjIso_nil]
  dsimp only [denote, Functor.comp_obj, flattenDrawing, Paths.lift,
    drawingRow, leftStrands, rightStrands, endRow, List.map, List.append, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, rowAppend, rowObj]
  simp [pairVectors, tripleCap, nestCap, capOf,
    MonoidalCategory.tensorHom_def]
  monoidal

set_option maxHeartbeats 3200000 in
/-- The tetrahedral graph denotes the two merged pairs of nodes against four nested caps. -/
theorem denote_tetraDrawing (a b c d e f : L × Bool)
    (φ₀ : 𝟙_ C ⟶ rowObj (endRow obj [a, b, c]))
    (φ₁ : 𝟙_ C ⟶ rowObj (endRow obj [negEnd c, d, e]))
    (φ₂ : 𝟙_ C ⟶ rowObj (endRow obj [negEnd e, f, negEnd a]))
    (φ₃ : 𝟙_ C ⟶ rowObj (endRow obj [negEnd f, negEnd d, negEnd b])) :
    (denote K).map (tetraDrawing K a b c d e f φ₀ φ₁ φ₂ φ₃) =
      pairVectors (quadCap (capOf K a) (capOf K b) (capOf K d) (capOf K e))
        (mergeEdge (capOf K c) φ₀ φ₁) (mergeInner (capOf K f) φ₂ φ₃) := by
  refine ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (denote_map_vertexLayer _ φ₀)
    ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
      ((denote_map_leftStrands [a, b, c] _).trans
        (congrArg (fun s => _ ≫ _ ◁ s ≫ _) (denote_map_vertexLayer _ φ₁)))
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
        ((denote_map_leftStrands [a, b] _).trans (congrArg (fun s => _ ≫ _ ◁ s ≫ _)
          ((denote_map_rightStrands [d, e] _).trans
              (congrArg (fun s => _ ≫ s ▷ _ ≫ _) (capRight_eq_capOf K c)))))
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
        ((denote_map_leftStrands [a, b, d, e] _).trans
          (congrArg (fun s => _ ≫ _ ◁ s ≫ _) (denote_map_vertexLayer _ φ₂)))
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
        ((denote_map_leftStrands [a, b, d, e, negEnd e, f] _).trans
          (congrArg (fun s => _ ≫ _ ◁ s ≫ _) ((denote_map_rightStrands [negEnd a] _).trans
            (congrArg (fun s => _ ≫ s ▷ _ ≫ _) (denote_map_vertexLayer _ φ₃)))))
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
        ((denote_map_leftStrands [a, b, d, e, negEnd e] _).trans
          (congrArg (fun s => _ ≫ _ ◁ s ≫ _)
            ((denote_map_rightStrands [negEnd d, negEnd b, negEnd a] _).trans
                (congrArg (fun s => _ ≫ s ▷ _ ≫ _) (capRight_eq_capOf K f)))))
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
        ((denote_map_leftStrands [a, b, d] _).trans (congrArg (fun s => _ ≫ _ ◁ s ≫ _)
          ((denote_map_rightStrands [negEnd d, negEnd b, negEnd a] _).trans
              (congrArg (fun s => _ ≫ s ▷ _ ≫ _) (capRight_eq_capOf K e)))))
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
        ((denote_map_leftStrands [a, b] _).trans (congrArg (fun s => _ ≫ _ ◁ s ≫ _)
          ((denote_map_rightStrands [negEnd b, negEnd a] _).trans
              (congrArg (fun s => _ ≫ s ▷ _ ≫ _) (capRight_eq_capOf K d)))))
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
        ((denote_map_leftStrands [a] _).trans (congrArg (fun s => _ ≫ _ ◁ s ≫ _)
          ((denote_map_rightStrands [negEnd a] _).trans
              (congrArg (fun s => _ ≫ s ▷ _ ≫ _) (capRight_eq_capOf K b)))))
        (capRight_eq_capOf K a))))))))))))))))))).trans ?_
  erw [leftObjIso_6, leftObjIso_6, leftObjIso_5, leftObjIso_5, leftObjIso_4, leftObjIso_4,
    leftObjIso_3, leftObjIso_3, leftObjIso_3, leftObjIso_3, leftObjIso_2, leftObjIso_2,
    leftObjIso_2, leftObjIso_2, leftObjIso_1, leftObjIso_1,
    rightObjIso_pair, rightObjIso_pair, rightObjIso_pair, rightObjIso_pair, rightObjIso_pair,
    rightObjIso_nil, rightObjIso_nil, rightObjIso_nil, rightObjIso_nil,
    rightObjIso_triple]
  dsimp only [denote, Functor.comp_obj, flattenDrawing, Paths.lift,
    drawingRow, leftStrands, rightStrands, endRow, List.map, List.append, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, rowAppend, rowObj]
  simp [pairVectors, quadCap, nestCap, mergeEdge,
    mergeInner, MonoidalCategory.tensorHom_def]
  monoidal

/-! ### Legs as ends of strands -/

section Legs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {ι : Type*} (V : ι → C)

/-- The end of a strand of the object and the direction of a leg. -/
abbrev legEnd (ℓ : ι × Bool) : C × Bool :=
  (V ℓ.1, ℓ.2)

omit [BraidedCategory C] in
/-- The object of a leg is that of its end. -/
theorem signedEnd_legEnd (ℓ : ι × Bool) : signedEnd id (legEnd V ℓ) = legObj V ℓ := by
  obtain ⟨i, _ | _⟩ := ℓ <;> rfl

/-- A vector on three legs as the vector of a trivalent vertex. -/
def legVector {x y z : ι × Bool} (f : multiplicitySpace V x y z) :
    𝟙_ C ⟶ rowObj (endRow id [legEnd V x, legEnd V y, legEnd V z]) :=
  f ≫ eqToHom (by simp [rowObj, endRow, signedEnd_legEnd])

variable {θ : 𝟭 C ≅ 𝟭 C}

/-- The cap of the pivotal structure of a twist is the cap of a forward leg. -/
theorem denote_capRight_twistPivotal (hθ : IsTwist θ) (i : ι) :
    (letI := twistPivotal θ hθ
     (denote (graphCoupons C)).map (capRight (graphCoupons C) (V i) true) =
        legPairing θ V (i, true)) ∧
    (letI := twistPivotal θ hθ
     (denote (graphCoupons C)).map (capRight (graphCoupons C) (V i) false) =
        legPairing θ V (i, false)) := by
  let _ := twistPivotal θ hθ
  refine ⟨(denote_map_capRight_true (K := graphCoupons C) (V i)).trans ?_,
    (denote_map_turn_false (K := graphCoupons C) (V i)).2.2.2⟩
  show (θ.hom.app (V i) ≫ drinfeldMorphism (V i)) ▷ ((V i)ᘁ : C) ≫
      ε_ ((V i)ᘁ : C) (((V i)ᘁ : C)ᘁ : C) = _
  rw [comp_whiskerRight, Category.assoc]
  exact congrArg (θ.hom.app (V i) ▷ ((V i)ᘁ : C) ≫ ·)
    (drinfeldMorphism_whiskerRight_comp_evaluation (V i))

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]

/-- The scalar of the drawing of the theta graph is the pairing of the two germs. -/
theorem endScalar_denote_thetaDrawing (hθ : IsTwist θ) {x y z : ι × Bool}
    (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    (letI := twistPivotal θ hθ
     endScalar k ((denote (graphCoupons C)).map (thetaDrawing (graphCoupons C) (legEnd V x)
       (legEnd V y) (legEnd V z) (legVector V f) (legVector V g)))) =
      multiplicityPairing k θ V f g := by
  let _ := twistPivotal θ hθ
  have h₁ := fun i => (denote_capRight_twistPivotal V hθ i).1
  have h₀ := fun i => (denote_capRight_twistPivotal V hθ i).2
  rw [multiplicityPairing_eq_pairVectors]
  refine congrArg (endScalar k) ((denote_thetaDrawing _ _ _ _ _ _).trans ?_)
  obtain ⟨i, _ | _⟩ := x <;> obtain ⟨j, _ | _⟩ := y <;> obtain ⟨l, _ | _⟩ := z <;>
    simp only [capOf, legVector, negLeg, legEnd, h₁, h₀] <;>
    exact congrArg₂ (pairVectors _) (Category.comp_id _) (Category.comp_id _)

set_option maxHeartbeats 1600000 in
/-- The scalar of the drawing of the tetrahedral graph is the normalised 6j-symbol. -/
theorem endScalar_denote_tetraDrawing (hθ : IsTwist θ) {a b c d e g : ι × Bool}
    (f₀ : multiplicitySpace V a b c) (f₁ : multiplicitySpace V (negLeg c) d e)
    (f₂ : multiplicitySpace V (negLeg e) g (negLeg a))
    (f₃ : multiplicitySpace V (negLeg g) (negLeg d) (negLeg b)) :
    (letI := twistPivotal θ hθ
     endScalar k ((denote (graphCoupons C)).map (tetraDrawing (graphCoupons C) (legEnd V a)
       (legEnd V b) (legEnd V c) (legEnd V d) (legEnd V e) (legEnd V g) (legVector V f₀)
       (legVector V f₁) (legVector V f₂) (legVector V f₃)))) =
      normalisedSixJ k θ V f₀ f₁ f₂ f₃ := by
  let _ := twistPivotal θ hθ
  have h₁ := fun i => (denote_capRight_twistPivotal V hθ i).1
  have h₀ := fun i => (denote_capRight_twistPivotal V hθ i).2
  rw [normalisedSixJ_eq_pairVectors]
  refine congrArg (endScalar k) ((denote_tetraDrawing _ _ _ _ _ _ _ _ _ _ _).trans ?_)
  obtain ⟨i₁, _ | _⟩ := a <;> obtain ⟨i₂, _ | _⟩ := b <;> obtain ⟨i₃, _ | _⟩ := c <;>
    obtain ⟨i₄, _ | _⟩ := d <;> obtain ⟨i₅, _ | _⟩ := e <;> obtain ⟨i₆, _ | _⟩ := g <;>
    simp only [capOf, legVector, negLeg, legEnd, h₁, h₀] <;>
    exact congrArg₂ (pairVectors _)
      (congrArg₂ (mergeEdge _) (Category.comp_id _) (Category.comp_id _))
      (congrArg₂ (mergeInner _) (Category.comp_id _) (Category.comp_id _))

end Legs

/-! ### The Reshetikhin–Turaev values -/

section Values

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] {k : Type*} [Field k] [Linear k C] [IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C} {ι : Type*} (V : ι → C)

variable (k) in
/-- A ribbon fusion category is spherical with the pivotal structure of its twist. -/
theorem isSphericalFusion_twistPivotal (hθ : IsRibbon θ) :
    @TensorCat.IsSphericalFusion k _ C _ _ _ _ _ (twistPivotal θ hθ.1) :=
  let _ := twistPivotal θ hθ.1
  { leftTrace_eq_rightTrace := (isSpherical_twistPivotal hθ).leftTrace_eq_rightTrace }

/-- In a ribbon fusion category the pairing is the Reshetikhin–Turaev value of the planar theta
graph. -/
theorem reshetikhinTuraev_thetaDrawing (hθ : IsRibbon θ) {x y z : ι × Bool}
    (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    @reshetikhinTuraev C _ _ _ (twistPivotal θ hθ.1) k _ _ _ (isSphericalFusion_twistPivotal k hθ)
      (Quot.mk _ (thetaDrawing (graphCoupons C) (legEnd V x) (legEnd V y) (legEnd V z)
        (legVector V f) (legVector V g))) = multiplicityPairing k θ V f g :=
  endScalar_denote_thetaDrawing V k hθ.1 f g

/-- In a ribbon fusion category the 6j-symbol is the Reshetikhin–Turaev value of the planar
tetrahedral graph. -/
theorem reshetikhinTuraev_tetraDrawing (hθ : IsRibbon θ) {a b c d e g : ι × Bool}
    (f₀ : multiplicitySpace V a b c) (f₁ : multiplicitySpace V (negLeg c) d e)
    (f₂ : multiplicitySpace V (negLeg e) g (negLeg a))
    (f₃ : multiplicitySpace V (negLeg g) (negLeg d) (negLeg b)) :
    @reshetikhinTuraev C _ _ _ (twistPivotal θ hθ.1) k _ _ _ (isSphericalFusion_twistPivotal k hθ)
      (Quot.mk _ (tetraDrawing (graphCoupons C) (legEnd V a) (legEnd V b) (legEnd V c)
        (legEnd V d) (legEnd V e) (legEnd V g) (legVector V f₀) (legVector V f₁)
        (legVector V f₂) (legVector V f₃))) = normalisedSixJ k θ V f₀ f₁ f₂ f₃ :=
  endScalar_denote_tetraDrawing V k hθ.1 f₀ f₁ f₂ f₃

end Values

end FurtherTheory.ShadowGraph
