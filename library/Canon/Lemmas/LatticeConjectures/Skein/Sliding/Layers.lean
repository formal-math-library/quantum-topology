/-
Expressions in eight layers with two lanes in the middle, and the boxes that cover their parts.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.StackIsotopy
import Canon.Lemmas.RibbonGraph.TubeCalculus
import Canon.Lemmas.Skein.RibbonSkein.Local
import Canon.RibbonDiagram.Figure

/-!
# Layered expressions with a gap in the middle

An expression of eight layers of equal height has, in its four middle layers, two lanes: one in
the quarter `y ≤ 1 / 4` and one in the quarter `3 / 4 ≤ y`.  Two adjacent layers, and each lane,
are drawn in an axis-parallel box by the expression that they form.

## Main definitions

* `LatticeConjectures.Skein.boxMap`: the affine map of the cube onto a box in the last two
  coordinates.
* `LatticeConjectures.Skein.passage`: the expression of eight layers.

## Main results

* `LatticeConjectures.Skein.figure_passage`: the figure of a passage, and
  `LatticeConjectures.Skein.figure_passage_low` and the following lemmas: the same with one box
  drawn by one expression.
* `LatticeConjectures.Skein.mem_map_boxMap_next`: adjacent layers share the points on their
  common face.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

/-- The map of space `(x, y, t) ↦ (x, c + d y, a + b t)`. -/
def boxMap (c d a b : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, c + d * p.2.1, a + b * p.2.2)

/-- The linear part of `boxMap`. -/
def boxLin (d b : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((d • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (b • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

theorem boxLin_apply (d b : ℝ) (v : ℝ × ℝ × ℝ) :
    boxLin d b v = (v.1, d * v.2.1, b * v.2.2) :=
  rfl

theorem hasFDerivAt_boxMap (c d a b : ℝ) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (boxMap c d a b) (boxLin d b) p := by
  have h : boxMap c d a b = fun q => (0, c, a) + boxLin d b q :=
    funext fun q => by simp [boxMap, boxLin_apply]
  rw [h]
  exact (boxLin d b).hasFDerivAt.const_add _

theorem differentiable_boxMap (c d a b : ℝ) : Differentiable ℝ (boxMap c d a b) := fun p =>
  (hasFDerivAt_boxMap c d a b p).differentiableAt

theorem fderiv_boxMap (c d a b : ℝ) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (boxMap c d a b) p = boxLin d b :=
  (hasFDerivAt_boxMap c d a b p).fderiv

theorem squeeze_eq_boxMap (top : Bool) : squeeze top = boxMap 0 1 (level top / 2) (1 / 2) := by
  funext p
  simp only [squeeze, boxMap]
  ext <;> simp
  ring

theorem tube_lHalf_eq_boxMap : Block.tube (fun _ => Block.lHalf) = boxMap 0 (1 / 2) 0 1 := by
  funext p
  simp only [Block.tube, Block.lHalf, Block.app_rect, boxMap]
  ext <;> simp

theorem tube_rHalf_eq_boxMap :
    Block.tube (fun _ => Block.rHalf) = boxMap (1 / 2) (1 / 2) 0 1 := by
  funext p
  simp only [Block.tube, Block.rHalf, Block.app_rect, boxMap]
  ext <;> simp

theorem boxMap_comp (c d a b c' d' a' b' : ℝ) :
    boxMap c' d' a' b' ∘ boxMap c d a b =
      boxMap (c' + d' * c) (d' * d) (a' + b' * a) (b' * b) := by
  funext p
  simp only [Function.comp_apply, boxMap]
  ext <;> simp <;> ring

variable {C : Type u} [Category.{v} C]

theorem map_boxMap_boxMap (F : Figure C) (c d a b c' d' a' b' : ℝ) :
    (F.map (boxMap c d a b)).map (boxMap c' d' a' b') =
      F.map (boxMap (c' + d' * c) (d' * d) (a' + b' * a) (b' * b)) := by
  rw [Figure.map_map (differentiable_boxMap _ _ _ _) (differentiable_boxMap _ _ _ _),
    boxMap_comp]

variable [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a figure under `boxMap`, written out. -/
theorem mem_map_boxMap_iff {F : Figure C} {c d a b : ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (F.map (boxMap c d a b)).1 ↔ ∃ q ∈ F.1,
      (boxMap c d a b q.1, boxLin d b q.2.1, boxLin d b q.2.2.1, q.2.2.2) = z := by
  simp only [Figure.map, mem_image, fderiv_boxMap]

/-- The figure of an expression lies in the closed cube, its squares in the open cube. -/
theorem figure_mem_cube {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y) :
    (∀ z ∈ f.figure.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧ ∀ w ∈ f.figure.2, ∀ q, w.1 q ∈ openCube := by
  obtain ⟨Λ, hΛ⟩ := f.isDrawn
  rw [← hΛ]
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Λ.mem_openSquare_and_mem_Icc_of_mem_support
      (Λ.fst_mem_support_of_mem_figure hz)
    exact ⟨⟨h1.1.1.le, h1.2.1.le, h2.1⟩, ⟨h1.1.2.le, h1.2.2.le, h2.2⟩⟩
  · rintro _ ⟨κ, rfl⟩ q
    exact Λ.plaque_mem_openCube κ q q.2

/-- **Adjacent layers share the points on their common face.** A point of a layer on its top is
a point of the next layer, and a point of the next layer on its bottom one of the layer. -/
theorem mem_map_boxMap_next {X Y Z : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y)
    (g : RibbonDiagramB C Y Z) {c d a b : ℝ} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hb : b ≠ 0) (h : z.1.2.2 = a + b) :
    z ∈ (f.figure.map (boxMap c d a b)).1 ↔ z ∈ (g.figure.map (boxMap c d (a + b) b)).1 := by
  obtain ⟨Λ, hΛ⟩ := f.isDrawn
  obtain ⟨Μ, hΜ⟩ := g.isDrawn
  obtain ⟨δ, hδ, -, -, -, hftop, hfin, -⟩ := Λ.exists_collar
  obtain ⟨ε, hε, -, hgbot, hgin, -, -, -⟩ := Μ.exists_collar
  rw [← hΛ, ← hΜ]
  simp only [mem_map_boxMap_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq1 : q.1.2.2 = 1 := mul_left_cancel₀ hb (by simpa [boxMap] using h)
    have hm := (RibbonDiagramB.boundary Y).mem_cylinder_of_mem_cylinder
      (hftop q hq (by linarith)) (t := 0)
      ⟨le_rfl, zero_le_one⟩ (c := 1) one_pos
    refine ⟨_, hgin _ hm hε.le, ?_⟩
    simp only [one_mul, boxMap, hq1]
    ext <;> simp
  · rintro ⟨q, hq, rfl⟩
    have hq1 : q.1.2.2 = 0 := by simpa [boxMap, hb] using h
    have hm := (RibbonDiagramB.boundary Y).mem_cylinder_of_mem_cylinder
      (hgbot q hq (by linarith)) (t := 1)
      ⟨zero_le_one, le_rfl⟩ (c := 1) one_pos
    refine ⟨_, hfin _ hm (by linarith), ?_⟩
    simp only [one_mul, boxMap, hq1]
    ext <;> simp

/-- Two rows in the outer quarters. -/
abbrev gapRow (L R : FreeMonoidalCategory (C × Bool)) : FreeMonoidalCategory (C × Bool) :=
  (L.tensor FreeMonoidalCategory.unit).tensor (FreeMonoidalCategory.unit.tensor R)

variable {L L' L'' R R' R'' P Q : FreeMonoidalCategory (C × Bool)}

/-- Two expressions in the outer quarters. -/
def lanes (l : RibbonDiagramB C L L') (r : RibbonDiagramB C R R') :
    RibbonDiagramB C (gapRow L R) (gapRow L' R') :=
  (l.tensor (.id FreeMonoidalCategory.unit)).tensor ((RibbonDiagramB.id .unit).tensor r)

/-- The expression drawn in the column of a lane through the four middle layers. -/
def column (c : RibbonDiagramB C L L') (c' : RibbonDiagramB C L' L'') :
    RibbonDiagramB C L L'' :=
  (c.comp (.id L')).comp ((RibbonDiagramB.id L').comp c')

/-- **A passage**: a layer at rest, a layer that opens the two lanes, four layers of lanes, a
layer that closes them and a layer at rest. -/
def passage (bot : RibbonDiagramB C P (gapRow L R)) (l : RibbonDiagramB C L L')
    (r : RibbonDiagramB C R R') (l' : RibbonDiagramB C L' L'') (r' : RibbonDiagramB C R' R'')
    (top : RibbonDiagramB C (gapRow L'' R'') Q) : RibbonDiagramB C P Q :=
  (((RibbonDiagramB.id P).comp bot).comp ((lanes l r).comp (lanes (.id L') (.id R')))).comp
    (((lanes (.id L') (.id R')).comp (lanes l' r')).comp (top.comp (.id Q)))

/-- The layer with the number `n` among eight. -/
abbrev layer (n : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := boxMap 0 1 (n / 8) (1 / 8)

/-- The box of the lane in the quarter `y ≤ 1 / 4`. -/
abbrev leftBox : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := boxMap 0 (1 / 4) 0 1

/-- The box of the lane in the quarter `3 / 4 ≤ y`. -/
abbrev rightBox : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := boxMap (3 / 4) (1 / 4) 0 1

theorem figure_id_unit :
    (RibbonDiagramB.id (FreeMonoidalCategory.unit (C := C × Bool))).figure = (⊥ : Figure C) := by
  refine Prod.ext ?_ ?_
  · refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨a, ha, -⟩ := hz
    exact ha
  · rfl

theorem figure_comp' {X Y Z : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y)
    (g : RibbonDiagramB C Y Z) :
    (f.comp g).figure = f.figure.map (boxMap 0 1 0 (1 / 2)) ⊔
      g.figure.map (boxMap 0 1 (1 / 2) (1 / 2)) := by
  change f.figure.map (squeeze false) ⊔ g.figure.map (squeeze true) = _
  rw [squeeze_eq_boxMap, squeeze_eq_boxMap]
  simp [level]

theorem figure_tensor' {X X' Y Y' : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y)
    (g : RibbonDiagramB C X' Y') :
    (f.tensor g).figure = f.figure.map (boxMap 0 (1 / 2) 0 1) ⊔
      g.figure.map (boxMap (1 / 2) (1 / 2) 0 1) := by
  change f.figure.map (Block.tube fun _ => Block.lHalf) ⊔
    g.figure.map (Block.tube fun _ => Block.rHalf) = _
  rw [tube_lHalf_eq_boxMap, tube_rHalf_eq_boxMap]

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem map_bot (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : (⊥ : Figure C).map f = ⊥ :=
  Prod.ext (image_empty _) (image_empty _)

/-- The figure of two lanes. -/
theorem figure_lanes (l : RibbonDiagramB C L L') (r : RibbonDiagramB C R R') :
    (lanes l r).figure = l.figure.map leftBox ⊔ r.figure.map rightBox := by
  simp only [lanes, figure_tensor', figure_id_unit, map_bot, map_boxMap_boxMap, sup_bot_eq,
    bot_sup_eq]
  norm_num

variable (bot : RibbonDiagramB C P (gapRow L R)) (l : RibbonDiagramB C L L')
  (r : RibbonDiagramB C R R') (l' : RibbonDiagramB C L' L'') (r' : RibbonDiagramB C R' R'')
  (top : RibbonDiagramB C (gapRow L'' R'') Q)

/-- **The figure of a passage.** -/
theorem figure_passage :
    (passage bot l r l' r' top).figure =
      (((RibbonDiagramB.id P).figure.map (layer 0) ⊔ bot.figure.map (layer 1)) ⊔
        ((lanes l r).figure.map (layer 2) ⊔
          (lanes (.id L') (.id R')).figure.map (layer 3))) ⊔
      (((lanes (.id L') (.id R')).figure.map (layer 4) ⊔ (lanes l' r').figure.map (layer 5)) ⊔
        (top.figure.map (layer 6) ⊔ (RibbonDiagramB.id Q).figure.map (layer 7))) := by
  simp only [passage, figure_comp', Figure.map_sup, map_boxMap_boxMap, layer]
  norm_num

/-- The figure of a passage with its second and third layers drawn by one expression. -/
theorem figure_passage_low :
    (passage bot l r l' r' top).figure =
      ((RibbonDiagramB.id P).figure.map (layer 0) ⊔
          (lanes (.id L') (.id R')).figure.map (layer 3) ⊔
          ((lanes (.id L') (.id R')).figure.map (layer 4) ⊔
            (lanes l' r').figure.map (layer 5)) ⊔
          (top.figure.map (layer 6) ⊔ (RibbonDiagramB.id Q).figure.map (layer 7))) ⊔
        (bot.comp (lanes l r)).figure.map (boxMap 0 1 (1 / 8) (1 / 4)) := by
  have h : ∀ a b c d e f g h : Figure C,
      a ⊔ b ⊔ (c ⊔ d) ⊔ (e ⊔ f ⊔ (g ⊔ h)) = a ⊔ d ⊔ (e ⊔ f) ⊔ (g ⊔ h) ⊔ (b ⊔ c) := by
    intros; ac_rfl
  rw [figure_passage, figure_comp' bot, Figure.map_sup, map_boxMap_boxMap, map_boxMap_boxMap]
  norm_num [layer]
  exact h ..

/-- The figure of a passage with its sixth and seventh layers drawn by one expression. -/
theorem figure_passage_high :
    (passage bot l r l' r' top).figure =
      ((RibbonDiagramB.id P).figure.map (layer 0) ⊔ bot.figure.map (layer 1) ⊔
          ((lanes l r).figure.map (layer 2) ⊔
            (lanes (.id L') (.id R')).figure.map (layer 3)) ⊔
          ((lanes (.id L') (.id R')).figure.map (layer 4) ⊔
            (RibbonDiagramB.id Q).figure.map (layer 7))) ⊔
        ((lanes l' r').comp top).figure.map (boxMap 0 1 (5 / 8) (1 / 4)) := by
  have h : ∀ a b c d e f g h : Figure C,
      a ⊔ b ⊔ (c ⊔ d) ⊔ (e ⊔ f ⊔ (g ⊔ h)) = a ⊔ b ⊔ (c ⊔ d) ⊔ (e ⊔ h) ⊔ (f ⊔ g) := by
    intros; ac_rfl
  rw [figure_passage, figure_comp' (lanes l' r'), Figure.map_sup, map_boxMap_boxMap,
    map_boxMap_boxMap]
  norm_num [layer]
  exact h ..

/-- The figure of a passage with the column of its first lane drawn by one expression. -/
theorem figure_passage_left :
    (passage bot l r l' r' top).figure =
      ((RibbonDiagramB.id P).figure.map (layer 0) ⊔ bot.figure.map (layer 1) ⊔
          (top.figure.map (layer 6) ⊔ (RibbonDiagramB.id Q).figure.map (layer 7)) ⊔
          (column r r').figure.map (boxMap (3 / 4) (1 / 4) (1 / 4) (1 / 2))) ⊔
        (column l l').figure.map (boxMap 0 (1 / 4) (1 / 4) (1 / 2)) := by
  rw [figure_passage]
  simp only [figure_lanes, column, figure_comp', Figure.map_sup, map_boxMap_boxMap, layer]
  norm_num
  ac_rfl

/-- The figure of a passage with the column of its second lane drawn by one expression. -/
theorem figure_passage_right :
    (passage bot l r l' r' top).figure =
      ((RibbonDiagramB.id P).figure.map (layer 0) ⊔ bot.figure.map (layer 1) ⊔
          (top.figure.map (layer 6) ⊔ (RibbonDiagramB.id Q).figure.map (layer 7)) ⊔
          (column l l').figure.map (boxMap 0 (1 / 4) (1 / 4) (1 / 2))) ⊔
        (column r r').figure.map (boxMap (3 / 4) (1 / 4) (1 / 4) (1 / 2)) := by
  rw [figure_passage_left]
  ac_rfl

end LatticeConjectures.Skein
