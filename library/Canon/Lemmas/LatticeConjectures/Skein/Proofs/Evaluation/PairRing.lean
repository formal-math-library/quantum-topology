/-
A ring round a state and its probe in the box of an edge.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Fold
import Canon.Lemmas.LatticeConjectures.Skein.Evaluation.RingCut
import Canon.Lemmas.RibbonGraph.BraidPaths
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.SlideMaps
import Canon.Lemmas.RibbonGraph.TubeAlgebra
import Canon.Lemmas.RibbonGraph.TubeMaps

/-!
# A ring round a strand and its probe

The open Hopf link of two strands of opposite directions carries the two strands along a path of
rectangles, while the ring runs outside them. A box that undoes the path of rectangles makes the
strands straight: they become the strand of a state and its probe in the chart of an edge, and
the ring stays away from both.

## Main definitions

* `LatticeConjectures.Skein.IsStill`: smooth paths of blocks that rest outside the times `[0, 1]`.
* `LatticeConjectures.Skein.joinPath`: two paths of blocks run one after the other.
* `LatticeConjectures.Skein.IsClear`: figures clear of a square moving along a path.
* `LatticeConjectures.Skein.encircledPath`: the path of a row that is encircled.
* `LatticeConjectures.Skein.pairRing`: two strands encircled at the heights `[1 / 2, 3 / 4]`.
* `LatticeConjectures.Skein.axisPath`: the path of the two strands.
* `LatticeConjectures.Skein.ringFigure`: the ring alone.
* `LatticeConjectures.Skein.depthSquash`, `LatticeConjectures.Skein.ringTube`: the box that
  straightens the two strands, after the depth is squashed to its middle.

## Main results

* `LatticeConjectures.Skein.figure_pairRing`: the strands and the ring.
* `LatticeConjectures.Skein.isPositiveMap_ringTube`, `LatticeConjectures.Skein.mapsTo_ringTube`:
  the box is a positive map into the middle of the chart of the edge.
* `LatticeConjectures.Skein.ringTube_strands`: the straight strands.
* `LatticeConjectures.Skein.exists_ring_clearance`: the ring stays away from them.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-! ### Paths of blocks one after the other -/

/-- A path of blocks that is smooth and rests before the time `0` and after the time `1`. -/
structure IsStill (P : ℝ → Block) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ P
  /-- It rests before the time `0`. -/
  of_le : ∀ t ≤ 0, P t = P 0
  /-- It rests after the time `1`. -/
  of_ge : ∀ t, 1 ≤ t → P t = P 1

/-- A resting path is still. -/
theorem IsStill.of_isResting {P : ℝ → Block} (h : Block.IsResting P) : IsStill P :=
  ⟨h.1, fun t ht => h.2.1 t (by linarith), fun t ht => h.2.2 t (by linarith)⟩

/-- A constant path is still. -/
theorem isStill_const (m : Block) : IsStill fun _ => m :=
  .of_isResting (Block.isResting_const m)

/-- The path that runs along `P` up to the time `1 / 2` and then along `Q`. -/
def joinPath (P Q : ℝ → Block) (t : ℝ) : Block :=
  P (2 * t) + Q (2 * t - 1) - Q 0

section Join

variable {P Q : ℝ → Block} {t : ℝ}

/-- Up to the time `1 / 2` the join runs along the first path. -/
theorem joinPath_of_le (hQ : IsStill Q) (ht : t ≤ 1 / 2) : joinPath P Q t = P (2 * t) := by
  rw [joinPath, hQ.of_le _ (by linarith)]
  simp

/-- From the time `1 / 2` on the join runs along the second path. -/
theorem joinPath_of_ge (hP : IsStill P) (h : P 1 = Q 0) (ht : 1 / 2 ≤ t) :
    joinPath P Q t = Q (2 * t - 1) := by
  rw [joinPath, hP.of_ge _ (by linarith), h]
  simp

/-- The join starts where the first path starts. -/
theorem joinPath_zero (hQ : IsStill Q) : joinPath P Q 0 = P 0 := by
  rw [joinPath_of_le hQ (by norm_num), mul_zero]

/-- The join ends where the second path ends. -/
theorem joinPath_one (hP : IsStill P) (h : P 1 = Q 0) : joinPath P Q 1 = Q 1 := by
  rw [joinPath_of_ge hP h (by norm_num)]
  norm_num

/-- The join of still paths is still. -/
theorem IsStill.join (hP : IsStill P) (hQ : IsStill Q) (h : P 1 = Q 0) :
    IsStill (joinPath P Q) where
  contDiff := ((hP.contDiff.comp (contDiff_const.mul contDiff_id)).add
    (hQ.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const
  of_le t ht := by
    rw [joinPath_zero hQ, joinPath_of_le hQ (by linarith), hP.of_le _ (by linarith)]
  of_ge t ht := by
    rw [joinPath_one hP h, joinPath_of_ge hP h (by linarith), hQ.of_ge _ (by linarith)]

/-- A join of rectangles consists of rectangles. -/
theorem isRect_joinPath (hP : IsStill P) (hQ : IsStill Q) (h : P 1 = Q 0)
    (rP : ∀ t, Block.IsRect (P t)) (rQ : ∀ t, Block.IsRect (Q t)) (t : ℝ) :
    Block.IsRect (joinPath P Q t) := by
  rcases le_total t (1 / 2) with ht | ht
  · rw [joinPath_of_le hQ ht]
    exact rP _
  · rw [joinPath_of_ge hP h ht]
    exact rQ _

variable {C : Type u} [Category.{v} C]

/-- Ribbons carried along a join are the ribbons carried along the two paths, stacked. -/
theorem tubeFigure_joinPath (A : Boundary C) (hP : IsStill P) (hQ : IsStill Q) (h : P 1 = Q 0) :
    A.tubeFigure (joinPath P Q) =
      (A.tubeFigure P).map (squeeze false) ⊔ (A.tubeFigure Q).map (squeeze true) := by
  rw [A.tubeFigure_eq_iSup_curveFigure (hP.join hQ h).contDiff,
    A.tubeFigure_eq_iSup_curveFigure hP.contDiff, A.tubeFigure_eq_iSup_curveFigure hQ.contDiff]
  rw [Figure.map_iSup, Figure.map_iSup, ← iSup_sup_eq]
  refine iSup_congr fun a => ?_
  by_cases ha : a ∈ A.pts
  swap
  · simp [ha, Figure.map_bot]
  simp only [ha, iSup_pos]
  have hd : ∀ {R : ℝ → Block}, ContDiff ℝ ∞ R → Differentiable ℝ
      fun τ => (((R τ).app a.1).1, ((R τ).app a.1).2, τ) := fun {R} hR => by
    have := (Block.contDiff_tube hR).comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id) :
        ContDiff ℝ ∞ fun τ : ℝ => ((a.1.1, a.1.2, τ) : ℝ × ℝ × ℝ))
    exact this.differentiable (by simp)
  have hJ := hd (hP.join hQ h).contDiff
  conv_lhs => rw [curveFigure, ← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1), curveFigureOn_union,
    ← curveFigure_comp_affine (by norm_num : (0 : ℝ) < 1 / 2),
    ← curveFigure_comp_affine (by norm_num : (1 / 2 : ℝ) < 1)]
  simp only [curveFigure]
  rw [curveFigureOn_map_squeeze _ (hd hP.contDiff), curveFigureOn_map_squeeze _ (hd hQ.contDiff)]
  congr 1 <;> refine curveFigureOn_congr zero_lt_one (hJ.comp (by fun_prop))
    (((contDiff_squeeze _).differentiable (by simp)).comp (hd (by first
      | exact hP.contDiff
      | exact hQ.contDiff))) (fun s hs => ?_) (fun s hs => ?_) _ _
  · simp only [Function.comp_apply, squeeze, joinPath_of_le (P := P) hQ
      (t := 0 + (1 / 2 - 0) * s) (by linarith [hs.2]), level, Bool.false_eq_true, if_false,
      show (2 : ℝ) * (0 + (1 / 2 - 0) * s) = s by ring]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    dsimp only
    ring
  · simp only [joinPath_of_le (P := P) hQ (t := 0 + (1 / 2 - 0) * s) (by linarith [hs.2]),
      show (2 : ℝ) * (0 + (1 / 2 - 0) * s) = s by ring, zero_div]
  · simp only [Function.comp_apply, squeeze, joinPath_of_ge hP h
      (t := 1 / 2 + (1 - 1 / 2) * s) (by linarith [hs.1]), level, if_true,
      show (2 : ℝ) * (1 / 2 + (1 - 1 / 2) * s) - 1 = s by ring]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    dsimp only
    ring
  · simp only [joinPath_of_ge hP h (t := 1 / 2 + (1 - 1 / 2) * s) (by linarith [hs.1]),
      show (2 : ℝ) * (1 / 2 + (1 - 1 / 2) * s) - 1 = s by ring, zero_div]

variable [MonoidalCategory C] [RightRigidCategory C]

/-- Stacked expressions that carry one row along two paths carry it along the join. -/
theorem figure_comp_eq_tubeFigure {X Y Z : FreeMonoidalCategory (C × Bool)} {A : Boundary C}
    {f : RibbonDiagramB C X Y} {g : RibbonDiagramB C Y Z} (hP : IsStill P) (hQ : IsStill Q)
    (h : P 1 = Q 0) (hf : f.figure = A.tubeFigure P) (hg : g.figure = A.tubeFigure Q) :
    (f.comp g).figure = A.tubeFigure (joinPath P Q) := by
  rw [tubeFigure_joinPath A hP hQ h, ← hf, ← hg]
  rfl

end Join

/-! ### Figures clear of a moving square -/

section Clear

variable {C : Type u} [Category.{v} C]

/-- A figure is clear of a path of blocks when it stays in the heights of the cube and out of
the open square carried along the path. -/
def IsClear (P : ℝ → Block) (F : Figure C) : Prop :=
  ∀ z ∈ F.1, z.1.2.2 ∈ Icc (0 : ℝ) 1 ∧
    ∀ q ∈ openSquare, (P z.1.2.2).app q ≠ (z.1.1, z.1.2.1)

/-- The empty figure is clear of every path. -/
theorem isClear_bot (P : ℝ → Block) : IsClear P (⊥ : Figure C) := fun _ hz => absurd hz id

/-- A union of clear figures is clear. -/
theorem IsClear.sup {P : ℝ → Block} {F G : Figure C} (hF : IsClear P F) (hG : IsClear P G) :
    IsClear P (F ⊔ G) := fun z hz => hz.elim (hF z) (hG z)

/-- Two clear figures, stacked, are clear of the join. -/
theorem IsClear.join {P Q : ℝ → Block} {F G : Figure C} (hF : IsClear P F) (hG : IsClear Q G)
    (hP : IsStill P) (hQ : IsStill Q) (h : P 1 = Q 0) :
    IsClear (joinPath P Q) (F.map (squeeze false) ⊔ G.map (squeeze true)) := by
  rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
  · obtain ⟨ht, hq⟩ := hF w hw
    simp only [squeeze, level]
    norm_num
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, fun a b hab => ?_⟩
    rw [joinPath_of_le hQ (by linarith [ht.2]), show 2 * (w.1.2.2 / 2) = w.1.2.2 by ring]
    exact hq _ hab
  · obtain ⟨ht, hq⟩ := hG w hw
    simp only [squeeze, level]
    norm_num
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, fun a b hab => ?_⟩
    rw [joinPath_of_ge hP h (by linarith [ht.1]),
      show 2 * ((1 + w.1.2.2) / 2) - 1 = w.1.2.2 by ring]
    exact hq _ hab

/-- A block moves clear figures to clear figures. -/
theorem IsClear.comp_left {P : ℝ → Block} {F : Figure C} (hF : IsClear P F) {m : Block}
    (hm : m.det ≠ 0) :
    IsClear (fun t => m.comp (P t)) (F.map (Block.tube fun _ => m)) := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨ht, hq⟩ := hF w hw
  refine ⟨ht, fun q hq' e => hq q hq' (Block.app_injective hm ?_)⟩
  rwa [Block.app_comp] at e

/-- A figure in the cube, moved along a path whose squares miss those of `P`, is clear of `P`. -/
theorem isClear_map_tube {P Q : ℝ → Block} {F : Figure C}
    (hF : ∀ z ∈ F.1, (z.1.1, z.1.2.1) ∈ openSquare ∧ z.1.2.2 ∈ Icc (0 : ℝ) 1)
    (h : ∀ t, Disjoint ((P t).app '' openSquare) ((Q t).app '' openSquare)) :
    IsClear P (F.map (Block.tube Q)) := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨hs, ht⟩ := hF w hw
  refine ⟨ht, fun q hq e => (h w.1.2.2).le_bot ⟨⟨q, hq, rfl⟩, ?_⟩⟩
  exact ⟨_, hs, e.symm⟩

/-- The vertical ribbons over a boundary lie in the cube. -/
theorem cylinder_mem_cube (A : Boundary C) :
    ∀ z ∈ A.cylinder.1, (z.1.1, z.1.2.1) ∈ openSquare ∧ z.1.2.2 ∈ Icc (0 : ℝ) 1 := by
  rintro _ ⟨a, ha, t, ht, x, -, y, -, w, rfl⟩
  exact ⟨A.mem_openSquare a ha, ht⟩

/-- The images of the open square under two rectangles one of which is never in front of the
other are disjoint. -/
theorem disjoint_image_openSquare {m n : Block} (hm : Block.IsRect m) (hn : Block.IsRect n)
    (h : Block.Behind m n) : Disjoint (m.app '' openSquare) (n.app '' openSquare) := by
  obtain ⟨a1, a2, a3, a4, -⟩ := hm
  obtain ⟨b1, b2, b3, b4, -⟩ := hn
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  simp only [openSquare, mem_prod, mem_Ioo] at hp hq
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [Block.app_fst, Block.app_snd, a1, a2, b1, b2, mul_zero, add_zero] at e1 e2
  rcases h with h | h | h <;> simp only [Block.YBelow, Block.XBelow] at h
  · nlinarith [mul_pos hq.2.1 b4, mul_lt_mul_of_pos_right hp.2.2 a4]
  · nlinarith [mul_pos hp.2.1 a4, mul_lt_mul_of_pos_right hq.2.2 b4]
  · nlinarith [mul_pos hq.1.1 b3, mul_lt_mul_of_pos_right hp.1.2 a3]

end Clear

/-! ### Two strands encircled -/

/-- The path of a row in the expression that encircles it. -/
def encircledPath : ℝ → Block :=
  joinPath (Block.slide Block.one Block.lHalf) <| joinPath (fun _ => Block.lHalf) <|
    joinPath (Block.slide Block.lHalf (Block.lHalf.comp Block.lHalf)) <|
      joinPath (fun t => Block.lHalf.comp
          (joinPath (Block.cross Block.front Block.lHalf Block.rHalf)
            (Block.cross Block.back Block.rHalf Block.lHalf) t)) <|
        joinPath (Block.slide (Block.lHalf.comp Block.lHalf) Block.lHalf) <|
          joinPath (fun _ => Block.lHalf) (Block.slide Block.lHalf Block.one)

/-- The path of the two strands: the identity outside the heights `[1 / 2, 3 / 4]`. -/
def axisPath : ℝ → Block :=
  joinPath (fun _ => Block.one) (joinPath encircledPath fun _ => Block.one)

/-- The two crossings of a strand with the ring, one after the other, are still. -/
theorem isStill_crossings :
    IsStill (joinPath (Block.cross Block.front Block.lHalf Block.rHalf)
      (Block.cross Block.back Block.rHalf Block.lHalf)) :=
  (IsStill.of_isResting (Block.isResting_cross _ _ _)).join
    (.of_isResting (Block.isResting_cross _ _ _))
    (by rw [Block.cross_of_ge _ _ _ (by norm_num), Block.cross_of_le _ _ _ (by norm_num)])

/-- The stages of the path of an encircled row are still and fit together. -/
theorem encircledPath_stages :
    let c := fun t => Block.lHalf.comp (joinPath (Block.cross Block.front Block.lHalf Block.rHalf)
      (Block.cross Block.back Block.rHalf Block.lHalf) t)
    let p₇ := Block.slide Block.lHalf Block.one
    let p₆ := joinPath (fun _ => Block.lHalf) p₇
    let p₅ := joinPath (Block.slide (Block.lHalf.comp Block.lHalf) Block.lHalf) p₆
    let p₄ := joinPath c p₅
    let p₃ := joinPath (Block.slide Block.lHalf (Block.lHalf.comp Block.lHalf)) p₄
    let p₂ := joinPath (fun _ => Block.lHalf) p₃
    IsStill c ∧ (∀ t, Block.IsRect (c t)) ∧
    (IsStill p₇ ∧ p₇ 0 = Block.lHalf ∧ p₇ 1 = Block.one ∧ ∀ t, Block.IsRect (p₇ t)) ∧
    (IsStill p₆ ∧ p₆ 0 = Block.lHalf ∧ p₆ 1 = Block.one ∧ ∀ t, Block.IsRect (p₆ t)) ∧
    (IsStill p₅ ∧ p₅ 0 = Block.lHalf.comp Block.lHalf ∧ p₅ 1 = Block.one ∧
      ∀ t, Block.IsRect (p₅ t)) ∧
    (IsStill p₄ ∧ p₄ 0 = Block.lHalf.comp Block.lHalf ∧ p₄ 1 = Block.one ∧
      ∀ t, Block.IsRect (p₄ t)) ∧
    (IsStill p₃ ∧ p₃ 0 = Block.lHalf ∧ p₃ 1 = Block.one ∧ ∀ t, Block.IsRect (p₃ t)) ∧
    (IsStill p₂ ∧ p₂ 0 = Block.lHalf ∧ p₂ 1 = Block.one ∧ ∀ t, Block.IsRect (p₂ t)) ∧
    (IsStill encircledPath ∧ encircledPath 0 = Block.one ∧ encircledPath 1 = Block.one ∧
      ∀ t, Block.IsRect (encircledPath t)) := by
  intro c p₇ p₆ p₅ p₄ p₃ p₂
  have key : ∀ {P Q : ℝ → Block} {e : Block}, IsStill P → (∀ t, Block.IsRect (P t)) →
      P 1 = e → (IsStill Q ∧ Q 0 = e ∧ Q 1 = Block.one ∧ ∀ t, Block.IsRect (Q t)) →
      IsStill (joinPath P Q) ∧ joinPath P Q 0 = P 0 ∧ joinPath P Q 1 = Block.one ∧
        ∀ t, Block.IsRect (joinPath P Q t) := fun {P Q e} hP rP he hQ =>
    have h := he.trans hQ.2.1.symm
    ⟨hP.join hQ.1 h, joinPath_zero hQ.1, (joinPath_one hP h).trans hQ.2.2.1,
      isRect_joinPath hP hQ.1 h rP hQ.2.2.2⟩
  have hl := Block.isRect_lHalf
  have hll := hl.comp hl
  have hc : IsStill c := by
    have h := isStill_crossings
    exact ⟨Block.contDiff_comp contDiff_const h.contDiff,
      fun t ht => congrArg Block.lHalf.comp (h.of_le t ht),
      fun t ht => congrArg Block.lHalf.comp (h.of_ge t ht)⟩
  have rc : ∀ t, Block.IsRect (c t) := fun t => hl.comp (isRect_joinPath
    (.of_isResting (Block.isResting_cross _ _ _)) (.of_isResting (Block.isResting_cross _ _ _))
    (by rw [Block.cross_of_ge _ _ _ (by norm_num), Block.cross_of_le _ _ _ (by norm_num)])
    Block.isRect_cross_front Block.isRect_cross_back t)
  have sl : ∀ m m', IsStill (Block.slide m m') := fun m m' =>
    .of_isResting (Block.isResting_slide m m')
  have h7 : IsStill p₇ ∧ p₇ 0 = Block.lHalf ∧ p₇ 1 = Block.one ∧ ∀ t, Block.IsRect (p₇ t) :=
    ⟨sl _ _, Block.slide_zero _ _, Block.slide_one _ _, Block.isRect_slide hl Block.isRect_one⟩
  have h6 := key (isStill_const Block.lHalf) (fun _ => hl) rfl h7
  have h5 := key (sl _ _) (Block.isRect_slide hll hl) (Block.slide_one _ _) h6
  rw [Block.slide_zero] at h5
  have h4 := key hc rc (by
    simp only [c, joinPath_one (P := Block.cross Block.front Block.lHalf Block.rHalf)
      (Q := Block.cross Block.back Block.rHalf Block.lHalf)
      (.of_isResting (Block.isResting_cross _ _ _))
      (by rw [Block.cross_of_ge _ _ _ (by norm_num), Block.cross_of_le _ _ _ (by norm_num)]),
      Block.cross_of_ge _ _ _ (by norm_num : (8 : ℝ) / 9 ≤ 1)]) h5
  have hc0 : c 0 = Block.lHalf.comp Block.lHalf := by
    simp only [c, joinPath_zero (P := Block.cross Block.front Block.lHalf Block.rHalf)
      (IsStill.of_isResting (Block.isResting_cross Block.back Block.rHalf Block.lHalf)),
      Block.cross_of_le _ _ _ (by norm_num : (0 : ℝ) ≤ 1 / 9)]
  rw [hc0] at h4
  have h3 := key (sl _ _) (Block.isRect_slide hl hll) (Block.slide_one _ _) h4
  rw [Block.slide_zero] at h3
  have h2 := key (isStill_const Block.lHalf) (fun _ => hl) rfl h3
  have h1 := key (sl _ _) (Block.isRect_slide Block.isRect_one hl) (Block.slide_one _ _) h2
  rw [Block.slide_zero] at h1
  exact ⟨hc, rc, h7, h6, h5, h4, h3, h2, h1⟩

/-- The path of the two strands is still, consists of rectangles and is the identity outside
the heights `[1 / 2, 3 / 4]`. -/
theorem axisPath_spec :
    IsStill axisPath ∧ (∀ t, Block.IsRect (axisPath t)) ∧
      ∀ t, t ≤ 1 / 2 ∨ 3 / 4 ≤ t → axisPath t = Block.one := by
  obtain ⟨-, -, -, -, -, -, -, -, hP, h0, h1, rP⟩ := encircledPath_stages
  have hone := isStill_const Block.one
  have hi := hP.join hone h1
  have hi0 : (Block.one : Block) = joinPath encircledPath (fun _ => Block.one) 0 := by
    rw [joinPath_zero hone, h0]
  refine ⟨hone.join hi hi0, isRect_joinPath hone hi hi0 (fun _ => Block.isRect_one)
    (isRect_joinPath hP hone h1 rP fun _ => Block.isRect_one), ?_⟩
  rintro t (ht | ht)
  · exact joinPath_of_le hi ht
  · rw [axisPath, joinPath_of_ge hone hi0 (by linarith), joinPath_of_ge hP h1 (by linarith)]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The row of a strand directed upwards and its probe, directed downwards. -/
abbrev pairRow (a a' : C) : FreeMonoidalCategory (C × Bool) :=
  (FreeMonoidalCategory.of (a, true)).tensor (FreeMonoidalCategory.of (a', false))

/-- The two strands, encircled by a ring of colour `b` at the heights `[1 / 2, 3 / 4]`. -/
def pairRing (a a' b : C) : RibbonDiagramB C (pairRow a a') (pairRow a a') :=
  ((RibbonDiagramB.id _).comp (RibbonDiagramB.id _)).comp
    ((encircled (pairRow a a') (FreeMonoidalCategory.of (b, true))
      (FreeMonoidalCategory.of (b, false)) (RibbonDiagramB.cup b) (RibbonDiagramB.twist _)
      (RibbonDiagramB.cap b)).comp (RibbonDiagramB.id _))

/-- The ring of `LatticeConjectures.Skein.pairRing`, in the cube. -/
def ringFigure (b : C) : Figure C :=
  ((encirclingLoop b).figure.map (squeeze false)).map (squeeze true)

/-- The value of the encircled strands is the value of the open Hopf link of their row. -/
theorem eval_pairRing [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (a a' b : C) :
    eval θ (pairRing a a' b) = eval θ (encircled (pairRow a a') (FreeMonoidalCategory.of (b, true))
      (FreeMonoidalCategory.of (b, false)) (RibbonDiagramB.cup b) (RibbonDiagramB.twist _)
      (RibbonDiagramB.cap b)) := by
  simp [pairRing, eval_comp, eval_id]

/-- An encircled row of two strands is the union of the strands and the ring. -/
theorem figure_encircled_pairRow (a a' b : C) :
    (encircled (pairRow a a') (FreeMonoidalCategory.of (b, true))
        (FreeMonoidalCategory.of (b, false)) (RibbonDiagramB.cup b) (RibbonDiagramB.twist _)
        (RibbonDiagramB.cap b)).figure =
      (encircled (pairRow a a') FreeMonoidalCategory.unit FreeMonoidalCategory.unit
        (RibbonDiagramB.struct (λ_ FreeMonoidalCategory.unit).inv)
        (RibbonDiagramB.id FreeMonoidalCategory.unit)
        (RibbonDiagramB.struct (λ_ FreeMonoidalCategory.unit).hom)).figure ⊔
        (encirclingLoop b).figure := by
  simp only [encirclingLoop, encircled, figure, boundary, pairRow,
    ← FreeMonoidalCategory.tensor_eq_tensor, ← FreeMonoidalCategory.unit_eq_unit, places, ends,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
    List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
    or_false, iSup_or, iSup_sup_eq, iSup_iSup_eq_left, iSup_false, iSup_bot,
    Boundary.braidFigure, Boundary.cylinder_empty,
    (Boundary.tubeFigure_eq_bot_iff (Boundary.empty : Boundary C) _).2 Boundary.empty_pts,
    Figure.map_bot, bot_sup_eq, sup_bot_eq, Figure.map_sup]
  ac_rfl

/-- The two strands of the open Hopf link follow the path of an encircled row. -/
theorem figure_encircled_axis (a a' : C) :
    (encircled (pairRow a a') FreeMonoidalCategory.unit FreeMonoidalCategory.unit
        (RibbonDiagramB.struct (λ_ FreeMonoidalCategory.unit).inv)
        (RibbonDiagramB.id FreeMonoidalCategory.unit)
        (RibbonDiagramB.struct (λ_ FreeMonoidalCategory.unit).hom)).figure =
      (boundary (pairRow a a')).tubeFigure encircledPath := by
  obtain ⟨hc, -, ⟨s7, e7, -⟩, ⟨s6, e6, -⟩, ⟨s5, e5, -⟩, ⟨s4, e4, -⟩, ⟨s3, e3, -⟩, ⟨s2, e2, -⟩,
    -⟩ := encircledPath_stages
  have sl : ∀ m m', IsStill (Block.slide m m') := fun m m' =>
    .of_isResting (Block.isResting_slide m m')
  refine figure_comp_eq_tubeFigure (sl _ _) s2 ((Block.slide_one _ _).trans e2.symm) ?_ ?_
  · simp [figure, boundary, places, ends, Boundary.tubeFigure_tensor_slide,
      ← FreeMonoidalCategory.tensor_eq_tensor, ← FreeMonoidalCategory.unit_eq_unit,
      iSup_or, iSup_sup_eq]
  refine figure_comp_eq_tubeFigure (isStill_const _) s3 e3.symm ?_ ?_
  · simp [figure, boundary, places, ends, Figure.map_bot, Boundary.tubeFigure,
      -FreeMonoidalCategory.tensor_eq_tensor, -FreeMonoidalCategory.unit_eq_unit]
  refine figure_comp_eq_tubeFigure (sl _ _) s4 ((Block.slide_one _ _).trans e4.symm) ?_ ?_
  · simp [figure, boundary, places, ends, Boundary.tubeFigure_tensor_slide,
      ← FreeMonoidalCategory.tensor_eq_tensor,
      iSup_or, iSup_sup_eq, Block.comp_assoc]
  refine figure_comp_eq_tubeFigure hc s5 ?_ ?_ ?_
  · rw [e5, joinPath_one (.of_isResting (Block.isResting_cross _ _ _))
      (by rw [Block.cross_of_ge _ _ _ (by norm_num), Block.cross_of_le _ _ _ (by norm_num)]),
      Block.cross_of_ge _ _ _ (by norm_num)]
  · change Figure.map _ _ ⊔ Figure.map _ _ = _
    rw [← Boundary.tubeFigure_map_tube _ contDiff_const isStill_crossings.contDiff,
      figure_comp_eq_tubeFigure (A := boundary (pairRow a a'))
        (P := Block.cross Block.front Block.lHalf Block.rHalf)
        (Q := Block.cross Block.back Block.rHalf Block.lHalf)
        (.of_isResting (Block.isResting_cross _ _ _)) (.of_isResting (Block.isResting_cross _ _ _))
        (by rw [Block.cross_of_ge _ _ _ (by norm_num), Block.cross_of_le _ _ _ (by norm_num)])
        (by simp [figure, boundary, Boundary.braidFigure,
          (Boundary.tubeFigure_eq_bot_iff (Boundary.empty : Boundary C) _).2 Boundary.empty_pts])
        (by simp [figure, boundary, Boundary.braidFigure,
          (Boundary.tubeFigure_eq_bot_iff (Boundary.empty : Boundary C) _).2 Boundary.empty_pts])]
    simp [figure, boundary, Boundary.cylinder_empty, Figure.map_bot]
  refine figure_comp_eq_tubeFigure (sl _ _) s6 ((Block.slide_one _ _).trans e6.symm) ?_ ?_
  · simp [figure, boundary, places, ends, Boundary.tubeFigure_tensor_slide,
      ← FreeMonoidalCategory.tensor_eq_tensor,
      iSup_or, iSup_sup_eq, Block.comp_assoc]
  refine figure_comp_eq_tubeFigure (isStill_const _) s7 e7.symm ?_ ?_
  · simp [figure, boundary, places, ends, Figure.map_bot, Boundary.tubeFigure,
      Boundary.cylinder_empty, Boundary.braidFigure, -FreeMonoidalCategory.tensor_eq_tensor,
      -FreeMonoidalCategory.unit_eq_unit]
  · simp [figure, boundary, places, ends, Boundary.tubeFigure_tensor_slide,
      iSup_or, iSup_sup_eq]

/-- The encircled strands are the strands carried along their path, and the ring. -/
theorem figure_pairRing (a a' b : C) :
    (pairRing a a' b).figure =
      (boundary (pairRow a a')).tubeFigure axisPath ⊔ ringFigure b := by
  obtain ⟨-, -, -, -, -, -, -, -, hP, h0, h1, -⟩ := encircledPath_stages
  have hone := isStill_const Block.one
  set A := boundary (pairRow a a') with hA
  change ((figure (RibbonDiagramB.id _)).map (squeeze false) ⊔
        (figure (RibbonDiagramB.id _)).map (squeeze true)).map (squeeze false) ⊔
      ((figure (encircled _ _ _ _ _ _)).map (squeeze false) ⊔
        (figure (RibbonDiagramB.id _)).map (squeeze true)).map (squeeze true) = _
  rw [figure_encircled_pairRow, figure_encircled_axis, ← hA]
  simp only [figure, ← hA, ← Boundary.tubeFigure_one A]
  rw [← tubeFigure_joinPath A hone hone rfl, axisPath,
    show joinPath (fun _ => Block.one) (fun _ => Block.one) = fun _ => Block.one from
      funext fun t => by simp [joinPath],
    tubeFigure_joinPath A hone (hP.join hone h1) (by rw [joinPath_zero hone, h0]),
    tubeFigure_joinPath A hP hone h1]
  simp only [Figure.map_sup, ringFigure]
  ac_rfl

/-! ### The ring is clear of the strands -/

/-- The curves of an expression lie over the open square, in the cube. -/
theorem curves_mem_cube {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y) :
    ∀ z ∈ D.figure.1, (z.1.1, z.1.2.1) ∈ openSquare ∧ z.1.2.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨E, hE⟩ := D.isDrawn
  rw [← hE]
  exact fun z hz =>
    E.mem_openSquare_and_mem_Icc_of_mem_support (E.fst_mem_support_of_mem_figure hz)

/-- The ring of the open Hopf link is clear of the path of the encircled row. -/
theorem isClear_encirclingLoop (b : C) : IsClear encircledPath (encirclingLoop b).figure := by
  obtain ⟨hc, rc, ⟨s7, e7, -⟩, ⟨s6, e6, -⟩, ⟨s5, e5, -⟩, ⟨s4, e4, -⟩, ⟨s3, e3, -⟩, ⟨s2, e2, -⟩,
    -⟩ := encircledPath_stages
  have sl : ∀ m m', IsStill (Block.slide m m') := fun m m' =>
    .of_isResting (Block.isResting_slide m m')
  have hl := Block.isRect_lHalf
  have hr := Block.isRect_rHalf
  have hll := hl.comp hl
  have hlr := hl.comp hr
  have hrl := hr.comp hl
  have hrr := hr.comp hr
  have hpt : ∀ (x : C × Bool) (P Q : ℝ → Block),
      (∀ t, Disjoint ((P t).app '' openSquare) ((Q t).app '' openSquare)) →
        IsClear P ((point x).tubeFigure Q) := fun x P Q h =>
    isClear_map_tube (cylinder_mem_cube (point x)) h
  have hempty : ∀ P : ℝ → Block, (Boundary.empty : Boundary C).tubeFigure P = ⊥ :=
    fun P => (Boundary.tubeFigure_eq_bot_iff _ _).2 Boundary.empty_pts
  refine IsClear.join ?_ ?_ (sl _ _) s2 ((Block.slide_one _ _).trans e2.symm)
  · refine fun z hz => absurd hz ?_
    simp [figure, places, ends, ← FreeMonoidalCategory.unit_eq_unit]
  refine IsClear.join ?_ ?_ (isStill_const _) s3 e3.symm
  · refine IsClear.sup ?_ (isClear_map_tube
      (curves_mem_cube (RibbonDiagramB.cup b))
      fun t => disjoint_image_openSquare hl hr (Or.inl Block.yBelow_lHalf_rHalf))
    refine fun z hz => absurd hz ?_
    simp [figure, boundary, Boundary.cylinder_empty,
      Figure.map_bot]
  refine IsClear.join ?_ ?_ (sl _ _) s4 ((Block.slide_one _ _).trans e4.symm)
  · simp only [figure, places, ends, ← FreeMonoidalCategory.tensor_eq_tensor,
      List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, iSup_or, iSup_sup_eq, iSup_iSup_eq_left, Block.comp_one]
    refine IsClear.sup (hpt _ _ _ fun t => ?_) (hpt _ _ _ fun t => ?_) <;>
      refine disjoint_image_openSquare (Block.isRect_slide hl hll t)
        (Block.isRect_slide (by assumption) (by assumption) t)
        (Or.inl (Block.yBelow_slide ?_ ?_ t)) <;>
      norm_num [Block.YBelow, Block.lHalf, Block.rHalf, Block.comp, Block.app, Block.lin,
        Block.rect]
  refine IsClear.join ?_ ?_ hc s5 (by
    rw [e5, joinPath_one (.of_isResting (Block.isResting_cross _ _ _))
        (by rw [Block.cross_of_ge _ _ _ (by norm_num), Block.cross_of_le _ _ _ (by norm_num)]),
        Block.cross_of_ge _ _ _ (by norm_num)])
  · refine IsClear.sup (IsClear.comp_left (IsClear.join ?_ ?_
      (.of_isResting (Block.isResting_cross _ _ _)) (.of_isResting (Block.isResting_cross _ _ _))
      (by rw [Block.cross_of_ge _ _ _ (by norm_num), Block.cross_of_le _ _ _ (by norm_num)]))
        (by norm_num [Block.det, Block.lHalf, Block.rect])) ?_
    · simp only [figure, boundary, Boundary.braidFigure,
        hempty, bot_sup_eq]
      exact hpt _ _ _ fun t => (disjoint_image_openSquare (Block.isRect_cross_back t)
        (Block.isRect_cross_front t) (Block.behind_cross t)).symm
    · simp only [figure, boundary, Boundary.braidFigure,
        hempty, sup_bot_eq]
      exact hpt _ _ _ fun t => disjoint_image_openSquare (Block.isRect_cross_back t)
        (Block.isRect_cross_front t) (Block.behind_cross t)
    · exact isClear_map_tube (cylinder_mem_cube (point (b, false))) fun t =>
        disjoint_image_openSquare (rc t) hr
          ((Block.Behind.comp_fst (Or.inl Block.yBelow_lHalf_rHalf) hl)
            (isRect_joinPath (.of_isResting (Block.isResting_cross _ _ _))
              (.of_isResting (Block.isResting_cross _ _ _))
              (by rw [Block.cross_of_ge _ _ _ (by norm_num), Block.cross_of_le _ _ _ (by norm_num)])
              Block.isRect_cross_front Block.isRect_cross_back t))
  refine IsClear.join ?_ ?_ (sl _ _) s6 ((Block.slide_one _ _).trans e6.symm)
  · simp only [figure, places, ends, ← FreeMonoidalCategory.tensor_eq_tensor,
      List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, iSup_or, iSup_sup_eq, iSup_iSup_eq_left, Block.comp_one]
    refine IsClear.sup (hpt _ _ _ fun t => ?_) (hpt _ _ _ fun t => ?_) <;>
      refine disjoint_image_openSquare (Block.isRect_slide hll hl t)
        (Block.isRect_slide (by assumption) (by assumption) t)
        (Or.inl (Block.yBelow_slide ?_ ?_ t)) <;>
      norm_num [Block.YBelow, Block.lHalf, Block.rHalf, Block.comp, Block.app, Block.lin,
        Block.rect]
  refine IsClear.join ?_ ?_ (isStill_const _) s7 e7.symm
  · refine IsClear.sup ?_ (isClear_map_tube
      (curves_mem_cube _)
      fun t => disjoint_image_openSquare hl hr (Or.inl Block.yBelow_lHalf_rHalf))
    refine fun z hz => absurd hz ?_
    simp [figure, boundary, Boundary.cylinder_empty,
      Figure.map_bot]
  · refine fun z hz => absurd hz ?_
    simp [figure, places, ends]

/-- The ring is clear of the path of the two strands. -/
theorem isClear_ringFigure (b : C) : IsClear axisPath (ringFigure b) := by
  obtain ⟨-, -, -, -, -, -, -, -, hP, h0, h1, -⟩ := encircledPath_stages
  have hone := isStill_const Block.one
  have h := (isClear_bot (C := C) fun _ => Block.one).join
    ((isClear_encirclingLoop b).join (isClear_bot fun _ => Block.one) hP hone h1) hone
    (hP.join hone h1) (by rw [joinPath_zero hone, h0])
  simpa [axisPath, ringFigure, Figure.map_bot] using h

/-! ### The box -/

/-- The squash of the depth to the middle of the box. -/
def depthSquash (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + Real.arctan (p.1 - 1 / 2) / 16, p.2)

/-- The box in which the encircled strands are the strand and its probe, in the chart of an
edge. -/
def ringTube : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  ringBox ∘ depthSquash ∘ Block.tube fun t => (axisPath t).inv

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The path of the inverse blocks is smooth. -/
theorem contDiff_axisPath_inv : ContDiff ℝ ∞ fun t => (axisPath t).inv := by
  obtain ⟨hs, hr, -⟩ := axisPath_spec
  have h := hs.contDiff
  have hd : ∀ t, (axisPath t).det ≠ 0 := fun t => by
    obtain ⟨h1, h2, h3, h4, -⟩ := hr t
    rw [Block.det, h1, h2]
    simp [h3.ne', h4.ne']
  revert h hd
  generalize axisPath = P
  intro h hd
  unfold Block.inv Block.det at *
  fun_prop (disch := exact hd)

/-- The blocks of the path of the strands are invertible, with positive determinant. -/
theorem det_axisPath_pos (t : ℝ) : 0 < (axisPath t).det := by
  obtain ⟨h1, h2, h3, h4, -⟩ := axisPath_spec.2.1 t
  rw [Block.det, h1, h2, zero_mul, sub_zero]
  positivity

/-- The derivative of the squash of the depth. -/
theorem fderiv_depthSquash (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ depthSquash p v = (v.1 / (1 + (p.1 - 1 / 2) ^ 2) / 16, v.2) := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  have h2 := (((h1.sub_const (1 / 2 : ℝ)).arctan).mul_const (16⁻¹ : ℝ)).const_add (1 / 2 : ℝ)
  have h : HasFDerivAt depthSquash _ p :=
    (h2.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp [depthSquash, div_eq_mul_inv])
  rw [h.fderiv]
  simp [div_eq_mul_inv]
  ring

/-- The squash of the depth is smooth. -/
theorem contDiff_depthSquash : ContDiff ℝ ∞ depthSquash := by
  unfold depthSquash
  have := Real.contDiff_arctan (n := ∞)
  fun_prop

/-- The squash of the depth is injective. -/
theorem depthSquash_injective : Function.Injective depthSquash := fun p q e => by
  simp only [depthSquash, Prod.mk.injEq] at e
  have h : Real.arctan (p.1 - 1 / 2) = Real.arctan (q.1 - 1 / 2) := by linarith [e.1]
  exact Prod.ext (by linarith [Real.arctan_injective h]) e.2

/-- The box is a positive map of space. -/
theorem isPositiveMap_ringTube : IsPositiveMap ringTube univ where
  contDiffOn := (((contDiffOn_univ.1 isPositiveMap_ringBox.contDiffOn).comp
    contDiff_depthSquash).comp (Block.contDiff_tube contDiff_axisPath_inv)).contDiffOn
  injOn := (((injOn_univ.1 isPositiveMap_ringBox.injOn).comp
    depthSquash_injective).comp (Block.tube_injective fun t => by
      rw [Block.det_inv (det_axisPath_pos t).ne']
      exact inv_ne_zero (det_axisPath_pos t).ne')).injOn
  det_pos p _ := by
    have hB : Differentiable ℝ ringBox :=
      (contDiffOn_univ.1 isPositiveMap_ringBox.contDiffOn).differentiable (by simp)
    have hS : Differentiable ℝ depthSquash := contDiff_depthSquash.differentiable (by simp)
    have hT : Differentiable ℝ (Block.tube fun t => (axisPath t).inv) :=
      (Block.contDiff_tube contDiff_axisPath_inv).differentiable (by simp)
    set q := Block.tube (fun t => (axisPath t).inv) p
    have e : fderiv ℝ ringTube p = (fderiv ℝ ringBox (depthSquash q)).comp
        ((fderiv ℝ depthSquash q).comp (fderiv ℝ (Block.tube fun t => (axisPath t).inv) p)) := by
      rw [ringTube, fderiv_comp p (hB _) ((hS.comp hT) p), fderiv_comp p (hS _) (hT p)]
      rfl
    simp only [e, ContinuousLinearMap.comp_apply]
    rw [det3_map (fderiv ℝ ringBox (depthSquash q)), det3_map (fderiv ℝ depthSquash q),
      Block.det3_fderiv_tube contDiff_axisPath_inv]
    refine mul_pos (isPositiveMap_ringBox.det_pos _ (mem_univ _)) (mul_pos ?_ (mul_pos ?_ ?_))
    · simp only [fderiv_depthSquash, det3]
      norm_num
      positivity
    · rw [Block.det_inv (det_axisPath_pos _).ne']
      exact inv_pos.2 (det_axisPath_pos _)
    · norm_num [det3]

/-- The box undoes the path of the strands. -/
theorem ringTube_tube_axisPath (p : ℝ × ℝ × ℝ) :
    ringTube (Block.tube axisPath p) = ringBox (depthSquash p) := by
  simp [ringTube, Block.tube, Block.app_inv_app (det_axisPath_pos _).ne']

/-- The box carries the height to the length along the edge and stays in the chart of the edge
across it. -/
theorem ringTube_range (p : ℝ × ℝ × ℝ) : (ringTube p).1 = 3 / 8 + p.2.2 / 4 ∧
    (ringTube p).2.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧
    (ringTube p).2.2 ∈ Ioo (-(1 / 4) : ℝ) (7 / 8) := by
  simp only [ringTube, Function.comp_apply, ringBox, foldPoint, mem_Ioo]
  set q := depthSquash (Block.tube (fun t => (axisPath t).inv) p)
  have hq : q.2.2 = p.2.2 := rfl
  have hw : 2 / 5 < q.1 := by
    simp only [q, depthSquash]
    nlinarith [Real.neg_pi_div_two_lt_arctan
      ((Block.tube (fun t => (axisPath t).inv) p).1 - 1 / 2), Real.pi_lt_d2]
  have hr : foldRadius q.1 < 1 / 2 := by
    rw [foldRadius]
    have he : Real.exp (1 / 2 - q.1) < 4 / 3 := by
      calc Real.exp (1 / 2 - q.1) ≤ Real.exp (1 / 10) := Real.exp_le_exp.2 (by linarith)
        _ ≤ 1 / (1 - 1 / 10) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
        _ < 4 / 3 := by norm_num
    linarith
  have hp := foldRadius_pos q.1
  rw [hq]
  refine ⟨rfl, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [Real.abs_cos_le_one (foldAngle q.2.1), Real.abs_sin_le_one (foldAngle q.2.1),
      abs_le.1 (Real.abs_cos_le_one (foldAngle q.2.1)),
      abs_le.1 (Real.abs_sin_le_one (foldAngle q.2.1))]

/-- The box carries the cube near the middle of the chart of the edge. -/
theorem mapsTo_ringTube :
    MapsTo ringTube (Icc 0 1)
      (Icc (3 / 8) (5 / 8) ×ˢ Ioo (-(1 / 2)) (1 / 2) ×ˢ Ioo (-(1 / 4)) (7 / 8)) := fun p hp => by
  obtain ⟨h1, h2, h3⟩ := ringTube_range p
  refine ⟨⟨?_, ?_⟩, h2, h3⟩ <;>
    linarith [show (0 : ℝ) ≤ p.2.2 from hp.1.2.2, show p.2.2 ≤ 1 from hp.2.2.2]

/-- In the box the two strands are the straight strand of a state and its probe. -/
theorem ringTube_strands (t : ℝ) :
    ringTube (Block.tube axisPath (1 / 2, 1 / 4, t)) = (3 / 8 + t / 4, 0, 0) ∧
      ringTube (Block.tube axisPath (1 / 2, 3 / 4, t)) = (3 / 8 + t / 4, 0, 3 / 4) ∧
      ∀ y, fderiv ℝ ringTube (Block.tube axisPath (1 / 2, y, t))
        (fderiv ℝ (Block.tube axisPath) (1 / 2, y, t) (1, 0, 0)) =
          (1 / 16 : ℝ) • fderiv ℝ ringBox (1 / 2, y, t) (1, 0, 0) := by
  have h0 : ∀ y, depthSquash (1 / 2, y, t) = (1 / 2, y, t) := fun y => by simp [depthSquash]
  obtain ⟨e1, e2, -⟩ := ringBox_strands t
  refine ⟨by rw [ringTube_tube_axisPath, h0, e1], by rw [ringTube_tube_axisPath, h0, e2],
    fun y => ?_⟩
  have hA : Differentiable ℝ (Block.tube axisPath) :=
    (Block.contDiff_tube axisPath_spec.1.contDiff).differentiable (by simp)
  have hR : Differentiable ℝ ringTube :=
    (contDiffOn_univ.1 isPositiveMap_ringTube.contDiffOn).differentiable (by simp)
  have hB : Differentiable ℝ ringBox :=
    (contDiffOn_univ.1 isPositiveMap_ringBox.contDiffOn).differentiable (by simp)
  have e : ringTube ∘ Block.tube axisPath = ringBox ∘ depthSquash :=
    funext ringTube_tube_axisPath
  have h := congrArg (fun f => fderiv ℝ f (1 / 2, y, t) (1, 0, 0)) e
  simp only [fderiv_comp _ (hR _) (hA _),
    fderiv_comp _ (hB _) ((contDiff_depthSquash.differentiable (by simp)) _),
    ContinuousLinearMap.comp_apply, h0, fderiv_depthSquash] at h
  rw [h, ← map_smul]
  norm_num

/-- The ring has the same points for every colour, and they form a compact set. -/
theorem ringFigure_points (b b' : C) :
    (Prod.fst '' (ringFigure b).1 : Set (ℝ × ℝ × ℝ)) = Prod.fst '' (ringFigure b').1 ∧
      IsCompact (Prod.fst '' (ringFigure b).1 : Set (ℝ × ℝ × ℝ)) := by
  have hmap : ∀ (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure C),
      (Prod.fst '' (T.map f).1 : Set (ℝ × ℝ × ℝ)) = f '' (Prod.fst '' T.1) := fun f T => by
    simp only [Figure.map, image_image]
  simp only [ringFigure, hmap]
  refine ⟨?_, ?_⟩
  · congr 2
    rw [paint_figure_encirclingLoop b b']
    ext p
    constructor
    · rintro ⟨w, ⟨X, hX, -⟩, rfl⟩
      exact ⟨_, hX, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(w.1, w.2.1, w.2.2.1, b), ⟨w.2.2.2, hw, rfl⟩, rfl⟩
  · obtain ⟨E, hE⟩ := isDrawn_encirclingLoop b
    have h := E.isCompact_support
    rw [E.support_eq_image_figure, hE, figure_encirclingLoop_snd] at h
    simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty, union_empty] at h
    exact (h.image (contDiff_squeeze false).continuous).image (contDiff_squeeze true).continuous

/-- **The ring stays away from the two strands in the box**, uniformly in its colour. -/
theorem exists_ring_clearance :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (b : C), ∀ z ∈ ((ringFigure b).map ringTube).1,
      ¬(|z.1.2.1| < ε ∧ |z.1.2.2| < ε) ∧ ∀ t : ℝ, z.1 ≠ (t, 0, 3 / 4) := by
  rcases isEmpty_or_nonempty C with hC | ⟨⟨b₀⟩⟩
  · exact ⟨1, one_pos, fun b => isEmptyElim b⟩
  set S := ringTube '' (Prod.fst '' (ringFigure b₀).1 : Set (ℝ × ℝ × ℝ)) with hS
  have hSc : IsCompact S := (ringFigure_points b₀ b₀).2.image
    (contDiffOn_univ.1 isPositiveMap_ringTube.contDiffOn).continuous
  have hoff : ∀ p ∈ S, ∀ t : ℝ, p ≠ (t, 0, 0) ∧ p ≠ (t, 0, 3 / 4) := by
    rintro _ ⟨q, ⟨w, hw, rfl⟩, rfl⟩ t
    obtain ⟨-, hcl⟩ := isClear_ringFigure b₀ w hw
    have hinj := injOn_univ.1 isPositiveMap_ringTube.injOn
    constructor <;> intro e
    · have e' := hinj (e.trans (((ringTube_strands (4 * (t - 3 / 8))).1.trans
        (by ring_nf)).symm))
      refine hcl (1 / 2, 1 / 4) (by simp [openSquare]; norm_num) ?_
      simp [e', Block.tube]
    · have e' := hinj (e.trans (((ringTube_strands (4 * (t - 3 / 8))).2.1.trans
        (by ring_nf)).symm))
      refine hcl (1 / 2, 3 / 4) (by simp [openSquare]; norm_num) ?_
      simp [e', Block.tube]
  obtain ⟨ε, hε, hb⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ S, ε ≤ max |p.2.1| |p.2.2| := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨p, hp, hmin⟩ := hSc.exists_isMinOn hne
      (f := fun p : ℝ × ℝ × ℝ => max |p.2.1| |p.2.2|) (by fun_prop)
    refine ⟨_, lt_of_not_ge fun h => (hoff p hp p.1).1 ?_, fun q hq => hmin hq⟩
    have h1 := (le_max_left _ _).trans h
    have h2 := (le_max_right _ _).trans h
    exact Prod.ext rfl (Prod.ext (abs_nonpos_iff.1 h1) (abs_nonpos_iff.1 h2))
  refine ⟨ε, hε, fun b => ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hm : ringTube w.1 ∈ S := ⟨w.1, by
    rw [(ringFigure_points b₀ b).1]
    exact mem_image_of_mem _ hw, rfl⟩
  exact ⟨fun h => (max_lt h.1 h.2).not_ge (hb _ hm), fun t => (hoff _ hm t).2⟩

end LatticeConjectures.Skein
