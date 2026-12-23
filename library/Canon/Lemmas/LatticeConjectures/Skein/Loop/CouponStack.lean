/-
A coupon between two centred boundaries, with legs that slide to their places and turn to the
bases.
-/
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.Eval.Drawing.CouponValue
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeColours
import Canon.Lemmas.RibbonGraph.Lanes
import Canon.Lemmas.RibbonGraph.Stacks

/-!
# A drawn coupon between centred boundaries

For centred boundaries `A` and `B` and a morphism `f` between their evaluations, the drawing of
the coupon of `f` between the rows of their points, with slides of the points below and above it,
stacks to a diagram in the plane of the centres whose value is `f`: its legs are graphs over the
height, in the order of their points.

## Main definitions

* `LatticeConjectures.Skein.baseHeight`: the heights of the two bases of the coupon of this diagram.
* `LatticeConjectures.Skein.bendPath`: the path of a leg, through the slide of its side and to
  its base.

## Main results

* `LatticeConjectures.Skein.exists_coupon_stack`: the diagram, its value and its figure.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonDiagramB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

open RibbonGraphB

/-- The height of a base of the coupon in the stack of a slide, a drawn coupon and a slide. -/
def baseHeight (top : Bool) : ℝ :=
  if top then 5 / 12 else 1 / 3

/-- The second coordinate of a leg of the stack at a height: it follows a path through the slide
of its side and then turns to its base. -/
def bendPath (top : Bool) (γ : ℝ → ℝ) (z : ℝ) : ℝ :=
  γ (if top then 2 * z - 1 else 4 * z) +
    legStep top (12 * z - if top then 5 else 3) * (1 / 4 - γ (if top then 2 * z - 1 else 4 * z) / 2)

/-- A turned path is smooth. -/
theorem contDiff_bendPath (top : Bool) {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (bendPath top γ) := by
  have h : ContDiff ℝ ∞ fun z : ℝ => γ (if top then 2 * z - 1 else 4 * z) := by
    cases top
    · exact hγ.comp (contDiff_const.mul contDiff_id)
    · exact hγ.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact h.add (((contDiff_legStep top).comp ((contDiff_const.mul contDiff_id).sub
    contDiff_const)).mul (contDiff_const.sub (h.div_const 2)))

/-- A turned path stays in the unit interval. -/
theorem bendPath_mem (top : Bool) {γ : ℝ → ℝ} (hγ : ∀ t, γ t ∈ Ioo (0 : ℝ) 1) (z : ℝ) :
    bendPath top γ z ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := hγ (if top then 2 * z - 1 else 4 * z)
  have hl := legStep_nonneg top (12 * z - if top then 5 else 3)
  have hl' := legStep_le_one top (12 * z - if top then 5 else 3)
  constructor <;> simp only [bendPath] <;>
    nlinarith [mul_nonneg h1.le (sub_nonneg.2 hl'), mul_nonneg (sub_pos.2 h2).le (sub_nonneg.2 hl')]

/-- Turning keeps the order of two paths. -/
theorem bendPath_lt (top : Bool) {γ γ' : ℝ → ℝ} (h : ∀ t, γ t < γ' t) (z : ℝ) :
    bendPath top γ z < bendPath top γ' z := by
  simp only [bendPath]
  nlinarith [mul_pos (sub_pos.2 (h (if top then 2 * z - 1 else 4 * z)))
    (show 0 < 1 - legStep top (12 * z - if top then 5 else 3) / 2 by
      linarith [legStep_le_one top (12 * z - if top then 5 else 3)])]

/-- Below the coupon a turned path follows its slide. -/
theorem bendPath_false_of_le (γ : ℝ → ℝ) {z : ℝ} (hz : z ≤ 5 / 18) :
    bendPath false γ z = γ (4 * z) := by
  simp [bendPath, legStep_of_free false (show 12 * z - 3 ≤ 1 / 3 by linarith)]

/-- Above the coupon a turned path follows its slide. -/
theorem bendPath_true_of_ge (γ : ℝ → ℝ) {z : ℝ} (hz : 17 / 36 ≤ z) :
    bendPath true γ z = γ (2 * z - 1) := by
  simp [bendPath, legStep_of_free true (show 2 / 3 ≤ 12 * z - 5 by linarith)]

/-- A turned path ends in the middle half. -/
theorem bendPath_baseHeight_mem (top : Bool) {γ : ℝ → ℝ} (hγ : ∀ t, γ t ∈ Ioo (0 : ℝ) 1) :
    bendPath top γ (baseHeight top) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨h1, h2⟩ := hγ (if top then 2 * baseHeight top - 1 else 4 * baseHeight top)
  rw [bendPath, legStep_of_attached top (by cases top <;> norm_num [baseHeight])]
  constructor <;> linarith

variable {C : Type u} [Category.{v} C]

/-- A curve that is another curve after an increasing affine change of parameter on the unit
interval has the figure of that curve over the image interval, for a constant framing. -/
theorem curveFigure_eq_curveFigureOn_of_affine {γ Γ : ℝ → ℝ × ℝ × ℝ} {k m a b : ℝ} (hk : 0 < k)
    (ha : m = a) (hb : k + m = b) (hγ : Differentiable ℝ γ) (hΓ : Differentiable ℝ Γ)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, γ s = Γ (k * s + m)) (w : ℝ × ℝ × ℝ) (σ : ℝ) (X : C) :
    curveFigure γ (fun _ => w) σ X = curveFigureOn (Icc a b) Γ (fun _ => w) σ X := by
  subst ha hb
  have hl : Differentiable ℝ fun s => Γ (k * s + m) :=
    hΓ.comp ((differentiable_id.const_mul k).add_const m)
  rw [curveFigure, curveFigureOn_congr zero_lt_one hγ hl h (fun _ _ => rfl),
    curveFigureOn_comp_affine_of_pos (Icc 0 1) Γ (fun _ => w) σ X hk m, image_affine_Icc' hk]
  simp

/-- Two pieces of a curve over adjacent intervals form the piece over their union. -/
theorem curveFigureOn_Icc_sup {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (γ ν : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) (X : C) :
    curveFigureOn (Icc a b) γ ν σ X ⊔ curveFigureOn (Icc b c) γ ν σ X =
      curveFigureOn (Icc a c) γ ν σ X := by
  rw [← curveFigureOn_union, Icc_union_Icc_eq_Icc hab hbc]

section Slides

open RibbonGraphB.Lanes

variable {k : ℕ} {a b : Fin k → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
  (hb : ∀ i, b i ∈ Ioo (0 : ℝ) 1) (hinj : Function.Injective a)
  (hab : ∀ i j, a i < a j → b i < b j)

/-- A slide rests at its start up to the time `1 / 3`. -/
theorem slide_pos_of_le (i : Fin k) {t : ℝ} (ht : t ≤ 1 / 3) :
    (slide a b ha hb hinj hab).pos i t = (1 / 2, a i) := by
  change ((1 / 2 : ℝ), _) = _
  rw [smoothStep_of_le (by norm_num) ht]
  simp

/-- A slide rests at its end from the time `2 / 3` on. -/
theorem slide_pos_of_ge (i : Fin k) {t : ℝ} (ht : 2 / 3 ≤ t) :
    (slide a b ha hb hinj hab).pos i t = (1 / 2, b i) := by
  change ((1 / 2 : ℝ), _) = _
  rw [smoothStep_of_ge (by norm_num) ht]
  simp

/-- The points of a slide between increasing families keep their order. -/
theorem strictMono_slide_pos (hma : StrictMono a) (hmb : StrictMono b) (t : ℝ) :
    StrictMono fun i => ((slide a b ha hb hinj hab).pos i t).2 := fun i j hij => by
  have h0 := smoothStep_nonneg (1 / 3) (2 / 3) t
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) t
  change (1 - smoothStep (1 / 3) (2 / 3) t) * _ + _ < (1 - smoothStep (1 / 3) (2 / 3) t) * _ + _
  rcases h0.eq_or_lt with h | h
  · rw [← h]; simpa using hma hij
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hma hij).le (by linarith))
      (mul_lt_mul_of_pos_left (hmb hij) h)

end Slides

/-- Two squeezes of a curve framed by the first coordinate direction. -/
theorem curveFigure_map_squeeze_squeeze (t₁ t₂ : Bool) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : Differentiable ℝ γ) (σ : ℝ) (Z : C) :
    ((curveFigure γ (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z).map (squeeze t₁)).map
        (squeeze t₂) =
      curveFigure (squeeze t₂ ∘ squeeze t₁ ∘ γ) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z := by
  rw [curveFigure, curveFigureOn_map_squeeze t₁ hγ,
    curveFigureOn_map_squeeze t₂
      (γ := squeeze t₁ ∘ γ)
      (fun s => (hasDerivAt_squeeze_comp t₁ (hγ s).hasDerivAt).differentiableAt)]
  simp [curveFigure, Function.comp_def]

/-- A path below, squeezed twice, and the leg of its end form the turned path. -/
theorem curveFigure_sup_leg_eq_bendPath_false {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) {y : ℝ}
    (hy : ∀ t, 2 / 3 ≤ t → γ t = y) (σ : ℝ) (Z : C) :
    ((curveFigure (fun s => ((1 / 2 : ℝ), γ s, s))
          (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z).map (squeeze false)).map (squeeze false) ⊔
        ((curveFigure (leg false y) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z).map
          (squeeze true)).map (squeeze false) =
      curveFigureOn (Icc 0 (baseHeight false)) (fun z => (1 / 2, bendPath false γ z, z))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z := by
  have hs : Differentiable ℝ fun s => ((1 / 2 : ℝ), γ s, s) :=
    (contDiff_const.prodMk (hγ.prodMk contDiff_id)).differentiable (n := ∞) (by simp)
  have hd : Differentiable ℝ fun z => ((1 / 2 : ℝ), bendPath false γ z, z) :=
    (contDiff_const.prodMk ((contDiff_bendPath false hγ).prodMk contDiff_id)).differentiable
      (n := ∞) (by simp)
  have dsq : ∀ top {δ : ℝ → ℝ × ℝ × ℝ}, Differentiable ℝ δ → Differentiable ℝ (squeeze top ∘ δ) :=
    fun top _ h s => (hasDerivAt_squeeze_comp top (h s).hasDerivAt).differentiableAt
  have hl : Differentiable ℝ (leg false y) := (contDiff_leg false y).differentiable (by simp)
  rw [curveFigure_map_squeeze_squeeze _ _ hs, curveFigure_map_squeeze_squeeze _ _ hl,
    curveFigure_eq_curveFigureOn_of_affine (Γ := fun z => (1 / 2, bendPath false γ z, z))
      (k := 1 / 4) (m := 0) (a := 0) (b := 1 / 4) (by norm_num) rfl (by norm_num)
      (dsq _ (dsq _ hs)) hd (fun s hs => ?_),
    curveFigure_eq_curveFigureOn_of_affine (Γ := fun z => (1 / 2, bendPath false γ z, z))
      (k := 1 / 12) (m := 1 / 4) (a := 1 / 4) (b := baseHeight false) (by norm_num) rfl
      (by norm_num [baseHeight]) (dsq _ (dsq _ hl)) hd (fun s hs => ?_),
    curveFigureOn_Icc_sup (by norm_num) (by norm_num [baseHeight])]
  · show _ = ((1 / 2 : ℝ), bendPath false γ _, _)
    simp only [bendPath, Function.comp_apply, leg_apply, squeeze, level, Bool.false_eq_true,
      if_false]
    rw [hy _ (by linarith [hs.1]), show 12 * (1 / 12 * s + 1 / 4) - 3 = s by ring]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp
    ring
  · show _ = ((1 / 2 : ℝ), bendPath false γ _, _)
    rw [bendPath_false_of_le γ (by linarith [hs.2]), show 4 * (1 / 4 * s + 0) = s by ring]
    simp [squeeze, level]
    ring

/-- The leg of the start of a path above and the path, squeezed, form the turned path. -/
theorem leg_sup_curveFigure_eq_bendPath_true {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) {y : ℝ}
    (hy : ∀ t, t ≤ 1 / 3 → γ t = y) (σ : ℝ) (Z : C) :
    ((curveFigure (leg true y) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z).map
          (squeeze true)).map (squeeze false) ⊔
        (curveFigure (fun s => ((1 / 2 : ℝ), γ s, s))
          (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z).map (squeeze true) =
      curveFigureOn (Icc (baseHeight true) 1) (fun z => (1 / 2, bendPath true γ z, z))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z := by
  have hs : Differentiable ℝ fun s => ((1 / 2 : ℝ), γ s, s) :=
    (contDiff_const.prodMk (hγ.prodMk contDiff_id)).differentiable (n := ∞) (by simp)
  have hd : Differentiable ℝ fun z => ((1 / 2 : ℝ), bendPath true γ z, z) :=
    (contDiff_const.prodMk ((contDiff_bendPath true hγ).prodMk contDiff_id)).differentiable
      (n := ∞) (by simp)
  have dsq : ∀ top {δ : ℝ → ℝ × ℝ × ℝ}, Differentiable ℝ δ → Differentiable ℝ (squeeze top ∘ δ) :=
    fun top _ h s => (hasDerivAt_squeeze_comp top (h s).hasDerivAt).differentiableAt
  have hl : Differentiable ℝ (leg true y) := (contDiff_leg true y).differentiable (by simp)
  have hmap : (curveFigure (fun s => ((1 / 2 : ℝ), γ s, s))
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z).map (squeeze true) =
      curveFigure (squeeze true ∘ fun s => ((1 / 2 : ℝ), γ s, s))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z := by
    rw [curveFigure, curveFigureOn_map_squeeze true hs]
    simp [curveFigure, Function.comp_def]
  rw [hmap, curveFigure_map_squeeze_squeeze _ _ hl,
    curveFigure_eq_curveFigureOn_of_affine (Γ := fun z => (1 / 2, bendPath true γ z, z))
      (k := 1 / 12) (m := 5 / 12) (a := baseHeight true) (b := 1 / 2) (by norm_num)
      (by simp [baseHeight]) (by norm_num) (dsq _ (dsq _ hl)) hd (fun s hs => ?_),
    curveFigure_eq_curveFigureOn_of_affine (Γ := fun z => (1 / 2, bendPath true γ z, z))
      (k := 1 / 2) (m := 1 / 2) (a := 1 / 2) (b := 1) (by norm_num) rfl (by norm_num)
      (dsq _ hs) hd (fun s hs => ?_),
    curveFigureOn_Icc_sup (by norm_num [baseHeight]) (by norm_num)]
  · show _ = ((1 / 2 : ℝ), bendPath true γ _, _)
    rw [bendPath_true_of_ge γ (by linarith [hs.1]), show 2 * (1 / 2 * s + 1 / 2) - 1 = s by ring]
    simp [squeeze, level]
    ring
  · show _ = ((1 / 2 : ℝ), bendPath true γ _, _)
    simp only [bendPath, Function.comp_apply, leg_apply, squeeze, level, if_true]
    rw [hy _ (by linarith [hs.2]), show 12 * (1 / 12 * s + 5 / 12) - 5 = s by ring]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp
    ring

omit [Category.{v} C] in
/-- A centred boundary is the boundary of lanes that are at its points. -/
theorem pts_eq_boundary_tracks {A : Boundary C} (hA : A.IsCentred)
    (L : Lanes A.pointList.length) {t : ℝ}
    (h : ∀ j, L.pos j t = (1 / 2, (A.pointList.get j).1.2)) :
    A.pts = ((L.tracks (fun j => (A.pointList.get j).2.2.1)
      fun j => (A.pointList.get j).2.2.2).boundary t).pts := by
  have hpt : ∀ j, A.pointList.get j = ((1 / 2, (A.pointList.get j).1.2), (1, 0),
      (A.pointList.get j).2.2.1, (A.pointList.get j).2.2.2) := fun j => by
    obtain ⟨h1, h2⟩ := hA _ (A.get_pointList_mem j)
    exact Prod.ext (Prod.ext h1 rfl) (Prod.ext h2 rfl)
  ext a
  constructor
  · intro ha
    obtain ⟨j, rfl⟩ := List.get_of_mem (A.mem_pointList.2 ha)
    exact ⟨j, by conv_rhs => rw [hpt j]
                 simp [Lanes.tracks, h]⟩
  · rintro ⟨j, rfl⟩
    have hm := A.get_pointList_mem j
    rw [hpt j] at hm
    simpa [Lanes.tracks, h] using hm

variable [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The row of the points of a boundary has an entry for every point. -/
theorem length_ends_listRow_colWord (A : Boundary C) :
    (ends (listRow A.colWord)).length = A.pointList.length := by
  rw [ends_listRow, Boundary.colWord, List.length_map]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The entries of the row of the points of a boundary are their colours and directions. -/
theorem rowEnd_listRow_colWord (A : Boundary C) (j : Fin A.pointList.length) :
    rowEnd (listRow A.colWord) (Fin.cast (length_ends_listRow_colWord A).symm j) =
      ((A.pointList.get j).2.2.1, (A.pointList.get j).2.2.2) := by
  simp [rowEnd, ends_listRow, Boundary.colWord]
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The row of the points of a boundary is the boundary of lanes that are at its places. -/
theorem pts_boundary_listRow_colWord (A : Boundary C) (L : Lanes A.pointList.length) {t : ℝ}
    (h : ∀ j, L.pos j t =
      (1 / 2, rowY (listRow A.colWord) (Fin.cast (length_ends_listRow_colWord A).symm j))) :
    (boundary (listRow A.colWord)).pts = ((L.tracks (fun j => (A.pointList.get j).2.2.1)
      fun j => (A.pointList.get j).2.2.2).boundary t).pts := by
  ext a
  rw [mem_boundary_pts_iff, ← (finCongr (length_ends_listRow_colWord A).symm).exists_congr_right]
  refine exists_congr fun j => ?_
  rw [finCongr_apply, rowEnd_listRow_colWord]
  simp [Lanes.tracks, h, eq_comm]

/-- The row of the points of a boundary has their objects. -/
theorem map_ptObj_pointList_boundary_colWord (A : Boundary C) :
    A.pointList.map Boundary.ptObj =
      (boundary (listRow A.colWord)).pointList.map Boundary.ptObj := by
  rw [map_ptObj_pointList_boundary, endObjs_eq_map, ends_listRow, Boundary.colWord, List.map_map]
  exact List.map_congr_left fun a _ => by obtain ⟨-, -, -, d⟩ := a; cases d <;> rfl

/-- The drawing of a coupon is its legs, as curves, and its square. -/
theorem figure_couponDrawing_eq_sup {X Y : FreeMonoidalCategory (C × Bool)} (g : obj X ⟶ obj Y) :
    (couponDrawing g).figure =
      (⨆ j, curveFigure (leg false (rowY X j)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
        (outward (rowEnd X j).2) (rowEnd X j).1) ⊔
      (⨆ j, curveFigure (leg true (rowY Y j)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
        (outward (rowEnd Y j).2) (rowEnd Y j).1) ⊔
      (∅, {(unitSquare.domRestrict square,
        Arrow.mk ((rowIso X).hom ≫ g ≫ (rowIso Y).inv))}) := by
  have hlegs : ∀ top (Z : FreeMonoidalCategory (C × Bool)),
      (⨆ z ∈ (places Z).zip (ends Z), legFigure top z.1 z.2) = ⨆ j, curveFigure (leg top (rowY Z j))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (rowEnd Z j).2) (rowEnd Z j).1 :=
    fun top Z => iSup_legFigure_eq top Z
  rw [figure_couponDrawing]
  refine (show _ = (⨆ z ∈ (places X).zip (ends X), legFigure false z.1 z.2) ⊔
    (⨆ z ∈ (places Y).zip (ends Y), legFigure true z.1 z.2) ⊔
    (∅, {(unitSquare.domRestrict square, Arrow.mk ((rowIso X).hom ≫ g ≫ (rowIso Y).inv))})
    from rfl).trans ?_
  rw [hlegs, hlegs]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The square in the middle of the stack is the flat plaque between the two bases. -/
theorem map_squeeze_squeeze_square (a : Arrow C) :
    Figure.map (squeeze false) (Figure.map (squeeze true)
      ((∅, {(unitSquare.domRestrict square, a)}) : Figure C)) =
    (∅, {(unitSquare.domRestrict (flatPlaque (1 / 2, 1 / 4, 1 / 3) (1 / 2) (1 / 12)), a)}) := by
  refine Prod.ext (by simp [Figure.map]) ?_
  simp only [Figure.map, image_singleton]
  refine congrArg singleton (Prod.ext (funext fun q => ?_) rfl)
  simp [square, squeeze, flatPlaque, level]
  constructor <;> ring

/-- A morphism between evaluations, conjugated to the rows and back, is itself as an arrow. -/
theorem arrow_mk_rowIso_conj {X Y : FreeMonoidalCategory (C × Bool)} {P Q : C}
    (h : (boundary X).evalObj = P) (h' : Q = (boundary Y).evalObj) (f : P ⟶ Q) :
    Arrow.mk ((rowIso X).hom ≫
      ((rowEval X).inv ≫ eqToHom h ≫ f ≫ eqToHom h' ≫ (rowEval Y).hom) ≫ (rowIso Y).inv) =
      Arrow.mk f := by
  have key : ∀ {P P' Q Q' : C} (h : P' = P) (h' : Q = Q') (k : P ⟶ Q),
      Arrow.mk (eqToHom h ≫ k ≫ eqToHom h') = Arrow.mk k := by
    intro P P' Q Q' h h' k
    subst h h'
    simp
  simp only [rowEval, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, eqToHom_trans_assoc]
  exact key _ _ f

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

section Diagrams

open RibbonGraphB.Diagram

/-- A diagram swept out by points that slide along the centre line has an identity as value. -/
theorem exists_slide_diagram (hθ : TensorCat.IsRibbon θ) {n : ℕ} (W : MovingPoints (Fin n) C)
    (hW : ∀ i t, (W.pos i t).1 = 1 / 2 ∧ W.frame i t = (1, 0)) {X Y : Boundary C}
    (h0 : X.pts = (W.boundary 0).pts) (h1 : Y.pts = (W.boundary 1).pts)
    (hX : X.IsCentred) (hY : Y.IsCentred)
    (hw : X.pointList.map Boundary.ptObj = Y.pointList.map Boundary.ptObj) :
    ∃ F : Diagram X Y, F.figure = W.figure ∧
      F.presentedVal hθ hX hY = eqToHom (congrArg tensorList hw) := by
  obtain ⟨F, hF⟩ := W.exists_diagram X Y h0 h1
  refine ⟨F, hF, (isCentredEvaluation_presentedVal hθ).upright hX hY F _ hw (by rw [hF]; rfl) ?_⟩
  rw [hF]
  rintro z ⟨i, s, -, a, ha, b, hb, w, rfl⟩
  have hd : (deriv (W.pos i) s).1 = 0 :=
    HasDerivAt.unique (((W.pos_contDiff i).differentiable (by simp) s).hasDerivAt.fst)
      ((hasDerivAt_const s (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => (hW i t).1))
  refine ⟨(hW i s).1, ?_, ?_⟩
  · cases W.dir i <;> simp [MovingPoints.velocity, outward, ha.ne']
  · simp [MovingPoints.velocity, MovingPoints.normal, hd, (hW i s).2, hb]

/-- A turned path over a slide that rests at `a` near its outer end stands at `a` near the face
and ends in the middle half. -/
theorem bendPath_spec (top : Bool) {γ : ℝ → ℝ} {a : ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hmem : ∀ t, γ t ∈ Ioo (0 : ℝ) 1)
    (ha : ∀ t, (if top then 2 / 3 ≤ t else t ≤ 1 / 3) → γ t = a) :
    ContDiff ℝ ∞ (bendPath top γ) ∧ (∀ z, bendPath top γ z ∈ Ioo (0 : ℝ) 1) ∧
      (∀ z, |z - level top| ≤ 1 / 12 → bendPath top γ z = a) ∧
        bendPath top γ (baseHeight top) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  refine ⟨contDiff_bendPath _ hγ, bendPath_mem _ hmem, fun z hz => ?_,
    bendPath_baseHeight_mem _ hmem⟩
  obtain ⟨h₁, h₂⟩ := abs_le.1 hz
  cases top <;> simp only [one_div, level, Bool.false_eq_true, ↓reduceIte, sub_zero,
    neg_le_sub_iff_le_add, tsub_le_iff_right] at h₁ h₂ ha
  · exact (bendPath_false_of_le _ (by linarith)).trans (ha _ (by linarith))
  · exact (bendPath_true_of_ge _ (by linarith)).trans (ha _ (by linarith))

/-- **A drawn coupon between centred boundaries.** For a morphism `f` between the evaluations of
centred boundaries `A` and `B` there are a diagram from `A` to `B` of value `f` and, for both
sides, paths `p top j` of second coordinates, ordered as the points, standing over their points
near their faces and ending in the middle half, such that the figure of the diagram consists of
the graphs of the paths between the faces and the bases and of a rectangle coloured by `f`. -/
theorem exists_coupon_stack (hθ : TensorCat.IsRibbon θ) {A B : Boundary C} (hA : A.IsCentred)
    (hB : B.IsCentred) (f : A.evalObj ⟶ B.evalObj) :
    ∃ (H : Diagram A B)
      (p : ∀ top : Bool, Fin (if top then B else A).pointList.length → ℝ → ℝ),
      H.presentedVal hθ hA hB = f ∧
      (∀ top j, ContDiff ℝ ∞ (p top j) ∧ (∀ z, p top j z ∈ Ioo (0 : ℝ) 1) ∧
        (∀ z, |z - level top| ≤ 1 / 12 →
          p top j z = ((if top then B else A).pointList.get j).1.2) ∧
        p top j (baseHeight top) ∈ Ioo (1 / 4 : ℝ) (3 / 4)) ∧
      (∀ top z, StrictMono fun j => p top j z) ∧
      H.figure = (⨆ top : Bool, ⨆ j, curveFigureOn
          (Icc (if top then baseHeight top else 0) (if top then 1 else baseHeight top))
          (fun z => ((1 / 2 : ℝ), p top j z, z)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
          (outward ((if top then B else A).pointList.get j).2.2.2)
          ((if top then B else A).pointList.get j).2.2.1) ⊔
        (∅, {(unitSquare.domRestrict (flatPlaque (1 / 2, 1 / 4, 1 / 3) (1 / 2) (1 / 12)),
          Arrow.mk f)}) := by
  set X := listRow A.colWord with hX
  set Y := listRow B.colWord with hY
  set eA : Fin A.pointList.length ≃ Fin (ends X).length :=
    finCongr (length_ends_listRow_colWord A).symm with heA
  set eB : Fin B.pointList.length ≃ Fin (ends Y).length :=
    finCongr (length_ends_listRow_colWord B).symm with heB
  have hmA : StrictMono fun j => rowY X (eA j) := fun i j h => strictMono_rowY X (by exact h)
  have hmB : StrictMono fun j => rowY Y (eB j) := fun i j h => strictMono_rowY Y (by exact h)
  have hsA : StrictMono fun j => (A.pointList.get j).1.2 := fun i j h => hA.get_pointList_lt h
  have hsB : StrictMono fun j => (B.pointList.get j).1.2 := fun i j h => hB.get_pointList_lt h
  have hiA : ∀ j, (A.pointList.get j).1.2 ∈ Ioo (0 : ℝ) 1 := fun j =>
    (A.mem_openSquare _ (A.get_pointList_mem j)).2
  have hiB : ∀ j, (B.pointList.get j).1.2 ∈ Ioo (0 : ℝ) 1 := fun j =>
    (B.mem_openSquare _ (B.get_pointList_mem j)).2
  -- the slides
  set LA := Lanes.slide (fun j => (A.pointList.get j).1.2) (fun j => rowY X (eA j)) hiA
    (fun j => rowY_mem X _) hsA.injective (fun i j h => hmA (hsA.lt_iff_lt.1 h)) with hLA
  set LB := Lanes.slide (fun j => rowY Y (eB j)) (fun j => (B.pointList.get j).1.2)
    (fun j => rowY_mem Y _) hiB hmB.injective (fun i j h => hsB (hmB.lt_iff_lt.1 h)) with hLB
  set WA := LA.tracks (fun j => (A.pointList.get j).2.2.1) fun j => (A.pointList.get j).2.2.2
  set WB := LB.tracks (fun j => (B.pointList.get j).2.2.1) fun j => (B.pointList.get j).2.2.2
  have hwA := map_ptObj_pointList_boundary_colWord A
  have hwB := (map_ptObj_pointList_boundary_colWord B).symm
  obtain ⟨F, hF, hFv⟩ := exists_slide_diagram hθ WA (fun i t => ⟨rfl, rfl⟩)
    (pts_eq_boundary_tracks hA LA (Lanes.slide_pos_zero _ _ _ _))
    (pts_boundary_listRow_colWord A LA (Lanes.slide_pos_one _ _ _ _)) hA (isCentred_boundary X) hwA
  obtain ⟨F', hF', hFv'⟩ := exists_slide_diagram hθ WB (fun i t => ⟨rfl, rfl⟩)
    (pts_boundary_listRow_colWord B LB (Lanes.slide_pos_zero _ _ _ _))
    (pts_eq_boundary_tracks hB LB (Lanes.slide_pos_one _ _ _ _)) (isCentred_boundary Y) hB hwB
  -- the drawn coupon
  set e₁ : A.evalObj = (boundary X).evalObj := congrArg tensorList hwA
  set e₂ : (boundary Y).evalObj = B.evalObj := congrArg tensorList hwB
  set g : obj X ⟶ obj Y :=
    (rowEval X).inv ≫ eqToHom e₁.symm ≫ f ≫ eqToHom e₂.symm ≫ (rowEval Y).hom with hg
  set G := couponDrawing g
  have hGv : G.presentedVal hθ (isCentred_boundary X) (isCentred_boundary Y) =
      (rowEval X).hom ≫ g ≫ (rowEval Y).inv :=
    hasValue_coupon g hθ G (figure_couponDrawing g)
  obtain ⟨H₁, hH₁⟩ := Diagram.exists_isStack F G
  obtain ⟨H, hH⟩ := Diagram.exists_isStack H₁ F'
  set pA : Fin A.pointList.length → ℝ → ℝ := fun j => bendPath false fun t => (LA.pos j t).2
    with hpA
  set pB : Fin B.pointList.length → ℝ → ℝ := fun j => bendPath true fun t => (LB.pos j t).2
    with hpB
  let p : ∀ top : Bool, Fin (if top then B else A).pointList.length → ℝ → ℝ :=
    fun top => match top with
      | false => pA
      | true => pB
  have hA₀ : ∀ j t, t ≤ 1 / 3 → (LA.pos j t).2 = (A.pointList.get j).1.2 := fun j t ht => by
    rw [hLA, slide_pos_of_le _ _ _ _ j ht]
  have hB₁ : ∀ j t, 2 / 3 ≤ t → (LB.pos j t).2 = (B.pointList.get j).1.2 := fun j t ht => by
    rw [hLB, slide_pos_of_ge _ _ _ _ j ht]
  refine ⟨H, p, ?_, ?_, ?_, ?_⟩
  · rw [hH.presentedVal_eq hθ hA (isCentred_boundary Y) hB,
      hH₁.presentedVal_eq hθ hA (isCentred_boundary X) (isCentred_boundary Y), hFv, hFv', hGv, hg]
    simp
  · intro top j
    cases top
    · exact bendPath_spec false (LA.contDiff_pos j).snd (fun t => (LA.pos_mem j t).2) (hA₀ j)
    · exact bendPath_spec true (LB.contDiff_pos j).snd (fun t => (LB.pos_mem j t).2) (hB₁ j)
  · intro top z
    cases top
    · exact fun i j hij => bendPath_lt _ (fun t => strictMono_slide_pos _ _ _ _ hsA hmA t hij) z
    · exact fun i j hij => bendPath_lt _ (fun t => strictMono_slide_pos _ _ _ _ hmB hsB t hij) z
  -- the figure
  have hlA : ∀ j, WA.curve j = fun s => ((1 / 2 : ℝ), (LA.pos j s).2, s) := fun j => rfl
  have hlB : ∀ j, WB.curve j = fun s => ((1 / 2 : ℝ), (LB.pos j s).2, s) := fun j => rfl
  have pieceA := fun j => curveFigure_sup_leg_eq_bendPath_false (C := C) (LA.contDiff_pos j).snd
    (y := rowY X (eA j)) fun t ht => by rw [hLA, slide_pos_of_ge _ _ _ _ j ht]
  have pieceB := fun j => leg_sup_curveFigure_eq_bendPath_true (C := C) (LB.contDiff_pos j).snd
    (y := rowY Y (eB j)) fun t ht => by rw [hLB, slide_pos_of_le _ _ _ _ j ht]
  have hrA : ∀ j, rowEnd X (eA j) = ((A.pointList.get j).2.2.1, (A.pointList.get j).2.2.2) :=
    rowEnd_listRow_colWord A
  have hrB : ∀ j, rowEnd Y (eB j) = ((B.pointList.get j).2.2.1, (B.pointList.get j).2.2.2) :=
    rowEnd_listRow_colWord B
  rw [(Prod.ext hH.1 hH.2 :
      H.figure = H₁.figure.map (squeeze false) ⊔ F'.figure.map (squeeze true)),
    (Prod.ext hH₁.1 hH₁.2 :
      H₁.figure = F.figure.map (squeeze false) ⊔ G.figure.map (squeeze true)),
    figure_couponDrawing_eq_sup, ← eA.iSup_comp, ← eB.iSup_comp, hF, hF',
    MovingPoints.figure_eq_iSup_curveFigure, MovingPoints.figure_eq_iSup_curveFigure, iSup_bool_eq]
  simp only [hrA, hrB, Figure.map_sup, Figure.map_iSup, hlA, hlB]
  rw [map_squeeze_squeeze_square, arrow_mk_rowIso_conj]
  change _ = ((⨆ j, curveFigureOn (Icc (baseHeight true) 1) (fun z => ((1 / 2 : ℝ), pB j z, z))
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (outward (B.pointList.get j).2.2.2) (B.pointList.get j).2.2.1) ⊔
    (⨆ j, curveFigureOn (Icc 0 (baseHeight false)) (fun z => ((1 / 2 : ℝ), pA j z, z))
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (outward (A.pointList.get j).2.2.2) (A.pointList.get j).2.2.1)) ⊔ _
  simp only [hpA, hpB, ← pieceA, ← pieceB, iSup_sup_eq]
  simp only [WA, WB, Lanes.tracks]
  unfold MovingPoints.normal
  ac_rfl

end Diagrams

end LatticeConjectures.Skein

end
