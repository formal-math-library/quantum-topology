import Canon.Lemmas.Links2.RibbonSlices.Rows
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.TubePoints

/-!
# Rows in the drawings of elementary ribbon graphs

The library draws expressions in elementary coloured ribbon graphs in the cube
(`RibbonDiagramB.figure`).  This file reads off the rows in which horizontal planes cut the drawings
of parallel strands, crossings, minima, maxima and the legs of coupons, and sees that their ribbons
are flat.
-/

open CategoryTheory RibbonGraphB Set
open scoped ContDiff

universe v u

noncomputable section

namespace Published2.RibbonSlices

variable {C : Type u} [Category.{v} C]

/-! ### Parallel strands -/

/-- The directions of the two signs: a multiple of the outward direction of a sign points in the
outward direction of another only when the signs agree. -/
theorem outward_pos_iff {ε δ : Bool} {x : ℝ} (hx : 0 < x) :
    0 < outward ε * (x * outward δ) ↔ ε = δ := by
  cases ε <;> cases δ <;> simp [outward, hx, hx.le]

/-- Vertical ribbons over a row of signed colours are cut by each plane in this row. -/
theorem isVertical_cylinder (X : FreeMonoidalCategory (C × Bool)) :
    IsVertical (RibbonDiagramB.boundary X).cylinder 0 1 (RibbonDiagramB.ends X) := by
  have hpts : ∀ a, a ∈ (RibbonDiagramB.boundary X).pts ↔
      ∃ z ∈ (RibbonDiagramB.places X).zip (RibbonDiagramB.ends X),
        a = (z.1.app (1 / 2, 1 / 2), z.1.lin (1, 0), z.2.1, z.2.2) := by
    intro a
    rw [RibbonDiagramB.boundary_pts_eq]
    simp [RibbonDiagramB.point, Boundary.movePt]
  have hrect : ∀ z ∈ (RibbonDiagramB.places X).zip (RibbonDiagramB.ends X), Block.IsRect z.1 :=
    fun z hz => RibbonDiagramB.isRect_of_mem_places X _ (List.of_mem_zip hz).1
  refine ⟨zero_le_one, fun h hh => isRowAt_iff_exists.2 ⟨⟨?_, fun κ hκ => hκ.elim⟩,
    ((RibbonDiagramB.places X).zip (RibbonDiagramB.ends X)).map
      fun z => (z.1.app (1 / 2, 1 / 2), z.2), ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨a, -, t, -, x, hx, y, -, w, rfl⟩ -
    exact mul_ne_zero hx.ne' (by cases a.2.2.2 <;> norm_num [outward])
  · rw [List.map_map]
    exact List.map_snd_zip (RibbonDiagramB.length_places X).ge
  · have := RibbonDiagramB.pairwise_places X
    rw [← List.map_fst_zip (RibbonDiagramB.length_places X).le, List.pairwise_map] at this
    refine List.pairwise_map.2 (this.imp_of_mem fun {z z'} hz hz' hlt => ?_)
    have h1 := hrect z hz
    have h2 := hrect z' hz'
    simp only [Block.app_snd, h1.1, h2.1]
    have : z.1.1.2 + z.1.2.2.2 ≤ z'.1.1.2 := hlt
    linarith [h1.2.2.2.1, h2.2.2.2.1]
  · intro p Y ε
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨m, Y, ε⟩, hz, he⟩
      cases he
      exact ⟨(0, 0, 1 * outward ε), _, ⟨_, (hpts _).2 ⟨_, hz, rfl⟩, h, hh, 1, one_pos, 1, one_pos,
        0, rfl⟩, (outward_pos_iff one_pos).2 rfl⟩
    · rintro ⟨τ, n, ⟨a, ha, t, -, x, hx, y, -, w, he⟩, ho⟩
      obtain ⟨⟨m, Y', δ⟩, hz, rfl⟩ := (hpts _).1 ha
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨h1, h2, -⟩, rfl, -, rfl⟩ := he
      obtain rfl := (outward_pos_iff hx).1 ho
      exact ⟨_, hz, Prod.ext (Prod.ext h1.symm h2.symm) rfl⟩
  · rintro _ ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩ -
    obtain ⟨z, hz, rfl⟩ := (hpts _).1 ha
    have h := hrect z hz
    refine ⟨_, ha, t, ht, x, hx, (z.1.2.1.1)⁻¹, inv_pos.2 h.2.2.1, 0, ?_⟩
    simp [Block.lin, h.1, h.2.2.1.ne']

/-! ### Crossings -/

/-- A single ribbon that is carried upwards along a path of blocks is cut by each plane in one
point. -/
theorem isRowAt_tube (a : C × Bool) {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) {h : ℝ}
    (hh : h ∈ Icc (0 : ℝ) 1) : IsRowAt ((RibbonDiagramB.point a).tubeFigure P) h [a] := by
  have hpt : (RibbonDiagramB.point a).pts = {((1 / 2, 1 / 2), (1, 0), a.1, a.2)} := rfl
  have hsq : ∀ ε : Bool, outward ε * outward ε = 1 := fun ε => by cases ε <;> simp [outward]
  refine isRowAt_iff_exists.2 ⟨⟨fun z hz hzh => ?_, ?_⟩, [((P h).app (1 / 2, 1 / 2), a)], rfl,
    List.pairwise_singleton _ _, fun p Y ε => ?_⟩
  · obtain ⟨t, -, -, h2, -⟩ := Boundary.of_mem_tubeFigure_single hpt hP hz
    exact left_ne_zero_of_mul h2.ne'
  · rintro κ ⟨k, hk, -⟩
    exact hk.elim
  · rw [List.mem_singleton]
    constructor
    · intro he
      cases he
      obtain ⟨⟨q, τ, n, Y'⟩, hz, h1, h2, h3⟩ := Boundary.exists_mem_tubeFigure_single hpt hP hh
      simp only at h1 h2 h3
      subst h1 h3
      refine ⟨τ, n, hz, ?_⟩
      rw [h2, hsq]
      exact one_pos
    · rintro ⟨τ, n, hz, ho⟩
      obtain ⟨t, -, h1, h2, h3⟩ := Boundary.of_mem_tubeFigure_single hpt hP hz
      simp only [Prod.mk.injEq] at h1 h2 h3
      obtain ⟨h1, h1', rfl⟩ := h1
      have hε : ε = a.2 := by
        rcases eq_or_ne ε a.2 with h | h
        · exact h
        · exfalso
          have : outward ε = -outward a.2 := by
            cases ε <;> cases h' : a.2 <;> simp_all [outward]
          rw [this] at ho
          linarith
      exact Prod.ext (Prod.ext h1 h1') (Prod.ext h3 hε)

/-- A single ribbon that is carried upwards along a path of rectangular blocks is flat. -/
theorem flat_tube (a : C × Bool) {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    (hlin : ∀ t, ∃ r > 0, (P t).lin (1, 0) = (r, 0)) :
    ∀ z ∈ ((RibbonDiagramB.point a).tubeFigure P).1,
      (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ ((RibbonDiagramB.point a).tubeFigure P).1 := by
  have hpt : (RibbonDiagramB.point a).pts = {((1 / 2, 1 / 2), (1, 0), a.1, a.2)} := rfl
  intro z hz
  obtain ⟨t, ht, x, hx, y, hy, w, rfl⟩ := (Boundary.mem_tubeFigure_single hpt hP z).1 hz
  obtain ⟨r, hr, he⟩ := hlin t
  refine (Boundary.mem_tubeFigure_single hpt hP _).2 ⟨t, ht, x, hx, r⁻¹, inv_pos.2 hr, 0, ?_⟩
  rw [he]
  simp [hr.ne']

/-- The second coordinate of the centre of the block in a crossing. -/
theorem cross_app_centre_snd (a b b' t : ℝ) :
    ((Block.cross (Block.rect a (1 / 2) 0 1) (Block.rect 0 1 b (1 / 2)) (Block.rect 0 1 b' (1 / 2))
      t).app (1 / 2, 1 / 2)).2 = b + 1 / 4 + (b' - b) * smoothStep (4 / 9) (5 / 9) t := by
  simp only [Block.cross, Block.slide3, Block.rect, Block.comp, Block.app, Block.lin, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring

/-- The block in a crossing is a rectangle. -/
theorem cross_lin (a b b' t : ℝ) : ∃ r > 0,
    (Block.cross (Block.rect a (1 / 2) 0 1) (Block.rect 0 1 b (1 / 2)) (Block.rect 0 1 b' (1 / 2))
      t).lin (1, 0) = (r, 0) := by
  refine ⟨1 - smoothStep (1 / 9) (2 / 9) t / 2 + smoothStep (7 / 9) (8 / 9) t / 2, ?_,
    Prod.ext ?_ ?_⟩
  · linarith [smoothStep_le_one (1 / 9) (2 / 9) t, smoothStep_nonneg (7 / 9) (8 / 9) t]
  · simp only [Block.cross, Block.slide3, Block.rect, Block.comp, Block.app, Block.lin,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul]
    ring
  · simp only [Block.cross, Block.slide3, Block.rect, Block.comp, Block.app, Block.lin,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul]
    ring

/-- A point of the ribbon through a block in a crossing: its slope, seen from the front, is the
speed of the centre of the block in the second coordinate, and in the middle of the crossing it lies
in the half of the square through which the block crosses. -/
theorem of_mem_cross {x : C × Bool} {a b b' : ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ ((RibbonDiagramB.point x).tubeFigure (Block.cross (Block.rect a (1 / 2) 0 1)
        (Block.rect 0 1 b (1 / 2)) (Block.rect 0 1 b' (1 / 2)))).1) :
    z.1.2.1 = b + 1 / 4 + (b' - b) * smoothStep (4 / 9) (5 / 9) z.1.2.2 ∧
      z.2.1.2.1 / z.2.1.2.2 = (b' - b) * deriv (smoothStep (4 / 9) (5 / 9)) z.1.2.2 ∧
      z.2.2.2 = x.1 ∧ 0 < outward x.2 * z.2.1.2.2 ∧ (z.1.2.2 = 1 / 2 → z.1.1 = a + 1 / 4) := by
  have hpt : (RibbonDiagramB.point x).pts = {((1 / 2, 1 / 2), (1, 0), x.1, x.2)} := rfl
  set P := Block.cross (Block.rect a (1 / 2) 0 1) (Block.rect 0 1 b (1 / 2))
    (Block.rect 0 1 b' (1 / 2)) with hPdef
  have hP : ContDiff ℝ ∞ P := Block.contDiff_cross _ _ _
  obtain ⟨t, -, r, hr, y, -, w, rfl⟩ := (Boundary.mem_tubeFigure_single hpt hP z).1 hz
  have hγ : HasDerivAt (fun s : ℝ => (((1 / 2 : ℝ), (1 / 2 : ℝ), s) : ℝ × ℝ × ℝ)) (0, 0, 1) t :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have hd : DifferentiableAt ℝ (fun s => Block.tube P (1 / 2, 1 / 2, s)) t :=
    (((Block.contDiff_tube hP).differentiable (by simp)).differentiableAt).comp t
      hγ.differentiableAt
  have hy : (deriv (fun s => Block.tube P (1 / 2, 1 / 2, s)) t).2.1 =
      (b' - b) * deriv (smoothStep (4 / 9) (5 / 9)) t := by
    have h2 : HasDerivAt (fun s => (Block.tube P (1 / 2, 1 / 2, s)).2.1)
        (deriv (fun s => Block.tube P (1 / 2, 1 / 2, s)) t).2.1 t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    have h3 : HasDerivAt (fun s => b + 1 / 4 + (b' - b) * smoothStep (4 / 9) (5 / 9) s)
        ((b' - b) * deriv (smoothStep (4 / 9) (5 / 9)) t) t :=
      ((((contDiff_smoothStep _ _).differentiable (by simp)).differentiableAt.hasDerivAt).const_mul
        (b' - b)).const_add (b + 1 / 4)
    refine h2.unique (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
    exact cross_app_centre_snd a b b' s
  have hh := Block.deriv_tube_height hP (1 / 2, 1 / 2) t
  have hsq : outward x.2 * outward x.2 = 1 := by cases x.2 <;> simp [outward]
  have h0 : outward x.2 ≠ 0 := by cases x.2 <;> simp [outward]
  refine ⟨cross_app_centre_snd a b b' t, ?_, rfl, ?_, fun ht => ?_⟩
  · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    rw [mul_div_mul_left _ _ (mul_ne_zero hr.ne' h0), hy, hh, div_one]
    rfl
  · simp only [Prod.smul_snd, smul_eq_mul]
    rw [hh, mul_one, mul_left_comm, hsq, mul_one]
    exact hr
  · obtain rfl : t = 1 / 2 := ht
    exact (Block.cross_app_centre_fst a (1 / 2) b b' (by norm_num) (by norm_num)).trans (by norm_num)

/-- The ribbon through a block in a crossing has a point at each height. -/
theorem exists_mem_cross (x : C × Bool) (a b b' : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ z ∈ ((RibbonDiagramB.point x).tubeFigure (Block.cross (Block.rect a (1 / 2) 0 1)
        (Block.rect 0 1 b (1 / 2)) (Block.rect 0 1 b' (1 / 2)))).1, z.1.2.2 = t := by
  have hpt : (RibbonDiagramB.point x).pts = {((1 / 2, 1 / 2), (1, 0), x.1, x.2)} := rfl
  obtain ⟨z, hz, h1, -⟩ := Boundary.exists_mem_tubeFigure_single hpt
    (Block.contDiff_cross (Block.rect a (1 / 2) 0 1) (Block.rect 0 1 b (1 / 2))
      (Block.rect 0 1 b' (1 / 2))) ht
  exact ⟨z, hz, by rw [h1]⟩

/-- Before its midpoint a smooth step is below `1 / 2`. -/
theorem smoothStep_lt_half {t : ℝ} (ht : t < 1 / 2) : smoothStep (4 / 9) (5 / 9) t < 1 / 2 := by
  rcases le_or_gt t (4 / 9) with h | h
  · rw [smoothStep_of_le (by norm_num) h]
    norm_num
  · rw [← smoothStep_half (a := 4 / 9) (b := 5 / 9) (by norm_num) (by norm_num)]
    exact strictMonoOn_smoothStep (by norm_num) ⟨h.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ ht

/-- After its midpoint a smooth step is above `1 / 2`. -/
theorem half_lt_smoothStep {t : ℝ} (ht : 1 / 2 < t) : 1 / 2 < smoothStep (4 / 9) (5 / 9) t := by
  rcases le_or_gt (5 / 9) t with h | h
  · rw [smoothStep_of_ge (by norm_num) h]
    norm_num
  · rw [← smoothStep_half (a := 4 / 9) (b := 5 / 9) (by norm_num) (by norm_num)]
    exact strictMonoOn_smoothStep (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by linarith, h.le⟩ ht

/-- Two ribbons that exchange their places: the ribbon `x` runs from the left to the right through
the half of the square that starts at the first coordinate `a`, and the ribbon `y` runs from the
right to the left through the half that starts at `a'`. -/
def crossFigure (x y : C × Bool) (a a' : ℝ) : Figure C :=
  (RibbonDiagramB.point x).tubeFigure (Block.cross (Block.rect a (1 / 2) 0 1)
      (Block.rect 0 1 0 (1 / 2)) (Block.rect 0 1 (1 / 2) (1 / 2))) ⊔
    (RibbonDiagramB.point y).tubeFigure (Block.cross (Block.rect a' (1 / 2) 0 1)
      (Block.rect 0 1 (1 / 2) (1 / 2)) (Block.rect 0 1 0 (1 / 2)))

/-- The ribbons in a crossing are flat. -/
theorem flat_cross (x y : C × Bool) (a a' : ℝ) : ∀ z ∈ (crossFigure x y a a').1,
    (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ (crossFigure x y a a').1 := by
  rintro z (hz | hz)
  exacts [Or.inl (flat_tube x (Block.contDiff_cross _ _ _) (cross_lin _ _ _) z hz),
    Or.inr (flat_tube y (Block.contDiff_cross _ _ _) (cross_lin _ _ _) z hz)]

/-- Below its middle a crossing is cut in the row `x, y`. -/
theorem isRowAt_cross_below (x y : C × Bool) (a a' : ℝ) {h : ℝ} (hh : h ∈ Ico (0 : ℝ) (1 / 2)) :
    IsRowAt (crossFigure x y a a') h [x, y] := by
  have h01 : h ∈ Icc (0 : ℝ) 1 := ⟨hh.1, by linarith [hh.2]⟩
  refine (isRowAt_tube x (Block.contDiff_cross _ _ _) h01).sup
    (isRowAt_tube y (Block.contDiff_cross _ _ _) h01) fun z hz z' hz' e e' => ?_
  rw [(of_mem_cross hz).1, (of_mem_cross hz').1, e, e']
  linarith [smoothStep_lt_half hh.2]

/-- Above its middle a crossing is cut in the row `y, x`. -/
theorem isRowAt_cross_above (x y : C × Bool) (a a' : ℝ) {h : ℝ} (hh : h ∈ Ioc (1 / 2 : ℝ) 1) :
    IsRowAt (crossFigure x y a a') h [y, x] := by
  have h01 : h ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hh.1], hh.2⟩
  rw [crossFigure, sup_comm]
  refine (isRowAt_tube y (Block.contDiff_cross _ _ _) h01).sup
    (isRowAt_tube x (Block.contDiff_cross _ _ _) h01) fun z hz z' hz' e e' => ?_
  rw [(of_mem_cross hz).1, (of_mem_cross hz').1, e, e']
  linarith [half_lt_smoothStep hh.1]

/-- In the middle plane of a crossing the points of both ribbons lie behind one another, and the
ribbon `x` moves to the right. -/
theorem of_mem_cross_half {x y : C × Bool} {a a' : ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (crossFigure x y a a').1)
    (h : z.1.2.2 = 1 / 2) :
    (z.1 = (a + 1 / 4, 1 / 2, 1 / 2) ∧ 0 < z.2.1.2.1 / z.2.1.2.2 ∧ z.2.2.2 = x.1 ∧
        0 < outward x.2 * z.2.1.2.2) ∨
      (z.1 = (a' + 1 / 4, 1 / 2, 1 / 2) ∧ z.2.1.2.1 / z.2.1.2.2 < 0 ∧ z.2.2.2 = y.1 ∧
        0 < outward y.2 * z.2.1.2.2) := by
  have hs : smoothStep (4 / 9) (5 / 9) (1 / 2) = 1 / 2 := smoothStep_half (by norm_num) (by norm_num)
  have hds : 0 < deriv (smoothStep (4 / 9) (5 / 9)) (1 / 2) :=
    deriv_smoothStep_pos (by norm_num) ⟨by norm_num, by norm_num⟩
  rcases hz with hz | hz
  · obtain ⟨h1, h2, h3, h4, h5⟩ := of_mem_cross hz
    rw [h, hs] at h1
    rw [h] at h2
    refine Or.inl ⟨Prod.ext (h5 h) (Prod.ext (h1.trans (by norm_num)) h), ?_, h3, h4⟩
    rw [h2]
    linarith
  · obtain ⟨h1, h2, h3, h4, h5⟩ := of_mem_cross hz
    rw [h, hs] at h1
    rw [h] at h2
    refine Or.inr ⟨Prod.ext (h5 h) (Prod.ext (h1.trans (by norm_num)) h), ?_, h3, h4⟩
    rw [h2]
    linarith

/-! ### Minima and maxima -/

/-- The points of the ribbon along the arc over the centre of the square. -/
theorem mem_arcFigure_centre {top : Bool} {σ : ℝ} {V : C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (arcFigure top 0 (1 / 2, 1 / 2) (1, 0) σ V).1 ↔ ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > 0, ∃ b > (0 : ℝ),
      ∃ e : ℝ, z = ((1 / 2, 1 / 4 + smoothStep (1 / 3) (2 / 3) s / 2,
          level top - outward top * arcHeight s),
        (0, a * σ * (deriv (smoothStep (1 / 3) (2 / 3)) s / 2),
          a * σ * -(outward top * deriv arcHeight s)),
        (b, e * (deriv (smoothStep (1 / 3) (2 / 3)) s / 2), e * -(outward top * deriv arcHeight s)),
        V) := by
  simp only [arcFigure, mem_ofPred_eq, (hasDerivAt_arc top 0 (1 / 2, 1 / 2) _).deriv,
    arcFraming_one_zero, arc]
  norm_num

/-- The ribbon along an arc is cut, at a distance less than `1 / 2` from the face of its ends, in
two points of opposite directions. -/
theorem isRowAt_arc {top ε : Bool} {σ : ℝ} (hσ : outward ε = -(σ * outward top)) (V : C) {k : ℝ}
    (hk : k ∈ Ico (0 : ℝ) (1 / 2)) :
    IsRowAt (arcFigure top 0 (1 / 2, 1 / 2) (1, 0) σ V) (level top - outward top * k)
      [(V, ε), (V, !ε)] := by
  have ho : outward top * outward top = 1 := by cases top <;> simp [outward]
  have hε : outward ε * outward ε = 1 := by cases ε <;> simp [outward]
  have hnot : outward (!ε) = -outward ε := by cases ε <;> simp [outward]
  have ho0 : outward top ≠ 0 := left_ne_zero_of_mul_eq_one ho
  obtain ⟨s, hs, hsk⟩ : ∃ s ∈ Icc (0 : ℝ) (1 / 2), arcHeight s = k := by
    have h := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
      contDiff_arcHeight.continuous.continuousOn
    rw [arcHeight_of_le (by norm_num), arcHeight_half] at h
    exact h ⟨hk.1, hk.2.le⟩
  have hs2 : s < 1 / 2 := by
    refine lt_of_le_of_ne hs.2 ?_
    rintro rfl
    rw [arcHeight_half] at hsk
    linarith [hk.2]
  have hS : smoothStep (1 / 3) (2 / 3) s < 1 / 2 := smoothStep_third_lt_half hs2
  have hS' := smoothStep_third_one_sub s
  have hd := deriv_arcHeight_pos hs2
  have hd' : deriv arcHeight (1 - s) < 0 := deriv_arcHeight_neg (by linarith)
  have hs' : ∀ s', level top - outward top * arcHeight s' = level top - outward top * k →
      s' = s ∨ s' = 1 - s := fun s' h => by
    refine eq_or_eq_one_sub_of_arcHeight_eq ?_
    rw [hsk]
    exact (mul_left_cancel₀ ho0 (sub_right_inj.1 h)).symm
  have sgn : ∀ (δ : Bool) (a e : ℝ), 0 < a →
      (0 < outward δ * (a * σ * -(outward top * e)) ↔ 0 < outward δ * outward ε * e) := by
    intro δ a e ha
    rw [hσ, show outward δ * (a * σ * -(outward top * e)) =
      a * (outward δ * -(σ * outward top) * e) by ring, mul_pos_iff_of_pos_left ha]
  have hmem : ∀ s' ∈ Icc (0 : ℝ) 1, arcHeight s' = k → ∃ τ n,
      ((1 / 2, 1 / 4 + smoothStep (1 / 3) (2 / 3) s' / 2, level top - outward top * k), τ, n, V) ∈
        (arcFigure top 0 (1 / 2, 1 / 2) (1, 0) σ V).1 ∧
      τ.2.2 = 1 * σ * -(outward top * deriv arcHeight s') := by
    rintro s' h01 rfl
    exact ⟨_, _, mem_arcFigure_centre.2 ⟨s', h01, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
  refine isRowAt_iff_exists.2 ⟨⟨?_, fun κ hκ => hκ.elim⟩,
    [((1 / 2, 1 / 4 + smoothStep (1 / 3) (2 / 3) s / 2), V, ε),
      ((1 / 2, 1 / 4 + smoothStep (1 / 3) (2 / 3) (1 - s) / 2), V, !ε)], rfl, ?_, fun p X δ => ?_⟩
  · intro z hz hzh
    obtain ⟨s', -, a, ha, b, -, e, rfl⟩ := mem_arcFigure_centre.1 hz
    have hσ0 : σ ≠ 0 := by
      rintro rfl
      rw [zero_mul, neg_zero] at hσ
      rw [hσ, mul_zero] at hε
      exact zero_ne_one hε
    refine mul_ne_zero (mul_ne_zero ha.ne' hσ0) (neg_ne_zero.2 (mul_ne_zero ho0 ?_))
    rcases hs' s' hzh with rfl | rfl
    exacts [hd.ne', hd'.ne]
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_imp_iff,
      implies_true, List.Pairwise.nil, and_true]
    rw [hS']
    linarith
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h)
      · cases h
        obtain ⟨τ, n, hz, hτ⟩ := hmem s ⟨hs.1, by linarith⟩ hsk
        refine ⟨τ, n, hz, ?_⟩
        rw [hτ, sgn _ _ _ one_pos, hε, one_mul]
        exact hd
      · cases h
        obtain ⟨τ, n, hz, hτ⟩ := hmem (1 - s) ⟨by linarith, by linarith [hs.1]⟩
          ((arcHeight_one_sub s).trans hsk)
        refine ⟨τ, n, hz, ?_⟩
        rw [hτ, sgn _ _ _ one_pos, hnot, neg_mul, hε, neg_one_mul]
        linarith
    · rintro ⟨τ, n, hz, hpos⟩
      obtain ⟨s', -, a, ha, b, -, e, he⟩ := mem_arcFigure_centre.1 hz
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨h1, h2, h3⟩, rfl, -, rfl⟩ := he
      rw [sgn _ _ _ ha] at hpos
      rcases hs' s' h3.symm with rfl | rfl
      · left
        refine Prod.ext (Prod.ext h1 h2) (Prod.ext rfl ?_)
        by_contra hne
        have : outward δ = -outward ε := by
          cases ε <;> cases δ <;> simp_all [outward]
        rw [this, neg_mul, hε] at hpos
        linarith
      · right
        refine Prod.ext (Prod.ext h1 h2) (Prod.ext rfl ?_)
        by_contra hne
        have : outward δ = outward ε := by
          cases ε <;> cases δ <;> simp_all [outward]
        rw [this, hε] at hpos
        linarith

/-- The ribbon along an arc is flat. -/
theorem flat_arc (top : Bool) (σ : ℝ) (V : C) :
    ∀ z ∈ (arcFigure top 0 (1 / 2, 1 / 2) (1, 0) σ V).1,
      (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ (arcFigure top 0 (1 / 2, 1 / 2) (1, 0) σ V).1 := by
  intro z hz
  obtain ⟨s, hs, a, ha, b, -, e, rfl⟩ := mem_arcFigure_centre.1 hz
  exact mem_arcFigure_centre.2 ⟨s, hs, a, ha, 1, one_pos, 0, by simp⟩

/-- The ribbon along an arc has a single point at the distance `1 / 2` from the face of its ends. -/
theorem exists_turning_arc (top : Bool) (σ : ℝ) (V : C) :
    ∃ z ∈ (arcFigure top 0 (1 / 2, 1 / 2) (1, 0) σ V).1,
      ∀ w ∈ (arcFigure top 0 (1 / 2, 1 / 2) (1, 0) σ V).1, w.1.2.2 = 1 / 2 ↔ w.1 = z.1 := by
  have ht : level top - outward top * arcHeight (1 / 2) = 1 / 2 := by
    rw [arcHeight_half]
    cases top <;> norm_num [level, outward]
  refine ⟨_, mem_arcFigure_centre.2 ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0,
    rfl⟩, fun w hw => ⟨fun h => ?_, fun h => h ▸ ht⟩⟩
  obtain ⟨s, -, a, -, b, -, e, rfl⟩ := mem_arcFigure_centre.1 hw
  have ho0 : outward top ≠ 0 := by cases top <;> simp [outward]
  have hs : arcHeight (1 / 2) = arcHeight s :=
    mul_left_cancel₀ ho0 (sub_right_inj.1 (ht.trans h.symm))
  have : s = 1 / 2 := by
    rcases eq_or_eq_one_sub_of_arcHeight_eq hs with h | h
    · exact h
    · rw [h]
      norm_num
  rw [this]

/-- In the drawing of a minimum the ribbons are flat, the planes below its lowest point miss it, and
the planes above cut it in an upward and a downward strand. -/
theorem rows_figure_cup [MonoidalCategory C] [RightRigidCategory C] (V : C) :
    (RibbonDiagramB.cup V).figure.2 = ∅ ∧
    (∀ z ∈ (RibbonDiagramB.cup V).figure.1,
      (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ (RibbonDiagramB.cup V).figure.1) ∧
    (∀ h < 1 / 2, IsRowAt (RibbonDiagramB.cup V).figure h []) ∧
    (∀ h ∈ Ioc (1 / 2 : ℝ) 1, IsRowAt (RibbonDiagramB.cup V).figure h [(V, true), (V, false)]) ∧
    ∃ z ∈ (RibbonDiagramB.cup V).figure.1,
      ∀ w ∈ (RibbonDiagramB.cup V).figure.1, w.1.2.2 = 1 / 2 ↔ w.1 = z.1 := by
  have e : (RibbonDiagramB.cup V).figure = arcFigure true 0 (1 / 2, 1 / 2) (1, 0) (-1) V := by
    show Boundary.arcsFigure true 0
      (Boundary.point (1 / 2, 1 / 2) RibbonDiagramB.centre_mem_openSquare V true) = _
    rw [Boundary.arcsFigure_point]
    simp [outward]
  rw [e]
  refine ⟨rfl, flat_arc _ _ _, fun h hh => isRowAt_nil (fun z hz hzh => ?_) fun κ hκ => hκ.elim,
    fun h hh => ?_, exists_turning_arc _ _ _⟩
  · obtain ⟨s, -, a, -, b, -, e, rfl⟩ := mem_arcFigure_centre.1 hz
    have h1 := arcHeight_le_half s
    simp only [level, outward, if_true] at hzh
    linarith
  · have := isRowAt_arc (top := true) (ε := true) (σ := -1) (by simp [outward]) V (k := 1 - h)
      ⟨by linarith [hh.2], by linarith [hh.1]⟩
    simpa [level, outward] using this

/-- In the drawing of a maximum the ribbons are flat, the planes above its highest point miss it,
and the planes below cut it in a downward and an upward strand. -/
theorem rows_figure_cap [MonoidalCategory C] [RightRigidCategory C] (V : C) :
    (RibbonDiagramB.cap V).figure.2 = ∅ ∧
    (∀ z ∈ (RibbonDiagramB.cap V).figure.1,
      (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ (RibbonDiagramB.cap V).figure.1) ∧
    (∀ h ∈ Ico (0 : ℝ) (1 / 2), IsRowAt (RibbonDiagramB.cap V).figure h [(V, false), (V, true)]) ∧
    (∀ h > 1 / 2, IsRowAt (RibbonDiagramB.cap V).figure h []) ∧
    ∃ z ∈ (RibbonDiagramB.cap V).figure.1,
      ∀ w ∈ (RibbonDiagramB.cap V).figure.1, w.1.2.2 = 1 / 2 ↔ w.1 = z.1 := by
  have e : (RibbonDiagramB.cap V).figure = arcFigure false 0 (1 / 2, 1 / 2) (1, 0) (-1) V := by
    show Boundary.arcsFigure false 0
      (Boundary.point (1 / 2, 1 / 2) RibbonDiagramB.centre_mem_openSquare V true) = _
    rw [Boundary.arcsFigure_point]
    simp [outward]
  rw [e]
  refine ⟨rfl, flat_arc _ _ _, fun h hh => ?_,
    fun h hh => isRowAt_nil (fun z hz hzh => ?_) fun κ hκ => hκ.elim, exists_turning_arc _ _ _⟩
  · have := isRowAt_arc (top := false) (ε := false) (σ := -1) (by simp [outward]) V (k := h)
      ⟨by linarith [hh.1], by linarith [hh.2]⟩
    simpa [level, outward] using this
  · obtain ⟨s, -, a, -, b, -, e, rfl⟩ := mem_arcFigure_centre.1 hz
    have h1 := arcHeight_le_half s
    simp only [level, outward, Bool.false_eq_true, if_false] at hzh
    linarith

/-! ### Coupons -/

/-- The points of the legs of a coupon. -/
theorem mem_legs {top : Bool} {L : List (Block × C × Bool)}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (⨆ l ∈ L, RibbonDiagramB.legFigure top l.1 l.2).1 ↔
      ∃ l ∈ L, z ∈ (RibbonDiagramB.legFigure top l.1 l.2).1 := by
  simp [Prod.fst_iSup]

/-- The leg of a coupon rises with constant speed. -/
theorem deriv_leg_height (top : Bool) (y s : ℝ) :
    (deriv (RibbonDiagramB.leg top y) s).2.2 = 1 / 3 := by
  have hS := ((contDiff_smoothStep (1 / 3) (2 / 3)).differentiable (by simp)).differentiableAt
    (x := s)
  have hd : DifferentiableAt ℝ (RibbonDiagramB.leg top y) s := by
    unfold RibbonDiagramB.leg
    refine (differentiableAt_const _).prodMk (DifferentiableAt.prodMk ?_ (by fun_prop))
    cases top
    · exact (hS.mul_const _).const_add _
    · exact ((hS.const_sub _).mul_const _).const_add _
  have h2 : HasDerivAt (fun s => (RibbonDiagramB.leg top y s).2.2)
      (deriv (RibbonDiagramB.leg top y) s).2.2 s :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt
  exact h2.unique (((hasDerivAt_id s).div_const 3).const_add (if top then (2 / 3 : ℝ) else 0))

/-- The legs of a coupon over a row are cut by each plane in this row. -/
theorem isRowAt_legs (top : Bool) (X : FreeMonoidalCategory (C × Bool)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    IsRowAt (⨆ l ∈ (RibbonDiagramB.places X).zip (RibbonDiagramB.ends X),
      RibbonDiagramB.legFigure top l.1 l.2) ((if top then 2 / 3 else 0) + s / 3)
      (RibbonDiagramB.ends X) := by
  have hrect : ∀ z ∈ (RibbonDiagramB.places X).zip (RibbonDiagramB.ends X), Block.IsRect z.1 :=
    fun z hz => RibbonDiagramB.isRect_of_mem_places X _ (List.of_mem_zip hz).1
  have hinj : ∀ s' : ℝ, (if top then (2 / 3 : ℝ) else 0) + s' / 3 =
      (if top then (2 / 3 : ℝ) else 0) + s / 3 → s' = s := fun s' h => by
    have := add_left_cancel h
    linarith
  refine isRowAt_iff_exists.2 ⟨⟨fun z hz _ => ?_, ?_⟩,
    ((RibbonDiagramB.places X).zip (RibbonDiagramB.ends X)).map
      fun z => (((RibbonDiagramB.leg top (z.1.app (1 / 2, 1 / 2)).2 s).1,
        (RibbonDiagramB.leg top (z.1.app (1 / 2, 1 / 2)).2 s).2.1), z.2), ?_, ?_, fun p Y ε => ?_⟩
  · obtain ⟨l, -, s', -, x, hx, b, -, c, rfl⟩ := mem_legs.1 hz
    rw [Prod.smul_snd, Prod.smul_snd, deriv_leg_height]
    refine smul_ne_zero (mul_ne_zero hx.ne' ?_) (by norm_num)
    cases l.2.2 <;> norm_num [outward]
  · intro κ hκ
    simp [Prod.snd_iSup, RibbonDiagramB.legFigure] at hκ
  · rw [List.map_map]
    exact List.map_snd_zip (RibbonDiagramB.length_places X).ge
  · have := RibbonDiagramB.pairwise_places X
    rw [← List.map_fst_zip (RibbonDiagramB.length_places X).le, List.pairwise_map] at this
    refine List.pairwise_map.2 (this.imp_of_mem fun {z z'} hz hz' hlt => ?_)
    have h1 := hrect z hz
    have h2 := hrect z' hz'
    have hlt' : (z.1.app (1 / 2, 1 / 2)).2 < (z'.1.app (1 / 2, 1 / 2)).2 := by
      simp only [Block.app_snd, h1.1, h2.1]
      have : z.1.1.2 + z.1.2.2.2 ≤ z'.1.1.2 := hlt
      linarith [h1.2.2.2.1, h2.2.2.2.1]
    have e0 := smoothStep_nonneg (1 / 3) (2 / 3) s
    have e1 := smoothStep_le_one (1 / 3) (2 / 3) s
    cases top
    · simp only [RibbonDiagramB.leg, Bool.false_eq_true, if_false]
      nlinarith
    · simp only [RibbonDiagramB.leg, if_true]
      nlinarith
  · rw [List.mem_map]
    constructor
    · rintro ⟨⟨m, Y, ε⟩, hz, he⟩
      cases he
      refine ⟨_, _, mem_legs.2 ⟨_, hz, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, ?_⟩
      rw [Prod.smul_snd, Prod.smul_snd, deriv_leg_height, smul_eq_mul, one_mul,
        mul_comm (outward ε) (1 / 3 : ℝ)]
      exact (outward_pos_iff (by norm_num)).2 rfl
    · rintro ⟨τ, n, hz, ho⟩
      obtain ⟨⟨m, Y', δ⟩, hl, s', -, x, hx, b, -, c, he⟩ := mem_legs.1 hz
      simp only [Prod.mk.injEq] at he
      obtain ⟨he, rfl, -, rfl⟩ := he
      obtain rfl := hinj s' (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) he).symm
      rw [Prod.smul_snd, Prod.smul_snd, deriv_leg_height, smul_eq_mul, mul_right_comm] at ho
      obtain rfl := (outward_pos_iff (by positivity)).1 ho
      exact ⟨_, hl, Prod.ext (Prod.ext (congrArg Prod.fst he).symm
        (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) he).symm) rfl⟩

/-- The legs of a coupon lie below its bottom base or above its top base. -/
theorem height_legs {top : Bool} {L : List (Block × C × Bool)}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (⨆ l ∈ L, RibbonDiagramB.legFigure top l.1 l.2).1) :
    if top then 2 / 3 ≤ z.1.2.2 else z.1.2.2 ≤ 1 / 3 := by
  obtain ⟨l, -, s, hs, x, -, b, -, c, rfl⟩ := mem_legs.1 hz
  cases top
  · simp only [RibbonDiagramB.leg, Bool.false_eq_true, if_false]
    linarith [hs.2]
  · simp only [RibbonDiagramB.leg, if_true]
    linarith [hs.1]

/-- The legs of a coupon are flat. -/
theorem flat_legs {top : Bool} {L : List (Block × C × Bool)} :
    ∀ z ∈ (⨆ l ∈ L, RibbonDiagramB.legFigure top l.1 l.2).1,
      (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ (⨆ l ∈ L, RibbonDiagramB.legFigure top l.1 l.2).1 := by
  intro z hz
  obtain ⟨l, hl, s, hs, x, hx, b, -, c, rfl⟩ := mem_legs.1 hz
  exact mem_legs.2 ⟨l, hl, s, hs, x, hx, 1, one_pos, 0, by simp⟩

/-! ### Juxtapositions and composites -/

/-- The retraction of the cube onto its left half. -/
theorem tube_lHalf : Block.tube (fun _ => Block.lHalf) = stretch 0 (1 / 2) 0 1 := by
  funext p
  simp only [Block.tube, Block.lHalf, Block.app_rect, stretch]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- The retraction of the cube onto its right half. -/
theorem tube_rHalf : Block.tube (fun _ => Block.rHalf) = stretch (1 / 2) (1 / 2) 0 1 := by
  funext p
  simp only [Block.tube, Block.rHalf, Block.app_rect, stretch]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- The retraction of the cube onto its lower or upper half. -/
theorem squeeze_eq (top : Bool) : squeeze top = stretch 0 1 (level top / 2) (1 / 2) := by
  funext p
  simp only [squeeze, stretch]
  exact Prod.ext rfl (Prod.ext (by ring) (by ring))

/-- The image of a union of two graphs. -/
theorem map_sup (S T : Figure C) (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :
    (S ⊔ T).map h = S.map h ⊔ T.map h :=
  Prod.ext (image_union _ _ _) (image_union _ _ _)

/-- The second coordinates of a moved graph. -/
theorem snd_mem_of_map {T : Figure C} {c d c' d' u v : ℝ} (hd : 0 < d)
    (h1 : ∀ z ∈ T.1, z.1.2.1 ∈ Ioo u v) (h2 : ∀ κ ∈ T.2, ∀ q, (κ.1 q).2.1 ∈ Ioo u v) :
    (∀ z ∈ (T.map (stretch c d c' d')).1, z.1.2.1 ∈ Ioo (c + d * u) (c + d * v)) ∧
      ∀ κ ∈ (T.map (stretch c d c' d')).2, ∀ q, (κ.1 q).2.1 ∈ Ioo (c + d * u) (c + d * v) := by
  have h : ∀ y, y ∈ Ioo u v → c + d * y ∈ Ioo (c + d * u) (c + d * v) := fun y hy =>
    ⟨by gcongr; exact hy.1, by gcongr; exact hy.2⟩
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨p, τ, n, X, hz', rfl⟩ := mem_map_stretch.1 hz
    exact h _ (h1 _ hz')
  · rintro _ ⟨κ, hκ, rfl⟩ q
    exact h _ (h2 κ hκ q)

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The ribbons of a diagram over the square lie over the open square. -/
theorem snd_mem_of_figure {A B : Boundary C} (D : Diagram A B) :
    (∀ z ∈ D.figure.1, z.1.2.1 ∈ Ioo (0 : ℝ) 1) ∧
      ∀ κ ∈ D.figure.2, ∀ q, (κ.1 q).2.1 ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨fun z hz => (D.mem_openSquare_and_mem_Icc_of_mem_support
    (D.fst_mem_support_of_mem_figure hz)).1.2, ?_⟩
  rintro _ ⟨c, rfl⟩ q
  exact (D.plaque_mem_openCube c q.1 q.2).1.2

/-- The drawing of an expression lies over the open square, between the heights `0` and `1`. -/
theorem mem_of_isDrawn {X Y : FreeMonoidalCategory (C × Bool)} {T : RibbonDiagramB C X Y}
    (hT : RibbonDiagramB.IsDrawn T) : (∀ z ∈ T.figure.1, z.1.2.1 ∈ Ioo (0 : ℝ) 1 ∧
      z.1.2.2 ∈ Icc (0 : ℝ) 1) ∧ ∀ κ ∈ T.figure.2, ∀ q, (κ.1 q).2.1 ∈ Ioo (0 : ℝ) 1 ∧
        (κ.1 q).2.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨D, hD⟩ := hT
  rw [← hD]
  refine ⟨fun z hz => ?_, ?_⟩
  · have := D.mem_openSquare_and_mem_Icc_of_mem_support (D.fst_mem_support_of_mem_figure hz)
    exact ⟨this.1.2, this.2⟩
  · rintro _ ⟨c, rfl⟩ q
    have := D.plaque_mem_openCube c q.1 q.2
    exact ⟨this.1.2, this.2.1.le, this.2.2.le⟩

/-- A plane cuts a juxtaposition in the row of the first graph, followed by that of the second. -/
theorem isRowAt_figure_tensor {X Y X' Y' : FreeMonoidalCategory (C × Bool)}
    {S : RibbonDiagramB C X Y} {T : RibbonDiagramB C X' Y'} (hS : RibbonDiagramB.IsDrawn S)
    (hT : RibbonDiagramB.IsDrawn T) {h : ℝ} {w w' : List (C × Bool)} (h1 : IsRowAt S.figure h w)
    (h2 : IsRowAt T.figure h w') : IsRowAt (S.tensor T).figure h (w ++ w') := by
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have k1 := h1.map_stretch (c := 0) (c' := 0) hh one_pos
  have k2 := h2.map_stretch (c := 1 / 2) (c' := 0) hh one_pos
  rw [← tube_lHalf, zero_add, one_mul] at k1
  rw [← tube_rHalf, zero_add, one_mul] at k2
  refine k1.sup k2 fun z hz z' hz' _ _ => ?_
  rw [tube_lHalf] at hz
  rw [tube_rHalf] at hz'
  have a1 := ((snd_mem_of_map hh (fun z hz => ((mem_of_isDrawn hS).1 z hz).1)
    fun κ hκ q => ((mem_of_isDrawn hS).2 κ hκ q).1).1 z hz).2
  have a2 := ((snd_mem_of_map hh (fun z hz => ((mem_of_isDrawn hT).1 z hz).1)
    fun κ hκ q => ((mem_of_isDrawn hT).2 κ hκ q).1).1 z' hz').1
  linarith

/-- A composite ends on the top face in the row of its upper factor. -/
theorem isRowAt_figure_comp_one {X Y Z : FreeMonoidalCategory (C × Bool)} {S : RibbonDiagramB C X Y}
    {T : RibbonDiagramB C Y Z} (hS : RibbonDiagramB.IsDrawn S) {w : List (C × Bool)}
    (h : IsRowAt T.figure 1 w) : IsRowAt (S.comp T).figure 1 w := by
  have k := h.map_stretch (c := 0) (c' := level true / 2) one_pos (d' := 1 / 2) (by norm_num)
  rw [← squeeze_eq, show level true / 2 + 1 / 2 * (1 : ℝ) = 1 by norm_num [level]] at k
  refine k.congr (fun z hz => ⟨?_, Or.inr⟩) ?_
  · rintro (⟨z', hz', rfl⟩ | h')
    · have := ((mem_of_isDrawn hS).1 z' hz').2.2
      simp only [squeeze, level, Bool.false_eq_true, if_false] at hz
      linarith
    · exact h'
  · rintro κ (⟨κ', hκ', rfl⟩ | h') ⟨q, hq⟩
    · have := ((mem_of_isDrawn hS).2 κ' hκ' q).2.2
      simp only [squeeze, level, Bool.false_eq_true, if_false, Function.comp_apply] at hq
      linarith
    · exact h'

end Published2.RibbonSlices
