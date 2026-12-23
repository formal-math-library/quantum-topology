/-
A vertex and its probe are isotopic to two coupons joined by their legs.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.TowerBox
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Moves
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.Stacks

/-!
# A vertex and its probe as a composite of two coupons

In the extended chart of a vertex the state and its probe, joined by the turns, are isotopic to
the image under `LatticeConjectures.Skein.foldBox` of the drawing of a coupon from no points to
the row of the legs followed by a coupon back to no points.

## Main definitions

* `LatticeConjectures.Skein.turnFamily`, `LatticeConjectures.Skein.boxFamily`: the two
  straightenings as families of loose data.
* `LatticeConjectures.Skein.turnDiagram`: the composite of the two coupons.

## Main results

* `LatticeConjectures.Skein.eval_turnDiagram`: its value is the composite of the two colours.
* `LatticeConjectures.Skein.isLooseIsotopic_turnDiagram`: the isotopy.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonGraphB.Exists RibbonDiagramB
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {col : Fin 3 → C} {up : Fin 3 → Bool}
  (e : 𝟙_ C ⟶ tensorList (endObjs (threeRow col up)))
  (g : tensorList (endObjs (threeRow col up)) ⟶ 𝟙_ C)

/-- A coupon from no points to the row of the three legs, followed by a coupon back to no
points. -/
abbrev turnDiagram : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  (RibbonDiagramB.coupon FreeMonoidalCategory.unit (threeRow col up)
      (e ≫ (rowIso (threeRow col up)).hom)).comp
    (RibbonDiagramB.coupon (threeRow col up) FreeMonoidalCategory.unit
      ((rowIso (threeRow col up)).inv ≫ g))

/-- The value of the composite of the two coupons. -/
theorem eval_turnDiagram [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) :
    RibbonDiagramB.eval θ (turnDiagram e g) = e ≫ g := by
  change (e ≫ (rowIso (threeRow col up)).hom) ≫ (rowIso (threeRow col up)).inv ≫ g = _
  simp

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The places and signed colours of the entries of the row. -/
theorem threeRow_entry (i : Fin 3) :
    rowY (threeRow col up) i = legRow i ∧ rowEnd (threeRow col up) i = (col i, up i) := by
  fin_cases i
  all_goals
    norm_num [rowY, rowEnd, places, ends, legRow, Block.app, Block.comp, Block.one, Block.rect,
      Block.lHalf, Block.rHalf, Block.lin]
  exact ⟨rfl, rfl⟩

/-- On each half of its parameters the last stage of a straightened turn is a leg of a coupon. -/
theorem boxStrand_eventuallyEq (top : Bool) (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (fun x => boxStrand 1 1 i ((level top + x) / 2)) =ᶠ[𝓝 t]
      fun x => squeeze top (leg (!top) (legRow i) x) := by
  cases top
  · filter_upwards [Iio_mem_nhds (show t < 4 / 3 by linarith [ht.2])] with x hx
    have h : arcBump ((0 + x) / 2) = smoothStep (1 / 3) (2 / 3) x := by
      rw [arcBump, smoothStep_of_le (a := 2 / 3) (by norm_num) (by linarith [mem_Iio.1 hx]),
        sub_zero, smoothStep, smoothStep]
      congr 1
      ring
    simp only [level, squeeze, leg, boxStrand, boxDepth, boxPlace, squareRow, attachAt,
      Bool.not_false, Bool.false_eq_true, if_false, if_true, h, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · filter_upwards [Ioi_mem_nhds (show -(1 / 3) < t by linarith [ht.1])] with x hx
    have h : arcBump ((1 + x) / 2) = 1 - smoothStep (1 / 3) (2 / 3) x := by
      rw [arcBump, smoothStep_of_ge (b := 1 / 3) (by norm_num) (by linarith [mem_Ioi.1 hx])]
      congr 1
      rw [smoothStep, smoothStep]
      congr 1
      ring
    simp only [level, squeeze, leg, boxStrand, boxDepth, boxPlace, squareRow, attachAt,
      Bool.not_true, Bool.false_eq_true, if_false, if_true, h, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The point and the velocity of the last stage of a turn at a parameter of a leg. -/
theorem boxStrand_piece (top : Bool) (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    boxStrand 1 1 i ((level top + t) / 2) = squeeze top (leg (!top) (legRow i) t) ∧
      deriv (boxStrand 1 1 i) ((level top + t) / 2) =
        (2 : ℝ) • squeezeL (deriv (leg (!top) (legRow i)) t) := by
  have h := boxStrand_eventuallyEq top i ht
  refine ⟨h.self_of_nhds, ?_⟩
  have hb : DifferentiableAt ℝ (boxStrand 1 1 i) ((level top + t) / 2) :=
    ((contDiff_boxStrand i).comp ((contDiff_const (c := ((1 : ℝ), (1 : ℝ)))).prodMk
      contDiff_id)).differentiable (by simp) _
  have hl := (hasFDerivAt_squeeze top _).comp_hasDerivAt t
    ((contDiff_leg (!top) (legRow i)).differentiable (by simp) t).hasDerivAt
  have hc := hb.hasDerivAt.scomp t (((hasDerivAt_id t).const_add (level top)).div_const 2)
  have := (hc.congr_of_eventuallyEq h.symm).unique hl
  rw [← this, smul_smul]
  norm_num

/-- The squares of the last stage are the squares of the two coupons. -/
theorem boxSquare_one (top : Bool) (q : ℝ × ℝ) :
    boxSquare 1 1 (if top then 1 else 0) q = squeeze top (square q) := by
  cases top <;>
    simp [boxSquare, boxDepth, boxPlace, squareRow, squareLevel, squeeze, square, level] <;> ring

/-- The last stage in the box is the drawing of the composite of the two coupons. -/
theorem shapeFigure_boxShape_one :
    shapeFigure (boxShape e g 1 1) = (turnDiagram e g).figure := by
  have hL : ∀ (top : Bool) p v, fderiv ℝ (squeeze top) p v = squeezeL v := fun top p v => by
    rw [RibbonGraphB.fderiv_squeeze]
  have h0 : squeezeL ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (1, 0, 0) := by simp [squeezeL_apply]
  refine Prod.ext ?_ ?_
  · ext w
    change w ∈ {z | ∃ i : Fin 3, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = (boxStrand 1 1 i s, (a * outward (up i)) • deriv (boxStrand 1 1 i) s,
        b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • deriv (boxStrand 1 1 i) s, col i)} ↔ _
    simp only [mem_ofPred_eq, RibbonDiagramB.figure, Figure.map, Prod.fst_sup, mem_union, mem_image,
      mem_iSup_legFigure_iff, Set.sup_eq_union, mem_empty_iff_false, or_false]
    constructor
    · rintro ⟨i, s, hs, a, ha, b, hb, c, rfl⟩
      obtain ⟨top, t, ht, rfl⟩ : ∃ top, ∃ t ∈ Icc (0 : ℝ) 1, s = (level top + t) / 2 := by
        rcases le_total s (1 / 2) with h | h
        · exact ⟨false, 2 * s, ⟨by linarith [hs.1], by linarith⟩, by simp [level]⟩
        · exact ⟨true, 2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩, by simp [level]⟩
      obtain ⟨h1, h2⟩ := boxStrand_piece top i ht
      obtain ⟨hy, hc⟩ := threeRow_entry (col := col) (up := up) i
      cases top
      · refine Or.inl ⟨_, Or.inr ⟨i, t, ht, 2 * a, by positivity, b, hb, 2 * c, rfl⟩, ?_⟩
        simp only [hy, hc, hL, map_add, map_smul, h0, h1, h2, Bool.not_false, smul_smul]
        ext1 <;> ring_nf
      · refine Or.inr ⟨_, Or.inl ⟨i, t, ht, 2 * a, by positivity, b, hb, 2 * c, rfl⟩, ?_⟩
        simp only [hy, hc, hL, map_add, map_smul, h0, h1, h2, Bool.not_true, smul_smul]
        ext1 <;> ring_nf
    · rintro (⟨z, hz | ⟨i, t, ht, a, ha, b, hb, c, rfl⟩, rfl⟩ |
        ⟨z, ⟨i, t, ht, a, ha, b, hb, c, rfl⟩ | hz, rfl⟩)
      · exact hz.choose.elim0
      · obtain ⟨h1, h2⟩ := boxStrand_piece false i ht
        obtain ⟨hy, hc⟩ := threeRow_entry (col := col) (up := up) i
        refine ⟨i, (level false + t) / 2, ?_, a / 2, by positivity, b, hb, c / 2, ?_⟩
        · simp [level]
          constructor <;> linarith [ht.1, ht.2]
        · simp only [hy, hc, hL, map_add, map_smul, h0, h1, h2, Bool.not_false, smul_smul]
          ext1 <;> ring_nf
      · obtain ⟨h1, h2⟩ := boxStrand_piece true i ht
        obtain ⟨hy, hc⟩ := threeRow_entry (col := col) (up := up) i
        refine ⟨i, (level true + t) / 2, ?_, a / 2, by positivity, b, hb, c / 2, ?_⟩
        · simp [level]
          constructor <;> linarith [ht.1, ht.2]
        · simp only [hy, hc, hL, map_add, map_smul, h0, h1, h2, Bool.not_true, smul_smul]
          ext1 <;> ring_nf
      · exact hz.choose.elim0
  · simp only [RibbonDiagramB.figure, Figure.map, Prod.snd_sup, iSup_legFigure_snd,
      Set.sup_eq_union, empty_union, image_singleton, shapeFigure]
    have hsq : ∀ top : Bool, unitSquare.domRestrict (boxSquare 1 1 (if top then 1 else 0)) =
        squeeze top ∘ unitSquare.domRestrict square := fun top =>
      funext fun q => boxSquare_one top q
    have h0' := hsq false
    have h1' := hsq true
    simp only [if_true, Bool.false_eq_true, if_false] at h0' h1'
    have he : Arrow.mk e = Arrow.mk (𝟙 (𝟙_ C) ≫
        (e ≫ (rowIso (threeRow col up)).hom) ≫ (rowIso (threeRow col up)).inv) := by
      generalize rowIso (threeRow col up) = ι
      simp
    have hg : Arrow.mk g = Arrow.mk ((rowIso (threeRow col up)).hom ≫
        ((rowIso (threeRow col up)).inv ≫ g) ≫ 𝟙 (𝟙_ C)) := by
      generalize rowIso (threeRow col up) = ι
      simp
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩
      fin_cases c
      · exact Or.inl (Prod.ext h0' ((arrow_towerColouring e g 0).trans he))
      · exact Or.inr (Prod.ext h1' ((arrow_towerColouring e g 1).trans hg))
    · rintro _ (rfl | rfl)
      · exact ⟨0, Prod.ext h0' ((arrow_towerColouring e g 0).trans he)⟩
      · exact ⟨1, Prod.ext h1' ((arrow_towerColouring e g 1).trans hg)⟩

variable {σ : Fin 3 → ℝ}

/-- The straightened turns are the first stage in the box, moved into the chart of the vertex. -/
theorem turnShape_one :
    turnShape col up σ e g 1 = (boxShape e g 0 0).move foldBox := by
  have hb : ∀ i, 3 * squareRow 0 (attachAt 0 i) - 3 / 2 = legColumn i := fun i => by
    rw [← (bend_turnPlaceOnBase i).1]
    simp [squareRow, attachAt]
    ring
  refine congr (congr (congrArg (Shape.mk (towerGraph up) (towerColouring e g)) ?_) ?_) ?_ <;>
    refine funext fun i => funext fun s => ?_
  · change turnCurve (σ i) (legColumn i) 1 (turnParam s) = foldBox (boxStrand 0 0 i s)
    simp only [foldBox, boxStrand, boxDepth, boxPlace, sub_zero, one_mul, zero_mul, add_zero,
      zero_div, foldPoint_unfold (turnOffset_ne s), hb]
    simp [turnCurve, turnOffset]
  · change turnFraming (σ i) 1 (turnParam s) = fderiv ℝ foldBox (boxStrand 0 0 i s) (1, 0, 0)
    obtain ⟨h1, h2⟩ := Prod.mk.inj (foldPoint_unfold (turnOffset_ne s))
    replace h2 := add_left_cancel h2
    simp only [fderiv_foldBox, boxStrand, boxDepth, boxPlace, sub_zero, one_mul, zero_mul,
      add_zero, zero_div, turnFraming]
    have ho : turnOffset s =
        (2 + arcHeight (turnParam s) / 4, 3 / 8 * Real.sin (turnAngle (turnParam s))) := by
      simp [turnOffset, turnProfile]
      ring
    simp only [ho] at h1 h2 ⊢
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp at h1 h2 ⊢ <;> linarith
  · change turnSquare i s = foldBox (boxSquare 0 0 i s)
    simp only [foldBox, boxSquare, boxDepth, boxPlace, sub_zero, one_mul, zero_mul, add_zero,
      zero_div, foldPoint_unfold (squareOffset_ne i s.2)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> fin_cases i <;>
      simp [squareOffset, turnSquare, couponSquare, squareRow] <;> ring

/-- The stages of the depth and of the place at a time are admissible. -/
theorem stages_mem (t : ℝ) :
    smoothStep 0 (1 / 2) t ∈ Icc (0 : ℝ) 1 ∧ smoothStep (1 / 2) 1 t ∈ Icc (0 : ℝ) 1 ∧
      (smoothStep (1 / 2) 1 t = 0 ∨ smoothStep 0 (1 / 2) t = 1) := by
  refine ⟨⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩,
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩, ?_⟩
  rcases le_total t (1 / 2) with h | h
  · exact Or.inl (smoothStep_of_le (by norm_num) h)
  · exact Or.inr (smoothStep_of_ge (by norm_num) h)

/-- The straightening of the bulges, as a family of loose data. -/
def turnFamily (hσ : ∀ i, σ i = 1 ∨ σ i = -1) : LooseFamily C where
  graph := towerGraph up
  colouring := towerColouring e g
  strand i p := turnCurve (σ i) (legColumn i) p.1 (turnParam p.2)
  framing i p := turnFraming (σ i) p.1 (turnParam p.2)
  plaque c p := turnSquare c p.2
  strand_contDiff i := (contDiff_turnCurve (σ i) (legColumn i)).comp
    (contDiff_fst.prodMk (contDiff_turnParam.comp contDiff_snd))
  framing_contDiff i := (contDiff_turnFraming (σ i)).comp
    (contDiff_fst.prodMk (contDiff_turnParam.comp contDiff_snd))
  plaque_contDiff c := (contDiff_turnSquare c).comp contDiff_snd
  isLoose _ ht := turnShape_isLoose col up e g hσ ht

/-- The straightening in the box, as a family of loose data in the chart of the vertex. -/
def boxFamily : LooseFamily C where
  graph := towerGraph up
  colouring := towerColouring e g
  strand i p :=
    foldBox (boxStrand (smoothStep 0 (1 / 2) p.1) (smoothStep (1 / 2) 1 p.1) i p.2)
  framing i p := fderiv ℝ foldBox
    (boxStrand (smoothStep 0 (1 / 2) p.1) (smoothStep (1 / 2) 1 p.1) i p.2) (1, 0, 0)
  plaque c p :=
    foldBox (boxSquare (smoothStep 0 (1 / 2) p.1) (smoothStep (1 / 2) 1 p.1) c p.2)
  strand_contDiff i := foldBox_space.1.comp ((contDiff_boxStrand i).comp
    ((((contDiff_smoothStep _ _).comp contDiff_fst).prodMk
      ((contDiff_smoothStep _ _).comp contDiff_fst)).prodMk contDiff_snd))
  framing_contDiff i := ((foldBox_space.1.fderiv_right (m := ∞) (by simp)).comp
    ((contDiff_boxStrand i).comp ((((contDiff_smoothStep _ _).comp contDiff_fst).prodMk
      ((contDiff_smoothStep _ _).comp contDiff_fst)).prodMk contDiff_snd))).clm_apply
        contDiff_const
  plaque_contDiff c := foldBox_space.1.comp ((contDiff_boxSquare c).comp
    ((((contDiff_smoothStep _ _).comp contDiff_fst).prodMk
      ((contDiff_smoothStep _ _).comp contDiff_fst)).prodMk contDiff_snd))
  isLoose t _ := (boxShape_isLoose e g (stages_mem t).2.1 (stages_mem t).2.2).move
    foldBox_space.1 foldBox_space.2.1 foldBox_space.2.2

/-- The ends of the straightening in the box. -/
theorem boxFamily_ends :
    (boxFamily e g).shapeAt 0 = turnShape col up σ e g 1 ∧
      shapeFigure ((boxFamily e g).shapeAt 1) = (turnDiagram e g).figure.map foldBox := by
  constructor
  · rw [turnShape_one, LooseFamily.shapeAt]
    simp only [boxFamily, smoothStep_of_le (show (0 : ℝ) < 1 / 2 by norm_num) le_rfl,
      smoothStep_of_le (show (1 / 2 : ℝ) < 1 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  · have h : (boxFamily e g).shapeAt 1 = (boxShape e g 1 1).move foldBox := by
      rw [LooseFamily.shapeAt]
      simp only [boxFamily, smoothStep_of_ge (show (1 / 2 : ℝ) < 1 by norm_num) le_rfl,
        smoothStep_of_ge (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
    rw [h, shapeFigure_move, shapeFigure_boxShape_one]
    · exact fun r => ((contDiff_boxStrand r).comp
        ((contDiff_const (c := ((1 : ℝ), (1 : ℝ)))).prodMk contDiff_id)).differentiable (by simp)
    · exact fun r s _ => foldBox_space.1.differentiable (by simp) _

/-- The straightening in the box stays in the extended chart. -/
theorem boxFamily_mem (t : ℝ) : shapePoints ((boxFamily e g).shapeAt t) ⊆ starDom := by
  simp only [boxFamily, LooseFamily.shapeAt]
  exact foldBox_boxShape_mem e g (stages_mem t).1 (stages_mem t).2.1 (stages_mem t).2.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ψ : ℝ × ℝ × ℝ → M}

/-- **In the extended chart of a vertex the state and its probe, joined by the turns, are
isotopic to the drawing of the two coupons**, inside the image of the chart. -/
theorem isLooseIsotopic_turnDiagram (hψ : IsSpaceChart o ψ starDom)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {T T' : InManifold C o}
    (hT : T.figure = Figure.image I ψ (shapeFigure (turnShape col up σ e g 0)))
    (hT' : T'.figure = Figure.image I ψ ((turnDiagram e g).figure.map foldBox)) :
    IsLooseIsotopic (ψ '' starDom) T T' := by
  have hσ1 : ∀ i, |σ i| ≤ 1 := fun i => by rcases hσ i with h | h <;> simp [h]
  have h1 := shapePoints_turnShape_subset col up e g hσ1 (l := 1) (right_mem_Icc.2 zero_le_one)
  obtain ⟨Tm, hTm⟩ := exists_looseGraph hψ
    (turnShape_isLoose col up e g hσ (right_mem_Icc.2 zero_le_one)) h1
  obtain ⟨hb0, hb1⟩ := boxFamily_ends (σ := σ) e g
  refine .trans _ Tm _
    (.rel _ _ ⟨ψ, starDom, turnFamily e g hσ, hψ, fun t ht => ?_, hT, hTm⟩)
    (.rel _ _ ⟨ψ, starDom, boxFamily e g, hψ, fun t _ => ?_, hb0 ▸ hTm, hb1 ▸ hT'⟩)
  · have := shapePoints_turnShape_subset col up e g hσ1 (l := t) ht
    exact ⟨this, image_mono this⟩
  · exact ⟨boxFamily_mem e g t, image_mono (boxFamily_mem e g t)⟩

/-- Both graphs of the isotopy exist. -/
theorem exists_turnDiagram_isotopic (hψ : IsSpaceChart o ψ starDom)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    ∃ T T' : InManifold C o,
      T.figure = Figure.image I ψ (shapeFigure (turnShape col up σ e g 0)) ∧
        T'.figure = Figure.image I ψ ((turnDiagram e g).figure.map foldBox) ∧
        IsLooseIsotopic (ψ '' starDom) T T' := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨T, hT⟩ := exists_looseGraph hψ (turnShape_isLoose col up e g hσ h01.1)
    (shapePoints_turnShape_subset col up e g
      (fun i => by rcases hσ i with h | h <;> simp [h]) h01.1)
  obtain ⟨T', hT'⟩ := exists_looseGraph (S := (boxFamily e g).shapeAt 1) hψ
    ((boxFamily e g).isLoose 1 h01.2) (boxFamily_mem e g 1)
  rw [(boxFamily_ends (σ := σ) e g).2] at hT'
  exact ⟨T, T', hT, hT', isLooseIsotopic_turnDiagram e g hψ hσ hT hT'⟩

end LatticeConjectures.Skein
