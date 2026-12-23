import Canon.Lemmas.HigherFusion.Ribbon.Regions.Cells

/-!
# The vertical maps between the two regions of a cell

The stratified space of a cell is included in its strand region, and the collapse of the slabs leads
back.  Both composites are the collapse, and the linear way from the identity to it consists of
vertical maps.

## Main definitions

* `HigherFusion.Cell.slide`: the height on the way from the identity to the collapse.

## Main results

* `HigherFusion.Cell.isVertical_inclusion`, `HigherFusion.Cell.isVertical_collapse`: the two maps.
* `HigherFusion.Cell.isVertical_slide_fat`, `HigherFusion.Cell.isVertical_slide`: the two ways.
-/

open Set
open scoped ContDiff Matrix

open CategoryTheory HigherBord

noncomputable section

namespace HigherFusion

open ParameterSpace (simplex line)

namespace Region

variable {P : ParameterSpace}

/-- A height function with a smooth extension moves the points continuously. -/
theorem continuous_liftPoint {h : ℝ → P.Point → ℝ}
    (hh : ContDiff ℝ ∞ fun v : ℝ × P.Vec => h v.1 (P.retract v.2)) :
    Continuous fun x : P.Space => (liftPoint h x, x.2) := by
  have h2 : Continuous fun x : P.Space => h (x.1 2) x.2 := by
    have e := hh.continuous.comp (((continuous_apply (2 : Fin 3)).comp continuous_fst).prodMk
      (P.continuous_vec.comp continuous_snd) : Continuous fun x : P.Space => (x.1 2, P.vec x.2))
    exact e.congr fun x => congrArg (h (x.1 2)) (P.retract_vec x.2)
  have h1 : ∀ i, Continuous fun x : P.Space => x.1 i := fun i =>
    (continuous_apply i).comp continuous_fst
  refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_snd
  fin_cases i
  exacts [h1 0, h1 1, h2]

/-- A part of a compact set that is closed where the values lie in another compact set. -/
theorem isCompact_of_isClosed {R : Region P} {f : P.Space → P.Space} (hf : Continuous f)
    {C L W : Set P.Space} (hC : IsClosed C) (hL : IsCompact L) (hW : IsCompact W)
    (H : ∀ x ∈ L, f x ∈ W → (x ∈ R.space ↔ x ∈ C)) :
    IsCompact {x ∈ R.space | x ∈ L ∧ f x ∈ W} := by
  have := P.t2Space
  refine (congrArg IsCompact (Set.ext fun x => ?_)).mp
    (hL.inter_right (hC.inter (hW.isClosed.preimage hf)))
  exact ⟨fun h => ⟨(H x h.1 h.2.2).2 h.2.1, h.1, h.2.2⟩,
    fun h => ⟨h.2.1, (H x h.2.1 h.2.2).1 h.1, h.2.2⟩⟩

end Region

namespace Cell

variable (J : Cell)

/-- The height on the way from the identity to the collapse. -/
def slide (y : ℝ) (z : ((simplex J.dim).prod line).Point) : ℝ :=
  (1 - Real.smoothTransition z.2) * y + Real.smoothTransition z.2 * J.collapse y z.1

/-- The slope on the way from the identity to the collapse. -/
def slideSlope (y : ℝ) (z : ((simplex J.dim).prod line).Point) : ℝ :=
  (1 - Real.smoothTransition z.2) + Real.smoothTransition z.2 * J.collapseSlope y z.1

open Region

/-- The middle of an interval lies in its interior. -/
theorem middle_mem (j : Fin (J.len 2 + 1)) (s : ExtSimplex J.dim) :
    (J.I 2).a j s < J.middle j s ∧ J.middle j s < (J.I 2).b j s := by
  have := (J.I 2).lt j s
  constructor <;> rw [middle] <;> linarith

/-- The slope of the collapse is its derivative in the height. -/
theorem hasDerivAt_collapse (y : ℝ) (s : ExtSimplex J.dim) :
    HasDerivAt (fun y => J.collapse y s) (J.collapseSlope y s) y := by
  have h := (J.contDiff_collapse.comp (contDiff_id.prodMk
    (contDiff_const (c := s.1)))).differentiable (by simp) y
  simp only [Function.comp_def, id, retractToSimplex_val] at h
  exact h.hasDerivAt

/-- The first two coordinates decide about a point of the box whether it lies in the strand
region. -/
theorem mem_tubeSpace_of_eq {x y : Fin 3 → ℝ} {s : ExtSimplex J.dim} (hx : (x, s) ∈ J.tubeSpace)
    (h0 : y 0 = x 0) (h1 : y 1 = x 1) (h2 : (J.I 2).a 0 s < y 2 ∧ y 2 < (J.I 2).b (Fin.last _) s) :
    (y, s) ∈ J.tubeSpace := by
  refine ⟨fun i => ?_, fun ⟨j, hj⟩ => hx.2.1 ⟨j, ?_⟩, fun ⟨j, hj⟩ => hx.2.2 ⟨j, ?_⟩⟩
  · have := hx.1 i
    fin_cases i
    · simpa [h0] using this
    · simpa [h1] using this
    · exact h2
  · simpa [h0] using hj
  · simpa [h1] using hj

/-- The middles of the intervals are continuous in the parameter. -/
theorem continuous_middle (j : Fin (J.len 2 + 1)) : Continuous (J.middle j) :=
  ((continuous_of_isSmooth ((J.I 2).smooth_a j)).add
    (continuous_of_isSmooth ((J.I 2).smooth_b j))).div_const 2

/-- The points between the first and the last wall form a closed set. -/
theorem isClosed_setOf_between :
    IsClosed {x : SpacePoint J.dim | J.middle 0 x.2 ≤ x.1 2 ∧ x.1 2 ≤ J.middle (Fin.last _) x.2} :=
  (isClosed_le ((J.continuous_middle _).comp' continuous_snd)
    ((continuous_apply 2).comp' continuous_fst)).inter
      (isClosed_le ((continuous_apply 2).comp' continuous_fst)
        ((J.continuous_middle _).comp' continuous_snd))

/-- A point of the strand region lies between the first and the last interval in the first two
directions. -/
theorem between_of_mem_tubeSpace {x : SpacePoint J.dim} (hx : x ∈ J.tubeSpace) {i : Fin 3}
    (hi : i ≠ 2) : (J.I i).b 0 x.2 < x.1 i ∧ x.1 i < (J.I i).a (Fin.last _) x.2 := by
  have h : ¬ J.InSlab i x := by
    fin_cases i
    exacts [hx.2.1, hx.2.2, absurd rfl hi]
  have hb := hx.1 i
  constructor <;> by_contra hc
  · exact h ⟨0, hb.1.le, not_lt.1 hc⟩
  · exact h ⟨Fin.last _, not_lt.1 hc, hb.2.le⟩

/-- The inclusion of the stratified space of a cell in its strand region. -/
theorem isVertical_inclusion : IsVertical J.region J.fatRegion (fun y _ => y) fun _ _ => 1 where
  contDiff := contDiff_fst
  hasDerivAt y _ := hasDerivAt_id y
  mapsTo x hx := J.mem_tubeSpace_of_eq hx.1 rfl rfl (hx.1.1 2)
  slope_nonneg _ _ := zero_le_one
  singular _ _ h := absurd h one_ne_zero
  wall x _ := fun ⟨j, hj⟩ => ⟨j, hj ▸ (J.middle_mem j x.2).1.le, hj ▸ (J.middle_mem j x.2).2.le⟩
  bounded L _ hL := by
    have hc : ∀ i ≠ 2, IsClosed {x : SpacePoint J.dim |
        (J.I i).b 0 x.2 ≤ x.1 i ∧ x.1 i ≤ (J.I i).a (Fin.last _) x.2} := fun i _ =>
      (isClosed_le ((continuous_of_isSmooth ((J.I i).smooth_b _)).comp' continuous_snd)
        ((continuous_apply i).comp' continuous_fst)).inter
          (isClosed_le ((continuous_apply i).comp' continuous_fst)
            ((continuous_of_isSmooth ((J.I i).smooth_a _)).comp' continuous_snd))
    refine ⟨L ∩ ((⋂ i, ⋂ (_ : i ≠ 2), {x : SpacePoint J.dim |
      (J.I i).b 0 x.2 ≤ x.1 i ∧ x.1 i ≤ (J.I i).a (Fin.last _) x.2}) ∩
        {x | J.middle 0 x.2 ≤ x.1 2 ∧ x.1 2 ≤ J.middle (Fin.last _) x.2}), fun x hx i => ?_,
      hL.inter_right ((isClosed_biInter hc).inter J.isClosed_setOf_between), fun x hx hxL => ?_⟩
    · by_cases hi : i = 2
      · subst hi
        exact ⟨(J.middle_mem 0 x.2).1.trans_le hx.2.2.1, hx.2.2.2.trans_lt (J.middle_mem _ x.2).2⟩
      · have h := mem_iInter₂.1 hx.2.1 i hi
        exact ⟨((J.I i).lt 0 x.2).trans_le h.1, h.2.trans_lt ((J.I i).lt _ x.2)⟩
    · rw [show (liftPoint (fun y _ => y) x, x.2) = x from Prod.ext (funext fun i => by
        fin_cases i <;> rfl) rfl]
      exact ⟨hxL, mem_iInter₂.2 fun i hi =>
        (J.between_of_mem_tubeSpace hx.1 hi).imp le_of_lt le_of_lt, hx.2⟩
  proper L _ hL W hW hc := isCompact_of_isClosed (continuous_liftPoint contDiff_fst)
    J.isClosed_setOf_between hL hc fun x _ hxW =>
      ⟨fun h => h.2, fun h => ⟨J.mem_tubeSpace_of_eq (hW hxW) rfl rfl ((hW hxW).1 2), h⟩⟩

/-- The collapse of the slabs. -/
theorem isVertical_collapse : IsVertical J.fatRegion J.region J.collapse J.collapseSlope where
  contDiff := J.contDiff_collapse
  hasDerivAt := J.hasDerivAt_collapse
  mapsTo x hx :=
    have h := J.collapse_mem_Icc (x.1 2) x.2
    ⟨J.mem_tubeSpace_of_eq hx rfl rfl ⟨(J.middle_mem 0 x.2).1.trans_le h.1,
      h.2.trans_lt (J.middle_mem _ x.2).2⟩, h⟩
  slope_nonneg x _ := J.collapseSlope_nonneg _ x.2
  singular x hx h := by
    obtain ⟨j, hj⟩ := J.inSlab_of_collapseSlope_eq_zero (hx.1 2) h
    exact ⟨j, J.collapse_eq j hj⟩
  wall x _ := fun ⟨j, hj⟩ => ⟨j, J.collapse_eq j hj⟩
  bounded L _ hL := ⟨_, subset_univ _, hL.image (continuous_liftPoint J.contDiff_collapse),
    fun x _ hxL => mem_image_of_mem _ hxL⟩
  proper L hLb hL W hW hc := isCompact_of_isClosed (continuous_liftPoint J.contDiff_collapse)
    isClosed_univ hL hc fun x hx hxW =>
      ⟨fun _ => mem_univ _, fun _ => J.mem_tubeSpace_of_eq (hW hxW).1 rfl rfl (hLb hx 2)⟩

/-- The way from the identity to the collapse is smooth. -/
theorem contDiff_slide : ContDiff ℝ ∞ fun v : ℝ × ((simplex J.dim).prod line).Vec =>
    J.slide v.1 (((simplex J.dim).prod line).retract v.2) := by
  have h1 : ContDiff ℝ ∞ fun v : ℝ × (Fin (J.dim + 1) → ℝ) × ℝ => Real.smoothTransition v.2.2 :=
    Real.smoothTransition.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun v : ℝ × (Fin (J.dim + 1) → ℝ) × ℝ =>
      J.collapse v.1 (retractToSimplex v.2.1) :=
    J.contDiff_collapse.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  exact ((contDiff_const.sub h1).mul contDiff_fst).add (h1.mul h2)

/-- The slope on the way from the identity to the collapse. -/
theorem hasDerivAt_slide (y : ℝ) (z : ((simplex J.dim).prod line).Point) :
    HasDerivAt (fun y => J.slide y z) (J.slideSlope y z) y := by
  have h := ((hasDerivAt_id y).const_mul (1 - Real.smoothTransition z.2)).add
    ((J.hasDerivAt_collapse y z.1).const_mul (Real.smoothTransition z.2))
  rw [mul_one] at h
  exact h

/-- On the way from the identity to the collapse the height stays in every convex set that contains
it at the two ends. -/
theorem slide_mem {C : Set ℝ} (hC : Convex ℝ C) {y : ℝ} {z : ((simplex J.dim).prod line).Point}
    (hy : y ∈ C) (h : J.collapse y z.1 ∈ C) : J.slide y z ∈ C :=
  hC hy h (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
    (sub_add_cancel _ _)

/-- The slope on the way from the identity to the collapse is not negative. -/
theorem slideSlope_nonneg (y : ℝ) (z : ((simplex J.dim).prod line).Point) : 0 ≤ J.slideSlope y z :=
  add_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))
    (mul_nonneg (Real.smoothTransition.nonneg _) (J.collapseSlope_nonneg _ _))

/-- Where the way from the identity to the collapse rests it has come to the collapse, and this
rests. -/
theorem slide_eq_of_slideSlope_eq_zero {y : ℝ} {z : ((simplex J.dim).prod line).Point}
    (h : J.slideSlope y z = 0) : J.slide y z = J.collapse y z.1 ∧ J.collapseSlope y z.1 = 0 := by
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))
    (mul_nonneg (Real.smoothTransition.nonneg _) (J.collapseSlope_nonneg _ _))).1 h
  have h3 : Real.smoothTransition z.2 = 1 := (sub_eq_zero.1 h1).symm
  rw [h3, one_mul] at h2
  exact ⟨by rw [slide, h3]; ring, h2⟩

/-- The way from the identity of the strand region to the collapse. -/
theorem isVertical_slide_fat :
    IsVertical (J.fatRegion.pull Prod.fst) (J.fatRegion.pull Prod.fst) J.slide J.slideSlope := by
  have hbox : ∀ x : ((simplex J.dim).prod line).Space, (x.1, x.2.1) ∈ boxFamily J.I →
      (J.I 2).a 0 x.2.1 < J.slide (x.1 2) x.2 ∧
        J.slide (x.1 2) x.2 < (J.I 2).b (Fin.last _) x.2.1 := fun x hx =>
    have h := J.collapse_mem_Icc (x.1 2) x.2.1
    J.slide_mem (convex_Ioo _ _) (hx 2) ⟨(J.middle_mem 0 x.2.1).1.trans_le h.1,
      h.2.trans_lt (J.middle_mem _ x.2.1).2⟩
  have hslab : ∀ x : ((simplex J.dim).prod line).Space, J.InSlab 2 (x.1, x.2.1) →
      J.InSlab 2 (liftPoint J.slide x, x.2.1) := fun x ⟨j, hj⟩ =>
    have h := J.middle_mem j x.2.1
    ⟨j, J.slide_mem (convex_Icc _ _) hj (J.collapse_eq j hj ▸ ⟨h.1.le, h.2.le⟩)⟩
  exact {
    contDiff := J.contDiff_slide
    hasDerivAt := J.hasDerivAt_slide
    mapsTo := fun x hx => J.mem_tubeSpace_of_eq hx rfl rfl (hbox x hx.1)
    slope_nonneg := fun x _ => J.slideSlope_nonneg _ x.2
    singular := fun x hx h => hslab x (J.inSlab_of_collapseSlope_eq_zero (hx.1 2)
      (J.slide_eq_of_slideSlope_eq_zero h).2)
    wall := fun x _ => hslab x
    bounded := fun L hLb hL => ⟨_, by
      rintro _ ⟨x, hx, rfl⟩ i
      have h := hLb hx i
      fin_cases i
      exacts [h, h, hbox x (hLb hx)], hL.image (continuous_liftPoint J.contDiff_slide),
      fun x _ hxL => mem_image_of_mem _ hxL⟩
    proper := fun L hLb hL W hW hc => isCompact_of_isClosed (continuous_liftPoint J.contDiff_slide)
      isClosed_univ hL hc fun x hx hxW =>
        have h := hW hxW
        ⟨fun _ => mem_univ _, fun _ => J.mem_tubeSpace_of_eq h rfl rfl (hLb hx 2)⟩ }

/-- The way from the identity of the stratified space to the collapse. -/
theorem isVertical_slide :
    IsVertical (J.region.pull Prod.fst) (J.region.pull Prod.fst) J.slide J.slideSlope := by
  have hin : ∀ (x : Fin 3 → ℝ) (s : ExtSimplex J.dim),
      J.middle 0 s ≤ x 2 ∧ x 2 ≤ J.middle (Fin.last _) s →
        (J.I 2).a 0 s < x 2 ∧ x 2 < (J.I 2).b (Fin.last _) s := fun x s h =>
    ⟨(J.middle_mem 0 s).1.trans_le h.1, h.2.trans_lt (J.middle_mem _ s).2⟩
  exact {
    contDiff := J.contDiff_slide
    hasDerivAt := J.hasDerivAt_slide
    mapsTo := fun x hx =>
      have h := J.slide_mem (convex_Icc _ _) hx.2 (J.collapse_mem_Icc (x.1 2) x.2.1)
      ⟨J.mem_tubeSpace_of_eq hx.1 rfl rfl (hin (liftPoint J.slide x) _ h), h⟩
    slope_nonneg := fun x _ => J.slideSlope_nonneg _ x.2
    singular := fun x hx h => by
      obtain ⟨h1, h2⟩ := J.slide_eq_of_slideSlope_eq_zero h
      obtain ⟨j, hj⟩ := J.inSlab_of_collapseSlope_eq_zero (hx.1.1 2) h2
      exact ⟨j, h1.trans (J.collapse_eq j hj)⟩
    wall := fun x _ ⟨j, hj⟩ => ⟨j, J.slide_mem (convex_singleton _) hj (J.collapse_eq j
      (hj ▸ ⟨(J.middle_mem j x.2.1).1.le, (J.middle_mem j x.2.1).2.le⟩))⟩
    bounded := fun L _ hL => ⟨_, subset_univ _, hL.image (continuous_liftPoint J.contDiff_slide),
      fun x _ hxL => mem_image_of_mem _ hxL⟩
    proper := fun L _ hL W hW hc => isCompact_of_isClosed (continuous_liftPoint J.contDiff_slide)
      (J.isClosed_setOf_between.preimage (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))) hL hc fun x _ hxW =>
          have h := hW hxW
          ⟨fun h => h.2, fun hx => ⟨J.mem_tubeSpace_of_eq h.1 rfl rfl (hin x.1 _ hx), hx⟩⟩ }

end Cell

end HigherFusion

end
