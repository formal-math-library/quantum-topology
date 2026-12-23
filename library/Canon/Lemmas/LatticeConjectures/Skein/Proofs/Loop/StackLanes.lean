/-
The crossing lanes at a vertex at the end of the move of a loop.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Lanes.LabelledLanes
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.CutFigures
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MoveIndependent
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MoveSeams
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackRows
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# The crossing lanes at a vertex

Between the heights `25 / 32` and `61 / 64` of the box of a vertex the loop at the end of its
move and the legs of the state are lanes: each point of the rows goes from its place in the body
to its place at the top, the top sheet in front of the legs and these in front of the bottom
sheet. Points of one sheet keep their order all the way.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.stackX`, `LatticeConjectures.Skein.ThickGraph.stackDepth`,
  `LatticeConjectures.Skein.ThickGraph.stackCoord`: the place across, the place across the sheets
  and the place in the coordinates of its vertex of a point of the rows at a height.
* `LatticeConjectures.Skein.StackProfile.stackLanes`: the lanes in the cube.

## Main results

* `LatticeConjectures.Skein.StackProfile.layered_stackLanes`,
  `LatticeConjectures.Skein.StackProfile.stackLanes_snd_ne`: the layers of the lanes.
* `LatticeConjectures.Skein.StackProfile.hasLabels_stackLanes_zero`,
  `LatticeConjectures.Skein.StackProfile.hasLabels_stackLanes_one`: the rows at their ends.
* `LatticeConjectures.Skein.StackProfile.figure_stackLanes`: in the box of the vertex they are
  the arcs of the loop and of the legs between the two heights.
-/

open CombinatorialMapB Set RibbonGraphB Real Filter CategoryTheory
open LatticeConjectures.Modular (isExit pointCurve eq_pointCurve)
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u w v

namespace LabelledLanes

variable {ι : Type*} {k : ℕ}

/-- Lanes numbered by their labels have the labels of a row that lists all of them once, in the
order of the lanes. -/
theorem hasLabels_of_pairwise {L : Lanes k} {t : ℝ} (e : Fin k ≃ ι) {W : FreeMonoidalCategory ι}
    {key : ι → ℝ} (hkey : ∀ i j, key (e i) < key (e j) → (L.pos i t).2 < (L.pos j t).2)
    (hW : (labels W).Pairwise fun a b => key a < key b) (hall : ∀ a, a ∈ labels W) :
    HasLabels L e t W := by
  classical
  have hnd : (labels W).Nodup := hW.imp fun {a b} h hab => h.ne (congrArg key hab)
  let g := hnd.getEquivOfForallMemList (labels W) hall
  have hlen : k = (labels W).length := Fin.equiv_iff_eq.1 ⟨e.trans g.symm⟩
  refine ⟨((finCongr hlen).trans g).trans e.symm, fun i j hij => hkey _ _ ?_, ?_⟩
  · simpa [g] using List.pairwise_iff_getElem.1 hW i.1 j.1 (hlen ▸ i.2) (hlen ▸ j.2) hij
  · refine List.ext_getElem (by simp [hlen]) fun n h₁ h₂ => ?_
    simp [g]

end LabelledLanes

/-- In the crossing some height across the sheets is kept, or the lanes stand still. -/
theorem flattening_lt_one_or (Y : ℝ) :
    flattening Y < 1 ∨ crossShare Y = 0 ∨ crossShare Y = 1 := by
  rcases le_or_gt Y (13 / 16) with h | h
  · exact Or.inr (Or.inl (crossShare_of_le (by linarith)))
  rcases le_or_gt (15 / 16) Y with h' | h'
  · exact Or.inr (Or.inr (crossShare_of_ge (by linarith)))
  refine Or.inl ?_
  have := mul_pos (smoothTransition.pos_of_pos (show 0 < (Y - 13 / 16) * 32 by linarith))
    (smoothTransition.pos_of_pos (show 0 < (15 / 16 - Y) * 32 by linarith))
  unfold flattening
  linarith

/-- The time after a chord of a height grows with the height. -/
theorem exists_hasDerivAt_crossTime {Y : ℝ} (hY : Y ∈ Ioo (1 / 2 : ℝ) (3 / 2)) :
    ∃ a, 0 < a ∧ HasDerivAt crossTime a Y := by
  obtain ⟨-, h1, -⟩ := crossTime_spec (Ioo_subset_Icc_self hY)
  set w := crossTime Y with hw
  have hd : HasDerivAt legHeight (2 / π * (1 / (1 + (w ^ 2 - 2) ^ 2)) * (2 * w)) w := by
    refine ((hasDerivAt_squash (w ^ 2 - 2)).comp w
      (h := fun x => x ^ 2 - 2) (((hasDerivAt_pow 2 w).sub_const 2).congr_deriv ?_)).const_add 1
    push_cast
    ring
  have hpos : 0 < 2 / π * (1 / (1 + (w ^ 2 - 2) ^ 2)) * (2 * w) := by positivity
  have hmem : Y - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hY.1], by linarith [hY.2]⟩
  have hc : ContinuousAt crossTime Y :=
    ((continuousOn_height.continuousAt (isOpen_Ioo.mem_nhds hmem)).comp_of_eq
      (continuous_id.sub continuous_const).continuousAt rfl |>.const_add 2).sqrt
  refine ⟨_, inv_pos.2 hpos, HasDerivAt.of_local_left_inverse hc hd hpos.ne' ?_⟩
  filter_upwards [Ioo_mem_nhds hY.1 hY.2] with y hy
  exact (crossTime_spec (Ioo_subset_Icc_self hy)).1

/-- The times of an interval of heights. -/
theorem image_crossTime :
    crossTime '' Icc (25 / 32 : ℝ) (61 / 64) = Icc (crossTime (25 / 32)) (crossTime (61 / 64)) := by
  refine ContinuousOn.image_Icc_of_monotoneOn (by norm_num) (fun Y hY => ?_) fun a ha b hb hab => ?_
  · obtain ⟨c, -, hc⟩ := exists_hasDerivAt_crossTime
      (Y := Y) ⟨by linarith [hY.1], by linarith [hY.2]⟩
    exact hc.continuousAt.continuousWithinAt
  · have h : ∀ x ∈ Icc (25 / 32 : ℝ) (61 / 64), x ∈ Icc (1 / 2 : ℝ) (3 / 2) := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (le_abs_self _).trans ((legHeight_le_iff (h b hb)).1
      ((crossTime_spec (h a ha)).1.le.trans hab))

namespace ThickGraph

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} (G : ThickGraph Γ) {p : P} {v : V}

/-- The place across of a point of the rows at a height. -/
def stackX (i : StackLabel L p v) (Y : ℝ) : ℝ :=
  G.lowPosition i + crossShare Y * (G.topPosition i - G.lowPosition i)

/-- The height across the sheets of a point of the rows at a height. -/
def stackDepth (i : StackLabel L p v) (Y : ℝ) : ℝ :=
  Sum.elim (fun q => sheetSign q.1 / 2 * (1 - flattening Y)) (fun _ => 0) i

/-- The place of a point of the rows at a height, in the coordinates of its vertex. -/
def stackCoord (i : StackLabel L p v) (Y : ℝ) : ℝ × ℝ × ℝ :=
  (G.stackX i Y, Y, stackDepth i Y)

variable {G}

/-- The places across stay in the box. -/
theorem stackX_mem_box (i : StackLabel L p v) (Y : ℝ) :
    G.stackX i Y ∈ Ioo (-(95 / 64) : ℝ) (11 / 8) :=
  blend_mem_Ioo ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    (lowPosition_mem_box i).1 (topPosition_mem_box i)

/-- The heights across stay near the plane of the vertex. -/
theorem abs_stackDepth_le (i : StackLabel L p v) (Y : ℝ) : |stackDepth i Y| ≤ 1 / 16 := by
  rcases i with q | d
  · obtain ⟨h0, h1⟩ := flattening_mem Y
    rcases sheetSign_cases q.1 with hs | hs <;>
      simp only [stackDepth, Sum.elim_inl, hs] <;> rw [abs_le] <;> constructor <;> linarith
  · simp [stackDepth]

/-- Two points of one layer keep their order. -/
theorem stackX_lt {i j : StackLabel L p v} (hl : stackLevel i = stackLevel j)
    (h : G.lowPosition i < G.lowPosition j) (Y : ℝ) : G.stackX i Y < G.stackX j Y := by
  suffices G.topPosition i < G.topPosition j by
    have h₀ : 0 ≤ crossShare Y := smoothTransition.nonneg _
    have h₁ : crossShare Y ≤ 1 := smoothTransition.le_one _
    simp only [stackX]
    nlinarith [mul_nonneg h₀ (sub_nonneg.2 this.le), mul_nonneg (sub_nonneg.2 h₁)
      (sub_nonneg.2 h.le)]
  rcases i with q | d <;> rcases j with q' | d'
  · have hs : q'.1.2.2.1 = q.1.2.2.1 := by
      simp only [stackLevel, Sum.elim_inl] at hl
      cases hq : q.1.2.2.1 <;> cases hq' : q'.1.2.2.1 <;> simp [hq, hq'] at hl ⊢ <;>
        norm_num at hl
    simp only [lowPosition, Sum.elim_inl, bodySlot, hs] at h
    exact slotEnd_lt_slotEnd (q'.2.2.trans q.2.2.symm) hs (by linarith)
  · simp only [stackLevel, Sum.elim_inl, Sum.elim_inr] at hl
    split_ifs at hl <;> norm_num at hl
  · simp only [stackLevel, Sum.elim_inl, Sum.elim_inr] at hl
    split_ifs at hl <;> norm_num at hl
  · exact h

/-- Different points of one layer are apart across. -/
theorem stackX_ne {i j : StackLabel L p v} (hl : stackLevel i = stackLevel j) (hne : i ≠ j)
    (Y : ℝ) : G.stackX i Y ≠ G.stackX j Y := by
  rcases lt_trichotomy (G.lowPosition i) (G.lowPosition j) with h | h | h
  · exact (stackX_lt hl h Y).ne
  · exact absurd (lowPosition_injective h) hne
  · exact (stackX_lt hl.symm h Y).ne'

/-- Where two points meet across, the one of the higher layer is nearer the top sheet. -/
theorem stackDepth_lt {i j : StackLabel L p v} {Y : ℝ} (h : G.stackX i Y = G.stackX j Y)
    (hl : stackLevel i < stackLevel j) : stackDepth i Y < stackDepth j Y := by
  rcases flattening_lt_one_or Y with hf | hf | hf
  · rcases i with q | d <;> rcases j with q' | d' <;>
      simp only [stackLevel, Sum.elim_inl, Sum.elim_inr, stackDepth, sheetSign] at hl ⊢
    · rcases Bool.eq_false_or_eq_true q.1.2.2.1 with a | a <;>
        rcases Bool.eq_false_or_eq_true q'.1.2.2.1 with b | b <;>
          simp only [a, b, if_true, if_false, Bool.false_eq_true] at hl ⊢ <;> linarith
    · rcases Bool.eq_false_or_eq_true q.1.2.2.1 with a | a <;>
        simp only [a, if_true, if_false, Bool.false_eq_true] at hl ⊢ <;> linarith
    · rcases Bool.eq_false_or_eq_true q'.1.2.2.1 with b | b <;>
        simp only [b, if_true, if_false, Bool.false_eq_true] at hl ⊢ <;> linarith
    · exact absurd hl (lt_irrefl _)
  · simp only [stackX, hf, zero_mul, add_zero] at h
    rw [lowPosition_injective h] at hl
    exact absurd hl (lt_irrefl _)
  · simp only [stackX, hf, one_mul, add_sub_cancel] at h
    rw [topPosition_injective h] at hl
    exact absurd hl (lt_irrefl _)

/-- Different points are nowhere at one place. -/
theorem eq_of_stackPlace_eq {i j : StackLabel L p v} {Y : ℝ} (hx : G.stackX i Y = G.stackX j Y)
    (hz : stackDepth i Y = stackDepth j Y) : i = j := by
  rcases lt_trichotomy (stackLevel i) (stackLevel j) with h | h | h
  · exact absurd hz (stackDepth_lt hx h).ne
  · by_contra hne
    exact stackX_ne h hne Y hx
  · exact absurd hz (stackDepth_lt hx.symm h).ne'

/-- The moved loop on the ends of a chord. -/
theorem movedLoop_one_end (p : P) (k : ℤ) {z : ℝ} (hz : z ∈ Ico (-2 : ℝ) 2) :
    G.movedLoop L p 1 (chordMidTime k + z) =
        G.vertexMap (Γ.vert (loopPoint L p k).1) (G.chordMove L 1 (loopPoint L p k) z) ∧
      G.movedFraming L p 1 (chordMidTime k + z) =
        fderiv ℝ (G.vertexMap (Γ.vert (loopPoint L p k).1))
          (G.chordMove L 1 (loopPoint L p k) z) (0, 0, 1) := by
  obtain ⟨ek, eo⟩ := loop_split (θ := chordMidTime k + z) (k := k)
    (by simp only [chordMidTime, add_sub_cancel_left]; exact ⟨hz.1, by linarith [hz.2]⟩)
  rw [show chordMidTime k + z - k * (41 / 10) = z by simp [chordMidTime]] at eo
  simp only [movedLoop, movedFraming]
  rw [ek, eo]
  simp only [if_pos hz.2, (turn_one _ z).1]
  exact ⟨trivial, trivial⟩

end ThickGraph

namespace StackProfile

variable (K : StackProfile) {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {P : Type*} {L : PlaquetteCurves Γ P} (G : ThickGraph Γ)
  {p : P} {v : V} {k : ℕ}

/-- Between the cuts the height of the box grows from `25 / 32` to `61 / 64`. -/
theorem image_upright_middle :
    (fun s => K.upright ((1 + s) / 4)) '' Icc 0 1 = Icc (25 / 32 : ℝ) (61 / 64) := by
  have hm : MonotoneOn (fun s : ℝ => K.upright ((1 + s) / 4)) (Icc 0 1) := fun a _ b _ hab =>
    (strictMono_of_deriv_pos K.deriv_upright_pos).monotone
      (by linarith : (1 + a) / 4 ≤ (1 + b) / 4)
  have hc : Continuous fun s => K.upright ((1 + s) / 4) :=
    K.contDiff_upright.continuous.comp (by fun_prop)
  rw [hc.continuousOn.image_Icc_of_monotoneOn zero_le_one hm]
  norm_num [K.upright_quarter, K.upright_half]

/-- The height across the sheets of the first coordinate. -/
theorem depthPlace_depthAt {z : ℝ} (hz : z ∈ range depthPlace) : depthPlace (K.depthAt z) = z := by
  obtain ⟨d, rfl⟩ := hz
  rw [depthAt_depthPlace]

/-- The place in the row of a point of the box lies in the row. -/
theorem rowAt_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-(95 / 64) : ℝ) (11 / 8)) :
    K.rowAt x ∈ Ioo (0 : ℝ) 1 := by
  have hr := K.mem_range_across (Ioo_subset_Icc_self hx)
  constructor
  · rw [← K.rowAt_across 0]
    exact K.rowAt_lt_rowAt (mem_range_self 0) hr (by rw [K.across_zero]; exact hx.1)
  · rw [← K.rowAt_across 1]
    exact K.rowAt_lt_rowAt hr (mem_range_self 1) (by rw [K.across_one]; exact hx.2)

/-- The first coordinate of a height near the plane lies inside the cube. -/
theorem depthAt_mem_Ioo {z : ℝ} (hz : |z| ≤ 1 / 16) : K.depthAt z ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := depthPlace_mem
  obtain ⟨hz₀, hz₁⟩ := abs_le.1 hz
  have hr := mem_range_depthPlace hz
  constructor
  · rw [← K.depthAt_depthPlace 0]
    exact K.depthAt_lt_depthAt (mem_range_self 0) hr (by linarith)
  · rw [← K.depthAt_depthPlace 1]
    exact K.depthAt_lt_depthAt hr (mem_range_self 1) (by linarith)

/-- The lanes of the crossing at a vertex, numbered by the points of its rows. -/
def stackLanes (e : Fin k ≃ StackLabel L p v) : Lanes k where
  pos i t := (K.depthAt (ThickGraph.stackDepth (e i) (K.upright ((1 + t) / 4))),
    K.rowAt (G.stackX (e i) (K.upright ((1 + t) / 4))))
  contDiff_pos i := by
    have hu : ContDiff ℝ ∞ fun t => K.upright ((1 + t) / 4) :=
      K.contDiff_upright.comp ((contDiff_const.add contDiff_id).div_const 4)
    have hz : ContDiff ℝ ∞ fun t => ThickGraph.stackDepth (e i) (K.upright ((1 + t) / 4)) := by
      rcases e i with q | d
      · exact contDiff_const.mul (contDiff_const.sub (contDiff_flattening.comp hu))
      · exact contDiff_const
    refine ContDiff.prodMk ?_ ?_
    · exact contDiff_fst.comp (K.contDiffOn_back.2.comp_contDiff
        (contDiff_const.prodMk (contDiff_const.prodMk hz)) fun t =>
          K.mem_range_coords (mem_range_self 0) (mem_range_self 0)
            (mem_range_depthPlace (ThickGraph.abs_stackDepth_le _ _)))
    · exact contDiff_fst.comp (contDiff_snd.comp (K.contDiffOn_back.2.comp_contDiff
        ((contDiff_const.add ((contDiff_crossShare.comp hu).mul contDiff_const)).prodMk
          (contDiff_const.prodMk contDiff_const)) fun t =>
          K.mem_range_coords (K.mem_range_across (Ioo_subset_Icc_self
            (ThickGraph.stackX_mem_box _ _))) (mem_range_self 0) (mem_range_self 0)))
  pos_mem i t := ⟨K.depthAt_mem_Ioo (ThickGraph.abs_stackDepth_le _ _),
    K.rowAt_mem_Ioo (ThickGraph.stackX_mem_box _ _)⟩
  pos_injective i j t h := by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    refine e.injective (ThickGraph.eq_of_stackPlace_eq (G := G)
      (Y := K.upright ((1 + t) / 4)) ?_ ?_)
    · have hr := fun a : StackLabel L p v => K.mem_range_across (Ioo_subset_Icc_self
        (ThickGraph.stackX_mem_box (G := G) a (K.upright ((1 + t) / 4))))
      rw [← K.across_rowAt (hr (e i)), h₂, K.across_rowAt (hr (e j))]
    · have hr := fun a : StackLabel L p v => mem_range_depthPlace
        (ThickGraph.abs_stackDepth_le a (K.upright ((1 + t) / 4)))
      rw [← K.depthPlace_depthAt (hr (e i)), h₁, K.depthPlace_depthAt (hr (e j))]
  const_near := by
    have hm := (strictMono_of_deriv_pos K.deriv_upright_pos).monotone
    have hlt : ∀ a b : ℝ, K.upright a < b → ∀ᶠ t in 𝓝 a, K.upright t < b := fun a b h =>
      K.contDiff_upright.continuous.continuousAt.eventually (eventually_lt_nhds h)
    have hgt : ∀ a b : ℝ, b < K.upright a → ∀ᶠ t in 𝓝 a, b < K.upright t := fun a b h =>
      K.contDiff_upright.continuous.continuousAt.eventually (eventually_gt_nhds h)
    obtain ⟨ε₀, hε₀, h₀⟩ := Metric.eventually_nhds_iff.1
      (hlt (1 / 4) (13 / 16) (by rw [K.upright_quarter]; norm_num))
    obtain ⟨ε₁, hε₁, h₁⟩ := Metric.eventually_nhds_iff.1
      (hgt (1 / 2) (15 / 16) (by rw [K.upright_half]; norm_num))
    set δ := min ε₀ ε₁
    have hδ : 0 < δ := lt_min hε₀ hε₁
    have hA : ∀ t ≤ δ, K.upright ((1 + t) / 4) ≤ 13 / 16 := fun t ht =>
      (hm (show (1 + t) / 4 ≤ (1 + δ) / 4 by linarith)).trans (h₀ (by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith [min_le_left ε₀ ε₁])).le
    have hB : ∀ t, 1 - δ ≤ t → 15 / 16 ≤ K.upright ((1 + t) / 4) := fun t ht =>
      (h₁ (show dist ((2 - δ) / 4) (1 / 2) < ε₁ by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        linarith [min_le_right ε₀ ε₁])).le.trans (hm (by linarith))
    refine ⟨δ, hδ, fun i t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · simp only [ThickGraph.stackX, crossShare_of_le (show K.upright ((1 + t) / 4) ≤ 27 / 32 by
        linarith [hA t ht]), crossShare_of_le (show K.upright ((1 + 0) / 4) ≤ 27 / 32 by
          linarith [hA 0 hδ.le])]
      rcases e i with q | d
      · simp only [ThickGraph.stackDepth, Sum.elim_inl, flattening_eq_one (Or.inl (hA t ht)),
          flattening_eq_one (Or.inl (hA 0 hδ.le))]
      · rfl
    · simp only [ThickGraph.stackX, crossShare_of_ge (show 29 / 32 ≤ K.upright ((1 + t) / 4) by
        linarith [hB t ht]), crossShare_of_ge (show 29 / 32 ≤ K.upright ((1 + 1) / 4) by
          linarith [hB 1 (by linarith)])]
      rcases e i with q | d
      · simp only [ThickGraph.stackDepth, Sum.elim_inl, flattening_eq_one (Or.inr (hB t ht)),
          flattening_eq_one (Or.inr (hB 1 (by linarith)))]
      · rfl
  fst_zero i := by
    change K.depthAt _ = _
    rw [show ((1 : ℝ) + 0) / 4 = 1 / 4 by norm_num, K.upright_quarter]
    rcases e i with q | d <;>
      simp [ThickGraph.stackDepth, flattening_eq_one (Or.inl (show (25 / 32 : ℝ) ≤ 13 / 16 by
        norm_num)), K.depthAt_zero]
  fst_one i := by
    change K.depthAt _ = _
    rw [show ((1 : ℝ) + 1) / 4 = 1 / 2 by norm_num, K.upright_half]
    rcases e i with q | d <;>
      simp [ThickGraph.stackDepth, flattening_eq_one (Or.inr (show 15 / 16 ≤ (61 / 64 : ℝ) by
        norm_num)), K.depthAt_zero]

variable {G} (e : Fin k ≃ StackLabel L p v)

/-- **The lanes are layered by their sheets.** -/
theorem layered_stackLanes :
    (K.stackLanes G e).Layered (ThickGraph.stackLevel ∘ e) := by
  intro t i j h hr
  have hrx := fun a : StackLabel L p v => K.mem_range_across (Ioo_subset_Icc_self
    (ThickGraph.stackX_mem_box (G := G) a (K.upright ((1 + t) / 4))))
  have hrz := fun a : StackLabel L p v => mem_range_depthPlace
    (ThickGraph.abs_stackDepth_le a (K.upright ((1 + t) / 4)))
  refine K.depthAt_lt_depthAt (hrz _) (hrz _) (ThickGraph.stackDepth_lt (G := G) ?_ hr)
  rw [← K.across_rowAt (hrx (e i)), show K.rowAt _ = K.rowAt _ from h, K.across_rowAt (hrx (e j))]

/-- **Two lanes of one layer never change places**, so the lanes are layered by every refinement
of the layers. -/
theorem stackLanes_snd_ne (t : ℝ) (i j : Fin k)
    (hl : ThickGraph.stackLevel (e i) = ThickGraph.stackLevel (e j)) (hne : i ≠ j) :
    ((K.stackLanes G e).pos i t).2 ≠ ((K.stackLanes G e).pos j t).2 := by
  intro h
  have hr := fun a : StackLabel L p v => K.mem_range_across (Ioo_subset_Icc_self
    (ThickGraph.stackX_mem_box (G := G) a (K.upright ((1 + t) / 4))))
  refine ThickGraph.stackX_ne (G := G) hl (fun h' => hne (e.injective h'))
    (K.upright ((1 + t) / 4)) ?_
  rw [← K.across_rowAt (hr (e i)), show K.rowAt _ = K.rowAt _ from h, K.across_rowAt (hr (e j))]

/-- The lanes at the bottom. -/
theorem stackLanes_pos_zero (i : Fin k) :
    (K.stackLanes G e).pos i 0 = (1 / 2, K.rowAt (G.lowPosition (e i))) := by
  refine Prod.ext ((K.stackLanes G e).fst_zero i) ?_
  change K.rowAt _ = _
  rw [show ((1 : ℝ) + 0) / 4 = 1 / 4 by norm_num, K.upright_quarter, ThickGraph.stackX,
    crossShare_of_le (by norm_num), zero_mul, add_zero]

/-- The lanes at the top. -/
theorem stackLanes_pos_one (i : Fin k) :
    (K.stackLanes G e).pos i 1 = (1 / 2, K.rowAt (G.topPosition (e i))) := by
  refine Prod.ext ((K.stackLanes G e).fst_one i) ?_
  change K.rowAt _ = _
  rw [show ((1 : ℝ) + 1) / 4 = 1 / 2 by norm_num, K.upright_half, ThickGraph.stackX,
    crossShare_of_ge (by norm_num), one_mul, add_sub_cancel]

/-- **The labels at the bottom**: any row of all points in the order of their places in the
body. -/
theorem hasLabels_stackLanes_zero {W : FreeMonoidalCategory (StackLabel L p v)}
    (hW : (LabelledLanes.labels W).Pairwise fun a b => G.lowPosition a < G.lowPosition b)
    (hall : ∀ a, a ∈ LabelledLanes.labels W) :
    LabelledLanes.HasLabels (K.stackLanes G e) e 0 W := by
  refine LabelledLanes.hasLabels_of_pairwise e (fun i j h => ?_) hW hall
  simp only [stackLanes_pos_zero]
  have hr := fun a : StackLabel L p v => K.mem_range_across (Ioo_subset_Icc_self
    (ThickGraph.lowPosition_mem_box (G := G) (p := p) (v := v) a).1)
  exact K.rowAt_lt_rowAt (hr _) (hr _) h

/-- **The labels at the top**: any row of all points in the order of their places at the top. -/
theorem hasLabels_stackLanes_one {W : FreeMonoidalCategory (StackLabel L p v)}
    (hW : (LabelledLanes.labels W).Pairwise fun a b => G.topPosition a < G.topPosition b)
    (hall : ∀ a, a ∈ LabelledLanes.labels W) :
    LabelledLanes.HasLabels (K.stackLanes G e) e 1 W := by
  refine LabelledLanes.hasLabels_of_pairwise e (fun i j h => ?_) hW hall
  simp only [stackLanes_pos_one]
  have hr := fun a : StackLabel L p v => K.mem_range_across (Ioo_subset_Icc_self
    (ThickGraph.topPosition_mem_box (G := G) (p := p) (v := v) a))
  exact K.rowAt_lt_rowAt (hr _) (hr _) h

variable {C : Type w}

/-- The row below the lanes. -/
theorem boundary_stackLanes_zero (pt : StackLabel L p v → C × Bool) :
    ((LabelledLanes.labelTracks pt (K.stackLanes G e) e).boundary 0).pts =
      range fun a => (((1 / 2 : ℝ), K.rowAt (G.lowPosition a)), ((1 : ℝ), (0 : ℝ)), pt a) := by
  refine (congrArg range (funext fun i => ?_)).trans (e.surjective.range_comp
    fun a => (((1 / 2 : ℝ), K.rowAt (G.lowPosition a)), ((1 : ℝ), (0 : ℝ)), pt a))
  simp [Lanes.tracks, stackLanes_pos_zero]

/-- The row above the lanes. -/
theorem boundary_stackLanes_one (pt : StackLabel L p v → C × Bool) :
    ((LabelledLanes.labelTracks pt (K.stackLanes G e) e).boundary 1).pts =
      range fun a => (((1 / 2 : ℝ), K.rowAt (G.topPosition a)), ((1 : ℝ), (0 : ℝ)), pt a) := by
  refine (congrArg range (funext fun i => ?_)).trans (e.surjective.range_comp
    fun a => (((1 / 2 : ℝ), K.rowAt (G.topPosition a)), ((1 : ℝ), (0 : ℝ)), pt a))
  simp [Lanes.tracks, stackLanes_pos_one]

variable [CategoryTheory.Category.{v} C]

/-- The box of a vertex on the middle layer. -/
theorem stackBox_middle {x z s : ℝ} (hx : x ∈ Ioo (-(95 / 64) : ℝ) (11 / 8))
    (hz : |z| ≤ 1 / 16) :
    K.stackBox G v (squeeze false (squeeze true (K.depthAt z, K.rowAt x, s))) =
        G.vertexMap v (x, K.upright ((1 + s) / 4), z) ∧
      ∃ b > (0 : ℝ), fderiv ℝ (K.stackBox G v ∘ squeeze false ∘ squeeze true)
          (K.depthAt z, K.rowAt x, s) (1, 0, 0) =
        b • fderiv ℝ (G.vertexMap v) (x, K.upright ((1 + s) / 4), z) (0, 0, 1) := by
  have hq : K.coords (squeeze false (squeeze true (K.depthAt z, K.rowAt x, s))) =
      (x, K.upright ((1 + s) / 4), z) := by
    simp only [coords, squeeze, level, if_true, Bool.false_eq_true, if_false, zero_add,
      K.across_rowAt (K.mem_range_across (Ioo_subset_Icc_self hx)),
      K.depthPlace_depthAt (mem_range_depthPlace hz)]
    ring_nf
  refine ⟨congrArg (G.vertexMap v) hq, ?_⟩
  obtain ⟨c, hc, hcd⟩ := hasDerivAt_depthPlace (K.depthAt z)
  refine ⟨c, hc, ?_⟩
  have hs : ∀ top p, DifferentiableAt ℝ (squeeze top) p := fun top p =>
    (hasFDerivAt_squeeze top p).differentiableAt
  have hv : DifferentiableAt ℝ (G.vertexMap v)
      (K.coords (squeeze false (squeeze true (K.depthAt z, K.rowAt x, s)))) :=
    ((G.vertexMap_positive v).contDiffOn.contDiffAt
      (isOpen_vertexDom.mem_nhds (vertexCoreDom_subset (K.coords_mem _)))).differentiableAt
        (by simp)
  have hK := K.contDiff_coords.differentiable (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    (squeeze false (squeeze true (K.depthAt z, K.rowAt x, s)))
  have hss : DifferentiableAt ℝ (squeeze false ∘ squeeze true) (K.depthAt z, K.rowAt x, s) :=
    DifferentiableAt.comp _ (hs false _) (hs true _)
  change (fderiv ℝ (G.vertexMap v ∘ K.coords ∘ squeeze false ∘ squeeze true) _) _ = _
  rw [fderiv_comp (f := K.coords ∘ squeeze false ∘ squeeze true) (K.depthAt z, K.rowAt x, s) hv
      (DifferentiableAt.comp (K.depthAt z, K.rowAt x, s) hK hss),
    fderiv_comp (f := squeeze false ∘ squeeze true) (K.depthAt z, K.rowAt x, s) hK hss,
    fderiv_comp _ (hs false _) (hs true _),
    fderiv_squeeze, fderiv_squeeze]
  simp only [ContinuousLinearMap.comp_apply, squeezeL_apply, zero_div, fderiv_coords_apply,
    Function.comp_apply, hq, mul_zero, mul_one]
  rw [← map_smul, show squeeze true (K.depthAt z, K.rowAt x, s) =
    (K.depthAt z, K.rowAt x, (1 + s) / 2) by simp [squeeze, level]]
  simp [squeeze, hcd.deriv]

/-- A point of the rows in the chart of its vertex lies in the core of the chart. -/
theorem stackCoord_mem (l : StackLabel L p v) (t : ℝ) :
    G.stackCoord l (K.upright t) ∈ vertexCoreDom := by
  obtain ⟨r, hr⟩ := K.mem_range_coords
    (K.mem_range_across (Ioo_subset_Icc_self (ThickGraph.stackX_mem_box (G := G) l (K.upright t))))
    (mem_range_self t) (mem_range_depthPlace (ThickGraph.abs_stackDepth_le l (K.upright t)))
  rw [show G.stackCoord l (K.upright t) = K.coords r from hr.symm]
  exact K.coords_mem r

/-- **A lane in the box of its vertex** runs over the places of its point. -/
theorem map_stackLane (pt : StackLabel L p v → C × Bool) (i : Fin k) (b : Bool) (X : C) :
    (curveFigure ((LabelledLanes.labelTracks pt (K.stackLanes G e) e).curve i)
        (fun _ => (1, 0, 0)) (outward b) X).map (K.stackBox G v ∘ squeeze false ∘ squeeze true) =
      curveFigureOn (Icc 0 1)
        (fun s => G.vertexMap v (G.stackCoord (e i) (K.upright ((1 + s) / 4))))
        (fun s => fderiv ℝ (G.vertexMap v) (G.stackCoord (e i) (K.upright ((1 + s) / 4)))
          (0, 0, 1)) (outward b) X := by
  have hΘ : Differentiable ℝ (K.stackBox G v ∘ squeeze false ∘ squeeze true) :=
    (differentiableOn_univ.1 ((K.isPositiveMap_stackBox G v).contDiffOn.differentiableOn
      (by simp))).comp ((Differentiable.comp (g := squeeze false) (f := squeeze true))
        (fun _ => (hasFDerivAt_squeeze false _).differentiableAt)
        fun _ => (hasFDerivAt_squeeze true _).differentiableAt)
  have hγ : Differentiable ℝ ((LabelledLanes.labelTracks pt (K.stackLanes G e) e).curve i) :=
    fun s => (((K.stackLanes G e).contDiff_pos i).differentiable (by simp) s).fst.prodMk
      ((((K.stackLanes G e).contDiff_pos i).differentiable (by simp) s).snd.prodMk
        differentiableAt_id)
  have hpt : (K.stackBox G v ∘ squeeze false ∘ squeeze true) ∘
      (LabelledLanes.labelTracks pt (K.stackLanes G e) e).curve i =
        fun s => G.vertexMap v (G.stackCoord (e i) (K.upright ((1 + s) / 4))) := funext fun s =>
    (K.stackBox_middle (ThickGraph.stackX_mem_box _ _) (ThickGraph.abs_stackDepth_le _ _)).1
  rw [curveFigure, curveFigureOn_map hΘ hγ, hpt]
  refine curveFigureOn_eq_of_change (h := id) (image_id _) X fun s _ => ⟨rfl, ?_, ?_⟩
  · refine ⟨1, ?_, (one_smul ℝ _).symm⟩
    cases b <;> simp [outward]
  · exact (K.stackBox_middle (ThickGraph.stackX_mem_box _ _) (ThickGraph.abs_stackDepth_le _ _)).2

/-- **The lane of an end of a chord is an arc of the moved loop.** -/
theorem figure_stackLane_loop (X : C) (dir : Bool) (up : E → Bool) (col : E → C)
    (q : LoopEnd L p v) {j : ℤ} {ε : ℝ}
    (h : q.1 = ThickGraph.loopPoint L p j ∧ ε = -1 ∨
      q.1 = L.chord (ThickGraph.loopPoint L p j) ∧ ε = 1) :
    curveFigureOn (Icc 0 1)
        (fun s => G.vertexMap v (G.stackCoord (Sum.inl q) (K.upright ((1 + s) / 4))))
        (fun s => fderiv ℝ (G.vertexMap v) (G.stackCoord (Sum.inl q) (K.upright ((1 + s) / 4)))
          (0, 0, 1)) (outward (G.stackPoint X dir up col (Sum.inl q)).2) X =
      G.loopArc L p X dir
        ((fun Y => chordMidTime j + ε * crossTime Y) '' Icc (25 / 32) (61 / 64)) := by
  have hε : ε = 1 ∨ ε = -1 := h.elim (fun h => Or.inr h.2) fun h => Or.inl h.2
  have hloop : ∀ Y ∈ Icc (1 / 2 : ℝ) (31 / 32),
      G.movedLoop L p 1 (chordMidTime j + ε * crossTime Y) =
          G.vertexMap v (G.stackCoord (Sum.inl q) Y) ∧
        G.movedFraming L p 1 (chordMidTime j + ε * crossTime Y) =
          fderiv ℝ (G.vertexMap v) (G.stackCoord (Sum.inl q) Y) (0, 0, 1) := by
    intro Y hY
    obtain ⟨e1, h1, h2⟩ := crossTime_spec (Icc_subset_Icc_right (by norm_num) hY)
    have hz : ε * crossTime Y ∈ Ico (-2 : ℝ) 2 := by
      rcases hε with rfl | rfl <;> constructor <;> linarith
    have hc : G.chordMove L 1 (ThickGraph.loopPoint L p j) (ε * crossTime Y) =
        G.stackCoord (Sum.inl q) Y := by
      have hend : G.endLane L q.1 Y = G.stackCoord (Sum.inl q) Y := by
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        simp [ThickGraph.endLane, ThickGraph.stackCoord, ThickGraph.liftEnd,
          loweredHeight_of_le hY.2]
      have hl : legHeight (ε * crossTime Y) = Y := by
        rcases hε with rfl | rfl <;> simpa [legHeight] using e1
      rcases h with ⟨hq, rfl⟩ | ⟨hq, rfl⟩
      · rw [ThickGraph.chordMove_one_of_le _ (by linarith), hl, ← hq, hend]
      · rw [ThickGraph.chordMove_one_of_ge _ (by linarith), hl, ← hq, hend]
    have hv : Γ.vert (ThickGraph.loopPoint L p j).1 = v := by
      rcases h with ⟨hq, -⟩ | ⟨hq, -⟩
      · rw [← hq]; exact q.2.2
      · rw [← L.chord_vert, ← hq]; exact q.2.2
    have := ThickGraph.movedLoop_one_end (G := G) (L := L) p j hz
    rwa [hc, hv] at this
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, K.upright ((1 + s) / 4) ∈ Icc (25 / 32 : ℝ) (61 / 64) :=
    fun s hs => (image_upright_middle K).subset (mem_image_of_mem _ hs)
  refine curveFigureOn_eq_of_change
    (h := fun s => chordMidTime j + ε * crossTime (K.upright ((1 + s) / 4)))
    (by rw [← image_upright_middle K, image_image]) X fun s hs => ?_
  obtain ⟨h₀, h₁⟩ := hu s hs
  obtain ⟨a, ha, hda⟩ := exists_hasDerivAt_crossTime
    (Y := K.upright ((1 + s) / 4)) ⟨by linarith, by linarith⟩
  have hus : HasDerivAt (fun s => K.upright ((1 + s) / 4))
      (deriv K.upright ((1 + s) / 4) * (1 / 4)) s :=
    ((K.contDiff_upright.differentiable (by simp)) _).hasDerivAt.comp s
      (((hasDerivAt_id s).const_add 1).div_const 4)
  have hd : HasDerivAt (fun s => chordMidTime j + ε * crossTime (K.upright ((1 + s) / 4)))
      (ε * (a * (deriv K.upright ((1 + s) / 4) * (1 / 4)))) s :=
    ((hda.comp s hus).const_mul ε).const_add _
  have hpos : 0 < a * (deriv K.upright ((1 + s) / 4) * (1 / 4)) := by
    have := K.deriv_upright_pos ((1 + s) / 4)
    positivity
  obtain ⟨e1, e2⟩ := hloop (K.upright ((1 + s) / 4)) ⟨by linarith, by linarith⟩
  refine ⟨e1.symm, ⟨ε * (a * (deriv K.upright ((1 + s) / 4) * (1 / 4))), ?_, ?_⟩,
    1, one_pos, by rw [one_smul]; exact e2.symm⟩
  rotate_left
  · have hev : (fun s => G.vertexMap v (G.stackCoord (Sum.inl q) (K.upright ((1 + s) / 4))))
        =ᶠ[𝓝 s] (G.movedLoop L p 1 ∘
          fun s => chordMidTime j + ε * crossTime (K.upright ((1 + s) / 4))) := by
      filter_upwards [hus.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (show (1 / 2 : ℝ) < _ by linarith) (show _ < (31 / 32 : ℝ) by linarith))]
        with t ht
      exact (hloop _ (Ioo_subset_Icc_self ht)).1.symm
    rw [hev.deriv_eq]
    exact ((((ThickGraph.contDiff_movedLoop p (σ := fun _ => 1) contDiff_const
      fun _ => right_mem_Icc.2 zero_le_one).comp
        (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun θ : ℝ => ((0 : ℝ), θ))
        ).differentiable (by simp) _).hasDerivAt.scomp s hd).deriv
  · rcases h with ⟨hq, rfl⟩ | ⟨hq, rfl⟩
    · simp only [ThickGraph.stackPoint, Sum.elim_inl, hq, ThickGraph.isExit_loopPoint]
      cases dir <;> simp [outward] <;> linarith
    · simp only [ThickGraph.stackPoint, Sum.elim_inl, hq, ThickGraph.isExit_chord_loopPoint]
      cases dir <;> simp [outward] <;> linarith

/-- **The lane of a leg is an arc of the leg.** -/
theorem figure_stackLane_leg (d : {d : D // Γ.vert d = v}) (σ : ℝ) (hσ : σ ≠ 0) (X : C) :
    curveFigureOn (Icc 0 1)
        (fun s => G.vertexMap v
          (G.stackCoord (Sum.inr d : StackLabel L p v) (K.upright ((1 + s) / 4))))
        (fun s => fderiv ℝ (G.vertexMap v)
          (G.stackCoord (Sum.inr d : StackLabel L p v) (K.upright ((1 + s) / 4))) (0, 0, 1)) σ X =
      curveFigureOn (Icc (25 / 32) (61 / 64))
        (fun y => G.vertexMap v (legPosition Γ G.base d.1, y, 0))
        (fun y => fderiv ℝ (G.vertexMap v) (legPosition Γ G.base d.1, y, 0) (0, 0, 1)) σ X := by
  have hc : ∀ Y, G.stackCoord (Sum.inr d : StackLabel L p v) Y =
      (legPosition Γ G.base d.1, Y, 0) := fun Y => by
    simp [ThickGraph.stackCoord, ThickGraph.stackX, ThickGraph.stackDepth,
      ThickGraph.lowPosition, ThickGraph.topPosition]
  refine curveFigureOn_eq_of_change (image_upright_middle K) X fun s _ => ?_
  have hus : HasDerivAt (fun s => K.upright ((1 + s) / 4))
      (deriv K.upright ((1 + s) / 4) * (1 / 4)) s :=
    ((K.contDiff_upright.differentiable (by simp)) _).hasDerivAt.comp s
      (((hasDerivAt_id s).const_add 1).div_const 4)
  refine ⟨by rw [hc], ⟨deriv K.upright ((1 + s) / 4) * (1 / 4), ?_, ?_⟩, 1, one_pos,
    by rw [one_smul, hc]⟩
  rotate_left
  · have hm : (legPosition Γ G.base d.1, K.upright ((1 + s) / 4), (0 : ℝ)) ∈ vertexCoreDom :=
      hc _ ▸ K.stackCoord_mem (G := G) (Sum.inr d : StackLabel L p v) _
    have hΦ : DifferentiableAt ℝ (fun y => G.vertexMap v (legPosition Γ G.base d.1, y, 0))
        (K.upright ((1 + s) / 4)) :=
      DifferentiableAt.comp (f := fun y : ℝ => (legPosition Γ G.base d.1, y, (0 : ℝ)))
        (K.upright ((1 + s) / 4))
        (((G.vertexMap_positive v).contDiffOn.contDiffAt (isOpen_vertexDom.mem_nhds
          (vertexCoreDom_subset hm))).differentiableAt (by simp))
        ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _)))
    simp only [hc]
    exact (hΦ.hasDerivAt.scomp s hus).deriv
  · have := K.deriv_upright_pos ((1 + s) / 4)
    rw [mul_right_comm, ← sq]
    positivity

/-- **The figure of the lanes in the box of the vertex**: the arcs of the loop between the two
cuts and those of the legs. -/
theorem figure_stackLanes (X : C) (dir : Bool) (up : E → Bool) (col : E → C) :
    (((LabelledLanes.labelTracks (G.stackPoint X dir up col) (K.stackLanes G e) e).figure.map
        (squeeze true)).map (squeeze false)).map (K.stackBox G v) =
      (⨆ j : ChordAt L p v,
        G.loopArc L p X dir (Icc (chordMidTime (j.1 : ℤ) - crossTime (61 / 64))
            (chordMidTime (j.1 : ℤ) - crossTime (25 / 32))) ⊔
          G.loopArc L p X dir (Icc (chordMidTime (j.1 : ℤ) + crossTime (25 / 32))
            (chordMidTime (j.1 : ℤ) + crossTime (61 / 64)))) ⊔
        ⨆ d : {d : D // Γ.vert d = v}, curveFigureOn (Icc (25 / 32) (61 / 64))
          (fun y => G.vertexMap v (legPosition Γ G.base d.1, y, 0))
          (fun y => fderiv ℝ (G.vertexMap v) (legPosition Γ G.base d.1, y, 0) (0, 0, 1))
          (outward (G.legEnd up col d.1).2) (G.legEnd up col d.1).1 := by
  have hsq : ∀ top, Differentiable ℝ (squeeze top) := fun top p =>
    (hasFDerivAt_squeeze top p).differentiableAt
  rw [Figure.map_map (hsq true) (hsq false), Figure.map_map ((hsq false).comp (hsq true))
    (differentiableOn_univ.1 ((K.isPositiveMap_stackBox G v).contDiffOn.differentiableOn
      (by simp))),
    MovingPoints.figure_eq_iSup_curveFigure, Figure.map_iSup]
  set f : StackLabel L p v → Figure C := fun l => curveFigureOn (Icc 0 1)
    (fun s => G.vertexMap v (G.stackCoord l (K.upright ((1 + s) / 4))))
    (fun s => fderiv ℝ (G.vertexMap v) (G.stackCoord l (K.upright ((1 + s) / 4))) (0, 0, 1))
    (outward (G.stackPoint X dir up col l).2) (G.stackPoint X dir up col l).1 with hf
  refine ((iSup_congr fun i => K.map_stackLane e (G.stackPoint X dir up col) i _ _).trans
    (e.iSup_comp (g := f))).trans ?_
  rw [iSup_sum]
  refine congrArg₂ (· ⊔ ·) ?_ (iSup_congr fun d => ?_)
  · have hA : ∀ (j : ℤ), (fun Y => chordMidTime j + -1 * crossTime Y) '' Icc (25 / 32) (61 / 64) =
        Icc (chordMidTime j - crossTime (61 / 64)) (chordMidTime j - crossTime (25 / 32)) :=
      fun j => by
        rw [show (fun Y => chordMidTime j + -1 * crossTime Y) =
          (fun w => chordMidTime j - w) ∘ crossTime from funext fun Y => by simp; ring, image_comp,
          image_crossTime, image_const_sub_Icc]
    have hB : ∀ (j : ℤ), (fun Y => chordMidTime j + 1 * crossTime Y) '' Icc (25 / 32) (61 / 64) =
        Icc (chordMidTime j + crossTime (25 / 32)) (chordMidTime j + crossTime (61 / 64)) :=
      fun j => by
        rw [show (fun Y => chordMidTime j + 1 * crossTime Y) =
          (fun w => chordMidTime j + w) ∘ crossTime from funext fun Y => by simp, image_comp,
          image_crossTime, image_const_add_Icc]
    refine le_antisymm (iSup_le fun q => ?_) (iSup_le fun j => sup_le ?_ ?_)
    · obtain ⟨j, hj | hj⟩ := exists_chordAt q
      · refine le_trans (le_of_eq ?_) (le_iSup_of_le j le_sup_left)
        exact (K.figure_stackLane_loop X dir up col q (Or.inl ⟨hj, rfl⟩)).trans (by rw [hA])
      · refine le_trans (le_of_eq ?_) (le_iSup_of_le j le_sup_right)
        exact (K.figure_stackLane_loop X dir up col q (Or.inr ⟨hj, rfl⟩)).trans (by rw [hB])
    · refine le_trans (le_of_eq ?_) (le_iSup _ (⟨ThickGraph.loopPoint L p (j.1 : ℤ),
        eq_pointCurve (Or.inl (ThickGraph.entersAt_loopPoint p _)), j.2⟩ : LoopEnd L p v))
      rw [← hA]
      exact (K.figure_stackLane_loop X dir up col _ (Or.inl ⟨rfl, rfl⟩)).symm
    · refine le_trans (le_of_eq ?_) (le_iSup _
        (⟨L.chord (ThickGraph.loopPoint L p (j.1 : ℤ)),
          eq_pointCurve (Or.inr (by rw [L.chord_chord]; exact ThickGraph.entersAt_loopPoint p _)),
          by rw [L.chord_vert]; exact j.2⟩ : LoopEnd L p v))
      rw [← hB]
      exact (K.figure_stackLane_loop X dir up col _ (Or.inr ⟨rfl, rfl⟩)).symm
  · refine K.figure_stackLane_leg d _ ?_ _
    simp [outward]
    split_ifs <;> norm_num

end StackProfile

end LatticeConjectures.Skein
