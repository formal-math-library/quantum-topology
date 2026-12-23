/-
The diagram of the arches at a vertex at the end of the move.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.CurvesDiagram
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.ArchCurves
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MoveIndependent
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MoveSeams
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.CutFigures
import Canon.Lemmas.RibbonGraph.StackIsotopy
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# The diagram of the arches at a vertex

The low parts of the chords of a loop at a vertex form a diagram from nothing to the row of the
points of the loop at the vertex over their places in the body: it lies in the middle plane, has
no coupon, and each ribbon joins the two ends of a chord with one minimum of the height. Put into
the lower left box of the vertex it is the figure of these parts of the loop.

## Main definitions

* `LatticeConjectures.Skein.StackProfile.archBoundary`: the row of the arches.
* `LatticeConjectures.Skein.StackProfile.archData`: the arches as curves of the cube.

## Main results

* `LatticeConjectures.Skein.StackProfile.archData_minimum`: the form of the arches.
* `LatticeConjectures.Skein.StackProfile.archData_ends`: an arch joins the two ends of a chord.
* `LatticeConjectures.Skein.StackProfile.figure_archData`: their figure in space.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB Filter
open LatticeConjectures.Modular (isExit pointCurve)
open LatticeConjectures.Skein.ThickGraph (loopPoint loopLength loop_split)
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u w v

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {p : P}

/-- The two ends of a chord of a loop are points of the loop at its vertex. -/
def chordEnd {v : V} (k : ChordAt L p v) (e : Bool) : LoopEnd L p v :=
  ⟨if e then L.chord (loopPoint L p (k.1 : ℤ)) else loopPoint L p (k.1 : ℤ), by
    have hc := LatticeConjectures.Modular.eq_pointCurve (x := loopPoint L p (k.1 : ℤ)) (p := p)
      (Or.inl (ThickGraph.entersAt_loopPoint p _))
    cases e
    · exact ⟨hc, k.2⟩
    · exact ⟨by simpa [LatticeConjectures.Modular.pointCurve_chord] using hc,
        by simpa [L.chord_vert] using k.2⟩⟩

/-- The end after a chord is an exit, that before it is none. -/
theorem isExit_chordEnd {v : V} (k : ChordAt L p v) (e : Bool) :
    isExit L (chordEnd k e).1 = e := by
  cases e
  · exact ThickGraph.isExit_loopPoint _ _
  · exact ThickGraph.isExit_chord_loopPoint p _

/-- A vector without first coordinate is independent of the first direction unless it is zero. -/
theorem linearIndependent_of_fst_eq_zero {a : ℝ × ℝ × ℝ} (h : a.1 = 0) (h' : a ≠ 0) :
    LinearIndependent ℝ ![a, ((1 : ℝ), (0 : ℝ), (0 : ℝ))] := by
  refine LinearIndependent.pair_iff.2 fun α β hab => ?_
  obtain rfl : β = 0 := by simpa [h] using congrArg Prod.fst hab
  simpa [h'] using hab

namespace StackProfile

variable {C : Type w} (K : StackProfile) (G : ThickGraph Γ) (X : C) (dir : Bool) (v : V)

/-- The place in the lower left box of a point of the loop at a vertex. -/
def archPlace (q : LoopEnd L p v) : ℝ :=
  2 * K.rowAt (G.lowPosition (Sum.inl q : StackLabel L p v))

variable {K G v}

/-- The places of the arches lie in the interval. -/
theorem archPlace_mem (q : LoopEnd L p v) : K.archPlace G v q ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hb, hl, -⟩ := ThickGraph.lowPosition_mem_box (G := G) (Sum.inl q : StackLabel L p v)
  have hlt := hl rfl
  have hm : ∀ {x : ℝ}, x ∈ Icc (-(95 / 64) : ℝ) (11 / 8) → x ∈ range K.across :=
    K.mem_range_across
  have h0 := K.rowAt_lt_rowAt (hm (left_mem_Icc.2 (by norm_num))) (hm ⟨hb.1.le, hb.2.le⟩) hb.1
  have h1 := K.rowAt_lt_rowAt (hm ⟨hb.1.le, hb.2.le⟩)
    (hm (show -(39 / 32) ∈ Icc (-(95 / 64) : ℝ) (11 / 8) by constructor <;> norm_num)) hlt
  rw [← K.across_zero, rowAt_across] at h0
  rw [← K.across_half, rowAt_across] at h1
  constructor <;> simp only [archPlace] <;> linarith

/-- Different points of the loop at a vertex have different places. -/
theorem archPlace_injective : Function.Injective (K.archPlace G v : LoopEnd L p v → ℝ) := by
  intro q q' h
  have hb := fun q : LoopEnd L p v =>
    (ThickGraph.lowPosition_mem_box (G := G) (Sum.inl q : StackLabel L p v)).1
  have h' : K.rowAt (G.lowPosition (Sum.inl q : StackLabel L p v)) =
      K.rowAt (G.lowPosition (Sum.inl q' : StackLabel L p v)) := by
    simp only [archPlace] at h
    linarith
  have h'' := congrArg K.across h'
  rw [K.across_rowAt (K.mem_range_across ⟨(hb q).1.le, (hb q).2.le⟩),
    K.across_rowAt (K.mem_range_across ⟨(hb q').1.le, (hb q').2.le⟩)] at h''
  exact Sum.inl_injective (ThickGraph.lowPosition_injective h'')

variable (K G v)

/-- The row of the arches. -/
def archBoundary (L : PlaquetteCurves Γ P) (p : P) : Boundary C where
  pts := range fun q : LoopEnd L p v =>
    ((1 / 2, K.archPlace G v q), (1, 0), X, isExit L q.1 == dir)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨q, rfl⟩
    exact ⟨⟨by norm_num, by norm_num⟩, archPlace_mem q⟩
  framing_ne_zero := by
    rintro _ ⟨q, rfl⟩
    simp
  position_injective := by
    rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ h
    rw [archPlace_injective (congrArg Prod.snd h)]

variable {K G v X dir}

/-- The row of the arches is centred. -/
theorem isCentred_archBoundary : (K.archBoundary G X dir v L p).IsCentred := by
  rintro _ ⟨q, rfl⟩
  exact ⟨rfl, rfl⟩

/-- An arch runs out of the two ends of its chord. -/
theorem archCurve_chordEnd (hK : 1 ≤ K.upright 1) (k : ChordAt L p v) (e : Bool) :
    K.archCurve G L (loopPoint L p (k.1 : ℤ)) (level e) =
        (1 / 2, K.archPlace G v (chordEnd k e), 1) ∧
      ∀ᶠ s in 𝓝 (level e), (K.archCurve G L (loopPoint L p (k.1 : ℤ)) s).2.1 =
        K.archPlace G v (chordEnd k e) := by
  obtain ⟨hev, htop⟩ := archCurve_eventually_end (G := G) (x := loopPoint L p (k.1 : ℤ)) hK e
  have hb : ∀ s, K.archCurve G L (loopPoint L p (k.1 : ℤ)) s = (1 / 2,
      2 * K.rowAt (bodySlot (loopPoint L p (k.1 : ℤ)).2.2.1 (G.pointAcross
        (if e then L.chord (loopPoint L p (k.1 : ℤ)) else loopPoint L p (k.1 : ℤ)))),
        (K.archCurve G L (loopPoint L p (k.1 : ℤ)) s).2.2) →
      (K.archCurve G L (loopPoint L p (k.1 : ℤ)) s).2.1 = K.archPlace G v (chordEnd k e) := by
    intro s hs
    rw [hs]
    cases e <;> simp [archPlace, ThickGraph.lowPosition, chordEnd, L.chord_sheet]
  refine ⟨?_, hev.mono hb⟩
  rw [← hb _ hev.self_of_nhds]
  exact Prod.ext rfl (Prod.ext rfl htop)

variable [DecidableEq V] (hK : 1 ≤ K.upright 1)

omit [DecidableEq V] in
include hK in
/-- An arch has a velocity independent of the first coordinate. -/
theorem linearIndependent_archCurve (x : Γ.SidePoint L.mid L.corner) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (K.archCurve G L x) s, ((1 : ℝ), (0 : ℝ), (0 : ℝ))] := by
  refine linearIndependent_of_fst_eq_zero ?_ ?_
  · have hd := ((contDiff_archCurve (G := G) (x := x) hK).differentiable (by simp) s).hasDerivAt
    exact (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hd).unique
      (show HasDerivAt (fun s => (K.archCurve G L x s).1) 0 s from hasDerivAt_const s (1 / 2)))
  · intro h0
    obtain ⟨V', hV, hli⟩ := ThickGraph.exists_hasDerivAt_chordMove (G := G) x (w := archTime s)
      (s := 1) (by simp)
    obtain ⟨a, ha, hat⟩ := exists_hasDerivAt_archTime s
    have hnear : ∀ᶠ t in 𝓝 s, K.coords (1 / 2, (K.archCurve G L x t).2.1 / 2,
        (K.archCurve G L x t).2.2 / 4) = G.chordMove L 1 x (archTime t) := by
      have hlow : legHeight (archTime s) ≤ 25 / 32 :=
        (legHeight_le_iff ⟨by norm_num, by norm_num⟩).2 (abs_archTime_le hs)
      have hc : Continuous fun t => legHeight (archTime t) := by
        unfold legHeight
        exact continuous_const.add ((contDiff_squash (n := 1)).continuous.comp
          ((contDiff_archTime.continuous.pow 2).sub continuous_const))
      filter_upwards [hc.continuousAt.eventually (eventually_le_nhds
        (lt_of_le_of_lt hlow (show (25 / 32 : ℝ) < 13 / 16 by norm_num)))] with t ht
      obtain ⟨h₁, h₂, -⟩ := archPoint_ranges (G := G) (x := x) hK t
      rw [archCurve_eq hK, mul_div_cancel_left₀ _ two_ne_zero,
        mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0),
        ThickGraph.chordMove_one_of_low (G := G) x (w := archTime t)
          ((G.chordRise_mem x _).2.trans ht)]
      simp only [coords, K.across_rowAt h₁, K.upright_heightAt h₂, depthPlace_half]
      rfl
    have hd := ((contDiff_archCurve (G := G) (x := x) hK).differentiable (by simp) s).hasDerivAt
    rw [h0] at hd
    have hsrc : HasDerivAt (fun t => ((1 / 2 : ℝ), (K.archCurve G L x t).2.1 / 2,
        (K.archCurve G L x t).2.2 / 4)) 0 s := by
      have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hd
      have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hd
      simpa [Prod.zero_eq_mk] using (hasDerivAt_const s (1 / 2 : ℝ)).prodMk
        ((h1.div_const 2).prodMk (h2.div_const 4))
    have e1 := ((K.contDiff_coords.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      hsrc).congr_of_eventuallyEq (hnear.mono fun t ht => ht.symm)
    have e2 := hV.scomp s hat
    have hz := e2.unique e1
    rw [map_zero, smul_eq_zero, or_iff_right ha.ne'] at hz
    exact hli.ne_zero 0 hz

omit [DecidableEq V] in
include hK in
/-- Two arches at a vertex meet only if they are one. -/
theorem archCurve_eq_imp {k k' : ChordAt L p v} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : K.archCurve G L (loopPoint L p (k.1 : ℤ)) s =
      K.archCurve G L (loopPoint L p (k'.1 : ℤ)) s') : k = k' ∧ s = s' := by
  have e : G.movedLoop L p 1 (chordMidTime (k.1 : ℤ) + archTime s) =
      G.movedLoop L p 1 (chordMidTime (k'.1 : ℤ) + archTime s') := by
    rw [(stackBox_archCurve hK _ hs).1, (stackBox_archCurve hK _ hs').1, k.2, k'.2, h]
  obtain ⟨-, -, m, hm⟩ := (ThickGraph.collarTube_eq_iff (G := G)
    (show ((chordMidTime (k.1 : ℤ) + archTime s, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈
      ThickGraph.collarDom from ⟨mem_univ _, ⟨by norm_num, by norm_num⟩, by norm_num⟩)
    (show ((chordMidTime (k'.1 : ℤ) + archTime s', 1 / 2, 0) : ℝ × ℝ × ℝ) ∈
      ThickGraph.collarDom from ⟨mem_univ _, ⟨by norm_num, by norm_num⟩, by norm_num⟩)).1
    (ThickGraph.collarTube_eq_of_movedLoop_eq (G := G) (by simp) e)
  have hlt : lowTime < 2 := (crossTime_spec (Y := 25 / 32) ⟨by norm_num, by norm_num⟩).2.2
  have b := abs_le.1 (abs_archTime_le hs)
  have b' := abs_le.1 (abs_archTime_le hs')
  simp only [chordMidTime, ThickGraph.loopPeriod] at hm
  have hz : ((k'.1 : ℤ) : ℝ) - (k.1 : ℤ) - m * loopLength L p =
      (archTime s - archTime s') / (41 / 10) := by
    field_simp
    linarith
  have hint : ((k'.1 : ℤ) - (k.1 : ℤ) - m * loopLength L p : ℤ) = 0 := by
    rw [← Int.abs_lt_one_iff, ← @Int.cast_lt ℝ, Int.cast_abs]
    push_cast at hz ⊢
    rw [hz, abs_div, div_lt_one (by norm_num), abs_of_pos (by norm_num : (0 : ℝ) < 41 / 10),
      abs_lt]
    constructor <;> linarith
  have hw : archTime s = archTime s' := by
    have := hz
    rw [show ((k'.1 : ℤ) : ℝ) - (k.1 : ℤ) - m * loopLength L p =
      (((k'.1 : ℤ) - (k.1 : ℤ) - m * loopLength L p : ℤ) : ℝ) by push_cast; ring, hint] at this
    rw [Int.cast_zero, eq_comm, div_eq_zero_iff] at this
    linarith [this.resolve_right (by norm_num)]
  have hkk : k = k' := Subtype.ext (loopPoint_fin_injective p (ThickGraph.loopPoint_eq_iff.2
    ⟨rfl, m, by linarith⟩))
  exact ⟨hkk, strictMono_archTime.injective hw⟩

variable (K G X dir v) in
include hK in
/-- **The arches at a vertex as curves of the cube.** -/
def archData (L : PlaquetteCurves Γ P) (p : P) :
    CurvesData Boundary.empty (K.archBoundary G X dir v L p)
      (Fintype.card (ChordAt L p v)) where
  curve i := K.archCurve G L (loopPoint L p (((Fintype.equivFin (ChordAt L p v)).symm i).1 : ℤ))
  colour _ := X
  dir _ := dir
  contDiff _ := contDiff_archCurve hK
  independent _ _ hs := linearIndependent_archCurve hK _ hs
  injective _ _ _ hs _ hs' h :=
    (archCurve_eq_imp hK hs hs' h).imp (fun e => (Fintype.equivFin _).symm.injective e) id
  mem_openCube i s hs := by
    obtain ⟨hr, hh, htop⟩ := archCurve_mem (G := G)
      (x := loopPoint L p (((Fintype.equivFin (ChordAt L p v)).symm i).1 : ℤ)) hK
      (Ioo_subset_Icc_self hs)
    have hne : |archTime s| ≠ lowTime := fun h => by
      rcases (abs_eq (by linarith [lowTime_spec.1])).1 h with h' | h'
      · rw [← archTime_values.2.1] at h'
        exact hs.2.ne (strictMono_archTime.injective h')
      · rw [← archTime_values.1] at h'
        exact hs.1.ne' (strictMono_archTime.injective h')
    exact ⟨⟨⟨by norm_num [archCurve], by norm_num [archCurve]⟩, hr⟩, hh.1,
      lt_of_le_of_ne hh.2 fun h => hne (htop h)⟩
  free_end i e := by
    obtain ⟨he, hev⟩ := archCurve_chordEnd (G := G) hK ((Fintype.equivFin (ChordAt L p v)).symm i) e
    refine ⟨true, (1 / 2, K.archPlace G v
      (chordEnd ((Fintype.equivFin (ChordAt L p v)).symm i) e)), he, ?_, ?_⟩
    · exact (hev.filter_mono nhdsWithin_le_nhds).mono fun s hs => ⟨rfl, hs⟩
    · exact ⟨chordEnd ((Fintype.equivFin (ChordAt L p v)).symm i) e, by simp [isExit_chordEnd]⟩
  covered top a ha := by
    cases top
    · exact absurd ha (Set.notMem_empty a)
    obtain ⟨q, rfl⟩ := ha
    obtain ⟨k, hq⟩ := exists_chordAt q
    rcases hq with hq | hq
    · refine ⟨Fintype.equivFin _ k, false, ?_⟩
      have := (archCurve_chordEnd (G := G) hK k false).1
      rw [show chordEnd k false = q from Subtype.ext hq.symm] at this
      simpa [level] using this
    · refine ⟨Fintype.equivFin _ k, true, ?_⟩
      have := (archCurve_chordEnd (G := G) hK k true).1
      rw [show chordEnd k true = q from Subtype.ext hq.symm] at this
      simpa [level] using this

/-- **The arches have one minimum each**, in the middle plane. -/
theorem archData_minimum (i : Fin (Fintype.card (ChordAt L p v))) :
    (∀ s ∈ Icc (0 : ℝ) 1, ((K.archData G X dir v hK L p).curve i s).1 = 1 / 2) ∧
    (∀ s, (deriv ((K.archData G X dir v hK L p).curve i) s).2.2 = 0 →
      0 < iteratedDeriv 2 (fun s => ((K.archData G X dir v hK L p).curve i s).2.2) s) ∧
    ∀ s s', (deriv ((K.archData G X dir v hK L p).curve i) s).2.2 = 0 →
      (deriv ((K.archData G X dir v hK L p).curve i) s').2.2 = 0 → s = s' := by
  refine ⟨fun s _ => rfl, fun s h => ?_, fun s s' h h' => ?_⟩
  · obtain rfl := (archCurve_critical (G := G) hK s).1.1 h
    exact (archCurve_critical (G := G) hK (1 / 2)).2
  · rw [(archCurve_critical (G := G) hK s).1.1 h, (archCurve_critical (G := G) hK s').1.1 h']

/-- **An arch joins the two ends of a chord.** -/
theorem archData_ends (i : Fin (Fintype.card (ChordAt L p v))) (e : Bool) :
    (K.archData G X dir v hK L p).curve i (level e) =
      (1 / 2, K.archPlace G v (chordEnd ((Fintype.equivFin (ChordAt L p v)).symm i) e), 1) :=
  (archCurve_chordEnd (G := G) hK _ e).1

/-- **The figure of the arches in space**: the loop at the times of the low layer round the
middles of the chords at the vertex. -/
theorem figure_archData [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :
    ((((K.archData G X dir v hK L p).diagram.figure.map (Block.tube fun _ => Block.lHalf)).map
        (squeeze false)).map (squeeze false)).map (K.stackBox G v) =
      ⨆ k : ChordAt L p v, G.loopArc L p X dir
        (Icc (chordMidTime (k.1 : ℤ) - lowTime) (chordMidTime (k.1 : ℤ) + lowTime)) := by
  rw [CurvesData.figure_diagram, Figure.map_iSup, Figure.map_iSup, Figure.map_iSup,
    Figure.map_iSup, ← (Fintype.equivFin (ChordAt L p v)).symm.iSup_comp]
  refine iSup_congr fun i => ?_
  set k := (Fintype.equivFin (ChordAt L p v)).symm i
  set x := loopPoint L p (k.1 : ℤ)
  have hA : Differentiable ℝ (K.archCurve G L x) :=
    (contDiff_archCurve hK).differentiable (by simp)
  have hBox : Differentiable ℝ (K.stackBox G v) :=
    (contDiffOn_univ.1 (K.isPositiveMap_stackBox G v).contDiffOn).differentiable (by simp)
  have hsq : ∀ top, Differentiable ℝ (squeeze top) := fun top p =>
    (hasFDerivAt_squeeze top p).differentiableAt
  have htube : Differentiable ℝ (Block.tube fun _ : ℝ => Block.lHalf) :=
    (Block.contDiff_tube contDiff_const).differentiable (by simp)
  rw [curveFigure, show (K.archData G X dir v hK L p).curve i = K.archCurve G L x from rfl,
    curveFigureOn_map_tube_const _ hA, curveFigureOn_map_squeeze _ (htube.comp hA),
    curveFigureOn_map_squeeze _ ((hsq false).comp (htube.comp hA)),
    curveFigureOn_map hBox ((hsq false).comp ((hsq false).comp (htube.comp hA)))]
  simp only [Block.lHalf, Block.lin_rect]
  replace htube : Differentiable ℝ (Block.tube fun _ : ℝ => Block.rect 0 1 0 (1 / 2)) := htube
  set ν : ℝ → ℝ × ℝ × ℝ := fun s => G.movedFraming L p 1 (chordMidTime (k.1 : ℤ) + archTime s)
  obtain ⟨c, hc, hcd⟩ := hasDerivAt_depthPlace (1 / 2)
  have hmove : Differentiable ℝ fun s => G.movedLoop L p 1 (chordMidTime (k.1 : ℤ) + archTime s) :=
    ((ThickGraph.contDiff_movedLoop (G := G) (L := L) p (σ := fun _ => 1) contDiff_const
      fun _ => by simp).comp ((contDiff_const (c := (1 : ℝ))).prodMk
        (contDiff_const.add contDiff_archTime))).differentiable (by simp)
  rw [curveFigureOn_congr zero_lt_one
    (hBox.comp ((hsq false).comp ((hsq false).comp (htube.comp hA)))) hmove
    (ν' := fun s => c • ν s) ?_ ?_]
  · refine curveFigureOn_eq_of_change (h := fun s => chordMidTime (k.1 : ℤ) + archTime s) ?_ X
      fun s hs => ⟨rfl, ?_, c, hc, rfl⟩
    · have himg : archTime '' Icc 0 1 = Icc (-lowTime) lowTime := by
        rw [contDiff_archTime.continuous.continuousOn.image_Icc_of_monotoneOn zero_le_one
          (strictMono_archTime.monotone.monotoneOn _), archTime_values.1, archTime_values.2.1]
      rw [show (fun s => chordMidTime (k.1 : ℤ) + archTime s) =
          (fun w => chordMidTime (k.1 : ℤ) + w) ∘ archTime from rfl, image_comp, himg,
        image_const_add_Icc, ← sub_eq_add_neg]
    · obtain ⟨a, ha, hat⟩ := exists_hasDerivAt_archTime s
      refine ⟨a, by rcases dir <;> simp [archData, outward, ha], ?_⟩
      have hl : Differentiable ℝ (G.movedLoop L p 1) :=
        ((ThickGraph.contDiff_movedLoop (G := G) (L := L) p (σ := fun _ => 1) contDiff_const
          fun _ => by simp).comp ((contDiff_const (c := (1 : ℝ))).prodMk
            contDiff_id)).differentiable
            (by simp)
      exact ((hl _).hasDerivAt.scomp s (hat.const_add _)).deriv
  · intro s hs
    simp only [Function.comp_apply, (stackBox_archCurve hK _ hs).1, k.2]
    congr 1
    simp [squeeze, level, Block.tube, Block.app_rect, archCurve, x, Prod.ext_iff]
    ring
  · intro s hs
    have hv := (stackBox_archCurve (G := G) (L := L) (p := p) hK (k.1 : ℤ) hs).2
    simp only [ν, hv, k.2, Function.comp_apply]
    have hco : K.coords (squeeze false (squeeze false (Block.tube (fun _ => Block.rect 0 1 0 (1/2))
        (K.archCurve G L x s)))) = archPoint G L x s := by
      obtain ⟨h₁, h₂, -⟩ := archPoint_ranges (G := G) (x := x) hK s
      rw [archCurve_eq hK]
      simp only [squeeze, level, Bool.false_eq_true, if_false, Block.tube, Block.app_rect, coords]
      rw [show (0 + 1 / 2 * (2 * K.rowAt (archPoint G L x s).1) : ℝ) =
          K.rowAt (archPoint G L x s).1 by ring,
        show ((0 + (0 + 4 * K.heightAt (archPoint G L x s).2.1) / 2) / 2 : ℝ) =
          K.heightAt (archPoint G L x s).2.1 by ring, K.across_rowAt h₁, K.upright_heightAt h₂,
        show (0 + 1 * (1 / 2) : ℝ) = 1 / 2 by ring, depthPlace_half]
      rfl
    have hd : DifferentiableAt ℝ (G.vertexMap v) (K.coords (squeeze false (squeeze false
        (Block.tube (fun _ => Block.rect 0 1 0 (1/2)) (K.archCurve G L x s))))) :=
      ((G.vertexMap_positive v).contDiffOn.contDiffAt (isOpen_vertexDom.mem_nhds
        (vertexCoreDom_subset (K.coords_mem _)))).differentiableAt (by simp)
    rw [stackBox, fderiv_comp _ hd (K.contDiff_coords.differentiable (by simp) _)]
    simp only [ContinuousLinearMap.comp_apply, fderiv_coords_apply, hco, ← map_smul]
    congr 1
    simp only [squeeze, Block.tube, one_div, archCurve, Block.app_rect, one_mul, zero_add, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, inv_mul_cancel_left₀, level, Bool.false_eq_true,
      ↓reduceIte, mul_zero, zero_div, mul_one, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, true_and]
    rw [← one_div]
    exact hcd.deriv

end StackProfile

end LatticeConjectures.Skein
