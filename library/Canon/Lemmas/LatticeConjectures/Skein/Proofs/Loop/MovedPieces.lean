/-
The figure of a state and a moved loop cut into the pieces at the vertices and over the edges.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MovedBands
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.RingPieces

/-!
# The pieces of a state and a moved loop

The cuts of the loop and of the state are collected vertex by vertex into the layers of the
stacks: the low layer with the arches and the coupon, the crossing, and the layer above it with
the turns round the corners. Beyond the top of a stack only straight lanes over the edge remain.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.legArc`: a window of a leg in the chart of its vertex.
* `LatticeConjectures.Skein.ThickGraph.lowLayer`,
  `LatticeConjectures.Skein.ThickGraph.crossLayer`,
  `LatticeConjectures.Skein.ThickGraph.topLayer`: the pieces in the three layers at a vertex.
* `LatticeConjectures.Skein.ThickGraph.laneLayer`: the lanes over an edge.

## Main results

* `LatticeConjectures.Skein.ThickGraph.shapeFigure_stateShape_union_movedRing`: a state and a
  moved loop are the union of their pieces.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB Real
open scoped ContDiff Topology

noncomputable section

universe u v w

namespace LatticeConjectures.Skein.ThickGraph

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} (G : ThickGraph Γ) (L : PlaquetteCurves Γ P) {C : Type w} [Category.{v} C]

/-- The figure of a window of the leg of a dart in the chart of the vertex at which it starts. -/
abbrev legArc (up : E → Bool) (col : E → C) (v : V) (d : D) (J : Set ℝ) : Figure C :=
  curveFigureOn J (fun y => G.vertexMap v (legPosition Γ G.base d, y, 0))
    (fun y => fderiv ℝ (G.vertexMap v) (legPosition Γ G.base d, y, 0) (0, 0, 1))
    (outward (G.legEnd up col d).2) (G.legEnd up col d).1

/-- The loop and the legs in the crossing of a vertex. -/
def crossLayer (p : P) (X : C) (dir : Bool) (up : E → Bool) (col : E → C) (v : V) : Figure C :=
  (⨆ j : ChordAt L p v,
    G.loopArc L p X dir (Icc (chordMidTime (j.1 : ℤ) - crossTime (61 / 64))
        (chordMidTime (j.1 : ℤ) - crossTime (25 / 32))) ⊔
      G.loopArc L p X dir (Icc (chordMidTime (j.1 : ℤ) + crossTime (25 / 32))
        (chordMidTime (j.1 : ℤ) + crossTime (61 / 64)))) ⊔
    ⨆ d : {d : D // Γ.vert d = v}, G.legArc up col v d.1 (Icc (25 / 32) (61 / 64))

/-- The loop and the legs above the crossing of a vertex, up to the height `top`: the turns round
the corners and the parts on the legs. -/
def topLayer (top : ℝ) (p : P) (X : C) (dir : Bool) (up : E → Bool) (col : E → C) (v : V) :
    Figure C :=
  (⨆ j : ChordAt L p v,
    (if (L.chord (loopPoint L p (j.1 : ℤ))).2.1 then
        G.loopArc L p X dir (Icc (chordMidTime (j.1 : ℤ) + crossTime (61 / 64))
          (chordMidTime ((j.1 : ℤ) + 1) - crossTime (61 / 64)))
      else G.loopArc L p X dir (Icc (chordMidTime (j.1 : ℤ) + crossTime (61 / 64))
        (chordMidTime (j.1 : ℤ) + crossTime top))) ⊔
      (if (loopPoint L p (j.1 : ℤ)).2.1 then ⊥ else G.loopArc L p X dir
        (Icc (chordMidTime (j.1 : ℤ) - crossTime top)
          (chordMidTime (j.1 : ℤ) - crossTime (61 / 64))))) ⊔
    ⨆ d : {d : D // Γ.vert d = v}, G.legArc up col v d.1 (Icc (61 / 64) top)

/-- The middle line of an edge and the lanes of a loop over it, beyond the height `top` of both
vertices. -/
def laneLayer (top : ℝ) (p : P) (X : C) (dir : Bool) (up : E → Bool) (col : E → C) (e : E) :
    Figure C :=
  curveFigureOn (Icc ((top - 1) / 4) (1 - (top - 1) / 4)) (G.corePoint e) (G.coreFraming e)
      (outward (up e)) (col e) ⊔
    ⨆ k : {k : Fin (loopLength L p) // (L.chord (loopPoint L p (k : ℤ))).2.1 = false ∧
        Γ.edge (L.chord (loopPoint L p (k : ℤ))).1 = e},
      curveFigureOn (Icc ((top - 1) / 4) (1 - (top - 1) / 4))
        (G.lanePoint e (G.laneU L (L.chord (loopPoint L p (k.1 : ℤ)))))
        (G.laneFraming e (G.laneU L (L.chord (loopPoint L p (k.1 : ℤ)))))
        (outward (dir == decide (G.tail e = (L.chord (loopPoint L p (k.1 : ℤ))).1))) X

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The arches of the loop and the coupon of the state with its legs, in the low layer of a
vertex. -/
def lowLayer (p : P) (X : C) (dir : Bool) (up : E → Bool) (col : E → C)
    (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v) (v : V) : Figure C :=
  (⨆ j : ChordAt L p v, G.loopArc L p X dir (Icc (chordMidTime (j.1 : ℤ) - crossTime (25 / 32))
      (chordMidTime (j.1 : ℤ) + crossTime (25 / 32)))) ⊔
    ((⨆ d : {d : D // Γ.vert d = v}, G.legArc up col v d.1 (Icc (3 / 4) (25 / 32))) ⊔
      (∅, {(unitSquare.domRestrict fun q => G.vertexMap v (couponSquare q), Arrow.mk (φ v))}))

variable {G L}

omit [Fintype D] [DecidableEq D] [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] in
/-- Between the times at which a loop passes a height above `1` at the two ends of a lane the
time along the band runs through the band beyond that height. -/
theorem bandTime_image_lane {top : ℝ} (htop : top ∈ Ioc (1 : ℝ) (3 / 2)) :
    Icc (crossTime top) (41 / 10 - crossTime top) ⊆ laneWindow ∧
      bandTime '' Icc (crossTime top) (41 / 10 - crossTime top) =
        Icc ((top - 1) / 4) (1 - (top - 1) / 4) := by
  set a := crossTime top with ha
  obtain ⟨haY, ha1, ha2⟩ := crossTime_spec (Y := top) ⟨by linarith [htop.1], htop.2⟩
  rw [← ha] at haY ha1 ha2
  have hsq : squash (a ^ 2 - 2) = top - 1 := by simp only [legHeight] at haY; linarith
  have hlow : √2 < a := by
    refine (sqrt_lt zero_le_two (by linarith)).2 ?_
    have := strictMono_squash.lt_iff_lt.1 (show squash 0 < squash (a ^ 2 - 2) by
      rw [squash_zero, hsq]; linarith [htop.1])
    linarith
  have hwin : Icc a (41 / 10 - a) ⊆ laneWindow := fun w hw =>
    ⟨hlow.trans_le hw.1, by linarith [hw.2]⟩
  have hmono : StrictMonoOn bandTime (Icc a (41 / 10 - a)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_bandTime (n := 0)).continuous.continuousOn
      fun w hw => by
        obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_bandTime
          (laneWindow_subset (hwin (interior_subset hw)))
        rwa [hd.deriv]
  refine ⟨hwin, ?_⟩
  rw [(contDiff_bandTime (n := 0)).continuous.continuousOn.image_Icc_of_monotoneOn (by linarith)
    hmono.monotoneOn, bandTime_of_le (by linarith), bandTime_of_ge (by linarith), sub_sub_cancel,
    hsq]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Beyond the top of a stack the loop after a chord that leaves on a leg runs on its lane. -/
theorem loopArc_lane (p : P) (X : C) (dir : Bool) {k : ℤ}
    (hy : (L.chord (loopPoint L p k)).2.1 = false) {top : ℝ}
    (htop : top ∈ Ioc (1 : ℝ) (3 / 2)) :
    G.loopArc L p X dir
        (Icc (chordMidTime k + crossTime top) (chordMidTime (k + 1) - crossTime top)) =
      curveFigureOn (Icc ((top - 1) / 4) (1 - (top - 1) / 4))
        (G.lanePoint (Γ.edge (L.chord (loopPoint L p k)).1) (G.laneU L (L.chord (loopPoint L p k))))
        (G.laneFraming (Γ.edge (L.chord (loopPoint L p k)).1)
          (G.laneU L (L.chord (loopPoint L p k))))
        (outward (dir == decide (G.tail (Γ.edge (L.chord (loopPoint L p k)).1) =
          (L.chord (loopPoint L p k)).1))) X := by
  set y := L.chord (loopPoint L p k) with hyd
  set t := (top - 1) / 4 with ht
  set a := crossTime top with ha
  obtain ⟨hwin, himg⟩ := bandTime_image_lane htop
  rw [← ha, ← ht] at himg
  rw [← ha] at hwin
  have hst : ∀ T ∈ Icc t (1 - t), T ∈ Ioo (0 : ℝ) 1 := fun T hT => by
    have : 0 < t := by linarith [htop.1]
    exact ⟨this.trans_le hT.1, by linarith [hT.2]⟩
  have hu := laneU_mem_Ioo (G := G) hy
  refine curveFigureOn_eq_of_change
    (h := fun s => (G.edgeCoord L y (s - chordMidTime k, 1 / 2, 0)).1) ?_ X fun s hs => ?_
  · have hshift : (fun s => s - chordMidTime k) ''
        Icc (chordMidTime k + a) (chordMidTime (k + 1) - a) = Icc a (41 / 10 - a) := by
      rw [image_sub_const_Icc]
      simp only [chordMidTime]
      push_cast
      congr 1 <;> ring
    simp only [edgeCoord]
    split_ifs
    · rw [show (fun s => bandTime (s - chordMidTime k)) = bandTime ∘ fun s => s - chordMidTime k
        from rfl, image_comp, hshift, himg]
    · rw [show (fun s => 1 - bandTime (s - chordMidTime k)) =
        (fun T => 1 - T) ∘ bandTime ∘ fun s => s - chordMidTime k from rfl, image_comp, image_comp,
        hshift, himg, image_const_sub_Icc, sub_sub_cancel]
  have hw : s - chordMidTime k ∈ Icc a (41 / 10 - a) := by
    obtain ⟨h, h'⟩ := hs
    simp only [chordMidTime] at h h' ⊢
    push_cast at h'
    constructor <;> linarith
  obtain ⟨w, rfl⟩ : ∃ w, s = chordMidTime k + w := ⟨_, (add_sub_cancel _ s).symm⟩
  rw [add_sub_cancel_left] at hw ⊢
  have hTm : (G.edgeCoord L y (w, 1 / 2, 0)).1 ∈ Icc t (1 - t) := by
    have : bandTime w ∈ Icc t (1 - t) := himg ▸ mem_image_of_mem _ hw
    simp only [edgeCoord]
    split_ifs
    exacts [this, ⟨by linarith [this.2], by linarith [this.1]⟩]
  obtain ⟨hT0, hT1⟩ := hst _ hTm
  have hlane : ∀ w' ∈ laneWindow, G.movedLoop L p 1 (chordMidTime k + w') =
      G.bandMap (Γ.edge y.1) ((G.edgeCoord L y (w', 1 / 2, 0)).1, G.laneU L y, 0) ∧
      G.movedFraming L p 1 (chordMidTime k + w') = fderiv ℝ (G.bandMap (Γ.edge y.1))
        ((G.edgeCoord L y (w', 1 / 2, 0)).1, G.laneU L y, 0) (0, 0, 1) := fun w' hw' =>
    (movedLoop_one_lane (G := G) p hy hw').2
  have hpt : G.lanePoint (Γ.edge y.1) (G.laneU L y) =ᶠ[𝓝 (G.edgeCoord L y (w, 1 / 2, 0)).1]
      fun T => G.bandMap (Γ.edge y.1) (T, G.laneU L y, 0) := by
    filter_upwards [Ioo_mem_nhds hT0 hT1] with T hT
    simp [lanePoint, not_le.2 hT.1, hT.2]
  obtain ⟨hm, hf⟩ := hlane w (hwin hw)
  refine ⟨hm.trans hpt.self_of_nhds.symm, ?_, 1, one_pos, ?_⟩
  · obtain ⟨c, hc, hb⟩ := exists_hasDerivAt_bandTime (laneWindow_subset (hwin hw))
    obtain ⟨δ, hsgn, hτ⟩ : ∃ δ, (0 < outward dir * δ *
        outward (dir == decide (G.tail (Γ.edge y.1) = y.1))) ∧
        HasDerivAt (fun w => (G.edgeCoord L y (w, 1 / 2, 0)).1) δ w := by
      simp only [edgeCoord]
      split_ifs with htl
      · refine ⟨c, ?_, hb⟩
        cases dir <;> simp [outward, htl, hc]
      · refine ⟨-c, ?_, hb.const_sub 1⟩
        cases dir <;> simp [outward, htl, hc]
    refine ⟨δ, hsgn, ?_⟩
    have hs' : HasDerivAt (fun s => (G.edgeCoord L y (s - chordMidTime k, 1 / 2, 0)).1) δ
        (chordMidTime k + w) := by
      exact (hτ.comp_of_eq (chordMidTime k + w)
        ((hasDerivAt_id' _).sub_const (chordMidTime k)) (by simp)).congr_deriv (mul_one δ)
    have hd : HasDerivAt (G.lanePoint (Γ.edge y.1) (G.laneU L y))
        (deriv (G.lanePoint (Γ.edge y.1) (G.laneU L y)) (G.edgeCoord L y (w, 1 / 2, 0)).1)
        (G.edgeCoord L y (w, 1 / 2, 0)).1 :=
      ((G.contDiffAt_lane _ (u := G.laneU L y) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        ⟨by linarith, by linarith⟩).1.differentiableAt (by simp)).hasDerivAt
    refine ((hd.scomp_of_eq _ hs' (by simp)).congr_of_eventuallyEq ?_).deriv
    have hcont : Continuous fun s : ℝ => s - chordMidTime k := by fun_prop
    filter_upwards [(hcont.tendsto' (chordMidTime k + w) w
      (add_sub_cancel_left _ _)).eventually (isOpen_Ioo.mem_nhds (hwin hw)),
      hs'.continuousAt.eventually_mem (Ioo_mem_nhds (a := (0 : ℝ)) (b := 1)
        (by simpa using hT0) (by simpa using hT1))] with s hs1 hs2
    obtain ⟨h, -⟩ := hlane _ hs1
    rw [add_sub_cancel] at h
    simp only [Function.comp_apply] at hs2 ⊢
    rw [h, lanePoint, if_neg (not_le.2 hs2.1), if_pos hs2.2]
  · rw [one_smul, hf, laneFraming, if_neg (not_le.2 hT0), if_pos hT1]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The loop round a middle of a chord up to the top of its crossing: the arch below and the two
lanes of the crossing. -/
theorem loopArc_chord (p : P) (X : C) (dir : Bool) (c : ℝ) :
    G.loopArc L p X dir (Icc (c - crossTime (61 / 64)) (c + crossTime (61 / 64))) =
      G.loopArc L p X dir (Icc (c - crossTime (25 / 32)) (c + crossTime (25 / 32))) ⊔
        (G.loopArc L p X dir (Icc (c - crossTime (61 / 64)) (c - crossTime (25 / 32))) ⊔
          G.loopArc L p X dir (Icc (c + crossTime (25 / 32)) (c + crossTime (61 / 64)))) := by
  have hA := crossTime_le_crossTime (Y := 25 / 32) (Y' := 61 / 64) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num)
  obtain ⟨-, hA1, -⟩ := crossTime_spec (Y := 25 / 32) ⟨by norm_num, by norm_num⟩
  simp only [loopArc, ← curveFigureOn_union]
  rw [← union_assoc, union_comm (Icc (c - crossTime (25 / 32)) _),
    Icc_union_Icc_eq_Icc (by linarith) (by linarith),
    Icc_union_Icc_eq_Icc (by linarith) (by linarith)]

variable [Fintype V] [Fintype E] (hΓ : Γ.IsTrivalent) (up : E → Bool) (col : E → C)
  (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v)

/-- **A state and a moved loop are the union of their pieces** in the layers of the vertices and
of their lanes over the edges. -/
theorem shapeFigure_stateShape_union_movedRing (X : C) (dir : Bool) (p : P) {top : ℝ}
    (htop : top ∈ Ioc (1 : ℝ) (3 / 2)) :
    shapeFigure (unionShape (G.stateShape hΓ up col φ) (G.movedRing L X dir p 1)) =
      (⨆ v, G.lowLayer L p X dir up col φ v ⊔ G.crossLayer L p X dir up col v ⊔
        G.topLayer L top p X dir up col v) ⊔ ⨆ e, G.laneLayer L top p X dir up col e := by
  have hlo : (61 / 64 : ℝ) ≤ top := by linarith [htop.1]
  have hV : ∀ g : Fin (loopLength L p) → Figure C, (⨆ k, g k) =
      ⨆ v, ⨆ j : ChordAt L p v, g j.1 := fun g =>
    le_antisymm
      (iSup_le fun k => le_iSup_of_le _ (le_iSup_of_le (ι := ChordAt L p _) ⟨k, rfl⟩ le_rfl))
      (iSup_le fun _ => iSup_le fun j => le_iSup g j.1)
  have hD : ∀ g : V → D → Figure C, (⨆ d, g (Γ.vert d) d) =
      ⨆ v, ⨆ d : {d : D // Γ.vert d = v}, g v d.1 := fun g =>
    le_antisymm (iSup_le fun d => le_iSup_of_le _ (le_iSup_of_le ⟨d, rfl⟩ le_rfl))
      (iSup_le fun v => iSup_le fun ⟨d, hd⟩ => hd ▸ le_iSup (fun d => g (Γ.vert d) d) d)
  have hexit : ∀ k : ℤ, ∀ A B Ln : Figure C,
      (if (L.chord (loopPoint L p k)).2.1 then A else B ⊔ Ln) =
        (if (L.chord (loopPoint L p k)).2.1 then A else B) ⊔
          (if (L.chord (loopPoint L p k)).2.1 then ⊥ else Ln) := fun k A B Ln => by
    split_ifs <;> simp
  have hE : (⨆ k : Fin (loopLength L p), if (L.chord (loopPoint L p (k : ℤ))).2.1 then ⊥ else
      G.loopArc L p X dir (Icc (chordMidTime (k : ℤ) + crossTime top)
        (chordMidTime ((k : ℤ) + 1) - crossTime top))) =
      ⨆ e, ⨆ k : {k : Fin (loopLength L p) // (L.chord (loopPoint L p (k : ℤ))).2.1 = false ∧
          Γ.edge (L.chord (loopPoint L p (k : ℤ))).1 = e},
        curveFigureOn (Icc ((top - 1) / 4) (1 - (top - 1) / 4))
          (G.lanePoint e (G.laneU L (L.chord (loopPoint L p (k.1 : ℤ)))))
          (G.laneFraming e (G.laneU L (L.chord (loopPoint L p (k.1 : ℤ)))))
          (outward (dir == decide (G.tail e = (L.chord (loopPoint L p (k.1 : ℤ))).1))) X := by
    refine le_antisymm (iSup_le fun k => ?_) (iSup_le fun e => iSup_le ?_)
    · split_ifs with h
      · exact bot_le
      · have h' := Bool.eq_false_of_not_eq_true h
        exact le_iSup_of_le _ (le_iSup_of_le ⟨k, h', rfl⟩ (loopArc_lane p X dir h' htop).le)
    · rintro ⟨k, h, rfl⟩
      refine le_iSup_of_le k ?_
      rw [if_neg (by simp [h]), loopArc_lane p X dir h htop]
  have hleg : ∀ d, curveFigureOn (Icc (3 / 4) top)
      (fun y => G.vertexMap (Γ.vert d) (legPosition Γ G.base d, y, 0))
      (fun y => fderiv ℝ (G.vertexMap (Γ.vert d)) (legPosition Γ G.base d, y, 0) (0, 0, 1))
      (outward (G.legEnd up col d).2) (col (Γ.edge d)) =
        G.legArc up col (Γ.vert d) d (Icc (3 / 4) (25 / 32)) ⊔
          G.legArc up col (Γ.vert d) d (Icc (25 / 32) (61 / 64)) ⊔
          G.legArc up col (Γ.vert d) d (Icc (61 / 64) top) := fun d => by
    simp only [legArc, ← curveFigureOn_union]
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) hlo]
    rfl
  have hsquares : ((∅, range fun v => (unitSquare.domRestrict fun q =>
      G.vertexMap v (couponSquare q), Arrow.mk (φ v))) : Figure C) = ⨆ v, (∅,
        {(unitSquare.domRestrict fun q => G.vertexMap v (couponSquare q), Arrow.mk (φ v))}) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_iSup]
    · rw [Prod.snd_iSup]
      exact (iUnion_singleton_eq_range _).symm
  rw [shapeFigure_unionShape, shapeFigure_movedRing, G.loopArc_univ_eq L p X dir ⟨hlo, htop.2⟩,
    shapeFigure_stateShape_cut hΓ up col φ ⟨by linarith, htop.2⟩]
  simp only [loopArc_chord, hexit, hleg, hsquares, iSup_sup_eq]
  rw [hE, hD fun v d => G.legArc up col v d (Icc (3 / 4) (25 / 32)),
    hD fun v d => G.legArc up col v d (Icc (25 / 32) (61 / 64)),
    hD fun v d => G.legArc up col v d (Icc (61 / 64) top),
    hV fun k => G.loopArc L p X dir
      (Icc (chordMidTime k - crossTime (25 / 32)) (chordMidTime k + crossTime (25 / 32))),
    hV fun k => G.loopArc L p X dir
      (Icc (chordMidTime k - crossTime (61 / 64)) (chordMidTime k - crossTime (25 / 32))),
    hV fun k => G.loopArc L p X dir
      (Icc (chordMidTime k + crossTime (25 / 32)) (chordMidTime k + crossTime (61 / 64))),
    hV fun k => if (L.chord (loopPoint L p k)).2.1 then
        G.loopArc L p X dir (Icc (chordMidTime k + crossTime (61 / 64))
          (chordMidTime ((k : ℤ) + 1) - crossTime (61 / 64)))
      else G.loopArc L p X dir
        (Icc (chordMidTime k + crossTime (61 / 64)) (chordMidTime k + crossTime top)),
    hV fun k => if (loopPoint L p k).2.1 then ⊥ else G.loopArc L p X dir
      (Icc (chordMidTime k - crossTime top) (chordMidTime k - crossTime (61 / 64)))]
  simp only [lowLayer, crossLayer, topLayer, laneLayer, iSup_sup_eq]
  have key : ∀ a b c m q A B B' T T' N : Figure C,
      a ⊔ b ⊔ c ⊔ m ⊔ q ⊔ (A ⊔ (B ⊔ B') ⊔ (T ⊔ N) ⊔ T') =
        A ⊔ (a ⊔ q) ⊔ (B ⊔ B' ⊔ b) ⊔ (T ⊔ T' ⊔ c) ⊔ (m ⊔ N) :=
    fun a b c m q A B B' T T' N => by ac_rfl
  exact key ..

end LatticeConjectures.Skein.ThickGraph
