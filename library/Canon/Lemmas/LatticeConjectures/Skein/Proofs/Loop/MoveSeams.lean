/-
The pieces of a moved loop put together.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MoveCoords

/-!
# The pieces of a moved loop put together

At every stage the piece of a chord fits the piece of the gap before and after it, with its
framing, so the moved loop and its framing are smooth in the stage and the time and come back
after a period.

## Main results

* `LatticeConjectures.Skein.ThickGraph.gapMove_before`,
  `LatticeConjectures.Skein.ThickGraph.gapMove_after`: the pieces fit with their framings.
* `LatticeConjectures.Skein.ThickGraph.loopGlue_eventually`: near a time a map given by pieces
  that fit is one piece, at all stages.
* `LatticeConjectures.Skein.ThickGraph.contDiff_movedLoop`,
  `LatticeConjectures.Skein.ThickGraph.periodic_movedLoop`: it is smooth and periodic.
-/

open CombinatorialMapB Set Function RibbonGraphB Real Filter
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u

namespace ThickGraph

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {G : ThickGraph Γ} {L : PlaquetteCurves Γ P}

/-- Near its start an edge chart is the affinely moved chart of the vertex, with differentials. -/
theorem bandMap_near_start (e : E) {q : ℝ × ℝ × ℝ} (hq : q ∈ bandDom) (h : q.1 < 1 / 4)
    (v : ℝ × ℝ × ℝ) :
    ((legPosition Γ G.base (G.tail e) - q.2.1 / 4, 1 + 4 * q.1, q.2.2) : ℝ × ℝ × ℝ) ∈ vertexDom ∧
      G.bandMap e q = G.vertexMap (Γ.vert (G.tail e))
        (legPosition Γ G.base (G.tail e) - q.2.1 / 4, 1 + 4 * q.1, q.2.2) ∧
      fderiv ℝ (G.bandMap e) q v = fderiv ℝ (G.vertexMap (Γ.vert (G.tail e)))
        (legPosition Γ G.base (G.tail e) - q.2.1 / 4, 1 + 4 * q.1, q.2.2)
        (-(v.2.1 / 4), 4 * v.1, v.2.2) := by
  obtain ⟨hl₁, hl₂⟩ := legPosition_mem (Γ := Γ) G.base (G.tail e)
  obtain ⟨⟨h₁, -⟩, ⟨h₂, h₃⟩, hz⟩ := hq
  have hv : ((legPosition Γ G.base (G.tail e) - q.2.1 / 4, 1 + 4 * q.1, q.2.2) : ℝ × ℝ × ℝ) ∈
      vertexDom := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hz⟩ <;> dsimp only <;> linarith
  have hq' : q ∈ bandDom := ⟨⟨h₁, by linarith⟩, ⟨h₂, h₃⟩, hz⟩
  refine ⟨hv, G.bandMap_start e q hq' h, ?_⟩
  have hb := (((G.bandMap_positive e).contDiffOn.contDiffAt
    (isOpen_bandDom.mem_nhds hq')).differentiableAt (by simp)).hasFDerivAt
  have hw := (((G.vertexMap_positive (Γ.vert (G.tail e))).contDiffOn.contDiffAt
    (isOpen_vertexDom.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun τ : ℝ => q + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have hcomp : ∀ a b : ℝ, HasDerivAt (fun τ : ℝ => a + τ * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have himage : HasDerivAt (fun τ : ℝ => ((legPosition Γ G.base (G.tail e) -
      (q.2.1 + τ * v.2.1) / 4, 1 + 4 * (q.1 + τ * v.1), q.2.2 + τ * v.2.2) : ℝ × ℝ × ℝ))
      (-(v.2.1 / 4), 4 * v.1, v.2.2) 0 :=
    (((hcomp _ _).div_const 4).const_sub _).prodMk
      ((((hcomp _ _).const_mul 4).const_add 1).prodMk (hcomp _ _))
  have d₁ := hb.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hline (by simp)
  have d₂ := hw.comp_hasDerivAt_of_eq (x := (0 : ℝ)) himage (by simp)
  refine d₁.unique (d₂.congr_of_eventuallyEq ?_)
  have hev := hline.continuousAt.eventually_mem ((isOpen_bandDom.inter
    (isOpen_Iio.preimage continuous_fst)).mem_nhds (x := q + (0 : ℝ) • v)
      (show q + (0 : ℝ) • v ∈ bandDom ∩ Prod.fst ⁻¹' Iio (1 / 4) by
        rw [zero_smul, add_zero]; exact ⟨hq', h⟩))
  filter_upwards [hev] with τ hτ
  exact G.bandMap_start e _ hτ.1 hτ.2

/-- Near its end an edge chart is the affinely moved chart of the vertex, with differentials. -/
theorem bandMap_near_end (e : E) {q : ℝ × ℝ × ℝ} (hq : q ∈ bandDom) (h : 3 / 4 < q.1)
    (v : ℝ × ℝ × ℝ) :
    ((legPosition Γ G.base (Γ.flip (G.tail e)) + q.2.1 / 4, 1 + 4 * (1 - q.1), q.2.2) :
        ℝ × ℝ × ℝ) ∈ vertexDom ∧
      G.bandMap e q = G.vertexMap (Γ.vert (Γ.flip (G.tail e)))
        (legPosition Γ G.base (Γ.flip (G.tail e)) + q.2.1 / 4, 1 + 4 * (1 - q.1), q.2.2) ∧
      fderiv ℝ (G.bandMap e) q v = fderiv ℝ (G.vertexMap (Γ.vert (Γ.flip (G.tail e))))
        (legPosition Γ G.base (Γ.flip (G.tail e)) + q.2.1 / 4, 1 + 4 * (1 - q.1), q.2.2)
        (v.2.1 / 4, -(4 * v.1), v.2.2) := by
  obtain ⟨hl₁, hl₂⟩ := legPosition_mem (Γ := Γ) G.base (Γ.flip (G.tail e))
  obtain ⟨⟨-, h₁⟩, ⟨h₂, h₃⟩, hz⟩ := hq
  have hv : ((legPosition Γ G.base (Γ.flip (G.tail e)) + q.2.1 / 4, 1 + 4 * (1 - q.1), q.2.2) :
      ℝ × ℝ × ℝ) ∈ vertexDom := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hz⟩ <;> dsimp only <;> linarith
  have hq' : q ∈ bandDom := ⟨⟨by linarith, h₁⟩, ⟨h₂, h₃⟩, hz⟩
  refine ⟨hv, G.bandMap_end e q hq' h, ?_⟩
  have hb := (((G.bandMap_positive e).contDiffOn.contDiffAt
    (isOpen_bandDom.mem_nhds hq')).differentiableAt (by simp)).hasFDerivAt
  have hw := (((G.vertexMap_positive (Γ.vert (Γ.flip (G.tail e)))).contDiffOn.contDiffAt
    (isOpen_vertexDom.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun τ : ℝ => q + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have hcomp : ∀ a b : ℝ, HasDerivAt (fun τ : ℝ => a + τ * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have himage : HasDerivAt (fun τ : ℝ => ((legPosition Γ G.base (Γ.flip (G.tail e)) +
      (q.2.1 + τ * v.2.1) / 4, 1 + 4 * (1 - (q.1 + τ * v.1)), q.2.2 + τ * v.2.2) : ℝ × ℝ × ℝ))
      (v.2.1 / 4, -(4 * v.1), v.2.2) 0 :=
    (((hcomp _ _).div_const 4).const_add _).prodMk (HasDerivAt.prodMk
      (((((hcomp _ _).const_sub 1).const_mul 4).const_add 1).congr_deriv (by ring)) (hcomp _ _))
  have d₁ := hb.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hline (by simp)
  have d₂ := hw.comp_hasDerivAt_of_eq (x := (0 : ℝ)) himage (by simp)
  refine d₁.unique (d₂.congr_of_eventuallyEq ?_)
  have hev := hline.continuousAt.eventually_mem ((isOpen_bandDom.inter
    (isOpen_Ioi.preimage continuous_fst)).mem_nhds (x := q + (0 : ℝ) • v)
      (show q + (0 : ℝ) • v ∈ bandDom ∩ Prod.fst ⁻¹' Ioi (3 / 4) by
        rw [zero_smul, add_zero]; exact ⟨hq', h⟩))
  filter_upwards [hev] with τ hτ
  exact G.bandMap_end e _ hτ.1 hτ.2

variable (G L)

/-- The piece after the exit `y` at a stage. -/
def gapMove (y : Γ.SidePoint L.mid L.corner) (s w : ℝ) : ℝ × ℝ × ℝ :=
  if y.2.1 then G.vertexMap (Γ.vert y.1) (G.rollMove L s y w)
  else G.bandMap (Γ.edge y.1) (G.bandMove L s y w)

/-- The framing of the piece after the exit `y` at a stage. -/
def gapTurn (y : Γ.SidePoint L.mid L.corner) (s w : ℝ) : ℝ × ℝ × ℝ :=
  if y.2.1 then fderiv ℝ (G.vertexMap (Γ.vert y.1)) (G.rollMove L s y w) (G.rollTurn L s y)
  else fderiv ℝ (G.bandMap (Γ.edge y.1)) (G.bandMove L s y w) (G.bandTurn L s y)

variable {G L}

/-- The moved loop by pieces. -/
theorem movedLoop_eq (p : P) (s θ : ℝ) :
    G.movedLoop L p s θ = if loopOffset θ < 2 then
        G.vertexMap (Γ.vert (loopPoint L p (loopIndex θ)).1)
          (G.chordMove L s (loopPoint L p (loopIndex θ)) (loopOffset θ))
      else G.gapMove L (L.chord (loopPoint L p (loopIndex θ))) s (loopOffset θ) :=
  rfl

/-- The framing of the moved loop by pieces. -/
theorem movedFraming_eq (p : P) (s θ : ℝ) :
    G.movedFraming L p s θ = if loopOffset θ < 2 then
        fderiv ℝ (G.vertexMap (Γ.vert (loopPoint L p (loopIndex θ)).1))
          (G.chordMove L s (loopPoint L p (loopIndex θ)) (loopOffset θ))
          (G.chordTurn L s (loopPoint L p (loopIndex θ)) (loopOffset θ))
      else G.gapTurn L (L.chord (loopPoint L p (loopIndex θ))) s (loopOffset θ) :=
  rfl

/-- Late in its time a moved chord runs straight across the top of its vertex. -/
theorem chordMove_of_late (x : Γ.SidePoint L.mid L.corner) {s w : ℝ}
    (hw : w ∈ Ioc (19 / 10 : ℝ) (81 / 40)) :
    (G.chordCoord L x (w, 1 / 2, 0)).1 = G.pointAcross (L.chord x) ∧
      G.chordTurn L s x w =
        (-((1 - s) * bodyFactor s * (sheetSign x * G.collarWidth L)), 0, s) ∧
      G.chordMove L s x w =
        (G.pointAcross (L.chord x) + s * (G.slotEnd L (L.chord x) - G.pointAcross (L.chord x)),
          (G.chordCoord L x (w, 1 / 2, 0)).2.1 + s * (liftEnd L (L.chord x)
            (G.chordCoord L x (w, 1 / 2, 0)).2.1 - (G.chordCoord L x (w, 1 / 2, 0)).2.1),
          sheetSign x * (1 / 2) * (1 - s)) := by
  have hw1 : (1 : ℝ) ≤ w := by linarith [hw.1]
  have hX : (G.chordCoord L x (w, 1 / 2, 0)).1 = G.pointAcross (L.chord x) := by
    simp only [chordCoord, arch_of_ge hw1, chordMiddle, chordRadius]
    ring
  have hY : 1 ≤ (G.chordCoord L x (w, 1 / 2, 0)).2.1 := by
    have h₁ := strictMono_squash.monotone (show (0 : ℝ) ≤ w ^ 2 - 2 by nlinarith [hw.1])
    rw [squash_zero] at h₁
    simp only [chordCoord, arch_of_ge hw1]
    linarith
  have hZ : (G.chordCoord L x (w, 1 / 2, 0)).2.2 = sheetSign x * (1 / 2) := rfl
  refine ⟨hX, by simp [chordTurn, turning_of_ge hw1], ?_⟩
  simp only [chordMove, chordSlot, chordLift, endShare_eq.2 hw1, hX, hZ,
    crossShare_of_ge (show 29 / 32 ≤ (G.chordCoord L x (w, 1 / 2, 0)).2.1 by linarith),
    flattening_eq_one (Or.inr (show 15 / 16 ≤ (G.chordCoord L x (w, 1 / 2, 0)).2.1 by linarith))]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

/-- Early in its time a moved chord runs straight across the top of its vertex. -/
theorem chordMove_of_early (x : Γ.SidePoint L.mid L.corner) {s w : ℝ} (hw : w ≤ -1)
    (hw2 : 2 ≤ w ^ 2) :
    (G.chordCoord L x (w, 1 / 2, 0)).1 = G.pointAcross x ∧
      G.chordTurn L s x w =
        ((1 - s) * bodyFactor s * (sheetSign x * G.collarWidth L), 0, s) ∧
      G.chordMove L s x w =
        (G.pointAcross x + s * (G.slotEnd L x - G.pointAcross x),
          (G.chordCoord L x (w, 1 / 2, 0)).2.1 + s * (liftEnd L x
            (G.chordCoord L x (w, 1 / 2, 0)).2.1 - (G.chordCoord L x (w, 1 / 2, 0)).2.1),
          sheetSign x * (1 / 2) * (1 - s)) := by
  have hX : (G.chordCoord L x (w, 1 / 2, 0)).1 = G.pointAcross x := by
    simp only [chordCoord, arch_of_le hw, chordMiddle, chordRadius]
    ring
  have hY : 1 ≤ (G.chordCoord L x (w, 1 / 2, 0)).2.1 := by
    have h₁ := strictMono_squash.monotone (show (0 : ℝ) ≤ w ^ 2 - 2 by linarith)
    rw [squash_zero] at h₁
    simp only [chordCoord, arch_of_le hw]
    linarith
  have hZ : (G.chordCoord L x (w, 1 / 2, 0)).2.2 = sheetSign x * (1 / 2) := rfl
  refine ⟨hX, by simp [chordTurn, turning_of_le hw], ?_⟩
  simp only [chordMove, chordSlot, chordLift, endShare_eq.1 hw, hX, hZ,
    crossShare_of_ge (show 29 / 32 ≤ (G.chordCoord L x (w, 1 / 2, 0)).2.1 by linarith),
    flattening_eq_one (Or.inr (show 15 / 16 ≤ (G.chordCoord L x (w, 1 / 2, 0)).2.1 by linarith))]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

/-- **Before a gap the pieces fit**, with their framings. -/
theorem gapMove_before (x : Γ.SidePoint L.mid L.corner) {s w : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hw : w ∈ Ioc (19 / 10 : ℝ) (81 / 40)) :
    G.gapMove L (L.chord x) s w = G.vertexMap (Γ.vert x.1) (G.chordMove L s x w) ∧
      G.gapTurn L (L.chord x) s w =
        fderiv ℝ (G.vertexMap (Γ.vert x.1)) (G.chordMove L s x w) (G.chordTurn L s x w) := by
  have hwin : w ∈ window := ⟨hw.1, by linarith [hw.2]⟩
  have hr : ((1 / 2 : ℝ)) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have ht : ((0 : ℝ)) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hσ : sheetSign (L.chord x) = sheetSign x := by simp only [sheetSign, L.chord_sheet]
  have hv := L.chord_vert x
  have hp := chordCoord_mem (G := G) x (q := (w, 1 / 2, 0)) hr ht
  obtain ⟨hX, hturn, hmove⟩ := chordMove_of_late (G := G) (s := s) x hw
  have hZ : (G.chordCoord L x (w, 1 / 2, 0)).2.2 = sheetSign x * (1 / 2) := rfl
  have he := gapPiece_eq_chordPiece_before (G := G) x hw hr ht
  rcases Bool.eq_false_or_eq_true (L.chord x).2.1 with hc | hc
  · rw [gapPiece, if_pos hc, chordPiece, hv] at he
    have hcc : G.cornerCoord L (L.chord x) (w, 1 / 2, 0) = G.chordCoord L x (w, 1 / 2, 0) :=
      (G.vertexMap_positive _).injOn (cornerCoord_mem _ ht) hp he
    have h₁ : G.rollMove L s (L.chord x) w = G.chordMove L s x w := by
      rw [hmove]
      simp only [rollMove, hcc, hX, hZ, slotEnd, liftEnd, hc, if_true, hσ]
      ring_nf
    have h₂ : G.rollTurn L s (L.chord x) = G.chordTurn L s x w := by
      rw [hturn]
      simp [rollTurn, hσ]
    simp only [gapMove, gapTurn, if_pos hc, h₁, h₂, hv, and_self]
  · have hqd := edgeCoord_mem (G := G) hc (q := (w, 1 / 2, 0)) hwin hr ht
    have hbd := bandMove_mem (G := G) hs hc hwin
    have hsq := squash_mem_Ioo (w ^ 2 - 2)
    have hb := bandTime_of_le hw.2
    rw [gapPiece, if_neg (by simp [hc]), chordPiece] at he
    simp only [gapMove, gapTurn, hc, Bool.false_eq_true, if_false]
    by_cases hd : G.tail (Γ.edge (L.chord x).1) = (L.chord x).1
    · have hq1 : (G.edgeCoord L (L.chord x) (w, 1 / 2, 0)).1 < 1 / 4 := by
        simp only [edgeCoord, if_pos hd, hb]; linarith [hsq.2]
      obtain ⟨hm, e₁, -⟩ := bandMap_near_start (G := G) _ hqd hq1 0
      rw [hd, hv] at e₁
      rw [hd] at hm
      rw [e₁] at he
      have hcc := (G.vertexMap_positive _).injOn hm hp he
      obtain ⟨-, e₂, e₃⟩ := bandMap_near_start (G := G) _ hbd
        (show (G.bandMove L s (L.chord x) w).1 < 1 / 4 from hq1) (G.bandTurn L s (L.chord x))
      rw [hd, hv] at e₂ e₃
      have h₁ : ((legPosition Γ G.base (L.chord x).1 - (G.bandMove L s (L.chord x) w).2.1 / 4,
          1 + 4 * (G.bandMove L s (L.chord x) w).1, (G.bandMove L s (L.chord x) w).2.2) :
            ℝ × ℝ × ℝ) = G.chordMove L s x w := by
        rw [hmove]
        simp only [← hcc, bandMove, bandFactor, if_pos hd, slotEnd, liftEnd, hc,
          Bool.false_eq_true, if_false]
        have hX' := hX
        rw [← hcc] at hX'
        simp only at hX'
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp only; linear_combination (1 - s) * hX'
        · simp only; ring
        · simp only [edgeCoord, hσ]
      have h₂ : ((-((G.bandTurn L s (L.chord x)).2.1 / 4), 4 * (G.bandTurn L s (L.chord x)).1,
          (G.bandTurn L s (L.chord x)).2.2) : ℝ × ℝ × ℝ) = G.chordTurn L s x w := by
        rw [hturn]
        simp only [bandTurn, bandFactor, if_pos hd, hσ]
        refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> ring
      rw [h₁] at e₂ e₃
      rw [h₂] at e₃
      exact ⟨e₂, e₃⟩
    · have hq1 : 3 / 4 < (G.edgeCoord L (L.chord x) (w, 1 / 2, 0)).1 := by
        simp only [edgeCoord, if_neg hd, hb]; linarith [hsq.2]
      obtain ⟨hm, e₁, -⟩ := bandMap_near_end (G := G) _ hqd hq1 0
      rw [flip_tail_of_ne G hd, hv] at e₁
      rw [flip_tail_of_ne G hd] at hm
      rw [e₁] at he
      have hcc := (G.vertexMap_positive _).injOn hm hp he
      obtain ⟨-, e₂, e₃⟩ := bandMap_near_end (G := G) _ hbd
        (show 3 / 4 < (G.bandMove L s (L.chord x) w).1 from hq1) (G.bandTurn L s (L.chord x))
      rw [flip_tail_of_ne G hd, hv] at e₂ e₃
      have h₁ : ((legPosition Γ G.base (L.chord x).1 + (G.bandMove L s (L.chord x) w).2.1 / 4,
          1 + 4 * (1 - (G.bandMove L s (L.chord x) w).1), (G.bandMove L s (L.chord x) w).2.2) :
            ℝ × ℝ × ℝ) = G.chordMove L s x w := by
        rw [hmove]
        simp only [← hcc, bandMove, bandFactor, if_neg hd, slotEnd, liftEnd, hc,
          Bool.false_eq_true, if_false]
        have hX' := hX
        rw [← hcc] at hX'
        simp only at hX'
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp only; linear_combination (1 - s) * hX'
        · simp only; ring
        · simp only [edgeCoord, hσ]
      have h₂ : (((G.bandTurn L s (L.chord x)).2.1 / 4, -(4 * (G.bandTurn L s (L.chord x)).1),
          (G.bandTurn L s (L.chord x)).2.2) : ℝ × ℝ × ℝ) = G.chordTurn L s x w := by
        rw [hturn]
        simp only [bandTurn, bandFactor, if_neg hd, hσ]
        refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> ring
      rw [h₁] at e₂ e₃
      rw [h₂] at e₃
      exact ⟨e₂, e₃⟩

/-- After a gap round a corner the pieces fit, with their framings. -/
theorem gapMove_after_corner (y : Γ.SidePoint L.mid L.corner) (hc : y.2.1 = true) {s w : ℝ}
    (hw : w ∈ Ico (83 / 40 : ℝ) (11 / 5)) :
    G.gapMove L y s w =
        G.vertexMap (Γ.vert (joinPoint y).1) (G.chordMove L s (joinPoint y) (w - 41 / 10)) ∧
      G.gapTurn L y s w = fderiv ℝ (G.vertexMap (Γ.vert (joinPoint y).1))
        (G.chordMove L s (joinPoint y) (w - 41 / 10))
        (G.chordTurn L s (joinPoint y) (w - 41 / 10)) := by
  have hw1 : w - 41 / 10 ≤ -1 := by linarith [hw.2]
  have hr : ((1 / 2 : ℝ)) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have ht : ((0 : ℝ)) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  obtain ⟨x, hxdef⟩ : ∃ x, x = joinPoint y := ⟨_, rfl⟩
  rw [← hxdef]
  have hp := chordCoord_mem (G := G) x (q := (w - 41 / 10, 1 / 2, 0)) hr ht
  obtain ⟨hX, hturn, hmove⟩ :=
    chordMove_of_early (G := G) (s := s) x hw1 (by nlinarith [hw.2])
  have hZ : (G.chordCoord L x (w - 41 / 10, 1 / 2, 0)).2.2 = sheetSign x * (1 / 2) := rfl
  have he := gapPiece_eq_chordPiece_after (G := G) y hw hr ht
  obtain ⟨hd, hxc, hsh⟩ := joinPoint_corner hc
  rw [← hxdef] at hd hxc hsh
  have hσ : sheetSign x = -sheetSign y := by
    simp only [sheetSign, hsh]; cases y.2.2.1 <;> simp
  have hv : Γ.vert x.1 = Γ.vert y.1 := congrArg Γ.vert hd
  rw [gapPiece, if_pos hc, chordPiece, ← hxdef, hv] at he
  have hcc : G.cornerCoord L y (w, 1 / 2, 0) = G.chordCoord L x (w - 41 / 10, 1 / 2, 0) :=
    (G.vertexMap_positive _).injOn (cornerCoord_mem _ ht) hp he
  have hslot : G.slotEnd L x = G.cornerSlot L y (sheetSign x * (1 / 2)) := by
    rw [slotEnd, if_pos hxc, ← cornerSlot_joinPoint (G := G) hc, ← hxdef]
    ring_nf
  have h₁ : G.rollMove L s y w = G.chordMove L s x (w - 41 / 10) := by
    rw [hmove]
    simp only [rollMove, hcc, hX, hZ, hslot, liftEnd, hxc, if_true]
  have h₂ : G.rollTurn L s y = G.chordTurn L s x (w - 41 / 10) := by
    rw [hturn]
    simp [rollTurn, hσ]
  simp only [gapMove, gapTurn, if_pos hc, h₁, h₂, hv, and_self]

/-- **After a gap the pieces fit**, with their framings. -/
theorem gapMove_after (y : Γ.SidePoint L.mid L.corner) {s w : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hw : w ∈ Ico (83 / 40 : ℝ) (11 / 5)) :
    G.gapMove L y s w =
        G.vertexMap (Γ.vert (joinPoint y).1) (G.chordMove L s (joinPoint y) (w - 41 / 10)) ∧
      G.gapTurn L y s w = fderiv ℝ (G.vertexMap (Γ.vert (joinPoint y).1))
        (G.chordMove L s (joinPoint y) (w - 41 / 10))
        (G.chordTurn L s (joinPoint y) (w - 41 / 10)) := by
  have hw1 : w - 41 / 10 ≤ -1 := by linarith [hw.2]
  have hwin : w ∈ window := ⟨by linarith [hw.1], hw.2⟩
  have hr : ((1 / 2 : ℝ)) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have ht : ((0 : ℝ)) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  obtain ⟨x, hxdef⟩ : ∃ x, x = joinPoint y := ⟨_, rfl⟩
  rw [← hxdef]
  have hp := chordCoord_mem (G := G) x (q := (w - 41 / 10, 1 / 2, 0)) hr ht
  obtain ⟨hX, hturn, hmove⟩ :=
    chordMove_of_early (G := G) (s := s) x hw1 (by nlinarith [hw.2])
  have he := gapPiece_eq_chordPiece_after (G := G) y hw hr ht
  rcases Bool.eq_false_or_eq_true y.2.1 with hc | hc
  · exact hxdef ▸ gapMove_after_corner y hc hw
  · obtain ⟨hd, hxc, hsh⟩ := joinPoint_mid hc
    rw [← hxdef] at hd hxc hsh
    have hσ : sheetSign x = sheetSign y := by simp only [sheetSign, hsh]
    have hqd := edgeCoord_mem (G := G) hc (q := (w, 1 / 2, 0)) hwin hr ht
    have hbd := bandMove_mem (G := G) hs hc hwin
    have hsq := squash_mem_Ioo ((41 / 10 - w) ^ 2 - 2)
    have hb := bandTime_of_ge hw.1
    have hpos := G.pointAcross_joinPoint_mid hc
    rw [← hxdef] at hpos
    rw [gapPiece, if_neg (by simp [hc]), chordPiece, ← hxdef] at he
    simp only [gapMove, gapTurn, hc, Bool.false_eq_true, if_false]
    by_cases ht' : G.tail (Γ.edge y.1) = y.1
    · have hq1 : 3 / 4 < (G.edgeCoord L y (w, 1 / 2, 0)).1 := by
        simp only [edgeCoord, if_pos ht', hb]; linarith [hsq.2]
      have hend : Γ.flip (G.tail (Γ.edge y.1)) = x.1 := (congrArg Γ.flip ht').trans hd.symm
      obtain ⟨hm, e₁, -⟩ := bandMap_near_end (G := G) _ hqd hq1 0
      rw [hend] at hm e₁
      rw [e₁] at he
      have hcc := (G.vertexMap_positive _).injOn hm hp he
      obtain ⟨-, e₂, e₃⟩ := bandMap_near_end (G := G) _ hbd
        (show 3 / 4 < (G.bandMove L s y w).1 from hq1) (G.bandTurn L s y)
      rw [hend] at e₂ e₃
      have htx : ¬ G.tail (Γ.edge x.1) = x.1 := by
        intro h
        rw [hd] at h
        rw [show Γ.edge (Γ.flip y.1) = Γ.edge y.1 from
          ((Γ.edge_eq_iff y.1 (Γ.flip y.1)).2 (Or.inr rfl)).symm, ht'] at h
        exact Γ.flip_ne y.1 h.symm
      have h₁ : ((legPosition Γ G.base x.1 + (G.bandMove L s y w).2.1 / 4,
          1 + 4 * (1 - (G.bandMove L s y w).1), (G.bandMove L s y w).2.2) : ℝ × ℝ × ℝ) =
            G.chordMove L s x (w - 41 / 10) := by
        rw [hmove]
        have hX' := hX
        rw [← hcc] at hX'
        simp only [← hcc, bandMove, bandFactor, if_pos ht', slotEnd, liftEnd, hxc,
          Bool.false_eq_true, if_false, legSlot, if_neg htx, hsh] at hX' ⊢
        rw [show sheetSign x = sheetSign y from hσ, ← hd] at *
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp only; linear_combination (1 - s) * hX' - s / 4 * hpos
        · simp only; ring
        · simp only [edgeCoord]
      have h₂ : (((G.bandTurn L s y).2.1 / 4, -(4 * (G.bandTurn L s y).1),
          (G.bandTurn L s y).2.2) : ℝ × ℝ × ℝ) = G.chordTurn L s x (w - 41 / 10) := by
        rw [hturn]
        simp only [bandTurn, bandFactor, if_pos ht', hσ]
        refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> ring
      rw [h₁] at e₂ e₃
      rw [h₂] at e₃
      exact ⟨e₂, e₃⟩
    · have hq1 : (G.edgeCoord L y (w, 1 / 2, 0)).1 < 1 / 4 := by
        simp only [edgeCoord, if_neg ht', hb]; linarith [hsq.2]
      have hstart : G.tail (Γ.edge y.1) = x.1 := by
        have h := flip_tail_of_ne G ht'
        rw [hd, ← h, Γ.flip_flip, h]
      obtain ⟨hm, e₁, -⟩ := bandMap_near_start (G := G) _ hqd hq1 0
      rw [hstart] at hm e₁
      rw [e₁] at he
      have hcc := (G.vertexMap_positive _).injOn hm hp he
      obtain ⟨-, e₂, e₃⟩ := bandMap_near_start (G := G) _ hbd
        (show (G.bandMove L s y w).1 < 1 / 4 from hq1) (G.bandTurn L s y)
      rw [hstart] at e₂ e₃
      have htx : G.tail (Γ.edge x.1) = x.1 := by
        rw [hd, show Γ.edge (Γ.flip y.1) = Γ.edge y.1 from
          ((Γ.edge_eq_iff y.1 (Γ.flip y.1)).2 (Or.inr rfl)).symm, hstart, hd]
      have h₁ : ((legPosition Γ G.base x.1 - (G.bandMove L s y w).2.1 / 4,
          1 + 4 * (G.bandMove L s y w).1, (G.bandMove L s y w).2.2) : ℝ × ℝ × ℝ) =
            G.chordMove L s x (w - 41 / 10) := by
        rw [hmove]
        have hX' := hX
        rw [← hcc] at hX'
        simp only [← hcc, bandMove, bandFactor, if_neg ht', slotEnd, liftEnd, hxc,
          Bool.false_eq_true, if_false, legSlot, if_pos htx, hsh] at hX' ⊢
        rw [show sheetSign x = sheetSign y from hσ, ← hd] at *
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp only; linear_combination (1 - s) * hX' - s / 4 * hpos
        · simp only; ring
        · simp only [edgeCoord]
      have h₂ : ((-((G.bandTurn L s y).2.1 / 4), 4 * (G.bandTurn L s y).1,
          (G.bandTurn L s y).2.2) : ℝ × ℝ × ℝ) = G.chordTurn L s x (w - 41 / 10) := by
        rw [hturn]
        simp only [bandTurn, bandFactor, if_neg ht', hσ]
        refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> ring
      rw [h₁] at e₂ e₃
      rw [h₂] at e₃
      exact ⟨e₂, e₃⟩

/-- **Near a time a map given by pieces that fit is one piece.** -/
theorem loopGlue_eventually {W : Type*} (p : P) {F : ℝ → ℝ → W}
    {A B : Γ.SidePoint L.mid L.corner → ℝ → ℝ → W}
    (hF : ∀ s θ, F s θ = if loopOffset θ < 2 then A (loopPoint L p (loopIndex θ)) s (loopOffset θ)
      else B (L.chord (loopPoint L p (loopIndex θ))) s (loopOffset θ))
    (hbefore : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ Ioc (19 / 10 : ℝ) (81 / 40),
      B (L.chord x) s w = A x s w)
    (hafter : ∀ y, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ Ico (83 / 40 : ℝ) (11 / 5),
      B y s w = A (joinPoint y) s (w - 41 / 10)) (θ : ℝ) :
    (loopOffset θ ≤ 2 ∧ ∀ᶠ u in 𝓝 θ, ∀ s ∈ Icc (0 : ℝ) 1,
        F s u = A (loopPoint L p (loopIndex θ)) s (u - loopIndex θ * (41 / 10))) ∨
      (loopOffset θ ∈ Ioo (2 : ℝ) (21 / 10) ∧ ∀ᶠ u in 𝓝 θ, ∀ s ∈ Icc (0 : ℝ) 1,
        F s u = B (L.chord (loopPoint L p (loopIndex θ))) s (u - loopIndex θ * (41 / 10))) := by
  set k := loopIndex θ
  have hmem := loopOffset_mem θ
  have hchord : ∀ {u : ℝ} {j : ℤ} (s : ℝ), u - j * (41 / 10) ∈ Ico (-2 : ℝ) 2 →
      F s u = A (loopPoint L p j) s (u - j * (41 / 10)) := fun {u j} s h => by
    obtain ⟨e₁, e₂⟩ := loop_split (θ := u) (k := j) ⟨h.1, by linarith [h.2]⟩
    rw [hF, e₁, e₂, if_pos h.2]
  have hgap : ∀ {u : ℝ} {j : ℤ} (s : ℝ), u - j * (41 / 10) ∈ Ico (2 : ℝ) (21 / 10) →
      F s u = B (L.chord (loopPoint L p j)) s (u - j * (41 / 10)) := fun {u j} s h => by
    obtain ⟨e₁, e₂⟩ := loop_split (θ := u) (k := j) ⟨by linarith [h.1], h.2⟩
    rw [hF, e₁, e₂, if_neg (not_lt.2 h.1)]
  have hoff : ∀ {a b : ℝ}, a < loopOffset θ → loopOffset θ < b →
      ∀ᶠ u in 𝓝 θ, u - (k : ℝ) * (41 / 10) ∈ Ioo a b := fun ha hb =>
    ((continuous_id.sub continuous_const).continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds ⟨ha, hb⟩))
  rcases lt_trichotomy (loopOffset θ) 2 with h | h | h
  · refine Or.inl ⟨h.le, ?_⟩
    rcases hmem.1.lt_or_eq with h' | h'
    · filter_upwards [hoff h' h] with u hu s _
      exact hchord s ⟨hu.1.le, hu.2⟩
    · filter_upwards [hoff (a := -81 / 40) (b := 0) (by linarith) (by linarith)] with u hu s hs
      rcases le_or_gt (-2) (u - k * (41 / 10)) with h'' | h''
      · exact hchord s ⟨h'', by linarith [hu.2]⟩
      · have hu1 : u - ((k - 1 : ℤ) : ℝ) * (41 / 10) = u - k * (41 / 10) + 41 / 10 := by
          push_cast; ring
        rw [hgap (j := k - 1) s (by rw [hu1]; constructor <;> linarith [hu.1]), hu1,
          hafter _ s hs _ ⟨by linarith [hu.1], by linarith⟩, joinPoint_chord_loopPoint,
          sub_add_cancel, add_sub_cancel_right]
  · refine Or.inl ⟨h.le, ?_⟩
    filter_upwards [hoff (a := 79 / 40) (b := 81 / 40) (by linarith) (by linarith)] with u hu s hs
    rcases lt_or_ge (u - k * (41 / 10)) 2 with h'' | h''
    · exact hchord s ⟨by linarith [hu.1], h''⟩
    · rw [hgap s ⟨h'', by linarith [hu.2]⟩, hbefore _ s hs _ ⟨by linarith, hu.2.le⟩]
  · refine Or.inr ⟨⟨h, hmem.2⟩, ?_⟩
    filter_upwards [hoff h hmem.2] with u hu s _
    exact hgap s ⟨hu.1.le, hu.2⟩

/-- **A map given by smooth pieces that fit is smooth**, in a smooth stage and the time. -/
theorem contDiff_loopGlue {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (p : P)
    {F : ℝ → ℝ → W} {A B : Γ.SidePoint L.mid L.corner → ℝ → ℝ → W}
    (hF : ∀ s θ, F s θ = if loopOffset θ < 2 then A (loopPoint L p (loopIndex θ)) s (loopOffset θ)
      else B (L.chord (loopPoint L p (loopIndex θ))) s (loopOffset θ))
    (hbefore : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ Ioc (19 / 10 : ℝ) (81 / 40),
      B (L.chord x) s w = A x s w)
    (hafter : ∀ y, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ Ico (83 / 40 : ℝ) (11 / 5),
      B y s w = A (joinPoint y) s (w - 41 / 10))
    (hA : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : ℝ,
      ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => A x z.1 z.2) (s, w))
    (hB : ∀ y, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ window,
      ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => B y z.1 z.2) (s, w))
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσI : ∀ t, σ t ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => F (σ z.1) z.2 := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t, θ⟩
  have hin : ContDiff ℝ ∞ fun z : ℝ × ℝ => (σ z.1, z.2 - loopIndex θ * (41 / 10)) :=
    (hσ.comp contDiff_fst).prodMk (contDiff_snd.sub contDiff_const)
  have hev : ∀ {p' : ℝ → Prop}, (∀ᶠ u in 𝓝 θ, p' u) → ∀ᶠ z : ℝ × ℝ in 𝓝 (t, θ), p' z.2 :=
    fun h => (continuous_snd.continuousAt (x := (t, θ))).eventually h
  rcases loopGlue_eventually p hF hbefore hafter θ with ⟨-, e⟩ | ⟨hw, e⟩
  · refine (ContDiffAt.comp (g := fun z : ℝ × ℝ => A (loopPoint L p (loopIndex θ)) z.1 z.2)
      (f := fun z : ℝ × ℝ => (σ z.1, z.2 - loopIndex θ * (41 / 10))) (t, θ)
      (hA _ _ (hσI t) (loopOffset θ)) hin.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hev e] with z hz
    exact hz _ (hσI _)
  · refine (ContDiffAt.comp
      (g := fun z : ℝ × ℝ => B (L.chord (loopPoint L p (loopIndex θ))) z.1 z.2)
      (f := fun z : ℝ × ℝ => (σ z.1, z.2 - loopIndex θ * (41 / 10))) (t, θ)
      (hB _ _ (hσI t) (loopOffset θ) ⟨by linarith [hw.1], by linarith [hw.2]⟩)
      hin.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hev e] with z hz
    exact hz _ (hσI _)

/-- A chord is smooth in the stage and the time. -/
theorem contDiff_chordMove (x : Γ.SidePoint L.mid L.corner) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => G.chordMove L z.1 x z.2 := by
  have hp : ContDiff ℝ ∞ fun z : ℝ × ℝ => G.chordCoord L x (z.2, 1 / 2, 0) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (isPositiveAt_chordCoord (G := G) x (q := (z.2, 1 / 2, 0)) (by norm_num)).1.comp z
      (contDiff_snd.prodMk contDiff_const).contDiffAt
  have hk : ContDiff ℝ ∞ fun z : ℝ × ℝ => endShare z.2 :=
    (contDiff_turning.div_const π).comp contDiff_snd
  have hY := hp.snd.fst
  have hcross : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      crossShare (G.chordCoord L x (z.2, 1 / 2, 0)).2.1 :=
    smoothTransition.contDiff.comp ((hY.sub contDiff_const).mul contDiff_const)
  have hflat : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      flattening (G.chordCoord L x (z.2, 1 / 2, 0)).2.1 :=
    contDiff_const.sub (contDiff_const.mul
      ((smoothTransition.contDiff.comp ((hY.sub contDiff_const).mul contDiff_const)).mul
        (smoothTransition.contDiff.comp ((contDiff_const.sub hY).mul contDiff_const))))
  have hlift : ∀ q : Γ.SidePoint L.mid L.corner, ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      liftEnd L q (G.chordCoord L x (z.2, 1 / 2, 0)).2.1 := fun q => by
    unfold liftEnd loweredHeight
    cases q.2.1 <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact hY
    · exact hY.add ((smoothTransition.contDiff.comp ((hY.sub contDiff_const).mul
        contDiff_const)).mul (((contDiff_const.add ((hY.sub contDiff_const).div_const 16))).sub hY))
  exact (hp.fst.add (contDiff_fst.mul (((contDiff_const.add (hp.fst.div_const 64)).add
    (hcross.mul (((contDiff_const.sub hk).mul contDiff_const).add
      (hk.mul contDiff_const)))).sub hp.fst))).prodMk
    ((hY.add (contDiff_fst.mul ((((contDiff_const.sub hk).mul (hlift x)).add
      (hk.mul (hlift (L.chord x)))).sub hY))).prodMk
        (hp.snd.snd.mul (contDiff_const.sub (contDiff_fst.mul hflat))))

/-- The framing of a chord is smooth in the stage and the time. -/
theorem contDiff_chordTurn (x : Γ.SidePoint L.mid L.corner) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => G.chordTurn L z.1 x z.2 := by
  have ht : ContDiff ℝ ∞ fun z : ℝ × ℝ => turning z.2 := contDiff_turning.comp contDiff_snd
  have hpos : ∀ z : ℝ × ℝ, 1 + (z.2 ^ 2 - 2 - G.chordSlope L x * G.chordRadius L x 0 *
      sin (turning z.2)) ^ 2 ≠ 0 := fun z => (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'
  unfold chordTurn arch bodyFactor
  fun_prop (disch := exact hpos)

/-- A roll is smooth in the stage and the time. -/
theorem contDiffAt_rollMove (y : Γ.SidePoint L.mid L.corner) {s w : ℝ} (hw : w ∈ window) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => G.rollMove L z.1 y z.2) (s, w) := by
  have hp : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => G.cornerCoord L y (z.2, 1 / 2, 0)) (s, w) :=
    (isPositiveAt_cornerCoord (G := G) y (q := (w, 1 / 2, 0)) hw (by norm_num)).1.comp
      (f := fun z : ℝ × ℝ => (z.2, (1 / 2 : ℝ), (0 : ℝ))) (s, w)
      (contDiff_snd.prodMk contDiff_const).contDiffAt
  have hY := hp.snd.fst
  have hl : ContDiffAt ℝ ∞
      (fun z : ℝ × ℝ => loweredHeight (G.cornerCoord L y (z.2, 1 / 2, 0)).2.1) (s, w) :=
    hY.add ((smoothTransition.contDiff.contDiffAt.comp _ ((hY.sub contDiffAt_const).mul
      contDiffAt_const)).mul ((contDiffAt_const.add ((hY.sub contDiffAt_const).div_const 16)).sub
        hY))
  exact (hp.fst.add (contDiffAt_fst.mul ((contDiffAt_const.add
    (contDiffAt_const.mul hp.snd.snd)).sub hp.fst))).prodMk
    ((hY.add (contDiffAt_fst.mul (hl.sub hY))).prodMk
      (hp.snd.snd.mul (contDiffAt_const.sub contDiffAt_fst)))

/-- The piece along an edge is smooth in the stage and the time. -/
theorem contDiff_bandMove (y : Γ.SidePoint L.mid L.corner) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => G.bandMove L z.1 y z.2 := by
  have hb : ContDiff ℝ ∞ fun z : ℝ × ℝ => bandTime z.2 := contDiff_bandTime.comp contDiff_snd
  unfold bandMove edgeCoord placeAt
  split_ifs <;> dsimp only <;> fun_prop

/-- **The moved loop is smooth** in a smooth stage and the time. -/
theorem contDiff_movedLoop (p : P) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσI : ∀ t, σ t ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => G.movedLoop L p (σ z.1) z.2 := by
  refine contDiff_loopGlue p (A := fun x s w => G.vertexMap (Γ.vert x.1) (G.chordMove L s x w))
    (B := G.gapMove L) (movedLoop_eq p) (fun x s hs w hw => (gapMove_before x hs hw).1)
    (fun y s hs w hw => (gapMove_after y hs hw).1) (fun x s hs w => ?_) (fun y s hs w hw => ?_)
    hσ hσI
  · exact ((G.vertexMap_positive _).contDiffOn.contDiffAt
      (isOpen_vertexDom.mem_nhds (chordMove_mem hs x w))).comp
        (f := fun z : ℝ × ℝ => G.chordMove L z.1 x z.2) (s, w) (contDiff_chordMove x).contDiffAt
  · unfold gapMove
    cases hy : y.2.1 <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact ((G.bandMap_positive _).contDiffOn.contDiffAt
        (isOpen_bandDom.mem_nhds (bandMove_mem hs hy hw))).comp
          (f := fun z : ℝ × ℝ => G.bandMove L z.1 y z.2) (s, w) (contDiff_bandMove y).contDiffAt
    · exact ((G.vertexMap_positive _).contDiffOn.contDiffAt
        (isOpen_vertexDom.mem_nhds (rollMove_mem hs y hy w))).comp
          (f := fun z : ℝ × ℝ => G.rollMove L z.1 y z.2) (s, w) (contDiffAt_rollMove y hw)

/-- **The framing of the moved loop is smooth** in a smooth stage and the time. -/
theorem contDiff_movedFraming (p : P) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσI : ∀ t, σ t ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => G.movedFraming L p (σ z.1) z.2 := by
  refine contDiff_loopGlue p (A := fun x s w => fderiv ℝ (G.vertexMap (Γ.vert x.1))
      (G.chordMove L s x w) (G.chordTurn L s x w))
    (B := G.gapTurn L) (movedFraming_eq p) (fun x s hs w hw => (gapMove_before x hs hw).2)
    (fun y s hs w hw => (gapMove_after y hs hw).2) (fun x s hs w => ?_) (fun y s hs w hw => ?_)
    hσ hσI
  · exact ((((G.vertexMap_positive _).contDiffOn.contDiffAt
      (isOpen_vertexDom.mem_nhds (chordMove_mem hs x w))).fderiv_right (m := ∞) (by simp)).comp
        (f := fun z : ℝ × ℝ => G.chordMove L z.1 x z.2) (s, w)
        (contDiff_chordMove x).contDiffAt).clm_apply (contDiff_chordTurn x).contDiffAt
  · unfold gapTurn
    cases hy : y.2.1 <;> simp only [Bool.false_eq_true, if_false, if_true]
    · refine ((((G.bandMap_positive _).contDiffOn.contDiffAt
        (isOpen_bandDom.mem_nhds (bandMove_mem hs hy hw))).fderiv_right (m := ∞) (by simp)).comp
          (f := fun z : ℝ × ℝ => G.bandMove L z.1 y z.2) (s, w)
          (contDiff_bandMove y).contDiffAt).clm_apply (g := fun z : ℝ × ℝ => G.bandTurn L z.1 y) ?_
      unfold bandTurn bodyFactor
      fun_prop
    · refine ((((G.vertexMap_positive _).contDiffOn.contDiffAt
        (isOpen_vertexDom.mem_nhds (rollMove_mem hs y hy w))).fderiv_right (m := ∞) (by simp)).comp
          (f := fun z : ℝ × ℝ => G.rollMove L z.1 y z.2) (s, w)
          (contDiffAt_rollMove y hw)).clm_apply (g := fun z : ℝ × ℝ => G.rollTurn L z.1 y) ?_
      unfold rollTurn bodyFactor
      fun_prop

/-- The moved loop and its framing come back after a period. -/
theorem periodic_movedLoop (p : P) (s : ℝ) :
    Periodic (G.movedLoop L p s) (loopPeriod L p) ∧
      Periodic (G.movedFraming L p s) (loopPeriod L p) := by
  have hk : ∀ θ, loopIndex (θ + loopPeriod L p) = loopIndex θ + loopLength L p := fun θ => by
    rw [loopIndex, loopIndex, show (θ + loopPeriod L p + 2) / (41 / 10) =
      (θ + 2) / (41 / 10) + ((loopLength L p : ℤ) : ℝ) by
        rw [loopPeriod]; push_cast; field_simp; ring, Int.floor_add_intCast]
  have hw : ∀ θ, loopOffset (θ + loopPeriod L p) = loopOffset θ := fun θ => by
    rw [loopOffset, loopOffset, hk, loopPeriod]; push_cast; ring
  have hp : ∀ θ, loopPoint L p (loopIndex θ + loopLength L p) = loopPoint L p (loopIndex θ) :=
    fun θ => loopPoint_eq_iff.2 ⟨rfl, ⟨-1, by ring⟩⟩
  constructor <;> intro θ
  · simp only [movedLoop_eq, hk, hw, hp]
  · simp only [movedFraming_eq, hk, hw, hp]

end ThickGraph

end LatticeConjectures.Skein
