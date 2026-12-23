/-
The pieces that are left when all rings are cut.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.CutBoxes
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.CutFigures
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Tower

/-!
# The pieces after the cut of all rings

When the ring of every edge is cut, the half of the edge of a dart in the layer of the state goes
round an arc in the box of the edge and comes back as the half in the layer of the probe. In the
star of the vertex of the dart these three parts are one turn, so the whole figure is a tower of
turns in the star of each vertex.

## Main definitions

* `LatticeConjectures.Skein.ringCutFigure`: the figure of the cut of one ring, in the cube.
* `LatticeConjectures.Skein.ThickGraph.legDart`: the darts of a vertex from the left.
* `LatticeConjectures.Skein.ThickGraph.turnPiece`: a part of the turn of a dart.
* `LatticeConjectures.Skein.ThickGraph.turnStrand`,
  `LatticeConjectures.Skein.ThickGraph.turnNormal`: the turn with its framing.

## Main results

* `LatticeConjectures.Skein.ThickGraph.layerFigure_sup_cut`: the pieces are the turns.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB RibbonDiagramB
open Filter Real
open scoped ContDiff Topology

noncomputable section

universe u v w

namespace LatticeConjectures.Skein

variable {C : Type w} [Category.{v} C]

/-- The figure of the cut of a ring round two strands: an arc at the bottom of the cube and one
at the top, each in the outer quarter. -/
def ringCutFigure (X : C) : Figure C :=
  ((arcFigure false 0 (1 / 2, 1 / 2) (1, 0) (-outward false) X).map (squeeze false)).map
      (squeeze false) ⊔
    ((arcFigure true 0 (1 / 2, 1 / 2) (1, 0) (-outward true) X).map (squeeze true)).map
      (squeeze true)

/-- The derivative of turning the coordinates of a band, across the band. -/
theorem fderiv_bandOrient_cross (up : Bool) (q : ℝ × ℝ × ℝ) (y z : ℝ) :
    fderiv ℝ (bandOrient up) q (0, y, z) = (0, outward up * y, z) := by
  cases up
  · rw [show fderiv ℝ (bandOrient false) q = _ from
      ((hasFDerivAt_fst.const_sub (1 : ℝ)).prodMk
        ((hasFDerivAt_fst.comp q hasFDerivAt_snd).neg.prodMk
          (hasFDerivAt_snd.comp q hasFDerivAt_snd))).fderiv]
    simp [outward]
  · rw [show fderiv ℝ (bandOrient true) q = _ from (hasFDerivAt_id q).fderiv]
    simp [outward]

/-- The derivative of the change from a star to a band, across the band. -/
theorem fderiv_legBand_cross (head : Bool) (L : ℝ) (q : ℝ × ℝ × ℝ) (x z : ℝ) :
    fderiv ℝ (legBand head L) q (x, 0, z) = (0, 4 * (outward head * x), z) := by
  have hy : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1) _ q :=
    hasFDerivAt_fst.comp q (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := q))
  have hz : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2) _ q :=
    hasFDerivAt_snd.comp q (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := q))
  have hx : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1) _ q := hasFDerivAt_fst (𝕜 := ℝ)
  cases head
  · rw [show fderiv ℝ (legBand false L) q = _ from
      (((((hy.sub_const 1).mul_const (4⁻¹ : ℝ))).prodMk
        (((hx.const_sub L).const_mul 4).prodMk hz)).congr_of_eventuallyEq
          (Eventually.of_forall fun p => by simp [legBand, div_eq_mul_inv])).fderiv]
    simp [outward]
  · rw [show fderiv ℝ (legBand true L) q = _ from
      (((((hy.sub_const 1).mul_const (4⁻¹ : ℝ)).const_sub 1).prodMk
        (((hx.sub_const L).const_mul 4).prodMk hz)).congr_of_eventuallyEq
          (Eventually.of_forall fun p => by simp [legBand, div_eq_mul_inv])).fderiv]
    simp [outward]

/-- The height of a turn inside an arc. -/
theorem arcHeight_mem_near {p : ℝ} (hp : p ∈ Ioo (-(1 / 8) : ℝ) (9 / 8)) :
    arcHeight p ∈ Icc (-(1 / 8) : ℝ) (1 / 2) := by
  refine ⟨?_, arcHeight_le_half p⟩
  rcases le_or_gt p (1 / 3) with h | h
  · rw [arcHeight_of_le h]; exact hp.1.le
  rcases le_or_gt (2 / 3) p with h' | h'
  · rw [arcHeight_of_ge h']; linarith [hp.2]
  · linarith [arcHeight_nonneg (s := p) ⟨by linarith, by linarith⟩]

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F}

namespace ThickGraph

variable (G : ThickGraph Γ)

/-- The darts of a vertex in the order of its legs, from the left. -/
def legDart (v : V) : Fin 3 → D :=
  ![Γ.rot (Γ.rot (G.base v)), Γ.rot (G.base v), G.base v]

/-- The turn of a dart in the star of its vertex. -/
def turnStrand (up : E → Bool) (d : D) (p : ℝ) : ℝ × ℝ × ℝ :=
  G.starMap (Γ.vert d) (turnCurve (outward (G.away up d)) (legPosition Γ G.base d) 0 p)

/-- The framing of the turn of a dart. -/
def turnNormal (up : E → Bool) (d : D) (p : ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ (G.starMap (Γ.vert d))
    (turnCurve (outward (G.away up d)) (legPosition Γ G.base d) 0 p)
    (turnFraming (outward (G.away up d)) 0 p)

/-- The part of the turn of a dart over a set of parameters. -/
def turnPiece (up : E → Bool) (d : D) (I : Set ℝ) (X : C) : Figure C :=
  curveFigureOn I (G.turnStrand up d) (G.turnNormal up d) (outward (G.away up d)) X

variable {G}

/-- A leg dart belongs to its vertex. -/
theorem vert_legDart (v : V) (i : Fin 3) : Γ.vert (G.legDart v i) = v := by
  fin_cases i <;> simp [legDart, Γ.vert_rot_apply, G.vert_base]

/-- The leg darts are at the columns. -/
theorem legPosition_legDart (hΓ : Γ.IsTrivalent) (v : V) (i : Fin 3) :
    legPosition Γ G.base (G.legDart v i) = legColumn i := by
  obtain ⟨h1, h0, h2⟩ := G.legPosition_values hΓ v
  fin_cases i <;> norm_num [legDart, legColumn, h0, h1, h2]

/-- Every dart is a leg dart of its vertex. -/
theorem exists_legDart (hΓ : Γ.IsTrivalent) (d : D) : ∃ i, G.legDart (Γ.vert d) i = d := by
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq (r := G.base (Γ.vert d)) (d := d)
    (G.vert_base _).symm with h | h | h
  · exact ⟨2, by simp [legDart, ← h]⟩
  · exact ⟨1, by simp [legDart, ← h]⟩
  · exact ⟨0, by simp [legDart, ← h]⟩

/-- The turn of a dart lies in the star of its vertex. -/
theorem turn_mem_starDom (hΓ : Γ.IsTrivalent) (up : E → Bool) (d : D) {p : ℝ}
    (hp : p ∈ Icc (-9 : ℝ) 10) :
    turnCurve (outward (G.away up d)) (legPosition Γ G.base d) 0 p ∈ starDom := by
  obtain ⟨i, hi⟩ := exists_legDart (G := G) hΓ d
  obtain ⟨hy, hz⟩ := turnProfile_bounds hp
  have hc := abs_cos_le_one (turnAngle p)
  rw [abs_le] at hc
  refine mem_starDom_column i ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [turnCurve]
  · rw [← legPosition_legDart hΓ (Γ.vert d), hi, abs_lt]
    cases G.away up d <;> simp [outward] <;> constructor <;> linarith
  all_goals linarith [hy.1, hy.2, hz.1, hz.2]

/-- The star is differentiable along a turn. -/
theorem differentiableAt_starMap_turn (hΓ : Γ.IsTrivalent) (up : E → Bool) (d : D) {p : ℝ}
    (hp : p ∈ Icc (-9 : ℝ) 10) :
    DifferentiableAt ℝ (G.starMap (Γ.vert d))
      (turnCurve (outward (G.away up d)) (legPosition Γ G.base d) 0 p) :=
  ((isPositiveMap_starMap (G := G) hΓ _).contDiffOn.contDiffAt
    (isOpen_starDom.mem_nhds (turn_mem_starDom hΓ up d hp))).differentiableAt (by simp)

/-- A half edge of a layer is a straight part of the turn of its dart. -/
theorem curveFigure_half_eq_turnPiece (hΓ : Γ.IsTrivalent) (up : E → Bool) (d : D)
    (probe : Bool) (X : C) :
    curveFigure (G.halfStrand d probe) (G.halfFraming d probe)
        (outward (bif probe then !G.away up d else G.away up d)) X =
      G.turnPiece up d (bif probe then Icc 1 8 else Icc (-7) 0) X := by
  set σ := outward (G.away up d)
  set L := legPosition Γ G.base d
  set w : ℝ → ℝ := fun y => bif probe then 11 - 4 * y else 4 * y - 10
  have himg : (fun s => w (halfHeight s)) '' Icc 0 1 =
      bif probe then Icc (1 : ℝ) 8 else Icc (-7) 0 := by
    have h : halfHeight '' Icc 0 1 = Icc (3 / 4) (5 / 2) := by
      rw [contDiff_halfHeight.continuous.continuousOn.image_Icc_of_monotoneOn zero_le_one
        strictMonoOn_halfHeight.monotoneOn, halfHeight_ends.1, halfHeight_ends.2 1 (by norm_num)]
      norm_num
    rw [← image_image, h]
    ext x
    cases probe <;> simp only [w, cond_true, cond_false, mem_image, mem_Icc] <;>
      refine ⟨fun ⟨y, ⟨h1, h2⟩, e⟩ => by constructor <;> linarith, fun ⟨h1, h2⟩ => ?_⟩
    · exact ⟨(x + 10) / 4, ⟨by linarith, by linarith⟩, by ring⟩
    · exact ⟨(11 - x) / 4, ⟨by linarith, by linarith⟩, by ring⟩
  refine curveFigureOn_eq_of_change himg X fun s hs => ?_
  obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_halfStrand (G := G) hΓ d probe hs
  have hmem := himg ▸ mem_image_of_mem (fun s => w (halfHeight s)) hs
  have hp : w (halfHeight s) ∈ Icc (-9 : ℝ) 10 := by
    cases probe <;> simp only [cond_true, cond_false, mem_Icc] at hmem ⊢ <;>
      constructor <;> linarith
  have hev : turnCurve σ L 0 =ᶠ[𝓝 (w (halfHeight s))] fun p =>
      (L, 5 / 2 + (bif probe then 1 - p else p) / 4, layerHeight probe) := by
    cases probe <;> simp only [cond_true, cond_false, mem_Icc] at hmem ⊢
    · filter_upwards [Iio_mem_nhds (show w (halfHeight s) < 1 / 3 by linarith)] with p hp
      simpa [layerHeight] using (turn_state_layer σ L 0 (le_of_lt hp)).2.1
    · filter_upwards [Ioi_mem_nhds (show 2 / 3 < w (halfHeight s) by linarith)] with p hp
      simpa [layerHeight] using (turn_probe_layer σ L 0 (le_of_lt hp)).2.1
  have hpt : turnCurve σ L 0 (w (halfHeight s)) = (L, halfHeight s, layerHeight probe) := by
    rw [hev.self_of_nhds]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    cases probe <;> simp [w] <;> ring
  have hlin : HasDerivAt (fun p : ℝ => bif probe then 1 - p else p)
      (bif probe then -1 else 1) (w (halfHeight s)) := by
    cases probe
    exacts [hasDerivAt_id' _, (hasDerivAt_id' _).const_sub 1]
  have hline : HasDerivAt (turnCurve σ L 0) ((0 : ℝ), (bif probe then -1 else 1) / 4, (0 : ℝ))
      (w (halfHeight s)) :=
    ((hasDerivAt_const (w (halfHeight s)) L).prodMk (((hlin.div_const 4).const_add (5 / 2)).prodMk
      (hasDerivAt_const (w (halfHeight s)) (layerHeight probe)))).congr_of_eventuallyEq hev
  have hturn : HasDerivAt (G.turnStrand up d)
      (fderiv ℝ (G.starMap (Γ.vert d)) (L, halfHeight s, layerHeight probe)
        (0, (bif probe then -1 else 1) / 4, 0)) (w (halfHeight s)) := by
    have := (differentiableAt_starMap_turn (G := G) hΓ up d hp).hasFDerivAt.comp_hasDerivAt _ hline
    rwa [hpt] at this
  refine ⟨?_, ⟨δ * (bif probe then -4 else 4), ?_, ?_⟩, 3 / 128, by norm_num, ?_⟩
  · rw [turnStrand, hpt, halfStrand]
  · cases probe <;> cases G.away up d <;> simp [outward] <;> linarith
  · rw [hd.deriv, hturn.deriv, ← map_smul, ← map_smul]
    congr 1
    cases probe <;> simp
    all_goals ring
  · have hf : (3 / 128 : ℝ) • turnFraming σ 0 (w (halfHeight s)) = (0, 0, layerFraming probe) := by
      cases probe <;> simp only [cond_true, cond_false, mem_Icc] at hmem
      · rw [(turn_state_layer σ L 0 (by linarith)).2.2]
        simp [layerFraming, outward]
      · rw [(turn_probe_layer σ L 0 (by linarith)).2.2]
        simp [layerFraming, outward]
    rw [turnNormal, hpt, halfFraming, ← map_smul, hf]

section Box

variable [Fintype E] {up : E → Bool} {ρ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  (hρ : ∀ q, (ρ q).1 = 3 / 8 + q.2.2 / 4 ∧ (ρ q).2.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧
    (ρ q).2.2 ∈ Ioo (-(1 / 4) : ℝ) (7 / 8))
  (hs : ContDiff ℝ ∞ ρ)
  (hring : ∀ y t, (t ≤ 1 / 2 ∨ 3 / 4 ≤ t) → ρ (1 / 2, y, t) = ringBox (1 / 2, y, t) ∧
    fderiv ℝ ρ (1 / 2, y, t) (1, 0, 0) = (1 / 16 : ℝ) • fderiv ℝ ringBox (1 / 2, y, t) (1, 0, 0))

include hρ hs hring

omit [Finite D] [DecidableEq D] [Fintype E] hρ hs in
/-- The map of the cube into a band on an arc of a cut ring. -/
theorem ringMap_cutArc (top : Bool) {p : ℝ} (hp : p ∈ Ioo (-(1 / 8) : ℝ) (9 / 8)) :
    let q : ℝ × ℝ × ℝ := (1 / 2, turnPlace p, level top - outward top * arcHeight p / 4)
    satPoint q = q ∧
      ρ q = (3 / 8 + (level top - outward top * arcHeight p / 4) / 4,
        -(3 / 8 * cos (turnAngle p)), 3 / 8 + 3 / 8 * sin (turnAngle p)) ∧
      fderiv ℝ ρ q (1, 0, 0) =
        (0, 3 / 128 * cos (turnAngle p), -(3 / 128 * sin (turnAngle p))) := by
  intro q
  obtain ⟨h1, h2⟩ := arcHeight_mem_near hp
  have ht : level top - outward top * arcHeight p / 4 ∈ Icc (-(1 / 8) : ℝ) (9 / 8) ∧
      (level top - outward top * arcHeight p / 4 ≤ 1 / 2 ∨
        3 / 4 ≤ level top - outward top * arcHeight p / 4) := by
    cases top <;> simp only [level, outward, if_true, if_false, Bool.false_eq_true, mem_Icc]
    · exact ⟨⟨by linarith, by linarith⟩, Or.inl (by linarith)⟩
    · exact ⟨⟨by linarith, by linarith⟩, Or.inr (by linarith)⟩
  obtain ⟨hr, hr'⟩ := hring (turnPlace p) _ ht.2
  refine ⟨by simp only [q, satPoint, (heightSat_values _).2 ht.1], ?_, ?_⟩
  · rw [hr]
    simp [ringBox, foldPoint, foldRadius, turnAngle]
  · rw [hr', fderiv_ringBox]
    simp [foldRadius, turnAngle]
    constructor <;> ring

/-- An arc of a cut ring is the middle of the turn of the dart at its end of the edge. -/
theorem map_cutArc_eq_turnPiece (hΓ : Γ.IsTrivalent) {d : D} {top : Bool}
    (htop : G.away up d = !top) (X : C) :
    (((arcFigure top 0 (1 / 2, 1 / 2) (1, 0) (-outward top) X).map (squeeze top)).map
        (squeeze top)).map (G.edgeBox up ρ (Fintype.equivFin E (Γ.edge d))) =
      G.turnPiece up d (Icc 0 1) X := by
  have hbox : Differentiable ℝ (G.edgeBox up ρ (Fintype.equivFin E (Γ.edge d))) := fun q => by
    obtain ⟨δ, -, A, B, h, -⟩ :=
      exists_hasFDerivAt_edgeBox (G := G) (up := up) hρ hs (Fintype.equivFin E (Γ.edge d)) q
    exact h.differentiableAt
  have harc := (contDiff_arc top 0 ((1 / 2 : ℝ), (1 / 2 : ℝ))).differentiable (by simp)
  have hsq : Differentiable ℝ (squeeze top) := fun p => (hasFDerivAt_squeeze top p).differentiableAt
  rw [arcFigure_eq_curveFigure, curveFigure, curveFigureOn_map_squeeze top harc,
    curveFigureOn_map_squeeze top (γ := squeeze top ∘ arc top 0 (1 / 2, 1 / 2)) (hsq.comp harc),
    curveFigureOn_map hbox (γ := squeeze top ∘ squeeze top ∘ arc top 0 (1 / 2, 1 / 2))
      (hsq.comp (hsq.comp harc))]
  set j := Fintype.equivFin E (Γ.edge d) with hj
  have hP : ∀ p, (squeeze top ∘ squeeze top ∘ arc top 0 (1 / 2, 1 / 2)) p =
      (1 / 2, turnPlace p, level top - outward top * arcHeight p / 4) := fun p => by
    cases top <;> simp [squeeze, arc, turnPlace, level, outward] <;> constructor <;> ring
  have hcol : ∀ p ∈ Ioo (-(1 / 8) : ℝ) (9 / 8),
      turnCurve (outward (G.away up d)) (legPosition Γ G.base d) 0 p ∈
        starColumn (legPosition Γ G.base d) := fun p hp => by
    obtain ⟨h1, h2⟩ := arcHeight_mem_near hp
    have hc := abs_le.1 (abs_cos_le_one (turnAngle p))
    have hs1 := sin_le_one (turnAngle p)
    have hs0 := neg_one_le_sin (turnAngle p)
    simp only [turnCurve, turnProfile, starColumn, mem_prod, mem_Ioo, sub_zero, one_mul]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> try linarith
    all_goals cases G.away up d <;> simp [outward] <;> linarith
  have hlb : ∀ p ∈ Ioo (-(1 / 8) : ℝ) (9 / 8),
      bandOrient (up (Γ.edge d)) (ρ (satPoint
        ((squeeze top ∘ squeeze top ∘ arc top 0 (1 / 2, 1 / 2)) p))) =
      legBand (G.isHead d) (legPosition Γ G.base d)
        (turnCurve (outward (G.away up d)) (legPosition Γ G.base d) 0 p) := fun p hp => by
    obtain ⟨hsat, hval, -⟩ := ringMap_cutArc hring top hp
    rw [hP, hsat, hval, htop]
    rw [away] at htop
    cases hh : G.isHead d <;> cases hu : up (Γ.edge d) <;> cases top <;>
      simp [hh, hu] at htop <;>
      simp [legBand, bandOrient, turnCurve, turnProfile, level, outward] <;>
      exact ⟨by ring, by ring⟩
  have hpt : ∀ p ∈ Ioo (-(1 / 8) : ℝ) (9 / 8),
      G.edgeBox up ρ j ((squeeze top ∘ squeeze top ∘ arc top 0 (1 / 2, 1 / 2)) p) =
        G.turnStrand up d p := fun p hp => by
    rw [turnStrand, (starMap_eventuallyEq (G := G) hΓ d (hcol p hp)).self_of_nhds,
      Function.comp_apply (f := G.bandMap _), edgeBox, hj, Equiv.symm_apply_apply, hlb p hp]
  refine curveFigureOn_eq_of_change (image_id _) X fun p hp => ?_
  have hp' : p ∈ Ioo (-(1 / 8) : ℝ) (9 / 8) := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  refine ⟨hpt p hp', ⟨1, ?_, ?_⟩, 3 / 128, by norm_num, ?_⟩
  · rw [htop]
    cases top <;> simp [outward]
  · rw [one_smul]
    exact (show _ =ᶠ[𝓝 p] _ from
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp') hpt).deriv_eq
  obtain ⟨hsat, -, hder⟩ := ringMap_cutArc hring top hp'
  set q : ℝ × ℝ × ℝ := (1 / 2, turnPlace p, level top - outward top * arcHeight p / 4) with hq
  have hv : ((arcFraming (1, 0) p).1, (arcFraming (1, 0) p).2.1,
      (arcFraming (1, 0) p).2.2 / 2 / 2) = ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    simp [arcFraming]
  have hmem : bandOrient (up (Γ.edge d)) (ρ (satPoint q)) ∈ bandDom := bandOrient_mem hρ _ _
  have hb := ((G.bandMap_positive (Γ.edge d)).contDiffOn.contDiffAt
    (isOpen_bandDom.mem_nhds hmem)).differentiableAt (by simp)
  obtain ⟨δ, -, B, hB, hBv⟩ := exists_hasFDerivAt_satPoint q
  obtain ⟨O, hO, -, -⟩ := exists_hasFDerivAt_bandOrient (up (Γ.edge d)) (ρ (satPoint q))
  obtain ⟨A, hA, -, -⟩ := hasFDerivAt_legBand (G.isHead d) (legPosition Γ G.base d)
    (turnCurve (outward (G.away up d)) (legPosition Γ G.base d) 0 p)
  have hfull : HasFDerivAt (G.edgeBox up ρ j) _ q :=
    (hb.hasFDerivAt.comp q (hO.comp q
      (((hs.differentiable (by simp)) (satPoint q)).hasFDerivAt.comp q hB))).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [edgeBox, hj])
  have hlq : bandOrient (up (Γ.edge d)) (ρ (satPoint q)) = legBand (G.isHead d)
      (legPosition Γ G.base d)
      (turnCurve (outward (G.away up d)) (legPosition Γ G.base d) 0 p) := by
    rw [← hlb p hp', hP]
  have hstar : HasFDerivAt (G.bandMap (Γ.edge d) ∘ legBand (G.isHead d) (legPosition Γ G.base d))
      _ (turnCurve (outward (G.away up d)) (legPosition Γ G.base d) 0 p) :=
    (hlq ▸ hb).hasFDerivAt.comp _ hA
  dsimp only
  rw [show _root_.id p = p from rfl, hv, hP, hfull.fderiv, turnNormal, ← map_smul,
    (starMap_eventuallyEq (G := G) hΓ d (hcol _ hp')).fderiv_eq, hstar.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hlq]
  congr 1
  rw [← hA.fderiv, ← hO.fderiv, hBv]
  simp only [mul_zero]
  rw [hsat, hder, fderiv_bandOrient_cross, turnFraming]
  simp only [Prod.smul_mk, smul_eq_mul, zero_mul, mul_zero, sub_zero, one_mul, neg_zero]
  rw [fderiv_legBand_cross, htop]
  rw [away] at htop
  cases hh : G.isHead d <;> cases hu : up (Γ.edge d) <;> cases top <;>
    simp [hh, hu] at htop <;> simp [outward] <;> ring

end Box

variable [MonoidalCategory C] [RightRigidCategory C] [Fintype E]
  {up : E → Bool} {col : E → C}

omit [Fintype E] in
/-- The figure of the turns of a vertex in its star. -/
theorem map_shapeFigure_turnShape (hΓ : Γ.IsTrivalent) (v : V)
    (e : 𝟙_ C ⟶ tensorList (endObjs (threeRow (fun i => col (Γ.edge (G.legDart v i)))
      fun i => G.away up (G.legDart v i))))
    (g : tensorList (endObjs (threeRow (fun i => col (Γ.edge (G.legDart v i)))
      fun i => G.away up (G.legDart v i))) ⟶ 𝟙_ C) :
    (shapeFigure (turnShape (fun i => col (Γ.edge (G.legDart v i)))
      (fun i => G.away up (G.legDart v i)) (fun i => outward (G.away up (G.legDart v i)))
      e g 0)).map (G.starMap v) =
        (⨆ i, G.turnPiece up (G.legDart v i) (Icc (-7) 8) (col (Γ.edge (G.legDart v i)))) ⊔
          (∅, {(unitSquare.domRestrict fun q => G.vertexMap v (layerSquare false q), Arrow.mk e),
            (unitSquare.domRestrict fun q => G.vertexMap v (layerSquare true q), Arrow.mk g)}) := by
  have himg : turnParam '' Icc 0 1 = Icc (-7) 8 := by
    obtain ⟨h0, h1, -⟩ := turnParam_values 0
    rw [contDiff_turnParam.continuous.continuousOn.image_Icc_of_monotoneOn zero_le_one
      strictMonoOn_turnParam.monotoneOn, h0, h1]
  have hcd : ∀ i, Differentiable ℝ fun s => turnCurve (outward (G.away up (G.legDart v i)))
      (legColumn i) 0 (turnParam s) := fun i =>
    ((contDiff_turnCurve _ _).comp
      (contDiff_const.prodMk contDiff_turnParam)).differentiable (by simp)
  have hdiff : ∀ i (p : ℝ), p ∈ Icc (-9 : ℝ) 10 → DifferentiableAt ℝ (G.starMap v)
      (turnCurve (outward (G.away up (G.legDart v i))) (legColumn i) 0 p) := fun i p hp => by
    have := differentiableAt_starMap_turn (G := G) hΓ up (G.legDart v i) hp
    rwa [vert_legDart, legPosition_legDart hΓ] at this
  rw [← shapeFigure_move _ hcd fun i s _ =>
    hdiff i _ (Ioo_subset_Icc_self (turnParam_values s).2.2)]
  have hcurve : ∀ i, curveFigure
      (fun s => G.starMap v (turnCurve (outward (G.away up (G.legDart v i))) (legColumn i) 0
        (turnParam s)))
      (fun s => fderiv ℝ (G.starMap v)
        (turnCurve (outward (G.away up (G.legDart v i))) (legColumn i) 0 (turnParam s))
        (turnFraming (outward (G.away up (G.legDart v i))) 0 (turnParam s)))
      (outward (G.away up (G.legDart v i))) (col (Γ.edge (G.legDart v i))) =
      G.turnPiece up (G.legDart v i) (Icc (-7) 8) (col (Γ.edge (G.legDart v i))) := fun i => by
    refine curveFigureOn_eq_of_change himg _ fun s hs' => ?_
    obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_turnParam hs'
    refine ⟨?_, ⟨δ, ?_, ?_⟩, 1, one_pos, ?_⟩
    · rw [turnStrand, vert_legDart, legPosition_legDart hΓ]
    · cases G.away up (G.legDart v i) <;> simp [outward] <;> linarith
    · have hc : DifferentiableAt ℝ (G.turnStrand up (G.legDart v i)) (turnParam s) :=
        (differentiableAt_starMap_turn (G := G) hΓ up _
          (Ioo_subset_Icc_self (turnParam_values s).2.2)).comp _
          (((contDiff_turnCurve _ _).comp (contDiff_const.prodMk contDiff_id)).differentiable
            (by simp) _)
      rw [← (hc.hasDerivAt.scomp s hd).deriv]
      congr 1
      funext t
      rw [Function.comp_apply, turnStrand, vert_legDart, legPosition_legDart hΓ]
    · rw [one_smul, turnNormal, vert_legDart, legPosition_legDart hΓ]
  refine Prod.ext ?_ ?_
  · simp only [← hcurve, Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union, union_empty]
    ext z
    simp only [shapeFigure, curveFigure, curveFigureOn, mem_iUnion, mem_ofPred_eq]
  · simp only [shapeFigure, turnPiece, curveFigureOn, Prod.snd_sup, Prod.snd_iSup,
      iSup_eq_iUnion, iUnion_empty, sup_eq_union, empty_union]
    have hsq : ∀ c : Fin 2, (unitSquare.domRestrict fun q => G.starMap v (turnSquare c q)) =
        unitSquare.domRestrict fun q => G.vertexMap v (layerSquare (c == 1) q) := fun c => by
      funext q
      fin_cases c <;>
        rw [Set.domRestrict_apply, Set.domRestrict_apply,
          ← starMap_of_mem (G := G) (layerSquare_mem _ _).1] <;>
        refine congrArg _ ?_ <;>
        simp [turnSquare, couponSquare, layerSquare, layerHeight, outward, sub_eq_add_neg]
    change range (fun c : Fin 2 => (unitSquare.domRestrict fun q => G.starMap v (turnSquare c q),
      Arrow.mk ((towerColouring e g).coupon c))) = _
    rw [show (fun c : Fin 2 => (unitSquare.domRestrict fun q => G.starMap v (turnSquare c q),
        Arrow.mk ((towerColouring e g).coupon c))) = fun c =>
        (unitSquare.domRestrict fun q => G.vertexMap v (layerSquare (c == 1) q),
          ![Arrow.mk e, Arrow.mk g] c) from
      funext fun c => Prod.ext (hsq c) (arrow_towerColouring e g c)]
    ext z
    simp [Fin.exists_fin_two, eq_comm]

/-- **After all rings are cut the pieces are the turns of the towers in the stars.** -/
theorem layerFigure_sup_cut (hΓ : Γ.IsTrivalent) {ρ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hρ : ∀ q, (ρ q).1 = 3 / 8 + q.2.2 / 4 ∧ (ρ q).2.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧
      (ρ q).2.2 ∈ Ioo (-(1 / 4) : ℝ) (7 / 8))
    (hs : ContDiff ℝ ∞ ρ)
    (hring : ∀ y t, (t ≤ 1 / 2 ∨ 3 / 4 ≤ t) → ρ (1 / 2, y, t) = ringBox (1 / 2, y, t) ∧
      fderiv ℝ ρ (1 / 2, y, t) (1, 0, 0) =
        (1 / 16 : ℝ) • fderiv ℝ ringBox (1 / 2, y, t) (1, 0, 0))
    (e : ∀ v, 𝟙_ C ⟶ tensorList (endObjs (threeRow (fun i => col (Γ.edge (G.legDart v i)))
      fun i => G.away up (G.legDart v i))))
    (g : ∀ v, tensorList (endObjs (threeRow (fun i => col (Γ.edge (G.legDart v i)))
      fun i => G.away up (G.legDart v i))) ⟶ 𝟙_ C)
    {fe fg : V → Arrow C} (he : ∀ v, fe v = Arrow.mk (e v)) (hg : ∀ v, fg v = Arrow.mk (g v)) :
    G.layerFigure up false col fe ⊔ G.layerFigure up true col fg ⊔
        ⨆ j, (ringCutFigure (col ((Fintype.equivFin E).symm j))).map (G.edgeBox up ρ j) =
      ⨆ v, (shapeFigure (turnShape (fun i => col (Γ.edge (G.legDart v i)))
        (fun i => G.away up (G.legDart v i)) (fun i => outward (G.away up (G.legDart v i)))
        (e v) (g v) 0)).map (G.starMap v) := by
  have hT := fun v => map_shapeFigure_turnShape (G := G) (up := up) (col := col) hΓ v (e v) (g v)
  have hturn : ∀ d, G.turnPiece up d (Icc (-7) 8) (col (Γ.edge d)) =
      G.turnPiece up d (Icc (-7) 0) (col (Γ.edge d)) ⊔
        G.turnPiece up d (Icc 1 8) (col (Γ.edge d)) ⊔
          G.turnPiece up d (Icc 0 1) (col (Γ.edge d)) := fun d => by
    simp only [turnPiece, ← curveFigureOn_union]
    rw [union_right_comm, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  have hdarts : (⨆ v, ⨆ i, G.turnPiece up (G.legDart v i) (Icc (-7) 8)
      (col (Γ.edge (G.legDart v i)))) = ⨆ d, G.turnPiece up d (Icc (-7) 8) (col (Γ.edge d)) := by
    refine le_antisymm (iSup₂_le fun v i => le_iSup (fun d => G.turnPiece up d (Icc (-7) 8)
      (col (Γ.edge d))) _) (iSup_le fun d => ?_)
    obtain ⟨i, hi⟩ := exists_legDart (G := G) hΓ d
    refine le_iSup₂_of_le (Γ.vert d) i ?_
    rw [hi]
  have hboxes : (⨆ j, (ringCutFigure (col ((Fintype.equivFin E).symm j))).map (G.edgeBox up ρ j)) =
      ⨆ d, G.turnPiece up d (Icc 0 1) (col (Γ.edge d)) := by
    refine le_antisymm (iSup_le fun j => ?_) (iSup_le fun d => ?_)
    · obtain ⟨a, rfl⟩ := (Fintype.equivFin E).surjective j
      have key : ∀ top, (((arcFigure top 0 (1 / 2, 1 / 2) (1, 0) (-outward top) (col a)).map
          (squeeze top)).map (squeeze top)).map (G.edgeBox up ρ (Fintype.equivFin E a)) ≤
            ⨆ d, G.turnPiece up d (Icc 0 1) (col (Γ.edge d)) := fun top => by
        refine le_iSup_of_le (G.endDart a (top == up a)) ?_
        have : G.away up (G.endDart a (top == up a)) = !top := by
          rw [away, isHead_endDart, edge_endDart]
          cases top <;> cases up a <;> rfl
        rw [← map_cutArc_eq_turnPiece hρ hs hring hΓ this, edge_endDart]
      simp only [Equiv.symm_apply_apply, ringCutFigure, Figure.map_sup]
      exact sup_le (key false) (key true)
    · refine le_iSup_of_le (Fintype.equivFin E (Γ.edge d)) ?_
      rw [← map_cutArc_eq_turnPiece hρ hs hring hΓ (Bool.not_not (G.away up d)).symm]
      simp only [Equiv.symm_apply_apply, ringCutFigure, Figure.map_sup]
      cases G.away up d
      · exact le_sup_right
      · exact le_sup_left
  have hhalf : ∀ d probe, curveFigure (G.halfStrand d probe) (G.halfFraming d probe)
      (outward (bif probe then !G.away up d else G.away up d)) (col (Γ.edge d)) = _ :=
    fun d probe => curveFigure_half_eq_turnPiece hΓ up d probe _
  have hlayer : ∀ (probe : Bool) (f : V → Arrow C), G.layerFigure up probe col f =
      (⨆ d, G.turnPiece up d (bif probe then Icc 1 8 else Icc (-7) 0) (col (Γ.edge d))) ⊔
        (∅, range fun v =>
          (unitSquare.domRestrict fun q => G.vertexMap v (layerSquare probe q), f v)) :=
    fun probe f => by simp only [layerFigure, hhalf]
  rw [hlayer, hlayer, hboxes, iSup_congr hT, iSup_sup_eq, hdarts, iSup_congr hturn, iSup_sup_eq,
    iSup_sup_eq, cond_false, cond_true]
  have hsq2 : (⨆ v,
      ((∅, {(unitSquare.domRestrict fun q => G.vertexMap v (layerSquare false q), fe v),
      (unitSquare.domRestrict fun q => G.vertexMap v (layerSquare true q), fg v)}) : Figure C)) =
        (∅, range fun v =>
          (unitSquare.domRestrict fun q => G.vertexMap v (layerSquare false q), fe v)) ⊔
        (∅, range fun v =>
          (unitSquare.domRestrict fun q => G.vertexMap v (layerSquare true q), fg v)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_iSup]
    · ext z
      simp [Prod.snd_iSup, eq_comm, exists_or]
  simp only [← he, ← hg]
  rw [hsq2]
  ac_rfl

end ThickGraph

end LatticeConjectures.Skein
