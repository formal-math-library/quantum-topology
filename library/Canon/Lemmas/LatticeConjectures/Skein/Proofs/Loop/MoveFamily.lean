/-
A loop on the collar moved beside a state, as an isotopy.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MoveSeams
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MoveIndependent
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MovedEnd
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.LoopFraming
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.LoopResolved
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MoveState
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Straightened

/-!
# The isotopy that moves a loop beside a state

The stages of the moved loop are loose rings in the body inside the collar, and the first one is
the ring of the slab with its framing turned round. So the ring of the slab is isotopic to the
last stage, also beside the graph of a state, which avoids all stages.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.movedRing`: the data of a stage.
* `LatticeConjectures.Skein.ThickGraph.movedStages`: the points of all stages.

## Main results

* `LatticeConjectures.Skein.ThickGraph.movedStages_subset_collarBody`: they lie in the body.
* `LatticeConjectures.Skein.ThickGraph.isLoose_movedRing`: a stage is loose.
* `LatticeConjectures.Skein.ThickGraph.exists_isLooseIsotopic_movedRing`,
  `LatticeConjectures.Skein.ThickGraph.exists_isLooseIsotopic_unionGraph_movedRing`: the isotopy.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function Filter RibbonGraphB
  RibbonGraphB.Exists RibbonSkein Real
open scoped ContDiff Manifold Topology

universe v u u₁

noncomputable section

namespace LatticeConjectures.Skein

/-- Nearer to the middle of its rounded side a body reaches farther. -/
theorem sideReach_le_of_mem_uIcc {h a b : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hb : b ∈ uIcc 0 a) :
    sideReach h a ≤ sideReach h b := by
  have hsin : ∀ {c d : ℝ}, c ≤ d → d ≤ 0 → sin (turning c) ≤ sin (turning d) := fun {c d} hcd hd =>
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [(turning_mem_Icc c).1, pi_pos])
      (by rw [← turning_zero]; exact monotone_turning hd) (monotone_turning hcd)
  have hsq : b ^ 2 ≤ a ^ 2 ∧ sin (turning a) ≤ sin (turning b) := by
    rcases le_total a 0 with ha | ha
    · rw [uIcc_of_ge ha] at hb
      exact ⟨by nlinarith [hb.1, hb.2], hsin hb.1 hb.2⟩
    · rw [uIcc_of_le ha] at hb
      have h' := hsin (c := -a) (d := -b) (by linarith [hb.2]) (by linarith [hb.1])
      rw [turning_neg, turning_neg, sin_pi_sub, sin_pi_sub] at h'
      exact ⟨by nlinarith [hb.1, hb.2], h'⟩
  simp only [sideReach, roll]
  refine add_le_add le_rfl (strictMono_squash.monotone ?_)
  nlinarith [mul_le_mul_of_nonneg_left hsq.2 (height_pos hh).le, hsq.1]

/-- The lowering raises no height above `1`, and no higher one. -/
theorem loweredHeight_le (Y : ℝ) : loweredHeight Y ≤ max Y 1 := by
  rcases le_or_gt Y 1 with h | h
  · refine le_max_of_le_right ((strictMono_loweredHeight.monotone h).trans_eq ?_)
    rw [loweredHeight_of_ge le_rfl]
    norm_num
  · refine le_max_of_le_left ?_
    rw [loweredHeight_of_ge h.le]
    linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Stretching the framing of a ring by a positive factor does not change its figure. -/
theorem shapeFigure_ringShape_smul (X : C) (d : Bool) (f ν : ℝ → ℝ × ℝ × ℝ) {c : ℝ} (hc : 0 < c) :
    shapeFigure (ringShape X d f fun s => c • ν s) = shapeFigure (ringShape X d f ν) := by
  refine Prod.ext ?_ rfl
  ext z
  simp only [shapeFigure, ringShape, mem_ofPred_eq]
  constructor
  · rintro ⟨r, s, hs, a, ha, b, hb, e, rfl⟩
    exact ⟨r, s, hs, a, ha, b * c, mul_pos hb hc, e, by rw [smul_smul]⟩
  · rintro ⟨r, s, hs, a, ha, b, hb, e, rfl⟩
    refine ⟨r, s, hs, a, ha, b / c, div_pos hb hc, e, ?_⟩
    rw [smul_smul, div_mul_cancel₀ b hc.ne']

namespace ThickGraph

variable {D : Type u₁} [Fintype D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {P : Type*} (G : ThickGraph Γ) (L : PlaquetteCurves Γ P)

/-- The data of the moved loop of a plaquette at a stage. -/
def movedRing (X : C) (d : Bool) (p : P) (s : ℝ) : Shape C :=
  ringShape X d (fun u => G.movedLoop L p s (loopPeriod L p * u))
    fun u => G.movedFraming L p s (loopPeriod L p * u)

/-- The points of all stages of the moved loop. -/
def movedStages (p : P) : Set (ℝ × ℝ × ℝ) :=
  image2 (G.movedLoop L p) (Icc 0 1) univ

variable {G L}

/-- A chord at a stage lies in the body. -/
theorem chordMove_mem_bodyVertexDom {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (x : Γ.SidePoint L.mid L.corner) {w : ℝ} (hw : w ∈ Icc (-2 : ℝ) 2) :
    G.chordMove L s x w ∈ bodyVertexDom (5 / 8) := by
  have hh : (5 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hp := chordCoord_mem (G := G) x (q := (w, 1 / 2, 0)) (by norm_num) (by norm_num)
  set p := G.chordCoord L x (w, 1 / 2, 0)
  have hspread : bodySpread (5 / 8) = 0 := by
    rw [bodySpread_eq (by constructor <;> norm_num)]
    norm_num
  have hX : p.1 ∈ Ioo (-(15 / 8) : ℝ) (15 / 8) := by
    have h := abs_le.1 (abs_arch_fst_sub_le (G.chordMiddle L x) (G.chordRadius L x 0)
      (G.chordSlope L x) w)
    have ha := G.pointAcross_mem x
    have hb := G.pointAcross_mem (L.chord x)
    rcases abs_cases (G.chordRadius L x 0) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h <;>
      simp only [chordMiddle, chordRadius, mul_zero, add_zero] at h <;> constructor <;>
      simp only [p, chordCoord, chordMiddle, chordRadius, mul_zero, add_zero] <;>
      linarith [h.1, h.2, ha.1, ha.2, hb.1, hb.2]
  have hX1 : (G.chordMove L 1 x w).1 ∈ Ioo (-(15 / 8) : ℝ) (15 / 8) := by
    have hbig : ∀ {u : ℝ}, u ∈ Ioo (-(3 / 2) : ℝ) (3 / 2) → u ∈ Ioo (-(15 / 8) : ℝ) (15 / 8) :=
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
    rcases G.chordMove_one_cases L x w with ⟨X, hX, Y, -, e⟩ | ⟨q, -, -, e⟩ <;> rw [e]
    · exact hbig (bodySlot_mem_chart _ hX)
    · exact hbig (laneX_mem q _)
  have hY : 0 < p.2.1 := by
    simp only [p, chordCoord]
    linarith [(squash_mem_Ioo (arch (G.chordMiddle L x) (G.chordRadius L x 0)
      (G.chordSlope L x) w).2).1]
  have hz : |(G.chordMove L s x w).2.2| ≤ 1 / 2 := by
    have hf := flattening_mem p.2.1
    have h0 : 0 ≤ 1 - s * flattening p.2.1 := by nlinarith [hs.1, hs.2, hf.1, hf.2]
    change |p.2.2 * (1 - s * flattening p.2.1)| ≤ 1 / 2
    rw [abs_mul, abs_of_nonneg h0, (chordCoord_facts (G := G) x w).1, abs_div, abs_two]
    rcases sheetSign_cases x with e | e <;> rw [e] <;> norm_num <;>
      nlinarith [mul_nonneg hs.1 (show 0 ≤ flattening p.2.1 by linarith [hf.1])]
  obtain ⟨a, ha, hae⟩ := exists_sideHeight_eq hh (z := (G.chordMove L s x w).2.2)
    ⟨by linarith [(abs_le.1 hz).1], by linarith [(abs_le.1 hz).2]⟩
  refine ⟨?_, ?_, a, ha, hae.symm, ?_⟩
  · rw [bodyWidth, hspread, add_zero, show (G.chordMove L s x w).1 =
      p.1 + s * ((G.chordMove L 1 x w).1 - p.1) by simp [chordMove, p]]
    exact blend_mem_Ioo hs hX hX1
  · rw [bodyBottom, hspread]
    have hl : ∀ q : Γ.SidePoint L.mid L.corner, 0 ≤ liftEnd L q p.2.1 := fun q => by
      unfold liftEnd
      split_ifs
      · have h := strictMono_loweredHeight.monotone hY.le
        rwa [loweredHeight_of_le (by norm_num)] at h
      · exact hY.le
    have hk := endShare_mem w
    have hc : 0 ≤ chordLift L x w p.2.1 :=
      add_nonneg (mul_nonneg (sub_nonneg.2 hk.2) (hl x)) (mul_nonneg hk.1 (hl (L.chord x)))
    change -(3 / 4 + 0) < p.2.1 + s * (chordLift L x w p.2.1 - p.2.1)
    nlinarith [hs.1, hs.2, mul_nonneg hs.1 hc, mul_nonneg (sub_nonneg.2 hs.2) hY.le]
  · refine (chordMove_snd_le x hw hs).trans_lt ?_
    have h₃ : (3 : ℝ) ≤ (roll (height (5 / 8)) a).1 := by
      have := le_roll_fst (height_pos hh).le a
      nlinarith [ha.1, ha.2]
    simp only [sideReach]
    linarith [strictMono_squash (by norm_num : (2 : ℝ) < 3), strictMono_squash.monotone h₃]

/-- A roll at a stage lies in the body. -/
theorem rollMove_mem_bodyVertexDom {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = true) (w : ℝ) :
    G.rollMove L s y w ∈ bodyVertexDom (5 / 8) := by
  have hh : (5 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hh' : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hspread : bodySpread (5 / 8) = 0 := by
    rw [bodySpread_eq (by constructor <;> norm_num)]
    norm_num
  have hp := cornerCoord_eq (G := G) y (w, 1 / 2, 0)
  set b := sheetSign y * rollTime w
  dsimp only at hp
  have hz := abs_le.1 (abs_sideHeight_le hh' b)
  obtain ⟨b', hb', hbe⟩ : ∃ b' ∈ uIcc 0 b, sideHeight (1 / 2) b' =
      sideHeight (1 / 2) b * (1 - s) := by
    have h0 : sideHeight (1 / 2) 0 = 0 := by
      simp [sideHeight, roll, turning_zero, squash_zero]
    refine intermediate_value_uIcc (continuous_side _).1.continuousOn ?_
    rw [h0, mem_uIcc]
    rcases le_total 0 (sideHeight (1 / 2) b) with h | h
    · exact Or.inl ⟨mul_nonneg h (sub_nonneg.2 hs.2), mul_le_of_le_one_right h (by linarith [hs.1])⟩
    · exact Or.inr ⟨by nlinarith [hs.1], mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.2 hs.2)⟩
  have hz' := abs_le.1 (abs_sideHeight_le hh' b')
  obtain ⟨a, ha, hae⟩ := exists_sideHeight_eq hh (z := sideHeight (1 / 2) b')
    ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  have hreach : max (sideReach (1 / 2) b) 1 < sideReach (5 / 8) a :=
    max_lt ((sideReach_le_of_mem_uIcc hh' hb').trans_lt
      (sideReach_lt hh' hh (by norm_num) hae.symm))
      (lt_trans (by norm_num) (five_quarters_lt_sideReach hh (Ioo_subset_Icc_self ha)))
  have hY : 0 ≤ sideReach (1 / 2) b := by
    simp only [sideReach]
    linarith [(squash_mem_Ioo (roll (height (1 / 2)) b).1).1]
  refine ⟨?_, ?_, a, ha, ?_, ?_⟩
  · rw [bodyWidth, hspread, add_zero]
    simp only [rollMove, hp]
    refine blend_mem_Ioo hs ?_ ?_
    · have h := G.pointAcross_mem y
      simp only [placeAt, mul_zero, add_zero]
      constructor <;> linarith [h.1, h.2]
    · have h := cornerSlot_mem_core (G := G) hy (z := sideHeight (1 / 2) b)
        (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      constructor <;> linarith [h.1, h.2]
  · rw [bodyBottom, hspread]
    simp only [rollMove, hp]
    have h := strictMono_loweredHeight.monotone hY
    rw [loweredHeight_of_le (by norm_num)] at h
    nlinarith [hs.1, hs.2, mul_nonneg hs.1 h, mul_nonneg (sub_nonneg.2 hs.2) hY]
  · simp only [rollMove, hp]
    exact hbe.symm.trans hae.symm
  · simp only [rollMove, hp]
    refine lt_of_le_of_lt ?_ hreach
    have h₁ := loweredHeight_le (sideReach (1 / 2) b)
    have h₂ := le_max_left (sideReach (1 / 2) b) 1
    nlinarith [mul_nonneg hs.1 (sub_nonneg.2 h₁), mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h₂)]

/-- The piece along an edge at a stage lies in the body. -/
theorem bandMove_mem_bodyBandDom {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = false) {w : ℝ} (hw : w ∈ window) :
    G.bandMove L s y w ∈ bodyBandDom (5 / 8) := by
  have hspread : bodySpread (5 / 8) = 0 := by
    rw [bodySpread_eq (by constructor <;> norm_num)]
    norm_num
  refine ⟨(bandMove_mem (G := G) hs hy hw).1, ?_, ?_⟩
  · have h := abs_lt.1 (G.abs_pointAcross_sub_lt hy)
    have hu := laneU_mem_Ioo (G := G) hy
    rw [bodyBreadth, hspread, add_zero]
    refine blend_mem_Ioo hs ?_ ⟨?_, ?_⟩
    · simp only [edgeCoord, placeAt, mul_zero, add_zero]
      split_ifs <;> constructor <;> linarith [h.1, h.2]
    · simp only [laneU] at hu; linarith [hu.1]
    · simp only [laneU] at hu; linarith [hu.2]
  · change (G.edgeCoord L y (w, 1 / 2, 0)).2.2 * (1 - s) ∈ _
    simp only [edgeCoord]
    rcases sheetSign_cases y with e | e <;> rw [e] <;> constructor <;> linarith [hs.1, hs.2]

/-- The stages lie in the body inside the collar. -/
theorem movedStages_subset_collarBody (p : P) : G.movedStages L p ⊆ G.collarBody := by
  rintro _ ⟨s, hs, θ, -, rfl⟩
  have hm := loopOffset_mem θ
  simp only [movedLoop]
  split_ifs with h₁ h₂
  · exact Or.inl (mem_iUnion.2 ⟨_, mem_image_of_mem _
      (chordMove_mem_bodyVertexDom hs _ ⟨hm.1, h₁.le⟩)⟩)
  · exact Or.inl (mem_iUnion.2 ⟨_, mem_image_of_mem _ (rollMove_mem_bodyVertexDom hs h₂ _)⟩)
  · exact Or.inr (mem_iUnion.2 ⟨_, mem_image_of_mem _ (bandMove_mem_bodyBandDom hs
      (by simpa using h₂) ⟨by linarith [not_lt.1 h₁], by linarith [hm.2]⟩)⟩)

/-- Near a time one piece gives the moved loop, and it gives the framing at the time. -/
theorem movedLoop_cases (p : P) (θ : ℝ) :
    (loopOffset θ ≤ 2 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (G.movedLoop L p s =ᶠ[𝓝 θ] fun u => G.vertexMap (Γ.vert (loopPoint L p (loopIndex θ)).1)
        (G.chordMove L s (loopPoint L p (loopIndex θ)) (u - loopIndex θ * (41 / 10)))) ∧
      G.movedFraming L p s θ = fderiv ℝ (G.vertexMap (Γ.vert (loopPoint L p (loopIndex θ)).1))
        (G.chordMove L s (loopPoint L p (loopIndex θ)) (loopOffset θ))
        (G.chordTurn L s (loopPoint L p (loopIndex θ)) (loopOffset θ))) ∨
    (loopOffset θ ∈ Ioo (2 : ℝ) (21 / 10) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (G.movedLoop L p s =ᶠ[𝓝 θ] fun u => G.gapMove L (L.chord (loopPoint L p (loopIndex θ))) s
        (u - loopIndex θ * (41 / 10))) ∧
      G.movedFraming L p s θ =
        G.gapTurn L (L.chord (loopPoint L p (loopIndex θ))) s (loopOffset θ)) := by
  rcases loopGlue_eventually p (A := fun x s w => G.vertexMap (Γ.vert x.1) (G.chordMove L s x w))
      (B := G.gapMove L) (movedLoop_eq p) (fun x s hs w hw => (gapMove_before x hs hw).1)
      (fun y s hs w hw => (gapMove_after y hs hw).1) θ with ⟨h, e⟩ | ⟨h, e⟩ <;>
    rcases loopGlue_eventually p (A := fun x s w => fderiv ℝ (G.vertexMap (Γ.vert x.1))
        (G.chordMove L s x w) (G.chordTurn L s x w)) (B := G.gapTurn L) (movedFraming_eq p)
      (fun x s hs w hw => (gapMove_before x hs hw).2)
      (fun y s hs w hw => (gapMove_after y hs hw).2) θ with ⟨h', e'⟩ | ⟨h', e'⟩
  · exact Or.inl ⟨h, fun s hs => ⟨e.mono fun u hu => hu s hs, e'.self_of_nhds s hs⟩⟩
  · exact absurd h'.1 (not_lt.2 h)
  · exact absurd h.1 (not_lt.2 h')
  · exact Or.inr ⟨h, fun s hs => ⟨e.mono fun u hu => hu s hs, e'.self_of_nhds s hs⟩⟩

/-- A chart carries an independent velocity and framing to independent ones. -/
theorem linearIndependent_chart {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {N : Set (ℝ × ℝ × ℝ)}
    (hN : IsOpen N) (hm : IsPositiveMap m N) {γ f : ℝ → ℝ × ℝ × ℝ} {v n : ℝ × ℝ × ℝ} {θ k c : ℝ}
    (hγ : HasDerivAt γ v (θ - k)) (hmem : γ (θ - k) ∈ N) (hf : f =ᶠ[𝓝 θ] fun u => m (γ (u - k)))
    (hc : c ≠ 0) (hli : LinearIndependent ℝ ![v, n]) :
    LinearIndependent ℝ ![c • deriv f θ, fderiv ℝ m (γ (θ - k)) n] := by
  have hd := (((hm.contDiffOn.contDiffAt (hN.mem_nhds hmem)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (θ - k) hγ rfl).comp_sub_const θ k
  rw [hf.deriv_eq, show deriv (fun u => m (γ (u - k))) θ = fderiv ℝ m (γ (θ - k)) v from
    hd.deriv]
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  rw [smul_smul, ← map_smul, ← map_smul, ← map_add] at hab
  obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.1 hli (a * c) b
    (injective_of_det3_pos _ (hm.det_pos _ hmem) (hab.trans (map_zero _).symm))
  exact ⟨(mul_eq_zero.1 h₁).resolve_right hc, h₂⟩

/-- The framing of a stage is transversal. -/
theorem linearIndependent_movedFraming (p : P) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (θ : ℝ) {c : ℝ}
    (hc : c ≠ 0) :
    LinearIndependent ℝ ![c • deriv (G.movedLoop L p s) θ, G.movedFraming L p s θ] := by
  have hoff : θ - (loopIndex θ : ℝ) * (41 / 10) = loopOffset θ := rfl
  rcases movedLoop_cases (G := G) (L := L) p θ with ⟨-, h⟩ | ⟨hw, h⟩
  · obtain ⟨he, hν⟩ := h s hs
    obtain ⟨v, hv, hli⟩ := exists_hasDerivAt_chordMove (G := G)
      (loopPoint L p (loopIndex θ)) (w := loopOffset θ) hs
    rw [hν, ← hoff]
    exact linearIndependent_chart isOpen_vertexDom (G.vertexMap_positive _) (hoff ▸ hv)
      (chordMove_mem hs _ _) he hc (hoff.symm ▸ hli)
  · obtain ⟨he, hν⟩ := h s hs
    have hwin : loopOffset θ ∈ window := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    set y := L.chord (loopPoint L p (loopIndex θ))
    rw [hν, ← hoff]
    unfold gapMove at he
    unfold gapTurn
    rcases Bool.eq_false_or_eq_true y.2.1 with hy | hy <;>
      simp only [hy, if_true, Bool.false_eq_true, if_false] at he ⊢
    · obtain ⟨v, hv, hli⟩ := exists_hasDerivAt_rollMove (G := G) (y := y)
        (isExit_chord_loopPoint p _) hwin hs
      exact linearIndependent_chart isOpen_vertexDom (G.vertexMap_positive _) (hoff ▸ hv)
        (rollMove_mem hs _ hy _) he hc hli
    · obtain ⟨v, hv, hli⟩ := exists_hasDerivAt_bandMove (G := G) y hwin hs
      exact linearIndependent_chart isOpen_bandDom (G.bandMap_positive _) (hoff ▸ hv)
        (bandMove_mem (G := G) hs hy (hoff.symm ▸ hwin)) he hc hli

/-- **A stage of the moved loop is loose.** -/
theorem isLoose_movedRing (X : C) (d : Bool) (p : P) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (G.movedRing L X d p s).IsLoose := by
  have hin : ContDiff ℝ ∞ fun u : ℝ => ((0 : ℝ), loopPeriod L p * u) :=
    contDiff_const.prodMk (contDiff_const.mul contDiff_id)
  have hT := loopPeriod_pos (L := L) p
  refine isLoose_ringShape X d
    ((contDiff_movedLoop (G := G) p (σ := fun _ => s) contDiff_const fun _ => hs).comp hin)
    ((contDiff_movedFraming (G := G) p (σ := fun _ => s) contDiff_const fun _ => hs).comp hin)
    (fun u => ?_) (fun u => ?_) (fun u _ => ?_) (fun u hu u' hu' h => ?_)
  · simp only [mul_add, mul_one]
    exact (periodic_movedLoop p s).1 _
  · simp only [mul_add, mul_one]
    exact (periodic_movedLoop p s).2 _
  · rw [show deriv (fun u => G.movedLoop L p s (loopPeriod L p * u)) u =
      loopPeriod L p • deriv (G.movedLoop L p s) (loopPeriod L p * u) from
        deriv_comp_mul_left _ _ _]
    exact linearIndependent_movedFraming p hs _ hT.ne'
  · obtain ⟨-, -, m, hm⟩ := (collarTube_eq_iff (G := G)
      (q := (loopPeriod L p * u, 1 / 2, 0)) (q' := (loopPeriod L p * u', 1 / 2, 0))
      ⟨trivial, by norm_num, by norm_num⟩ ⟨trivial, by norm_num, by norm_num⟩).1
      (collarTube_eq_of_movedLoop_eq hs h)
    dsimp only at hm
    have hm' : u' = u + m := mul_left_cancel₀ hT.ne' (by rw [hm]; ring)
    have l₁ : (-1 : ℤ) ≤ m := by exact_mod_cast (show (-1 : ℝ) ≤ m by linarith [hu.2, hu'.1])
    have l₂ : m ≤ 1 := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith [hu.1, hu'.2])
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · exact Or.inr (by rw [hm']; norm_num)
    · exact Or.inl (by rw [hm']; norm_num)
    · exact Or.inr (by rw [hm']; norm_num)

/-- **At the start the framing is that across the collar turned round.** -/
theorem movedFraming_zero (p : P) (θ : ℝ) :
    G.movedFraming L p 0 θ = fderiv ℝ (G.collarTube L p) (θ, 1 / 2, 0) (0, 0, -1) := by
  have hq : ((θ, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ collarDom := ⟨trivial, by norm_num, by norm_num⟩
  have hd := ((isPositiveAt_collarTube (G := G) (L := L) p hq).1.differentiableAt
    (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun u : ℝ => ((θ, 1 / 2, -u) : ℝ × ℝ × ℝ)) (0, 0, -1) 0 :=
    (hasDerivAt_const ..).prodMk ((hasDerivAt_const ..).prodMk (hasDerivAt_id 0).neg)
  have d₁ := hd.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hline (by simp)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hev := hline.continuousAt.tendsto
  rw [show ((θ, 1 / 2, -(0 : ℝ)) : ℝ × ℝ × ℝ) = (θ, 1 / 2, 0) by simp] at hev
  have hW : ∀ x : Γ.SidePoint L.mid L.corner,
      HasDerivAt (fun u : ℝ => sheetSign x * G.collarWidth L * -u)
        (-(sheetSign x * G.collarWidth L)) 0 := fun x => by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.const_mul (sheetSign x * G.collarWidth L)
  have key : ∀ {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {N : Set (ℝ × ℝ × ℝ)} {g : ℝ → ℝ × ℝ × ℝ}
      {v a : ℝ × ℝ × ℝ}, IsOpen N → IsPositiveMap m N → g 0 = a → a ∈ N → HasDerivAt g v 0 →
      (∀ᶠ u in 𝓝 (0 : ℝ), G.collarTube L p (θ, 1 / 2, -u) = m (g u)) →
      fderiv ℝ (G.collarTube L p) (θ, 1 / 2, 0) (0, 0, -1) = fderiv ℝ m a v := by
    intro m N g v a hN hm ha hmem hg he
    exact d₁.unique (((((hm.contDiffOn.contDiffAt (hN.mem_nhds hmem)).differentiableAt
      (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq (x := (0 : ℝ)) hg ha.symm).congr_of_eventuallyEq
        he)
  rcases movedLoop_cases (G := G) (L := L) p θ with ⟨hle, h⟩ | ⟨hw, h⟩ <;>
    rcases collarTube_eventuallyEq (G := G) (L := L) p hq with ⟨hle', he⟩ | ⟨hw', he⟩
  · obtain ⟨-, hν⟩ := h 0 h0
    rw [hν]
    set x := loopPoint L p (loopIndex θ)
    set w := loopOffset θ with hwdef
    refine (key (g := fun u => G.chordCoord L x (w, 1 / 2, -u)) isOpen_vertexDom
      (G.vertexMap_positive (Γ.vert x.1)) ?_ (chordMove_mem h0 x w) ?_ ?_).symm
    · simp [chordMove_zero]
    · have hrad : HasDerivAt (fun u : ℝ => G.chordRadius L x (-u))
          (-(sheetSign x * G.collarWidth L)) 0 := by
        simpa [chordRadius] using (hW x).const_add
          ((G.pointAcross (L.chord x) - G.pointAcross x) / 2)
      dsimp only [chordCoord]
      refine (HasDerivAt.prodMk ((hrad.mul_const (cos (turning w))).const_sub (G.chordMiddle L x))
        (HasDerivAt.prodMk (HasDerivAt.const_add 1 ((hasDerivAt_squash _).comp (0 : ℝ)
          (((hrad.const_mul (G.chordSlope L x)).mul_const (sin (turning w))).const_sub
            (w ^ 2 - 2)))) (hasDerivAt_const ..))).congr_deriv ?_
      simp [chordTurn, bodyFactor, arch]
    · filter_upwards [hev.eventually he] with u hu
      rw [hu]
      rfl
  · exact absurd hw'.1 (not_lt.2 hle)
  · exact absurd hw.1 (not_lt.2 hle')
  · obtain ⟨-, hν⟩ := h 0 h0
    have hwin : loopOffset θ ∈ window := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    rw [hν]
    set y := L.chord (loopPoint L p (loopIndex θ)) with hydef
    set w := loopOffset θ with hwdef
    unfold gapTurn
    rcases Bool.eq_false_or_eq_true y.2.1 with hy | hy <;>
      simp only [hy, if_true, Bool.false_eq_true, if_false]
    · refine (key (g := fun u => G.cornerCoord L y (w, 1 / 2, -u)) isOpen_vertexDom
        (G.vertexMap_positive (Γ.vert y.1)) ?_ (rollMove_mem h0 y hy w) ?_ ?_).symm
      · simp [rollMove_zero]
      · dsimp only [cornerCoord, placeAt]
        refine (((hW y).const_add (G.pointAcross y)).prodMk
          (hasDerivAt_const (x := (0 : ℝ)) ..)).congr_deriv ?_
        simp [rollTurn, bodyFactor, Prod.ext_iff]
      · filter_upwards [hev.eventually he] with u hu
        rw [hu, gapPiece, if_pos hy]
        rfl
    · refine (key (g := fun u => G.edgeCoord L y (w, 1 / 2, -u)) isOpen_bandDom
        (G.bandMap_positive (Γ.edge y.1)) ?_ (bandMove_mem (G := G) h0 hy hwin) ?_ ?_).symm
      · simp [bandMove_zero]
      · dsimp only [edgeCoord, placeAt]
        refine ((hasDerivAt_const ..).prodMk ((((hW y).const_add (G.pointAcross y)).sub_const
          (legPosition Γ G.base y.1)).const_mul _ |>.prodMk (hasDerivAt_const ..))).congr_deriv ?_
        simp only [bandTurn, bandFactor, bodyFactor]
        split_ifs <;> simp
      · filter_upwards [hev.eventually he] with u hu
        rw [hu, gapPiece, if_neg (by simp [hy])]
        rfl

/-- The stages begin on the ring of the slab. -/
theorem slabTube_mem_movedStages (p : P) {q : ℝ × ℝ × ℝ} (hq : planarNorm q = 2)
    (hw : q.2.2 = 0) : G.slabTube L p q ∈ G.movedStages L p :=
  ⟨0, left_mem_Icc.2 zero_le_one, loopPeriod L p / (2 * π) * Complex.arg (planarPoint q),
    mem_univ _, by rw [movedLoop_zero, slabTube, hq, hw]; norm_num⟩

section Isotopy

variable {T : InManifold C spaceManifoldOrientation}

/-- **The ring of a slab is isotopic to the moved loop**, within its stages. -/
theorem exists_isLooseIsotopic_movedRing (X : C) (d : Bool) (p : P)
    (hT : T.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (G.slabTube L p)
      (shapeFigure (slabRing X d 2 0))) :
    ∃ T' : InManifold C spaceManifoldOrientation,
      T'.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure (G.movedRing L X d p 1)) ∧
      IsLooseIsotopic (G.movedStages L p) T T' := by
  have hopen : IsOpen {q ∈ slabWide | 1 / 2 < planarNorm q} :=
    ((isOpen_lt continuous_planarNorm continuous_const).inter
      (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))).inter
      (isOpen_lt continuous_const continuous_planarNorm)
  have hψ := (isPositiveMap_slabTube (G := G) (L := L) p).isSpaceChart hopen
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hring : ∀ q : ℝ × ℝ × ℝ, planarNorm q = 2 → q.2.2 = 0 →
      q ∈ {q ∈ slabWide | 1 / 2 < planarNorm q} ∧ G.slabTube L p q ∈ G.movedStages L p := by
    intro q hq hw
    exact ⟨⟨⟨by rw [hq]; norm_num, by rw [hw]; norm_num⟩, by rw [hq]; norm_num⟩,
      slabTube_mem_movedStages p hq hw⟩
  have hsub : shapePoints (framedRing X d 2 0 π) ⊆ {q ∈ slabWide | 1 / 2 < planarNorm q} := by
    rw [shapePoints_framedRing X d two_pos]
    exact fun q hq => (hring q hq.1 hq.2).1
  obtain ⟨T₁, hT₁⟩ := exists_looseGraph hψ (isLoose_framedRing X d two_pos 0 π) hsub
  obtain ⟨T', hT'⟩ := exists_looseGraph (C := C) isSpaceChart_id
    (isLoose_movedRing (G := G) (L := L) X d p h1) (subset_univ _)
  refine ⟨T', hT', .trans _ T₁ _ (.rel _ _ (isLooseMove_tilt hψ X d two_pos hring
    0 π hT hT₁)) (.rel _ _ ?_)⟩
  have hin : ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.1, loopPeriod L p * z.2) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hI : ∀ t, smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothTransition.nonneg t, smoothTransition.le_one t⟩
  refine (isLooseMove_ring isSpaceChart_id (X := X) (d := d)
    (F := fun z => G.movedLoop L p (smoothTransition z.1) (loopPeriod L p * z.2))
    (ν := fun z => G.movedFraming L p (smoothTransition z.1) (loopPeriod L p * z.2))
    ((contDiff_movedLoop p smoothTransition.contDiff hI).comp hin)
    ((contDiff_movedFraming p smoothTransition.contDiff hI).comp hin)
    (fun t => ((isLoose_movedRing (G := G) X d p (hI t)).annular_periodic (0 : Fin 1) rfl).1)
    (fun t => ((isLoose_movedRing (G := G) X d p (hI t)).annular_periodic (0 : Fin 1) rfl).2)
    (fun t _ => (isLoose_movedRing (G := G) X d p (hI t)).framing_independent (0 : Fin 1))
    (fun t _ u hu u' hu' h => ((isLoose_movedRing (G := G) X d p (hI t)).strand_injective
      (0 : Fin 1) (0 : Fin 1) u hu u' hu' h).2.imp_right And.right)
    (K := G.movedStages L p) (fun t _ u _ => mem_image2_of_mem (hI t) (mem_univ _))
    (subset_univ _) ?_ (by simp only [smoothTransition.one]; exact hT')).mono (by rw [image_id])
  rw [hT₁]
  have hmove : shapeFigure ((framedRing X d 2 0 π).move (G.slabTube L p)) =
      shapeFigure (G.movedRing L X d p 0) := by
    have e : (framedRing X d 2 0 π).move (G.slabTube L p) = ringShape X d
        (fun u => G.movedLoop L p 0 (loopPeriod L p * u))
        fun u => (2 / 3 : ℝ) • G.movedFraming L p 0 (loopPeriod L p * u) := by
      have e₁ : (fun u => G.slabTube L p (ringStrand 2 0 u)) =
          fun u => G.movedLoop L p 0 (loopPeriod L p * u) := funext fun u => by
        rw [slabTube_ringStrand p two_pos, movedLoop_zero]
        norm_num
      have e₂ : (fun u => fderiv ℝ (G.slabTube L p) (ringStrand 2 0 u) (ringFraming π u)) =
          fun u => (2 / 3 : ℝ) • G.movedFraming L p 0 (loopPeriod L p * u) := funext fun u => by
        rw [fderiv_slabTube_ringFraming p (by constructor <;> norm_num)
          (by constructor <;> norm_num), movedFraming_zero, ← map_smul]
        norm_num
      have e₀ : (framedRing X d 2 0 π).move (G.slabTube L p) = ringShape X d
          (fun u => G.slabTube L p (ringStrand 2 0 u))
          fun u => fderiv ℝ (G.slabTube L p) (ringStrand 2 0 u) (ringFraming π u) :=
        congrArg (Shape.mk (annulusGraph d) ⟨fun _ => X, fun c => Fin.elim0 c⟩ _ _)
          (funext fun c => Fin.elim0 c)
      rw [e₀, e₁, e₂]
    rw [e, shapeFigure_ringShape_smul X d _ _ (by norm_num)]
    rfl
  simp only [smoothTransition.zero]
  change _ = Figure.image _ id (shapeFigure (G.movedRing L X d p 0))
  rw [← hmove]
  exact (image_shapeFigure_move_eq (isLoose_framedRing X d two_pos 0 π)
    (fun _ _ => mdifferentiableAt_id)
    (fun q hq => ((isPositiveAt_slabTube p (hsub hq).1 (hsub hq).2).1.differentiableAt (by simp)))
    fun q _ => .rfl).symm

/-- **The ring of a slab beside a state** is isotopic within the body to the moved loop beside
it, which has loose data in the core. -/
theorem exists_isLooseIsotopic_unionGraph_movedRing [Fintype V] [Fintype E]
    {hΓ : Γ.IsTrivalent} {up : E → Bool} {col : E → C} {φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v}
    {T₀ : InManifold C spaceManifoldOrientation}
    (hT₀ : IsSpaceShape G.core T₀ (G.stateShape hΓ up col φ)) (X : C) (d : Bool) (p : P)
    (hT : T.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (G.slabTube L p)
      (shapeFigure (slabRing X d 2 0))) :
    ∃ T' : InManifold C spaceManifoldOrientation,
      IsSpaceShape G.core (unionGraph T₀ T')
        (unionShape (G.stateShape hΓ up col φ) (G.movedRing L X d p 1)) ∧
      IsLooseIsotopic G.collarBody (unionGraph T₀ T) (unionGraph T₀ T') := by
  obtain ⟨T', hT', h⟩ := exists_isLooseIsotopic_movedRing X d p hT
  have hsupp : T₀.support = shapePoints (G.stateShape hΓ up col φ) := by
    rw [support_of_figure_eq hT₀.figure_eq, image_id]
  have hoff : G.movedStages L p ⊆ G.collarBody \ T₀.support := fun x hx => by
    refine ⟨movedStages_subset_collarBody p hx, ?_⟩
    obtain ⟨s, hs, θ, -, rfl⟩ := hx
    rw [hsupp]
    exact movedLoop_notMem_stateShape p hs θ
  have hsub : T.support ⊆ G.movedStages L p := by
    rw [support_of_figure_eq hT, shapePoints_framedRing X d two_pos]
    rintro _ ⟨q, ⟨hq, hw⟩, rfl⟩
    exact slabTube_mem_movedStages p hq hw
  have hbody : T₀.support ⊆ G.collarBody :=
    hsupp ▸ hT₀.subset.trans (core_subset_bodyAt (by constructor <;> norm_num))
  have hcore : shapePoints (G.movedRing L X d p 1) ⊆ G.core := by
    rw [movedRing, shapePoints_ringShape]
    rintro _ ⟨u, -, rfl⟩
    exact image_movedLoop_one_subset_core p (mem_range_self _)
  obtain ⟨h₁, h₂⟩ := isLooseIsotopic_unionShape hT₀
    ⟨isLoose_movedRing X d p (right_mem_Icc.2 zero_le_one), hcore, hT'⟩
    (hsub.trans hoff) hbody (h.mono hoff)
  exact ⟨T', h₂, h₁⟩

end Isotopy

end ThickGraph

end LatticeConjectures.Skein
