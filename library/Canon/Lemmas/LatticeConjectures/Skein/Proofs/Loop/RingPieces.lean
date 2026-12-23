/-
The moved loop and a state cut at the levels of the boxes of the vertices.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.CutFigures
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MoveFamily
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackRows
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.StateBoxes

/-!
# The moved loop and a state at the levels of the stacks

At the end of the move the figure of the loop is that of its curve on any period. It is cut at
the times at which the ends of the chords are at the height `61 / 64` of the stack and at a height
`top` of the top of the box: below, the chords with their ends, above, the caps round the corners,
the legs and the lanes over the edges. A state is cut at the same top into its coupons with their
legs and the middle lines over the edges.

## Main results

* `LatticeConjectures.Skein.ThickGraph.loopArc_le`: an arc depends only on the times modulo the
  period.
* `LatticeConjectures.Skein.ThickGraph.shapeFigure_movedRing`: the ring is the arc of all times.
* `LatticeConjectures.Skein.ThickGraph.loopArc_univ_eq`: the loop cut at the two levels.
* `LatticeConjectures.Skein.ThickGraph.shapeFigure_stateShape_cut`: the state cut at the top.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB Real
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

/-- The times of the ends of chords keep the order of the heights. -/
theorem crossTime_le_crossTime {Y Y' : ℝ} (hY : Y ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hY' : Y' ∈ Icc (1 / 2 : ℝ) (3 / 2)) (h : Y ≤ Y') : crossTime Y ≤ crossTime Y' := by
  obtain ⟨e, h1, -⟩ := crossTime_spec hY
  have := (legHeight_le_iff hY').1 (e.le.trans h)
  rwa [abs_of_nonneg (by linarith)] at this

namespace ThickGraph

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {G : ThickGraph Γ} {L : PlaquetteCurves Γ P} {C : Type w} [Category.{v} C]

variable (G L) in
/-- **An arc of the loop depends only on its times modulo the period.** -/
theorem loopArc_le (p : P) (X : C) (d : Bool) {J J' : Set ℝ}
    (h : ∀ θ ∈ J, ∃ m : ℤ, θ + m * loopPeriod L p ∈ J') :
    G.loopArc L p X d J ≤ G.loopArc L p X d J' := by
  refine ⟨?_, le_of_eq rfl⟩
  rintro z ⟨θ, hθ, a, ha, b, hb, e, rfl⟩
  obtain ⟨m, hm⟩ := h θ hθ
  have hf := (periodic_movedLoop (G := G) (L := L) p 1).1.int_mul m
  have hν := (periodic_movedLoop (G := G) (L := L) p 1).2.int_mul m
  have hd : deriv (G.movedLoop L p 1) (θ + m * loopPeriod L p) = deriv (G.movedLoop L p 1) θ := by
    rw [← deriv_comp_add_const (G.movedLoop L p 1) (m * loopPeriod L p) θ,
      show (fun x => G.movedLoop L p 1 (x + m * loopPeriod L p)) = G.movedLoop L p 1 from funext hf]
  exact ⟨_, hm, a, ha, b, hb, e, by rw [hf θ, hd, hν θ]⟩

variable [MonoidalCategory C] [RightRigidCategory C]

variable (G L) in
/-- **The moved ring is the arc of all times.** -/
theorem shapeFigure_movedRing (p : P) (X : C) (d : Bool) :
    shapeFigure (G.movedRing L X d p 1) = G.loopArc L p X d univ := by
  have hc := loopPeriod_pos (L := L) p
  have h1 : shapeFigure (G.movedRing L X d p 1) =
      G.loopArc L p X d (Icc 0 (loopPeriod L p)) := by
    have hd : ∀ u, deriv (fun u => G.movedLoop L p 1 (loopPeriod L p * u)) u =
        loopPeriod L p • deriv (G.movedLoop L p 1) (loopPeriod L p * u) :=
      fun u => deriv_comp_mul_left (loopPeriod L p) (G.movedLoop L p 1) u
    refine Eq.trans (Prod.ext ?_ ?_) (curveFigureOn_eq_of_change (I := Icc (0 : ℝ) 1)
      (h := fun u => loopPeriod L p * u) (γ := fun u => G.movedLoop L p 1 (loopPeriod L p * u))
      (ν := fun u => G.movedFraming L p 1 (loopPeriod L p * u)) (σ := outward d) ?_ X
      fun s _ => ⟨rfl, ⟨_, ?_, hd s⟩, 1, one_pos, (one_smul ℝ _).symm⟩)
    · ext z
      constructor
      · rintro ⟨r, h⟩
        exact h
      · exact fun h => ⟨(0 : Fin 1), h⟩
    · exact range_eq_empty (fun c : Fin 0 => _)
    · rw [image_mul_left_Icc hc.le zero_le_one, mul_zero, mul_one]
    · cases d <;> simp [outward, hc]
  rw [h1]
  refine le_antisymm (G.loopArc_le L p X d fun θ _ => ⟨0, trivial⟩)
    (G.loopArc_le L p X d fun θ _ => ?_)
  refine ⟨-⌊θ / loopPeriod L p⌋, ?_⟩
  have h₁ := mul_le_mul_of_nonneg_right (Int.floor_le (θ / loopPeriod L p)) hc.le
  have h₂ := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ / loopPeriod L p)) hc
  rw [div_mul_cancel₀ _ hc.ne'] at h₁ h₂
  push_cast
  constructor <;> linarith

omit [MonoidalCategory C] [RightRigidCategory C] in
variable (G L) in
/-- An arc at a point near a chord is an arc at the chord of the same index in the first
period. -/
theorem exists_fin_loopArc_le (p : P) (X : C) (d : Bool) {θ a' b' : ℝ} {j : ℤ}
    (hj : θ ∈ Icc (chordMidTime j + a') (chordMidTime j + b')) :
    ∃ k : Fin (loopLength L p), loopPoint L p (k : ℤ) = loopPoint L p j ∧
      G.loopArc L p X d {θ} ≤
        G.loopArc L p X d (Icc (chordMidTime k + a') (chordMidTime k + b')) := by
  have hn : 0 < loopLength L p := loopLength_pos p
  refine ⟨⟨(j % (loopLength L p : ℤ)).toNat, by
    have := Int.emod_lt_of_pos j (show (0 : ℤ) < loopLength L p by exact_mod_cast hn)
    have := Int.emod_nonneg j (show (loopLength L p : ℤ) ≠ 0 by omega)
    omega⟩, ?_, G.loopArc_le L p X d fun θ' hθ' => ⟨-(j / (loopLength L p : ℤ)), ?_⟩⟩
  · refine loopPoint_eq_iff.2 ⟨rfl, ⟨j / (loopLength L p : ℤ), ?_⟩⟩
    have := Int.emod_add_ediv_mul j (loopLength L p : ℤ)
    have := Int.emod_nonneg j (show (loopLength L p : ℤ) ≠ 0 by omega)
    push_cast
    rw [Int.toNat_of_nonneg this]
    linarith
  · rw [mem_singleton_iff.1 hθ']
    have h := Int.emod_add_ediv_mul j (loopLength L p : ℤ)
    have h0 := Int.emod_nonneg j (show (loopLength L p : ℤ) ≠ 0 by omega)
    simp only [chordMidTime, loopPeriod] at hj ⊢
    have hcast : (((j % (loopLength L p : ℤ)).toNat : ℤ) : ℝ) =
        (j : ℝ) - ((j / (loopLength L p : ℤ) : ℤ) : ℝ) * (loopLength L p : ℝ) := by
      rw [Int.toNat_of_nonneg h0, eq_sub_iff_add_eq]
      exact_mod_cast h
    rw [hcast]
    push_cast
    constructor <;> linarith [hj.1, hj.2]

omit [MonoidalCategory C] [RightRigidCategory C] in
variable (G L) in
/-- **The moved loop cut at the levels of a stack.** Every chord gives its part below `61 / 64`,
the cap round a corner where it leaves at one, and otherwise the part of its leg up to `top`, the
lane over the edge and, at the next chord, the part of the leg there. -/
theorem loopArc_univ_eq (p : P) (X : C) (d : Bool) {top : ℝ}
    (htop : top ∈ Icc (61 / 64 : ℝ) (3 / 2)) :
    G.loopArc L p X d univ = ⨆ k : Fin (loopLength L p),
      G.loopArc L p X d (Icc (chordMidTime k - crossTime (61 / 64))
          (chordMidTime k + crossTime (61 / 64))) ⊔
        (if (L.chord (loopPoint L p k)).2.1 then
          G.loopArc L p X d (Icc (chordMidTime k + crossTime (61 / 64))
            (chordMidTime ((k : ℤ) + 1) - crossTime (61 / 64)))
        else G.loopArc L p X d (Icc (chordMidTime k + crossTime (61 / 64))
              (chordMidTime k + crossTime top)) ⊔
            G.loopArc L p X d (Icc (chordMidTime k + crossTime top)
              (chordMidTime ((k : ℤ) + 1) - crossTime top))) ⊔
        (if (loopPoint L p k).2.1 then ⊥ else G.loopArc L p X d
          (Icc (chordMidTime k - crossTime top) (chordMidTime k - crossTime (61 / 64)))) := by
  have h61 : (61 / 64 : ℝ) ∈ Icc (1 / 2 : ℝ) (3 / 2) := by norm_num
  have hle := crossTime_le_crossTime h61 ⟨by linarith [htop.1], htop.2⟩ htop.1
  obtain ⟨-, hw1, -⟩ := crossTime_spec h61
  obtain ⟨-, -, hwT⟩ := crossTime_spec (Y := top) ⟨by linarith [htop.1], htop.2⟩
  have hmono : ∀ J, G.loopArc L p X d J ≤ G.loopArc L p X d univ := fun J =>
    G.loopArc_le L p X d fun _ _ => ⟨0, trivial⟩
  refine le_antisymm (Prod.le_def.2 ⟨?_, fun z hz => hz.elim⟩) (iSup_le fun k => ?_)
  · intro z hz
    obtain ⟨θ, -, a, ha, b, hb, e, rfl⟩ := hz
    simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion, Prod.fst_sup, sup_eq_union, mem_union]
    have key := fun {a' b'} {j} =>
      G.exists_fin_loopArc_le L p X d (θ := θ) (a' := a') (b' := b') (j := j)
    have hsing : (G.movedLoop L p 1 θ, (a * outward d) • deriv (G.movedLoop L p 1) θ,
        b • G.movedFraming L p 1 θ + e • deriv (G.movedLoop L p 1) θ, X) ∈
          (G.loopArc L p X d {θ}).1 := ⟨θ, rfl, a, ha, b, hb, e, rfl⟩
    have h₁ := Int.floor_le (θ / (41 / 10))
    have h₂ := Int.lt_floor_add_one (θ / (41 / 10))
    set j := ⌊θ / (41 / 10)⌋
    have hc0 : chordMidTime j ≤ θ := by simp only [chordMidTime]; linarith
    have hc1 : θ ≤ chordMidTime (j + 1) := by simp only [chordMidTime]; push_cast; linarith
    have hgap : chordMidTime (j + 1) = chordMidTime j + 41 / 10 := by
      simp only [chordMidTime]; push_cast; ring
    rcases le_or_gt θ (chordMidTime j + crossTime (61 / 64)) with c₁ | c₁
    · obtain ⟨k, -, hk⟩ := key (a' := -crossTime (61 / 64)) (j := j) ⟨by linarith, c₁⟩
      exact ⟨k, Or.inl (Or.inl (hk.1 hsing))⟩
    rcases le_or_gt (chordMidTime (j + 1) - crossTime (61 / 64)) θ with c₂ | c₂
    · obtain ⟨k, -, hk⟩ := key (a' := -crossTime (61 / 64)) (b' := crossTime (61 / 64)) (j := j + 1)
        ⟨by linarith, by linarith⟩
      exact ⟨k, Or.inl (Or.inl (hk.1 hsing))⟩
    rcases Bool.eq_false_or_eq_true (L.chord (loopPoint L p j)).2.1 with hc | hc
    · obtain ⟨k, hkp, hk⟩ := key (a' := crossTime (61 / 64))
        (b' := 41 / 10 - crossTime (61 / 64)) (j := j) ⟨c₁.le, by linarith⟩
      refine ⟨k, Or.inl (Or.inr ?_)⟩
      rw [hkp, if_pos hc]
      have hgk : chordMidTime ((k : ℤ) + 1) = chordMidTime k + 41 / 10 := by
        simp only [chordMidTime]; push_cast; ring
      rw [show chordMidTime ((k : ℤ) + 1) - crossTime (61 / 64) =
        chordMidTime k + (41 / 10 - crossTime (61 / 64)) by rw [hgk]; ring]
      exact hk.1 hsing
    rcases le_or_gt θ (chordMidTime j + crossTime top) with c₃ | c₃
    · obtain ⟨k, hkp, hk⟩ := key (a' := crossTime (61 / 64)) (b' := crossTime top) (j := j)
        ⟨c₁.le, c₃⟩
      refine ⟨k, Or.inl (Or.inr ?_)⟩
      rw [hkp, if_neg (by simp [hc])]
      exact Or.inl (hk.1 hsing)
    rcases le_or_gt θ (chordMidTime (j + 1) - crossTime top) with c₄ | c₄
    · obtain ⟨k, hkp, hk⟩ := key (a' := crossTime top) (b' := 41 / 10 - crossTime top) (j := j)
        ⟨c₃.le, by linarith⟩
      refine ⟨k, Or.inl (Or.inr ?_)⟩
      rw [hkp, if_neg (by simp [hc])]
      refine Or.inr ?_
      rw [show chordMidTime ((k : ℤ) + 1) - crossTime top =
        chordMidTime k + (41 / 10 - crossTime top) by simp only [chordMidTime]; push_cast; ring]
      exact hk.1 hsing
    · obtain ⟨k, hkp, hk⟩ := key (a' := -crossTime top) (b' := -crossTime (61 / 64)) (j := j + 1)
        ⟨by linarith, by linarith⟩
      refine ⟨k, Or.inr ?_⟩
      rw [hkp, if_neg]
      · exact hk.1 hsing
      · rw [← joinPoint_chord_loopPoint, (joinPoint_mid hc).2.1]
        simp
  · refine sup_le (sup_le (hmono _) ?_) ?_ <;> split_ifs
    exacts [hmono _, sup_le (hmono _) (hmono _), bot_le, hmono _]

section State

variable [Fintype V] [Fintype E] (hΓ : Γ.IsTrivalent) (up : E → Bool) (col : E → C)
  (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v)

/-- **A state as middle lines and squares**: the middle line of every edge with its stubs and
the square of every vertex. -/
theorem shapeFigure_stateShape_eq_core :
    shapeFigure (G.stateShape hΓ up col φ) =
      (⨆ e, curveFigureOn (Icc (-(1 / 16)) (17 / 16)) (G.corePoint e) (G.coreFraming e)
        (outward (up e)) (col e)) ⊔
        (∅, range fun v => (unitSquare.domRestrict fun q => G.vertexMap v (couponSquare q),
          Arrow.mk (φ v))) := by
  have hcurve : ∀ e, curveFigure (fun s => G.corePoint e (edgeParam s))
      (fun s => G.coreFraming e (edgeParam s)) (outward (up e)) (col e) =
        curveFigureOn (Icc (-(1 / 16)) (17 / 16)) (G.corePoint e) (G.coreFraming e)
          (outward (up e)) (col e) := fun e => by
    refine curveFigureOn_eq_of_change ?_ _ fun s hs =>
      ⟨rfl, ?_, 1, one_pos, (one_smul ℝ _).symm⟩
    · rw [show Icc (-(1 / 16) : ℝ) (17 / 16) = Icc (edgeParam 0) (edgeParam 1) by
        rw [edgeParam_zero_one.1, edgeParam_zero_one.2]]
      have := contDiff_bend.continuous
      exact (show Continuous edgeParam by unfold edgeParam; fun_prop).continuousOn
        |>.image_Icc_of_monotoneOn zero_le_one strictMonoOn_edgeParam.monotoneOn
    · obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_edgeParam hs
      refine ⟨δ, ?_, ?_⟩
      · cases up e <;> simp [outward, hδ]
      · exact (((G.contDiffAt_lane _ (u := 0) (by norm_num) (edgeParam_mem s)).1.differentiableAt
          (by simp)).hasDerivAt.scomp s hd).deriv
  simp only [← hcurve]
  refine Prod.ext ?_ ?_
  · ext z
    simp only [shapeFigure, curveFigure, curveFigureOn, Prod.fst_sup, Prod.fst_iSup,
      iSup_eq_iUnion, sup_eq_union, union_empty, mem_iUnion, mem_ofPred_eq]
    exact ((Fintype.equivFin E).symm.exists_congr fun r => Iff.rfl)
  · have key : ∀ c, Arrow.mk ((G.stateShape hΓ up col φ).colouring.coupon c) =
        Arrow.mk (φ ((Fintype.equivFin V).symm c)) := fun c =>
      Arrow.arrow_mk_comp_eqToHom _ _
    ext z
    simp only [shapeFigure, curveFigure, curveFigureOn, Prod.snd_sup, Prod.snd_iSup,
      iSup_eq_iUnion, iUnion_empty, sup_eq_union, empty_union, mem_range]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, Prod.ext rfl (key c).symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨Fintype.equivFin V v, Prod.ext (funext fun q => ?_) ((key _).trans ?_)⟩
      · change G.vertexMap _ (couponSquare _) = G.vertexMap v (couponSquare _)
        rw [Equiv.symm_apply_apply]
      · rw [Equiv.symm_apply_apply]

/-- **A state cut at a top**: its squares, the legs up to the top and the middle lines over the
edges between. -/
theorem shapeFigure_stateShape_cut {top : ℝ} (htop : top ∈ Icc (3 / 4 : ℝ) (3 / 2)) :
    shapeFigure (G.stateShape hΓ up col φ) =
      (⨆ d, curveFigureOn (Icc (3 / 4) top)
          (fun y => G.vertexMap (Γ.vert d) (legPosition Γ G.base d, y, 0))
          (fun y => fderiv ℝ (G.vertexMap (Γ.vert d)) (legPosition Γ G.base d, y, 0) (0, 0, 1))
          (outward (G.legEnd up col d).2) (col (Γ.edge d))) ⊔
        (⨆ e, curveFigureOn (Icc ((top - 1) / 4) (1 - (top - 1) / 4)) (G.corePoint e)
          (G.coreFraming e) (outward (up e)) (col e)) ⊔
        (∅, range fun v => (unitSquare.domRestrict fun q => G.vertexMap v (couponSquare q),
          Arrow.mk (φ v))) := by
  have hleg : ∀ d, curveFigureOn (Icc (3 / 4) top)
      (fun y => G.vertexMap (Γ.vert d) (legPosition Γ G.base d, y, 0))
      (fun y => fderiv ℝ (G.vertexMap (Γ.vert d)) (legPosition Γ G.base d, y, 0) (0, 0, 1))
      (outward (G.legEnd up col d).2) (col (Γ.edge d)) =
        curveFigureOn (endLength (G.isHead d) '' Icc (3 / 4) top) (G.corePoint (Γ.edge d))
          (G.coreFraming (Γ.edge d)) (outward (up (Γ.edge d))) (col (Γ.edge d)) := fun d => by
    refine curveFigureOn_eq_of_change rfl _ fun y hy => ?_
    have hy' : y ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hy.1], by linarith [hy.2, htop.2]⟩
    have hn := fun {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 2) => G.core_near (Γ.edge d) (G.isHead d) hz
    simp only [endDart_isHead] at hn
    have hev : (fun y => G.vertexMap (Γ.vert d) (legPosition Γ G.base d, y, 0)) =ᶠ[𝓝 y]
        G.corePoint (Γ.edge d) ∘ endLength (G.isHead d) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy'] with z hz
      exact (hn hz).1.symm
    have hsum : HasDerivAt (endLength (G.isHead d)) (-outward (G.isHead d) * (1 / 4)) y := by
      unfold endLength
      cases G.isHead d
      · simpa [outward] using ((hasDerivAt_id y).sub_const 1).div_const 4
      · simpa [outward] using (((hasDerivAt_id y).sub_const 1).div_const 4).const_sub 1
    have hT : endLength (G.isHead d) y ∈ Ioo (-(1 / 4) : ℝ) (5 / 4) := by
      cases G.isHead d <;> simp only [endLength, cond_true, cond_false] <;>
        constructor <;> linarith [hy'.1, hy'.2]
    refine ⟨hev.self_of_nhds, ⟨-outward (G.isHead d) * (1 / 4), ?_, ?_⟩, 1, one_pos,
      ((hn hy').2.symm).trans (one_smul ℝ _).symm⟩
    · simp only [legEnd]
      cases G.isHead d <;> cases up (Γ.edge d) <;> simp [outward]
    · rw [hev.deriv_eq]
      exact (((G.contDiffAt_lane _ (u := 0) (by norm_num) hT).1.differentiableAt
        (by simp)).hasDerivAt.scomp y hsum).deriv
  have himg : ∀ b, endLength b '' Icc (3 / 4) top =
      bif b then Icc (1 - (top - 1) / 4) (17 / 16) else Icc (-(1 / 16)) ((top - 1) / 4) := by
    intro b
    ext T
    cases b <;> simp only [endLength, cond_true, cond_false, mem_image, mem_Icc]
    · refine ⟨?_, fun hT => ⟨4 * T + 1, ⟨by linarith, by linarith⟩, by ring⟩⟩
      rintro ⟨y, hy, rfl⟩
      constructor <;> linarith
    · refine ⟨?_, fun hT => ⟨4 * (1 - T) + 1, ⟨by linarith, by linarith⟩, by ring⟩⟩
      rintro ⟨y, hy, rfl⟩
      constructor <;> linarith
  have hall : ∀ e, curveFigureOn (Icc (-(1 / 16)) (17 / 16)) (G.corePoint e) (G.coreFraming e)
      (outward (up e)) (col e) =
        curveFigureOn (endLength false '' Icc (3 / 4) top) (G.corePoint e) (G.coreFraming e)
            (outward (up e)) (col e) ⊔
          curveFigureOn (Icc ((top - 1) / 4) (1 - (top - 1) / 4)) (G.corePoint e)
            (G.coreFraming e) (outward (up e)) (col e) ⊔
          curveFigureOn (endLength true '' Icc (3 / 4) top) (G.corePoint e) (G.coreFraming e)
            (outward (up e)) (col e) := fun e => by
    rw [← curveFigureOn_union, ← curveFigureOn_union, himg, himg, cond_true, cond_false,
      Icc_union_Icc_eq_Icc (by linarith [htop.1]) (by linarith [htop.2]),
      Icc_union_Icc_eq_Icc (by linarith [htop.2, htop.1]) (by linarith [htop.1])]
  rw [shapeFigure_stateShape_eq_core]
  congr 1
  simp only [hleg]
  refine le_antisymm (iSup_le fun e => ?_) (sup_le (iSup_le fun d => ?_) (iSup_le fun e => ?_))
  · rw [hall]
    refine sup_le (sup_le (le_sup_of_le_left ?_) (le_sup_of_le_right ?_)) (le_sup_of_le_left ?_)
    · refine le_iSup_of_le (G.endDart e false) (le_of_eq ?_)
      rw [isHead_endDart, edge_endDart]
    · exact le_iSup_of_le e le_rfl
    · refine le_iSup_of_le (G.endDart e true) (le_of_eq ?_)
      rw [isHead_endDart, edge_endDart]
  · refine le_iSup_of_le (Γ.edge d) ?_
    rw [hall]
    cases G.isHead d
    · exact le_sup_of_le_left le_sup_left
    · exact le_sup_right
  · refine le_iSup_of_le e ?_
    rw [hall]
    exact le_sup_of_le_left le_sup_right

end State

end ThickGraph

end LatticeConjectures.Skein
