/-
The framings of the moved loop are transversal.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MoveInjective

/-!
# The framings of the moved loop are transversal

Below the crossing a chord moves affinely across and keeps its height, so the framing keeps
off the velocity as across the collar does; above it the lanes rise. Round a corner the tilt of
the slot has the sign of the sheet of the exit, which keeps velocity and framing apart also at
the middle of the roll.

## Main results

* `LatticeConjectures.Skein.ThickGraph.exists_hasDerivAt_chordMove`,
  `LatticeConjectures.Skein.ThickGraph.exists_hasDerivAt_rollMove`,
  `LatticeConjectures.Skein.ThickGraph.exists_hasDerivAt_bandMove`: each piece has at every time a
  velocity that is independent of its framing.
-/

open CombinatorialMapB Set RibbonGraphB Real Filter
open LatticeConjectures.Modular (isExit)
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- The lowering has a positive velocity. -/
theorem exists_hasDerivAt_loweredHeight (Y : ℝ) : ∃ c, 0 < c ∧ HasDerivAt loweredHeight c Y := by
  have hd : HasDerivAt smoothTransition (deriv smoothTransition ((Y - 31 / 32) * 32))
      ((Y - 31 / 32) * 32) :=
    ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt
  set b := smoothTransition ((Y - 31 / 32) * 32)
  set b' := deriv smoothTransition ((Y - 31 / 32) * 32)
  have hb' : 0 ≤ b' := smoothTransition.monotone.deriv_nonneg
  have hb : b ≤ 1 := smoothTransition.le_one _
  have hb₀ : 0 ≤ b := smoothTransition.nonneg _
  rcases le_or_gt Y 1 with hY | hY
  · refine ⟨1 + (b' * 32 * (1 + (Y - 1) / 16 - Y) + b * (1 / 16 - 1)), ?_, ?_⟩
    · nlinarith [mul_nonneg hb' (show 0 ≤ 1 + (Y - 1) / 16 - Y by linarith)]
    · refine ((hasDerivAt_id Y).add ((hd.comp Y (((hasDerivAt_id Y).sub_const _).mul_const 32)).mul
        (((((hasDerivAt_id Y).sub_const 1).div_const 16).const_add 1).sub
          (hasDerivAt_id Y)))).congr_deriv ?_
      simp only [Function.comp_apply, Pi.sub_apply, id_eq, b, b']
      ring
  · refine ⟨1 / 16, by norm_num, ((((hasDerivAt_id Y).sub_const 1).div_const 16).const_add
      (1 : ℝ)).congr_of_eventuallyEq ?_⟩
    filter_upwards [lt_mem_nhds hY] with T hT
    rw [loweredHeight_of_ge hT.le]
    rfl

/-- A combination of two vectors vanishes only trivially if one of them has a coordinate that the
other lacks and the other is not zero. -/
theorem linearIndependent_of_snd {a b : ℝ × ℝ × ℝ} (ha : a.2.1 ≠ 0) (hb : b.2.1 = 0) (hb' : b ≠ 0) :
    LinearIndependent ℝ ![a, b] := by
  refine LinearIndependent.pair_iff.2 fun α β h => ?_
  have h2 := congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) h
  simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hb, mul_zero,
    add_zero, Prod.snd_zero, Prod.fst_zero, mul_eq_zero, ha, or_false] at h2
  subst h2
  simpa [hb'] using h

namespace ThickGraph

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {G : ThickGraph Γ} {L : PlaquetteCurves Γ P}

/-- The factor of the body is positive at a stage. -/
theorem bodyFactor_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < bodyFactor s := by
  unfold bodyFactor
  linarith [hs.1, hs.2]

/-- The exit of a chord of a curve is an exit. -/
theorem isExit_chord_loopPoint (p : P) (k : ℤ) : isExit L (L.chord (loopPoint L p k)) = true := by
  classical
  have h := entersAt_loopPoint (L := L) p k
  rw [isExit, decide_eq_true_iff, L.chord_chord, LatticeConjectures.Modular.eq_pointCurve
    (p := p) (Or.inr (by rw [L.chord_chord]; exact h))]
  exact h

/-- A chord at or above the crossing has at a stage a velocity independent of its framing: the
height moves and the framing is level. -/
theorem exists_hasDerivAt_chordMove_high (x : Γ.SidePoint L.mid L.corner) {w s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hlow : 27 / 32 ≤ (G.chordCoord L x (w, 1 / 2, 0)).2.1) :
    ∃ V, HasDerivAt (G.chordMove L s x) V w ∧ LinearIndependent ℝ ![V, G.chordTurn L s x w] := by
  have hk := bodyFactor_pos hs
  set σ := sheetSign x
  set Y := (G.chordCoord L x (w, 1 / 2, 0)).2.1 with hY
  have hwide : w ≤ -1 ∨ 1 ≤ w := by
    by_contra hw'
    push Not at hw'
    have := chordCoord_snd_lt_half (G := G) x (r := 1 / 2) (t := 0) (by norm_num) ⟨hw'.1, hw'.2⟩
    linarith
  have hw2 : w ^ 2 - 2 > -1 := by
    rcases hwide with h | h <;> by_contra hc <;> push Not at hc
    · obtain rfl : w = -1 := by nlinarith
      rw [hY] at hlow
      simp only [chordCoord, arch_of_le le_rfl] at hlow
      norm_num [squash_neg, show squash 1 = 1 / 2 by
        rw [squash, arctan_one]; field_simp; norm_num] at hlow
    · obtain rfl : w = 1 := by nlinarith
      rw [hY] at hlow
      simp only [chordCoord, arch_of_ge le_rfl] at hlow
      norm_num [squash_neg, show squash 1 = 1 / 2 by
        rw [squash, arctan_one]; field_simp; norm_num] at hlow
  obtain ⟨q, T, hev⟩ : ∃ (q : Γ.SidePoint L.mid L.corner) (T : ℝ),
      G.chordMove L s x =ᶠ[𝓝 w] fun u =>
        (G.pointAcross q + s * (bodySlot x.2.2.1 (G.pointAcross q) +
            crossShare (1 + squash (u ^ 2 - 2)) * T - G.pointAcross q),
          1 + squash (u ^ 2 - 2) +
            s * (liftEnd L q (1 + squash (u ^ 2 - 2)) - (1 + squash (u ^ 2 - 2))),
          σ * (1 / 2) * (1 - s * flattening (1 + squash (u ^ 2 - 2)))) := by
    rcases hwide with h | h
    · refine ⟨x, G.slotEnd L x - bodySlot x.2.2.1 (G.pointAcross x), ?_⟩
      filter_upwards [gt_mem_nhds (show w < -1 by
        rcases h.lt_or_eq with e | e
        · exact e
        · rw [e] at hw2; norm_num at hw2)] with u hu
      simp only [chordMove, chordSlot, chordLift, chordCoord, arch_of_le hu.le,
        endShare_eq.1 hu.le, chordMiddle, chordRadius, σ]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring_nf
    · refine ⟨L.chord x, G.slotEnd L (L.chord x) - bodySlot x.2.2.1 (G.pointAcross (L.chord x)),
        ?_⟩
      filter_upwards [lt_mem_nhds (show 1 < w by
        rcases h.lt_or_eq with e | e
        · exact e
        · rw [← e] at hw2; norm_num at hw2)] with u hu
      simp only [chordMove, chordSlot, chordLift, chordCoord, arch_of_ge hu.le,
        endShare_eq.2 hu.le, chordMiddle, chordRadius, σ]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring_nf
  set Y₀ := 1 + squash (w ^ 2 - 2)
  have hY₀ : HasDerivAt (fun u : ℝ => 1 + squash (u ^ 2 - 2))
      (2 / π * (1 / (1 + (w ^ 2 - 2) ^ 2)) * (2 * w)) w :=
    (((hasDerivAt_squash _).comp w (((hasDerivAt_id w).pow 2).sub_const 2)).const_add 1).congr_deriv
      (by simp)
  have hne : 2 / π * (1 / (1 + (w ^ 2 - 2) ^ 2)) * (2 * w) ≠ 0 := by
    refine mul_ne_zero (squash_deriv_pos _).ne' ?_
    rcases hwide with h | h <;> intro h0 <;> linarith
  obtain ⟨c, hc, hlc⟩ : ∃ c, 0 < c ∧
      HasDerivAt (fun Z => Z + s * (liftEnd L q Z - Z)) c Y₀ := by
    by_cases hq : q.2.1 = true
    · obtain ⟨c, hc, h⟩ := exists_hasDerivAt_loweredHeight Y₀
      refine ⟨1 + s * (c - 1), ?_, ?_⟩
      · rcases hs.2.lt_or_eq with e | rfl
        · nlinarith [mul_nonneg hs.1 hc.le]
        · linarith
      · simp only [liftEnd, hq, if_true]
        exact (hasDerivAt_id Y₀).add ((h.sub (hasDerivAt_id Y₀)).const_mul s)
    · refine ⟨1, one_pos, ?_⟩
      simp only [liftEnd, hq]
      simpa using hasDerivAt_id' Y₀
  have hcd := ((contDiff_crossShare.differentiable (by simp)) Y₀).hasDerivAt.comp w hY₀
  have hfd := ((contDiff_flattening.differentiable (by simp)) Y₀).hasDerivAt.comp w hY₀
  refine ⟨_, HasDerivAt.congr_of_eventuallyEq ((((hcd.mul_const T).const_add
    (bodySlot x.2.2.1 (G.pointAcross q))).sub_const (G.pointAcross q) |>.const_mul s |>.const_add
      (G.pointAcross q)).prodMk ((hlc.comp w hY₀).prodMk
        (((hfd.const_mul s).const_sub 1).const_mul (σ * (1 / 2))))) hev, ?_⟩
  refine linearIndependent_of_snd (mul_ne_zero hc.ne' hne) ?_ ?_
  · simp only [chordTurn]
    rcases hwide with h | h <;> simp [turning_of_le, turning_of_ge, h]
  · simp only [chordTurn]
    intro h0
    simp only [Prod.mk_eq_zero, neg_eq_zero, mul_eq_zero] at h0
    obtain ⟨h1, -, h3⟩ := h0
    subst h3
    rcases h1 with (h1 | h1) | h1
    · norm_num at h1
    · exact hk.ne' h1
    · rcases hwide with h | h <;>
        rcases sheetSign_cases x with e | e <;>
        simp [e, turning_of_le, turning_of_ge, h, (G.collarWidth_pos L).1.ne'] at h1

/-- The velocity of a chord on the collar across and up keeps off the change with the thickness
of the collar. -/
theorem exists_chordCoord_velocity (x : Γ.SidePoint L.mid L.corner) (w : ℝ) :
    ∃ a₁ a₂ : ℝ, HasDerivAt (fun u => (G.chordCoord L x (u, 1 / 2, 0)).1) a₁ w ∧
      HasDerivAt (fun u => (G.chordCoord L x (u, 1 / 2, 0)).2.1) a₂ w ∧
      a₁ * (2 / π * (1 / (1 + (arch (G.chordMiddle L x) (G.chordRadius L x 0)
          (G.chordSlope L x) w).2 ^ 2)) *
        -(G.chordSlope L x * (sheetSign x * G.collarWidth L) * sin (turning w))) -
      a₂ * -(sheetSign x * G.collarWidth L * cos (turning w)) ≠ 0 := by
  obtain ⟨hd, hdet⟩ := isPositiveAt_chordCoord (G := G) x (q := (w, 1 / 2, 0)) (by norm_num)
  have hd' := (hd.differentiableAt (by simp)).hasFDerivAt
  set A := fderiv ℝ (G.chordCoord L x) (w, 1 / 2, 0)
  have hw : HasDerivAt (fun u => G.chordCoord L x (u, 1 / 2, 0)) (A (1, 0, 0)) w := by
    have := hd'.comp_hasDerivAt w ((hasDerivAt_id w).prodMk
      (hasDerivAt_const w ((1 / 2 : ℝ), (0 : ℝ))))
    exact this
  set S := 2 / π * (1 / (1 + (arch (G.chordMiddle L x) (G.chordRadius L x 0)
    (G.chordSlope L x) w).2 ^ 2))
  set κ := G.chordSlope L x
  set σ := sheetSign x
  set W := G.collarWidth L
  have hr : HasDerivAt (fun r => G.chordCoord L x (w, r, 0)) (0, 0, σ) (1 / 2) := by
    dsimp only [chordCoord]
    refine HasDerivAt.prodMk (hasDerivAt_const ..) (HasDerivAt.prodMk (hasDerivAt_const ..) ?_)
    simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul σ
  have ht : HasDerivAt (fun t => G.chordCoord L x (w, 1 / 2, t))
      (-(σ * W * cos (turning w)), S * -(κ * (σ * W) * sin (turning w)), 0) 0 := by
    have hrad : HasDerivAt (fun t => G.chordRadius L x t) (σ * W) 0 := by
      simpa [chordRadius] using ((hasDerivAt_id (0 : ℝ)).const_mul (σ * W)).const_add
        ((G.pointAcross (L.chord x) - G.pointAcross x) / 2)
    dsimp only [chordCoord]
    refine HasDerivAt.prodMk ?_
      (HasDerivAt.prodMk (HasDerivAt.const_add 1 ?_) (hasDerivAt_const ..))
    · exact ((hrad.mul_const (cos (turning w))).const_sub (G.chordMiddle L x)).congr_deriv (by ring)
    · exact ((hasDerivAt_squash _).comp (0 : ℝ) (((hrad.const_mul κ).mul_const
        (sin (turning w))).const_sub (w ^ 2 - 2))).congr_deriv (by simp [S, κ, arch]; try ring)
  have e₂ := hd'.comp_hasDerivAt (1 / 2 : ℝ)
    ((hasDerivAt_const (1 / 2 : ℝ) w).prodMk ((hasDerivAt_id (1 / 2 : ℝ)).prodMk
      (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ))))
  have e₃ := hd'.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_const (0 : ℝ) w).prodMk ((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).prodMk
      (hasDerivAt_id (0 : ℝ))))
  rw [e₂.unique hr, e₃.unique ht] at hdet
  set a := A (1, 0, 0)
  have ha : a.2.2 = 0 := by
    have := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt w
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt w hw)
    exact this.unique (hasDerivAt_const w (σ * (1 / 2)))
  have hkey : a.1 * (S * -(κ * (σ * W) * sin (turning w))) -
      a.2.1 * -(σ * W * cos (turning w)) ≠ 0 := fun h0 => by
    simp only [det3, ha] at hdet
    nlinarith [congrArg (fun r => σ * r) h0]
  exact ⟨a.1, a.2.1, (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt w hw,
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt w
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt w hw), hkey⟩

/-- **A chord at a stage has a velocity independent of its framing.** -/
theorem exists_hasDerivAt_chordMove (x : Γ.SidePoint L.mid L.corner) {w s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ V, HasDerivAt (G.chordMove L s x) V w ∧ LinearIndependent ℝ ![V, G.chordTurn L s x w] := by
  obtain ⟨a₁, a₂, hX, hYd, hkey⟩ := exists_chordCoord_velocity (G := G) x w
  set S := 2 / π * (1 / (1 + (arch (G.chordMiddle L x) (G.chordRadius L x 0)
    (G.chordSlope L x) w).2 ^ 2))
  set κ := G.chordSlope L x
  set σ := sheetSign x
  set W := G.collarWidth L
  have hk := bodyFactor_pos hs
  set Y := (G.chordCoord L x (w, 1 / 2, 0)).2.1 with hY
  have hf := ((contDiff_flattening.differentiable (by simp)) Y).hasDerivAt
  by_cases hlow : Y < 27 / 32
  · refine ⟨(bodyFactor s * a₁, a₂,
      σ * (1 / 2) * -(s * (deriv flattening Y * a₂))), ?_, ?_⟩
    · have hev : G.chordMove L s x =ᶠ[𝓝 w] fun u =>
          ((G.chordCoord L x (u, 1 / 2, 0)).1 +
            s * (bodySlot x.2.2.1 (G.chordCoord L x (u, 1 / 2, 0)).1 -
              (G.chordCoord L x (u, 1 / 2, 0)).1), (G.chordCoord L x (u, 1 / 2, 0)).2.1,
            σ * (1 / 2) * (1 - s * flattening (G.chordCoord L x (u, 1 / 2, 0)).2.1)) := by
        filter_upwards [hYd.continuousAt.eventually_lt continuousAt_const hlow] with u hu
        replace hu : (G.chordCoord L x (u, 1 / 2, 0)).2.1 < 27 / 32 := hu
        have hl : ∀ q : Γ.SidePoint L.mid L.corner,
            liftEnd L q (G.chordCoord L x (u, 1 / 2, 0)).2.1 =
              (G.chordCoord L x (u, 1 / 2, 0)).2.1 := fun q => by
          unfold liftEnd
          split_ifs
          · exact loweredHeight_of_le (hu.le.trans (by norm_num))
          · rfl
        simp only [chordMove, chordSlot, chordLift, crossShare_of_le hu.le, hl, zero_mul, add_zero]
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · simp only; ring
        · simp only [chordCoord, σ]
      refine HasDerivAt.congr_of_eventuallyEq (HasDerivAt.prodMk ?_ (hYd.prodMk ?_)) hev
      · have hb : HasDerivAt (fun u => bodySlot x.2.2.1 (G.chordCoord L x (u, 1 / 2, 0)).1)
            (a₁ / 64) w := (hX.div_const 64).const_add _
        exact (hX.add ((hb.sub hX).const_mul s)).congr_deriv
          (by simp only [bodyFactor]; ring)
      · exact ((((hf.comp w hYd)).const_mul s).const_sub 1).const_mul (σ * (1 / 2))
    · refine LinearIndependent.pair_iff.2 fun α β h => ?_
      simp only [chordTurn, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_eq_zero, smul_eq_mul] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hmul : β * ((1 - s) * bodyFactor s) *
          (a₁ * (S * -(κ * (σ * W) * sin (turning w))) -
            a₂ * -(σ * W * cos (turning w))) = 0 := by
        linear_combination a₂ * h1 - bodyFactor s * a₁ * h2
      rcases mul_eq_zero.1 hmul with h0 | h0
      · rcases mul_eq_zero.1 h0 with hβ | h1s
        · subst hβ
          simp only [zero_mul, add_zero] at h1 h2
          refine ⟨by_contra fun hα => hkey ?_, rfl⟩
          rw [(mul_eq_zero.1 h2).resolve_left hα]
          rw [show a₁ = 0 by
            have := (mul_eq_zero.1 h1).resolve_left hα
            exact (mul_eq_zero.1 this).resolve_left hk.ne']
          ring
        · have hs1 : s = 1 := by
            rcases mul_eq_zero.1 h1s with e | e
            · linarith
            · exact absurd e hk.ne'
          subst hs1
          simp only [sub_self, zero_mul, neg_zero, mul_zero, add_zero] at h1 h2
          have hα : α = 0 := by_contra fun hα => hkey (by
            rw [(mul_eq_zero.1 h2).resolve_left hα, show a₁ = 0 from
              (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hα)).resolve_left hk.ne']
            ring)
          subst hα
          exact ⟨rfl, by simpa using h3⟩
      · exact absurd h0 hkey
  · exact exists_hasDerivAt_chordMove_high x hs (not_lt.1 hlow)

/-- **A roll at a stage has a velocity independent of its framing.** -/
theorem exists_hasDerivAt_rollMove {y : Γ.SidePoint L.mid L.corner} (hex : isExit L y = true)
    {w : ℝ} (hw : w ∈ window) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ V, HasDerivAt (G.rollMove L s y) V w ∧ LinearIndependent ℝ ![V, G.rollTurn L s y] := by
  obtain ⟨hd, hdet⟩ := isPositiveAt_cornerCoord (G := G) y (q := (w, 1 / 2, 0)) hw (by norm_num)
  set A := fderiv ℝ (G.cornerCoord L y) (w, 1 / 2, 0)
  have hd' := (hd.differentiableAt (by simp)).hasFDerivAt
  have hw' : HasDerivAt (fun u => G.cornerCoord L y (u, 1 / 2, 0)) (A (1, 0, 0)) w := by
    have := hd'.comp_hasDerivAt w
      ((hasDerivAt_id w).prodMk (hasDerivAt_const w ((1 / 2 : ℝ), (0 : ℝ))))
    exact this
  set a := A (1, 0, 0)
  have ha : a.1 = 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt w hw').unique
      (hasDerivAt_const w (G.placeAt L y 0))
  have hne : a.2.1 ≠ 0 ∨ a.2.2 ≠ 0 := by
    by_contra h
    push Not at h
    simp only [det3, ha, h.1, h.2] at hdet
    norm_num at hdet
  have hY : HasDerivAt (fun u => (G.cornerCoord L y (u, 1 / 2, 0)).2.1) a.2.1 w :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt w
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt w hw')
  have hZ : HasDerivAt (fun u => (G.cornerCoord L y (u, 1 / 2, 0)).2.2) a.2.2 w :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt w
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt w hw')
  have hX : HasDerivAt (fun u => (G.cornerCoord L y (u, 1 / 2, 0)).1) 0 w := by
    have := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt w hw'
    exact this.congr_deriv ha
  obtain ⟨c, hc, hl⟩ := exists_hasDerivAt_loweredHeight (G.cornerCoord L y (w, 1 / 2, 0)).2.1
  have hslot : HasDerivAt (fun u => G.cornerSlot L y (G.cornerCoord L y (u, 1 / 2, 0)).2.2)
      (G.cornerTilt L y * a.2.2) w :=
    (hZ.const_mul (G.cornerTilt L y)).const_add (cornerBase (G.pointAcross y))
  refine ⟨(0 + s * (G.cornerTilt L y * a.2.2 - 0), a.2.1 + s * (c * a.2.1 - a.2.1),
    a.2.2 * (1 - s)), (hX.add ((hslot.sub hX).const_mul s)).prodMk
      ((hY.add (((hl.comp w hY).sub hY).const_mul s)).prodMk (hZ.mul_const (1 - s))), ?_⟩
  have hk := bodyFactor_pos hs
  have hW := (G.collarWidth_pos L).1
  have hg := (G.collarGap_spec L).1
  refine LinearIndependent.pair_iff.2 fun α β h => ?_
  simp only [rollTurn, cornerTilt, hex, if_true, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_eq_zero,
    smul_eq_mul, mul_zero, add_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hα : α = 0 := by
    by_contra hα
    have h2' := (mul_eq_zero.1 h2).resolve_left hα
    have ha1 : a.2.1 = 0 := by
      have hpos : 0 < 1 + s * (c - 1) := by
        rcases hs.2.lt_or_eq with e | rfl
        · nlinarith [mul_nonneg hs.1 hc.le]
        · linarith
      exact (mul_eq_zero.1 (show (1 + s * (c - 1)) * a.2.1 = 0 by linarith)).resolve_left hpos.ne'
    have ha2 := hne.resolve_left (not_not.2 ha1)
    have hkey : (α * a.2.2) * (sheetSign y * (s ^ 2 * (G.collarGap L / 16) +
        (1 - s) ^ 2 * (bodyFactor s * G.collarWidth L))) = 0 := by
      linear_combination s * h1 + (1 - s) * bodyFactor s * (sheetSign y * G.collarWidth L) * h3
    have hpos : 0 < s ^ 2 * (G.collarGap L / 16) +
        (1 - s) ^ 2 * (bodyFactor s * G.collarWidth L) := by
      rcases hs.1.eq_or_lt with e | e
      · subst e; positivity
      · positivity
    have hσ : sheetSign y ≠ 0 := by rcases sheetSign_cases y with e | e <;> simp [e]
    exact mul_ne_zero (mul_ne_zero hα ha2) (mul_ne_zero hσ hpos.ne') hkey
  subst hα
  refine ⟨rfl, by_contra fun hβ => ?_⟩
  simp only [zero_mul, zero_add, mul_eq_zero, neg_eq_zero, hβ, false_or] at h1 h3
  subst h3
  rcases h1 with (h1 | h1) | h1
  · norm_num at h1
  · exact hk.ne' h1
  · rcases sheetSign_cases y with e | e <;> simp [e, hW.ne'] at h1

/-- **A piece along an edge at a stage has a velocity independent of its framing.** -/
theorem exists_hasDerivAt_bandMove (y : Γ.SidePoint L.mid L.corner) {w : ℝ} (hw : w ∈ window)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ V, HasDerivAt (G.bandMove L s y) V w ∧ LinearIndependent ℝ ![V, G.bandTurn L s y] := by
  classical
  obtain ⟨c, hc, hb⟩ := exists_hasDerivAt_bandTime
    (Ioo_subset_Ioo (by norm_num) (by norm_num) hw)
  set ε : ℝ := if G.tail (Γ.edge y.1) = y.1 then 1 else -1 with hε
  have hε0 : ε ≠ 0 := by rw [hε]; split_ifs <;> norm_num
  have hform : G.bandMove L s y = fun u => ((1 - ε) / 2 + ε * bandTime u,
      (G.bandMove L s y w).2.1, (G.bandMove L s y w).2.2) := by
    funext u
    simp only [bandMove, edgeCoord, hε]
    split_ifs <;> refine Prod.ext ?_ rfl <;> simp only <;> ring
  refine ⟨(ε * c, 0, 0), ?_, ?_⟩
  · rw [hform]
    exact ((hb.const_mul ε).const_add _).prodMk
      ((hasDerivAt_const w _).prodMk (hasDerivAt_const w _))
  · have hk := bodyFactor_pos hs
    have hW := (G.collarWidth_pos L).1
    refine LinearIndependent.pair_iff.2 fun α β h => ?_
    simp only [bandTurn, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_eq_zero, smul_eq_mul, mul_zero,
      add_zero, zero_add, mul_eq_zero, hε0, hc.ne', or_false] at h
    obtain ⟨rfl, h2, h3⟩ := h
    refine ⟨rfl, by_contra fun hβ => ?_⟩
    have hs0 := h3.resolve_left hβ
    subst hs0
    simp only [neg_eq_zero, mul_eq_zero, hβ, false_or, bandFactor] at h2
    rcases h2 with (h2 | h2) | h2
    · norm_num at h2
    · exact hk.ne' h2
    · rcases sheetSign_cases y with e | e <;> split_ifs at h2 <;> simp [e, hW.ne'] at h2

/-- A point at which a curve enters is no exit. -/
theorem isExit_loopPoint (p : P) (k : ℤ) : isExit L (loopPoint L p k) = false := by
  classical
  have hc := LatticeConjectures.Modular.eq_pointCurve (L := L) (p := p) (x := loopPoint L p k)
    (Or.inl (entersAt_loopPoint p k))
  rw [isExit, decide_eq_false_iff_not, hc]
  exact L.isCurveFamily.not_entersAt_chord (entersAt_loopPoint p k)

end ThickGraph

end LatticeConjectures.Skein
