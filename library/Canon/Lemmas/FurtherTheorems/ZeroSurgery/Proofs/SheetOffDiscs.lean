/-
A sheet moved off a disc in each part of the edge.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.AngleCover
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CountStep
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.DiscMove
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FlatSheet

/-!
# A sheet moved off two discs

A sheet with one curve in a part of the edge is moved off a disc in each part: the discs are moved
into open sets where the sheet map is minus one.  The angle of the map along a path between the
discs is corrected by moving one of the discs round the part of the edge, across the curve.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_sheet_offDiscs`
-/

noncomputable section

open Set Metric Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- A path in the circle has a continuous angle. -/
private theorem exists_angle_path {z : ℝ → ℂ} (hz : ContinuousOn z (Icc 0 1))
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖z t‖ = 1) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, (Circle.exp (θ t) : ℂ) = z t := by
  set g : ℝ → Circle := fun t => Circle.exp (z t).arg
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (g t : ℂ) = z t := by
    have := Complex.norm_mul_exp_arg_mul_I (z t)
    rwa [h1 t ht, Complex.ofReal_one, one_mul] at this
  have hgc : ContinuousOn g (Icc 0 1) := IsInducing.subtypeVal.continuousOn_iff.2 (hz.congr hg)
  obtain ⟨a, ha⟩ := Circle.exp_surjective (g 0)
  obtain ⟨θ, hθ, hθg⟩ := hasLiftOn_of_homotopy (S := Icc (0 : ℝ) 1)
    (H := fun q : ℝ × ℝ => g (q.1 * q.2))
    (hgc.comp (continuous_fst.mul continuous_snd).continuousOn fun q hq =>
      ⟨mul_nonneg hq.1.1 hq.2.1, mul_le_one₀ hq.1.2 hq.2.1 hq.2.2⟩)
    ⟨fun _ => a, continuousOn_const, fun t _ => ha.trans (congrArg g (zero_mul t).symm)⟩
  refine ⟨θ, hθ, fun t ht => ?_⟩
  calc (Circle.exp (θ t) : ℂ) = (g (1 * t) : ℂ) := congrArg (fun w : Circle => (w : ℂ)) (hθg t ht)
    _ = z t := by rw [one_mul, hg t ht]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {Q : Piece M} {α₀ : M → ℂ} {δ₀ : ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A part of the edge is pushed off a straight band, keeping the values of the map. -/
private theorem exists_push_of_isStraight (hs : Q.IsStraight α₀ δ₀) {r : ℝ} (hr : 0 ≤ r)
    (hrδ : r ≤ δ₀) (b : Bool) :
    ∃ q : M → M, ContinuousOn q (outerPart Q 0 b) ∧ MapsTo q (outerPart Q 0 b) (outerPart Q r b) ∧
      (∀ x ∈ outerPart Q r b, q x = x) ∧ ∀ x ∈ outerPart Q 0 b, α₀ (q x) = α₀ x := by
  obtain ⟨e, he, hfib⟩ := hs.exists_isBandChart
  obtain ⟨q, hq, hqm, hqo, hqe⟩ := exists_push_outerPart he hr hrδ b
  refine ⟨q, hq, hqm, hqo, fun x hx => ?_⟩
  rcases hqe x hx with h1 | ⟨y, hy, t, ht, t', ht', rfl, h2⟩
  · rw [h1]
  · rw [h2, hfib y hy t ht, hfib y hy t' ht']

omit [IsManifold (𝓡 3) ∞ M] in
/-- In a part of the edge without lift a straight map takes the value minus one off the band. -/
private theorem exists_eq_neg_one (hα : Q.IsSheet α₀) (hs : Q.IsStraight α₀ δ₀) (b : Bool)
    (hl : ¬ ∃ θ : M → ℝ, ContinuousOn θ (outerPart Q 0 b) ∧
      ∀ x ∈ outerPart Q 0 b, (Circle.exp (θ x) : ℂ) = α₀ x) :
    ∃ x ∈ outerPart Q δ₀ b, α₀ x = -1 := by
  obtain ⟨q, hq, hqm, -, hqα⟩ := exists_push_of_isStraight hs hs.1.le le_rfl b
  by_contra! hno
  have h1 (x : M) (hx : x ∈ outerPart Q 0 b) : ‖α₀ (q x)‖ = 1 := hα.norm_eq_one _ (hqm hx).1.ge
  refine hl ⟨fun x => (α₀ (q x)).arg, fun x hx => ?_, fun x hx => ?_⟩
  · refine (Complex.continuousAt_arg ?_).comp_continuousWithinAt (f := fun x => α₀ (q x))
      (hα.contMDiff.continuous.continuousAt.comp_continuousWithinAt (hq x hx))
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hno _ (hqm hx) ?_, fun h0 => ?_⟩
    · have := Complex.norm_mul_exp_arg_mul_I (α₀ (q x))
      rw [h1 x hx, Complex.ofReal_one, one_mul, h, Complex.exp_pi_mul_I] at this
      exact this.symm
    · simpa [h0] using h1 x hx
  · have := Complex.norm_mul_exp_arg_mul_I (α₀ (q x))
    rw [h1 x hx, Complex.ofReal_one, one_mul] at this
    exact this.trans (hqα x hx)

omit [IsManifold (𝓡 3) ∞ M] in
/-- Over an open part of the edge with one curve the angles of a straight map form a connected
cover, also when the map is turned by a function on the piece. -/
private theorem isPreconnected_edgeAngles (hα : Q.IsSheet α₀) (hs : Q.IsStraight α₀ δ₀)
    (hr : IsPreconnected (Q.rim α₀ ∩ Q.rPlus))
    (hl : ¬ ∃ θ : M → ℝ, ContinuousOn θ Q.rPlus ∧ ∀ x ∈ Q.rPlus, (Circle.exp (θ x) : ℂ) = α₀ x)
    (hR : IsPreconnected ({x | Q.height x = 0} ∩ {x | 0 < Q.sign x})) {α : M → ℂ} {β : M → ℝ}
    (hβ : Continuous β) (hαβ : ∀ x ∈ Q.side, α x = α₀ x * (Circle.exp (β x) : ℂ))
    (hone : ∀ x ∈ Q.side, α x = 1 ↔ α₀ x = 1) :
    IsPreconnected {p : M × ℝ | p.1 ∈ {x | Q.height x = 0} ∩ {x | 0 < Q.sign x} ∧
      (Circle.exp p.2 : ℂ) = α p.1} := by
  have hR0 : outerPart Q 0 true = Q.rPlus := Set.ext fun x => by
    simp [outerPart, Piece.sideSign, Piece.rPlus, Piece.edge]
  have hmem (r : ℝ) (x : M) : x ∈ outerPart Q r true ↔ Q.height x = 0 ∧ r ≤ Q.sign x := by
    simp [outerPart, Piece.sideSign, Piece.edge]
  have hside (x : M) (hx : Q.height x = 0) : x ∈ Q.side := hx.ge
  refine isPreconnected_angles ?_ (fun x hx => ?_) hR ?_ ?_
  · exact ((hα.contMDiff.continuous.mul (continuous_subtype_val.comp
      (Circle.exp.continuous.comp hβ))).continuousOn).congr fun x hx => hαβ x (hside x hx.1)
  · rw [hαβ x (hside x hx.1), norm_mul, Circle.norm_coe, mul_one, hα.norm_eq_one x hx.1.ge]
  · refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    set r := min δ₀ (min (Q.sign x) (Q.sign y))
    have hr0 : 0 < r := lt_min hs.1 (lt_min hx.1.2 hy.1.2)
    obtain ⟨q, hq, hqm, hqo, hqα⟩ := exists_push_of_isStraight hs hr0.le (min_le_left _ _) true
    rw [hR0] at hq hqm hqα
    have hin (z : M) (hz : Q.height z = 0) (hrz : r ≤ Q.sign z) (h1 : α z = 1) :
        z ∈ q '' (Q.rim α₀ ∩ Q.rPlus) :=
      ⟨z, ⟨⟨hz, (hone z (hside z hz)).1 h1⟩, hz, hr0.le.trans hrz⟩, hqo z ((hmem r z).2 ⟨hz, hrz⟩)⟩
    refine ⟨q '' (Q.rim α₀ ∩ Q.rPlus), ?_, hin x hx.1.1 ?_ hx.2, hin y hy.1.1 ?_ hy.2,
      hr.image q (hq.mono inter_subset_right)⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨h1, h2⟩ := (hmem r _).1 (hqm hz.2)
      exact ⟨⟨h1, hr0.trans_le h2⟩, (hone _ (hside _ h1)).2 ((hqα z hz.2).trans hz.1.2)⟩
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · rintro ⟨θ, hθ, hθα⟩
    obtain ⟨q, hq, hqm, -, hqα⟩ := exists_push_of_isStraight hs hs.1.le le_rfl true
    rw [hR0] at hq hqm hqα
    have hq' (x : M) (hx : x ∈ Q.rPlus) : q x ∈ {x | Q.height x = 0} ∩ {x | 0 < Q.sign x} :=
      have h := (hmem δ₀ _).1 (hqm hx)
      ⟨h.1, hs.1.trans_le h.2⟩
    refine hl ⟨fun x => θ (q x) - β (q x), (hθ.comp hq hq').sub (hβ.comp_continuousOn hq),
      fun x hx => ?_⟩
    rw [Circle.exp_sub, Circle.coe_div, hθα _ (hq' x hx), hαβ _ (hside _ (hq' x hx).1),
      mul_div_cancel_right₀ _ (Circle.coe_ne_zero _), hqα x hx]

variable [CompactSpace M] {fp fm : ℂ → M} {p : ℝ → M}

/-- **A sheet off two discs.**  A sheet with one curve in each part of the edge is moved off a disc
in each part, such that its angle along a given path between the discs does not change. -/
theorem exists_sheet_offDiscs (hα : Q.IsSheet α₀) (hs : Q.IsStraight α₀ δ₀)
    (hrp : IsConnected (Q.rim α₀ ∩ Q.rPlus))
    (hlp : ¬ ∃ θ : M → ℝ, ContinuousOn θ Q.rPlus ∧ ∀ x ∈ Q.rPlus, (Circle.exp (θ x) : ℂ) = α₀ x)
    (hlm : ¬ ∃ θ : M → ℝ, ContinuousOn θ Q.rMinus ∧ ∀ x ∈ Q.rMinus, (Circle.exp (θ x) : ℂ) = α₀ x)
    (hRp : IsPreconnected {x | Q.height x = 0 ∧ 0 < Q.sign x})
    (hRm : IsPreconnected {x | Q.height x = 0 ∧ Q.sign x < 0})
    (hfpc : ContinuousOn fp (closedBall 0 2)) (hfpi : InjOn fp (closedBall 0 2))
    (hfp : ∀ w ∈ closedBall (0 : ℂ) 2, Q.height (fp w) = 0 ∧ 0 < Q.sign (fp w))
    (hfmc : ContinuousOn fm (closedBall 0 2)) (hfmi : InjOn fm (closedBall 0 2))
    (hfm : ∀ w ∈ closedBall (0 : ℂ) 2, Q.height (fm w) = 0 ∧ Q.sign (fm w) < 0)
    (hp : ContinuousOn p (Icc 0 1)) (hps : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ Q.side)
    (hp0 : p 0 ∈ fm '' closedBall 0 1) (hp1 : p 1 ∈ fp '' closedBall 0 1) :
    ∃ (Φ : M ≃ₜ M) (α : M → ℂ) (δ : ℝ), Q.IsSheet α ∧ Q.IsStraight α δ ∧ EqOn α α₀ Q.sutures ∧
      (∀ᶠ x in 𝓝ˢ (fp '' closedBall 0 1 ∪ fm '' closedBall 0 1), α x = -1) ∧
      (¬ ∃ θ : M → ℝ, ContinuousOn θ Q.rPlus ∧ ∀ x ∈ Q.rPlus, (Circle.exp (θ x) : ℂ) = α x) ∧
      (¬ ∃ θ : M → ℝ, ContinuousOn θ Q.rMinus ∧ ∀ x ∈ Q.rMinus, (Circle.exp (θ x) : ℂ) = α x) ∧
      Φ '' Q.sheet α₀ = Q.sheet α ∧ Φ '' (Q.rim α₀ ∩ Q.rPlus) = Q.rim α ∩ Q.rPlus ∧
      Φ '' (Q.rim α₀ ∩ Q.rMinus) = Q.rim α ∩ Q.rMinus ∧
      ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, α (p t) = (Circle.exp (2 * π * θ t) : ℂ)) ∧ θ 0 = θ 1 := by
  have hh := Q.isCompactSide.contMDiff
  have hreg := Q.isCompactSide.regular
  have hδ := hs.1
  have hRP : outerPart Q 0 true = Q.rPlus := Set.ext fun x => by
    simp [outerPart, Piece.sideSign, Piece.rPlus, Piece.edge]
  have hRM : outerPart Q 0 false = Q.rMinus := Set.ext fun x => by
    simp [outerPart, Piece.sideSign, Piece.rMinus, Piece.edge]
  have hsub : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall one_le_two
  obtain ⟨α₁, β, hα₁, hβ, hαβ, hone, hband, hflat⟩ := exists_flat_sheet hα (r := δ₀ / 4)
    (by positivity)
  -- the discs are moved into sets where the flat sheet map is minus one
  set Op : Set M := {x | 0 < Q.sign x}
  set Om : Set M := {x | Q.sign x < 0}
  set Vp : Set M := {x | ‖α₀ x + 1‖ < 1 / 4 ∧ δ₀ / 2 < Q.sign x}
  set Vm : Set M := {x | ‖α₀ x + 1‖ < 1 / 4 ∧ Q.sign x < -(δ₀ / 2)}
  have hOp : IsOpen Op := isOpen_lt continuous_const Q.continuous_sign
  have hOm : IsOpen Om := isOpen_lt Q.continuous_sign continuous_const
  have hV : IsOpen {x | ‖α₀ x + 1‖ < 1 / 4} :=
    isOpen_lt (hα.contMDiff.continuous.add continuous_const).norm continuous_const
  have hVp : IsOpen Vp := hV.inter (isOpen_lt continuous_const Q.continuous_sign)
  have hVm : IsOpen Vm := hV.inter (isOpen_lt Q.continuous_sign continuous_const)
  have hVpO : Vp ⊆ Op := fun x hx => (half_pos hδ).trans hx.2
  have hVmO : Vm ⊆ Om := fun x hx => hx.2.trans (by linarith)
  have hαp (x : M) (hx : x ∈ Vp) : α₁ x = -1 :=
    hflat x hx.1.le ((by linarith [hx.2] : 2 * (δ₀ / 4) ≤ Q.sign x).trans (le_abs_self _))
  have hαm (x : M) (hx : x ∈ Vm) : α₁ x = -1 :=
    hflat x hx.1.le ((by linarith [hx.2] : 2 * (δ₀ / 4) ≤ -Q.sign x).trans (neg_le_abs _))
  obtain ⟨Ψp, c, hΨp, hc, hcV, hfc⟩ := exists_isMoveIn_disc hh hreg hOp hRp (hfpc.mono hsub)
    (hfpi.mono hsub) (fun w hw => hfp w (hsub hw)) hVp (by
      obtain ⟨x, hx, h1⟩ := exists_eq_neg_one hα hs true (hRP ▸ hlp)
      have h2 : δ₀ ≤ Q.sign x := by simpa [Piece.sideSign] using hx.2
      exact ⟨x, ⟨hx.1, hδ.trans_le h2⟩, by simp [h1], by linarith⟩)
  obtain ⟨Ψm, cm, hΨm, -, hcmV, hfmc'⟩ := exists_isMoveIn_disc hh hreg hOm hRm (hfmc.mono hsub)
    (hfmi.mono hsub) (fun w hw => hfm w (hsub hw)) hVm (by
      obtain ⟨x, hx, h1⟩ := exists_eq_neg_one hα hs false (hRM ▸ hlm)
      have h2 : δ₀ ≤ -Q.sign x := by simpa [Piece.sideSign] using hx.2
      exact ⟨x, ⟨hx.1, by show Q.sign x < 0; linarith⟩, by simp [h1], by linarith⟩)
  have hkeep {O O' : Set M} {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΦ : IsMoveIn Q.height O Φ)
      (hd : Disjoint O O') (x : M) : Φ x ∈ O' ↔ x ∈ O' := by
    by_cases hx : x ∈ O
    · exact iff_of_false (disjoint_left.1 hd (hΦ.mem_iff.2 hx)) (disjoint_left.1 hd hx)
    · rw [hΦ.eq_self hx]
  have hpm : Disjoint Op Om := disjoint_left.2 fun x (h1 : 0 < Q.sign x) h2 => lt_asymm h1 h2
  -- the angle along the path changes by whole turns, which a return of the upper disc takes back
  have hΨs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Ψp (Ψm (p t)) ∈ Q.side :=
    (hps t ht).trans_eq ((hΨp.apply_eq _).trans (hΨm.apply_eq _)).symm
  have hΨc : ContinuousOn (fun t => Ψp (Ψm (p t))) (Icc 0 1) :=
    (Ψp.continuous.comp Ψm.continuous).comp_continuousOn hp
  obtain ⟨θ, hθ, hθα⟩ := exists_angle_path (z := fun t => α₁ (Ψp (Ψm (p t))))
    (hα₁.contMDiff.continuous.comp_continuousOn hΨc) fun t ht => hα₁.norm_eq_one _ (hΨs t ht)
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨v, hv, hv1⟩ : ∃ v ∈ closedBall (0 : ℂ) 1, c v = Ψp (Ψm (p 1)) := by
    obtain ⟨w, hw, hwp⟩ := hp1
    rw [← hwp, hΨm.eq_self (disjoint_left.1 hpm (hfp w (hsub hw)).2)]
    exact hfc hw
  have hm0 : Ψm (p 0) ∈ Vm := by
    obtain ⟨w, hw, hwp⟩ := hp0
    obtain ⟨w', hw', hw'p⟩ := hfmc' hw
    rw [← hwp, ← comp_apply (f := Ψm), ← hw'p]
    exact hcmV (hsub hw')
  have hp0' : Ψp (Ψm (p 0)) = Ψm (p 0) := hΨp.eq_self (disjoint_right.1 hpm (hVmO hm0))
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext (((hθα 0 hI0).trans
    ((congrArg α₁ hp0').trans (hαm _ hm0))).trans ((hθα 1 hI1).trans
      (hαp _ (hv1 ▸ hcV (hsub hv)))).symm))
  obtain ⟨T, u, hT, hTV, hTu⟩ := hc.exists_return hh hreg hα₁.contMDiff.continuous
    hα₁.norm_eq_one hOp (isPreconnected_edgeAngles hα hs hrp.isPreconnected hlp hRp hβ hαβ hone) hVp
    hVpO hcV (θ := π) (fun x hx => by rw [hαp x hx, Circle.coe_exp, Complex.exp_pi_mul_I]) m
  -- the move
  set R := (Ψm.trans Ψp).trans T
  have hRa (x : M) : R x = T (Ψp (Ψm x)) := rfl
  have hOp0 : Op ⊆ {x | Q.sign x ≠ 0} := fun x (hx : 0 < Q.sign x) => hx.ne'
  have hOm0 : Om ⊆ {x | Q.sign x ≠ 0} := fun x (hx : Q.sign x < 0) => hx.ne
  have hR : IsMoveIn Q.height {x | Q.sign x ≠ 0} R :=
    ((hΨm.mono hOm0).trans (hΨp.mono hOp0)).trans (hT.toIsMoveIn.mono hOp0)
  have hRp (x : M) : R x ∈ Op ↔ x ∈ Op := by
    rw [hRa, hT.toIsMoveIn.mem_iff, hΨp.mem_iff, hkeep hΨm hpm.symm]
  have hRm (x : M) : R x ∈ Om ↔ x ∈ Om := by
    rw [hRa, hkeep hT.toIsMoveIn hpm, hkeep hΨp hpm, hΨm.mem_iff]
  have hRP' (x : M) : R x ∈ Q.rPlus ↔ x ∈ Q.rPlus := by
    show Q.height (R x) = 0 ∧ 0 ≤ Q.sign (R x) ↔ Q.height x = 0 ∧ 0 ≤ Q.sign x
    rw [hR.apply_eq, ← not_lt, ← not_lt]
    exact and_congr_right fun _ => not_congr (hRm x)
  have hRM' (x : M) : R x ∈ Q.rMinus ↔ x ∈ Q.rMinus := by
    show Q.height (R x) = 0 ∧ Q.sign (R x) ≤ 0 ↔ Q.height x = 0 ∧ Q.sign x ≤ 0
    rw [hR.apply_eq, ← not_lt, ← not_lt]
    exact and_congr_right fun _ => not_congr (hRp x)
  have hRs (x : M) : R x ∈ Q.side ↔ x ∈ Q.side := by
    show 0 ≤ Q.height (R x) ↔ 0 ≤ Q.height x
    rw [hR.apply_eq]
  -- near the sutures nothing changes
  obtain ⟨L, hL, hLO, hLR⟩ := hR.exists_support
  obtain ⟨ε, hε, hLε⟩ := hL.isCompact.exists_forall_le' Q.continuous_sign.abs.continuousOn (a := 0)
    fun x hx => abs_pos.2 (hLO hx)
  set δ := min (δ₀ / 4) (ε / 2)
  have hδ' : 0 < δ := lt_min (by positivity) (half_pos hε)
  have hαR (x : M) (hx : |Q.sign x| ≤ δ) : α₁ (R x) = α₀ x := by
    rw [hLR x fun h => (hLε x h).not_gt ((hx.trans (min_le_right _ _)).trans_lt (half_lt_self hε)),
      hband x (hx.trans (min_le_left _ _))]
  have hnl {S : Set M} (hS : S ⊆ Q.side) (hRS : ∀ x, R x ∈ S ↔ x ∈ S)
      (hl : ¬ ∃ θ : M → ℝ, ContinuousOn θ S ∧ ∀ x ∈ S, (Circle.exp (θ x) : ℂ) = α₀ x) :
      ¬ ∃ θ : M → ℝ, ContinuousOn θ S ∧ ∀ x ∈ S, (Circle.exp (θ x) : ℂ) = (α₁ ∘ R) x := by
    rintro ⟨θ, hθ, hθα⟩
    have hRS' (x : M) (hx : x ∈ S) : R.symm x ∈ S := (hRS _).1 (by rwa [R.apply_symm_apply])
    refine hl ⟨fun x => θ (R.symm x) - β x,
      (hθ.comp R.symm.continuous.continuousOn hRS').sub hβ.continuousOn, fun x hx => ?_⟩
    rw [Circle.exp_sub, Circle.coe_div, hθα _ (hRS' x hx), comp_apply, R.apply_symm_apply,
      hαβ x (hS hx), mul_div_cancel_right₀ _ (Circle.coe_ne_zero _)]
  have himage {A B : Set M} (h : ∀ x, x ∈ B ↔ R x ∈ A) : R.toHomeomorph.symm '' A = B := by
    rw [R.toHomeomorph.image_symm]
    exact Set.ext fun x => (h x).symm
  have hone' (x : M) (hx : x ∈ Q.side) : (α₁ ∘ R) x = 1 ↔ α₀ (R x) = 1 := hone _ ((hRs x).2 hx)
  refine ⟨R.toHomeomorph.symm, α₁ ∘ R, δ, hR.isSheet_comp hα₁, ?_, fun x hx => hαR x ?_, ?_,
    hnl (fun x hx => hx.1.ge) hRP' hlp, hnl (fun x hx => hx.1.ge) hRM' hlm, himage fun x => ?_,
    himage fun x => ?_, himage fun x => ?_,
    fun t => (θ t + u (Ψp (Ψm (p t)))) / (2 * π), ?_, fun t ht => ?_, ?_⟩
  · obtain ⟨h0, h1, U, E, hU, hSU, hE, hbij, hfib⟩ := isStraight_of_le hs hδ'
      ((min_le_left _ _).trans (by linarith))
    refine ⟨h0, h1, U, E, hU, hSU, hE, hbij, fun x hx t ht => ⟨(hfib x hx t ht).1, ?_⟩⟩
    rw [comp_apply, comp_apply, hαR _ (hbij.mapsTo (mk_mem_prod hx ht)).2,
      hαR x (by rw [hx.2, abs_zero]; exact hδ'.le), (hfib x hx t ht).2]
  · rw [hx.2, abs_zero]
    exact hδ'.le
  · refine mem_of_superset (((hVp.union hVm).preimage R.continuous).mem_nhdsSet.2
      (union_subset ?_ ?_)) fun x hx => hx.elim (hαp _) (hαm _)
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨v, hv, hvw⟩ := hfc hw
      refine .inl ?_
      rw [hRa, hΨm.eq_self (disjoint_left.1 hpm (hfp w (hsub hw)).2), ← comp_apply (f := Ψp), ← hvw]
      exact hTV hv
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨v, hv, hvw⟩ := hfmc' hw
      have h1 : Ψm (fm w) ∈ Vm := by
        rw [← comp_apply (f := Ψm), ← hvw]
        exact hcmV (hsub hv)
      have h2 : Ψm (fm w) ∉ Op := disjoint_right.1 hpm (hVmO h1)
      refine .inr ?_
      rwa [hRa, hΨp.eq_self h2, hT.toIsMoveIn.eq_self h2]
  · exact ⟨fun h => ⟨(hRs x).2 h.1, (hone' x h.1).1 h.2⟩,
      fun h => ⟨(hRs x).1 h.1, (hone' x ((hRs x).1 h.1)).2 h.2⟩⟩
  · refine ⟨fun h => ⟨⟨(hR.apply_eq x).trans h.1.1, (hone' x h.1.1.ge).1 h.1.2⟩, (hRP' x).2 h.2⟩,
      fun h => ?_⟩
    have hx := (hR.apply_eq x).symm.trans h.1.1
    exact ⟨⟨hx, (hone' x hx.ge).2 h.1.2⟩, (hRP' x).1 h.2⟩
  · refine ⟨fun h => ⟨⟨(hR.apply_eq x).trans h.1.1, (hone' x h.1.1.ge).1 h.1.2⟩, (hRM' x).2 h.2⟩,
      fun h => ?_⟩
    have hx := (hR.apply_eq x).symm.trans h.1.1
    exact ⟨⟨hx, (hone' x hx.ge).2 h.1.2⟩, (hRM' x).1 h.2⟩
  · exact (hθ.add (hT.continuousOn.comp hΨc hΨs)).div_const _
  · rw [mul_div_cancel₀ _ (by positivity), Circle.exp_add, Circle.coe_mul, hθα t ht]
    exact hT.turn _ (hΨs t ht)
  · show (θ 0 + u (Ψp (Ψm (p 0)))) / (2 * π) = (θ 1 + u (Ψp (Ψm (p 1)))) / (2 * π)
    rw [hp0', hT.eq_zero _ (disjoint_right.1 hpm (hVmO hm0)), ← hv1, hTu v hv, hm, add_zero]

end FurtherTheorems.ZeroSurgery
