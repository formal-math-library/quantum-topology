/-
Straight pairs compressed away from the edge.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.Tubes
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Compress

/-!
# Straight pairs compressed away from the edge

A component of one sheet cut by the other that misses the edge and has positive weight is removed
by a surgery which turns the second map by a constant near the edge.  Repeating this gives a pair
in the same classes, still straight, in which no such component is left.

## Main definitions

* `FloerLinks.GrigsbyNi.IsConstNearEdge`, `FloerLinks.GrigsbyNi.IsReducedInside`

## Main results

* `FloerLinks.GrigsbyNi.exists_fewer_inside`
* `FloerLinks.GrigsbyNi.exists_reducedInside`
* `FloerLinks.GrigsbyNi.LiftedExterior.IsStraightPair.exists_reduced`
-/

noncomputable section

open Set Metric Filter Topology Function Real
open scoped Manifold ContDiff

namespace FloerLinks

namespace GrigsbyNi

open Canon Canon.Sutured Manifold3.DoubleSum

/-- A point of the circle at the turn `w` on either side of one. -/
theorem nearTurn_of_gap_eq_zero {N : Type} {ψ : N → ℂ} (hn : ∀ x, ‖ψ x‖ = 1) {w : ℝ} (h0 : 0 < w)
    (h1 : w < 1 / 8) {x : N} (hx : gap ψ w x = 0) :
    ψ x ≠ 1 ∧ ((nearTurn (ψ x) = w ∧ sheetTurn (ψ x) = w) ∨
      (nearTurn (ψ x) = -w ∧ sheetTurn (ψ x) = 1 - w)) := by
  obtain ⟨hne, hor⟩ := (gap_eq_zero_iff hn h0 (by linarith)).1 hx
  have hcos : 1 / 4 ≤ cos (2 * π * w) := by
    have hb : |2 * π * w| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      nlinarith [pi_lt_four, pi_pos]
    nlinarith [one_sub_sq_div_two_le_cos (x := 2 * π * w),
      sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2]
  have hre : 1 / 4 ≤ (ψ x).re := by simp only [gap] at hx; linarith
  have key : ∀ {s : ℝ}, |s| < 1 / 4 → ψ x = (Circle.exp (2 * π * s) : ℂ) →
      nearTurn (ψ x) = s := fun {s} hs hz => by
    rw [nearTurn_eq hre, hz, signedTurn_exp hs]
  refine ⟨hne, hor.imp (fun ht => ⟨key (by rw [abs_of_pos h0]; linarith) ?_, ht⟩)
    fun ht => ⟨key (by rw [abs_neg, abs_of_pos h0]; linarith) ?_, ht⟩⟩
  · rw [← ht, exp_sheetTurn (hn x) hne]
  · rw [← exp_sheetTurn (hn x) hne, ht]
    refine congrArg Subtype.val (exp_two_pi_eq_iff.2 ⟨1, ?_⟩)
    push_cast; ring

/-- The distance to the radial projection to a circle about the origin. -/
theorem norm_sub_radial {w : ℂ} (hw : ‖w‖ ≠ 0) (r : ℝ) :
    ‖w - ((r / ‖w‖ : ℝ) : ℂ) * w‖ = |‖w‖ - r| := by
  rw [show w - ((r / ‖w‖ : ℝ) : ℂ) * w = ((1 - r / ‖w‖ : ℝ) : ℂ) * w by push_cast; ring, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  conv_lhs => arg 2; rw [← abs_norm]
  rw [← abs_mul, sub_mul, one_mul, div_mul_cancel₀ _ hw]

/-- A function that is one constant near the zeros of `h`. -/
def IsConstNearEdge {N : Type} (h u : N → ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∃ c : ℝ, ∀ x, |h x| < δ → u x = c

/-- Sums of functions constant near the edge are constant near it. -/
theorem IsConstNearEdge.add {N : Type} {h u v : N → ℝ} (hu : IsConstNearEdge h u)
    (hv : IsConstNearEdge h v) : IsConstNearEdge h fun x => u x + v x := by
  obtain ⟨δ, hδ, c, hc⟩ := hu
  obtain ⟨η, hη, d, hd⟩ := hv
  refine ⟨min δ η, lt_min hδ hη, c + d, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hx
  show u x + v x = c + d
  rw [hc x h1, hd x h2]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- For all small widths no component with zeros of the first sheet cut by the second that misses
the edge has positive weight. -/
def IsReducedInside (h : N → ℝ) (φ ψ : N → ℂ) : Prop :=
  ∃ ε > (0 : ℝ), ∀ w ∈ Ioo 0 ε, ∀ x ∈ sheet h φ ∩ {x | 0 ≤ gap ψ w x},
    (∀ y ∈ connectedComponentIn (sheet h φ ∩ {x | 0 ≤ gap ψ w x}) x, h y ≠ 0) →
    (connectedComponentIn (sheet h φ ∩ {x | 0 ≤ gap ψ w x}) x ∩ {x | gap ψ w x = 0}).Nonempty →
      ∀ m, HasWeight (gap ψ w) (connectedComponentIn (sheet h φ ∩ {x | 0 ≤ gap ψ w x}) x) m →
        m ≤ 0

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {h : N → ℝ} {φ ψ : N → ℂ}

/-- A component with zeros and positive weight that misses the edge frames a surgery away from the
edge. -/
theorem exists_capFrame_inside (hN : IsOrientableManifold 3 N) (hc : IsCrossing h φ ψ) {w : ℝ}
    (hw : 0 < w) (hw8 : w < 1 / 8)
    (hpar : ∀ c, |c| = w → IsCrossing h φ (turn ψ fun _ => c))
    (hcut : IsCut (sheet h φ) {x | 3 / 4 < (φ x).re} h (fun y => nearTurn (φ y)) (gap ψ w))
    {x₀ : N} (hx₀ : x₀ ∈ sheet h φ ∩ {x | 0 ≤ gap ψ w x})
    (hin : ∀ y ∈ connectedComponentIn (sheet h φ ∩ {x | 0 ≤ gap ψ w x}) x₀, h y ≠ 0)
    (hzero : (connectedComponentIn (sheet h φ ∩ {x | 0 ≤ gap ψ w x}) x₀ ∩
      {x | gap ψ w x = 0}).Nonempty)
    {m : ℤ}
    (hm : HasWeight (gap ψ w) (connectedComponentIn (sheet h φ ∩ {x | 0 ≤ gap ψ w x}) x₀) m)
    (hpos : 0 < m) :
    ∃ (e : ℝ) (U : Set N) (H : N → ℝ) (P : Set N),
      IsCapFrame h φ (turn ψ fun _ => -(e * w)) U H e P ∧ IsPreconnected P ∧
      (P ∩ {x | H x = 0}).Nonempty ∧ HasWeight H P m ∧ m ≠ 1 ∧
      ∃ δ > (0 : ℝ), U ⊆ {x | δ ≤ h x} := by
  have hψn := hc.right.norm_eq_one
  have hw12 : w < 1 / 2 := by linarith
  set D := sheet h φ ∩ {x | 0 ≤ gap ψ w x}
  set P := connectedComponentIn D x₀
  have hgc := hcut.contMDiff.continuous
  have hhc := hc.left.isCompactSide.contMDiff.continuous
  have hPc : IsClosed P := TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
    (hc.left.isClosed_sheet.inter (isClosed_le continuous_const hgc)) _
  obtain ⟨V, hV, hPV⟩ := hcut.exists_isOpen_component hN hx₀
  have hPsub : P ⊆ D := connectedComponentIn_subset _ _
  have hPcpt : IsCompact P := hcut.isCompact_nonneg.of_isClosed_subset hPc hPsub
  -- the component is a positive distance from the edge
  obtain ⟨z, hz, hzmin⟩ := hPcpt.exists_isMinOn ⟨x₀, mem_connectedComponentIn hx₀⟩
    hhc.continuousOn
  have hhz : 0 < h z := lt_of_le_of_ne (hPsub hz).1.1 (hin z hz).symm
  -- all zeros on it are on one side
  set ρ : N → ℝ := fun x => smoothTransition ((nearTurn (ψ x) + w) / (2 * w))
  have hρ : Continuous ρ := (smoothTransition.contDiff (n := 1)).continuous.comp
    ((hc.right.contMDiff_nearTurn.continuous.add continuous_const).div_const _)
  have hside : ∀ {x}, gap ψ w x = 0 →
      (sheetTurn (ψ x) = w ∧ ρ x = 1) ∨ (sheetTurn (ψ x) = 1 - w ∧ ρ x = 0) := fun {x} hx => by
    obtain ⟨-, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := nearTurn_of_gap_eq_zero hψn hw hw8 hx
    · refine Or.inl ⟨hb, smoothTransition.one_of_one_le ?_⟩
      rw [ha, le_div_iff₀ (by linarith)]; linarith
    · refine Or.inr ⟨hb, smoothTransition.zero_of_nonpos ?_⟩
      rw [ha, neg_add_cancel, zero_div]
  have hconst := hcut.constant_of_weight_pos hN hPc hV hPV isPreconnected_connectedComponentIn
    hzero hm hpos hρ fun x _ h0 => (hside h0).symm.imp And.right And.right
  obtain ⟨z₀, hz₀, hz₀0⟩ := hzero
  obtain ⟨e, he, heval⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ x ∈ P, gap ψ w x = 0 →
      sheetTurn (ψ x) = (1 - e) / 2 + e * w := by
    rcases hside hz₀0 with ⟨-, h1⟩ | ⟨-, h1⟩
    · refine ⟨1, Or.inl rfl, fun x hx h0 => ?_⟩
      rcases hside h0 with ⟨h2, -⟩ | ⟨-, h3⟩
      · rw [h2]; ring
      · exact absurd ((hconst x hx h0 z₀ hz₀ hz₀0).symm.trans h3) (by rw [h1]; exact one_ne_zero)
    · refine ⟨-1, Or.inr rfl, fun x hx h0 => ?_⟩
      rcases hside h0 with ⟨-, h3⟩ | ⟨h2, -⟩
      · exact absurd ((hconst x hx h0 z₀ hz₀ hz₀0).symm.trans h3) (by rw [h1]; exact zero_ne_one)
      · rw [h2]; ring
  set η := turnWidth (w / 2) with hη
  have hηp : 0 < η := turnWidth_pos (half_pos hw) (by linarith)
  set H : N → ℝ := fun x => e * farTurn η (ψ x) + ((1 - e) / 2 - w)
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H :=
    (contMDiff_const.mul ((contDiff_farTurn η).contMDiff.comp hc.right.contMDiff)).add
      contMDiff_const
  set U : Set N := V ∩ {x | 3 / 4 < (φ x).re} ∩ {x | η < Complex.normSq (ψ x - 1)} ∩
    {x | H x < 1 - 2 * w} ∩ {x | h z / 2 < h x}
  have hU : IsOpen U := ((((hV.inter (isOpen_lt continuous_const
    (Complex.continuous_re.comp hc.left.contMDiff.continuous))).inter
    (isOpen_lt continuous_const (Complex.continuous_normSq.comp
      (hc.right.contMDiff.continuous.sub continuous_const)))).inter
    (isOpen_lt hH.continuous continuous_const))).inter (isOpen_lt continuous_const hhc)
  have hval : ∀ {x}, η < Complex.normSq (ψ x - 1) →
      ψ x ≠ 1 ∧ H x = e * sheetTurn (ψ x) + ((1 - e) / 2 - w) := fun {x} hx =>
    ⟨fun h1 => by rw [h1, sub_self, map_zero] at hx; linarith,
      by
      show e * farTurn η (ψ x) + _ = _
      rw [farTurn_eq hηp (hψn x) hx.le]⟩
  have hηlt : ∀ {x}, 0 ≤ gap ψ w x → η < Complex.normSq (ψ x - 1) := fun {x} hx => by
    rw [normSq_sub_one (hψn x)]
    have : cos (2 * π * w) < cos (2 * π * (w / 2)) :=
      cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
        (by nlinarith [pi_pos])
    simp only [gap] at hx
    rw [hη, turnWidth]
    linarith
  have hPU : P = sheet h φ ∩ U ∩ {x | 0 ≤ H x} := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨hxS, hxg⟩, hxV⟩ := hPV.subset hx
      obtain ⟨hne, hmem⟩ := (gap_nonneg_iff hψn hw hw12).1 hxg
      obtain ⟨-, hHx⟩ := hval (hηlt hxg)
      have hlt : H x < 1 - 2 * w := by
        rw [hHx]
        rcases he with rfl | rfl
        · rcases hmem.2.lt_or_eq with h' | h'
          · linarith
          · have := heval x hx ((gap_eq_zero_iff hψn hw hw12).2 ⟨hne, Or.inr h'⟩)
            linarith
        · rcases hmem.1.lt_or_eq with h' | h'
          · linarith
          · have := heval x hx ((gap_eq_zero_iff hψn hw hw12).2 ⟨hne, Or.inl h'.symm⟩)
            linarith
      refine ⟨⟨hxS, ⟨⟨⟨hxV, ?_⟩, hηlt hxg⟩, hlt⟩, ?_⟩, ?_⟩
      · show 3 / 4 < (φ x).re
        rw [hxS.2, Complex.one_re]; norm_num
      · show h z / 2 < h x
        linarith [isMinOn_iff.1 hzmin x hx]
      · show 0 ≤ H x
        rw [hHx]
        rcases he with rfl | rfl <;> linarith [hmem.1, hmem.2]
    · rintro ⟨⟨hxS, ⟨⟨⟨hxV, -⟩, hxη⟩, hxlt⟩, -⟩, hx0 : 0 ≤ H x⟩
      obtain ⟨hne, hHx⟩ := hval hxη
      change H x < 1 - 2 * w at hxlt
      rw [hHx] at hx0 hxlt
      refine hPV.superset ⟨⟨hxS, (gap_nonneg_iff hψn hw hw12).2 ⟨hne, ?_⟩⟩, hxV⟩
      rcases he with rfl | rfl <;> constructor <;> linarith
  have hzeros : P ∩ {x | H x = 0} = P ∩ {x | gap ψ w x = 0} := by
    ext x
    refine and_congr_right fun hx => ?_
    obtain ⟨⟨-, hxg⟩, -⟩ := hPV.subset hx
    obtain ⟨hne, hHx⟩ := hval (hηlt hxg)
    show H x = 0 ↔ gap ψ w x = 0
    rw [hHx]
    refine ⟨fun h0 => (gap_eq_zero_iff hψn hw hw12).2 ⟨hne, ?_⟩, fun h0 => ?_⟩
    · rcases he with rfl | rfl
      · left; linarith
      · right; linarith
    · rw [heval x hx h0]
      rcases he with rfl | rfl <;> ring
  refine ⟨e, U, H, P, ⟨hpar _ ?_, hU, fun x hx => hx.1.1.1.2, hH, he, fun x hx => ?_,
    fun x hx => ?_, hPcpt, hPU⟩, isPreconnected_connectedComponentIn,
    hzeros ▸ ⟨z₀, hz₀, hz₀0⟩, ?_, fun h1 => ?_, h z / 2, half_pos hhz,
    fun x hx => (show h z / 2 < h x from hx.2).le⟩
  · rcases he with rfl | rfl <;> simp [abs_of_pos hw]
  · obtain ⟨-, hHx⟩ := hval hx.1.1.2
    have hmem := sheetTurn_mem_Ioo (ψ x)
    rw [hHx]
    rcases he with rfl | rfl <;> constructor <;> linarith [hmem.1, hmem.2]
  · obtain ⟨hne, hHx⟩ := hval hx.1.1.2
    show turn ψ (fun _ => -(e * w)) x = _
    rw [turn_apply_const]
    conv_lhs => rw [← exp_sheetTurn (hψn x) hne]
    rw [← Circle.coe_mul, ← Circle.exp_add, ← mul_add, hHx]
    refine congrArg Subtype.val (exp_two_pi_eq_iff.2 ?_)
    rcases he with rfl | rfl
    · exact ⟨0, by push_cast; ring⟩
    · exact ⟨1, by push_cast; ring⟩
  · obtain ⟨a, c, ha, hcc, rfl⟩ := hm
    exact ⟨a, c, ha, hcc.of_homeomorph (Homeomorph.setCongr hzeros.symm), rfl⟩
  · obtain ⟨y, hy, -, hye⟩ := hcut.exists_edge_zero hN hPc hV hPV (h1 ▸ hm)
    exact hin y hy hye

/-- A component with zeros and positive weight that misses the edge gives a surgery with fewer
crossings whose turn is constant near the edge. -/
theorem exists_fewer_inside (hN : IsOrientableManifold 3 N) (hc : IsCrossing h φ ψ)
    (hred : ¬ IsReducedInside h φ ψ) {b : ℕ} (hb : EulerBound (sheet h ψ) b) :
    ∃ v : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v ∧ IsConstNearEdge h v ∧
      IsCrossing h φ (turn ψ v) ∧ EulerBound (sheet h (turn ψ v)) b ∧
      crossingCount h φ (turn ψ v) < crossingCount h φ ψ := by
  obtain ⟨ε₀, hε₀, hε₀40, hcutw⟩ := hc.exists_width
  obtain ⟨ε₁, hε₁, hpar⟩ := hc.exists_parallel
  simp only [IsReducedInside, not_exists, not_and, not_forall, not_le, exists_prop] at hred
  obtain ⟨w, hw, x₀, hx₀, hin, hzero, m, hm, hpos⟩ := hred (min ε₀ ε₁) (lt_min hε₀ hε₁)
  obtain ⟨hwε₀, hwε₁⟩ := lt_min_iff.1 hw.2
  have hc1 : ∀ c, |c| = w → |c| < ε₁ := fun c hc' => hc' ▸ hwε₁
  obtain ⟨e, U, H, P, fr, hPconn, hzne, hwt, hm1, δ, hδ, hUδ⟩ := exists_capFrame_inside hN hc
    hw.1 (by linarith) (fun c hc' => (hpar c (hc1 c hc')).1) (hcutw w ⟨hw.1, hwε₀⟩) hx₀ hin hzero
    hm hpos
  have hew : |-(e * w)| < ε₁ := by
    rcases fr.sign with rfl | rfl <;> simpa [abs_of_pos hw.1] using hwε₁
  obtain ⟨-, ⟨eT⟩, ⟨eC⟩⟩ := hpar _ hew
  obtain ⟨S⟩ := fr.nonempty_surgery
  refine ⟨fun x => -(e * w) + cappedTurn e S x, contMDiff_const.add (fr.contMDiff_cappedTurn S),
    ⟨δ, hδ, -(e * w), fun x hx => ?_⟩, ?_, ?_, ?_⟩
  · have hxU : x ∉ U := fun hU => (abs_lt.1 hx).2.not_ge (hUδ hU)
    simp [cappedTurn, S.eqOn fun hs => hxU (S.support_subset hs)]
  · rw [← turn_turn]; exact fr.isCrossing_new S
  · rw [← turn_turn]
    exact fr.eulerBound S hN hPconn hzne hwt hpos (fun h1 => absurd h1 hm1)
      (hb.of_homeomorph hc.right.isCompact_sheet eT)
  · rw [← turn_turn]
    unfold crossingCount
    rw [fr.inter_eq S, ncard_componentSet_eq eC]
    refine ncard_lt_ncard ?_ fr.isCrossing.finite_componentSet
    rw [← sdiff_self_inter]
    set ψw := turn ψ fun _ => -(e * w)
    have hA : (sheet h φ ∩ sheet h ψw) ∩ U = P ∩ {x | H x = 0} := by
      rw [fr.eq]
      ext x
      exact ⟨fun ⟨⟨a, b'⟩, c⟩ =>
        ⟨⟨⟨a, c⟩, ((fr.eq_one_iff c).1 b'.2).ge⟩, (fr.eq_one_iff c).1 b'.2⟩,
        fun ⟨⟨⟨a, c⟩, _⟩, d⟩ => ⟨⟨a, a.1, (fr.eq_one_iff c).2 d⟩, c⟩⟩
    refine componentSet_ssubset (A := (sheet h φ ∩ sheet h ψw) ∩ U) ?_ fr.isOpen rfl ?_
    · rw [hA]
      exact fr.isCompact.isClosed.inter (isClosed_eq fr.contMDiff.continuous continuous_const)
    · rw [hA]; exact hzne

/-- Crossing sheets can be replaced by sheets reduced inside, with turns constant near the
edge. -/
theorem exists_reducedInside (hN : IsOrientableManifold 3 N) (hc : IsCrossing h φ ψ) {a b : ℕ}
    (ha : EulerBound (sheet h φ) a) (hb : EulerBound (sheet h ψ) b) :
    ∃ u v : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v ∧
      IsConstNearEdge h u ∧ IsConstNearEdge h v ∧
      IsCrossing h (turn φ u) (turn ψ v) ∧ EulerBound (sheet h (turn φ u)) a ∧
      EulerBound (sheet h (turn ψ v)) b ∧ IsReducedInside h (turn φ u) (turn ψ v) ∧
      IsReducedInside h (turn ψ v) (turn φ u) := by
  induction hn : crossingCount h φ ψ using Nat.strong_induction_on generalizing φ ψ with
  | _ n ih =>
    subst hn
    have h0 : ∀ f : N → ℂ, turn f (fun _ => (0 : ℝ)) = f := fun f => funext fun x =>
      turn_eq_self rfl
    have hz : IsConstNearEdge h fun _ : N => (0 : ℝ) := ⟨1, one_pos, 0, fun _ _ => rfl⟩
    by_cases h1 : IsReducedInside h φ ψ
    · by_cases h2 : IsReducedInside h ψ φ
      · exact ⟨fun _ => 0, fun _ => 0, contMDiff_const, contMDiff_const, hz, hz,
          by simp only [h0]; exact ⟨hc, ha, hb, h1, h2⟩⟩
      · obtain ⟨u₁, hu₁, hk₁, hc₁, ha₁, hlt⟩ := exists_fewer_inside hN hc.symm h2 ha
        obtain ⟨u, v, hu, hv, hku, hkv, hrest⟩ := ih _ (by
          rw [crossingCount_comm]; exact hlt.trans_eq crossingCount_comm) hc₁.symm ha₁ hb rfl
        refine ⟨fun x => u₁ x + u x, v, hu₁.add hu, hv, hk₁.add hku, hkv, ?_⟩
        rw [← turn_turn]
        exact hrest
    · obtain ⟨v₁, hv₁, hk₁, hc₁, hb₁, hlt⟩ := exists_fewer_inside hN hc h1 hb
      obtain ⟨u, v, hu, hv, hku, hkv, hrest⟩ := ih _ hlt hc₁ ha hb₁ rfl
      refine ⟨u, fun x => v₁ x + v x, hu, hv₁.add hv, hku, hk₁.add hkv, ?_⟩
      rw [← turn_turn]
      exact hrest

namespace LiftedExterior

variable {n : ℕ} {X : LiftedExterior N n} {k : ℕ} {ε : ℤ}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
variable (X) in
/-- The side read in the cover is continuous on the domain of the covering map. -/
theorem continuousOn_side_proj : ContinuousOn (fun p => X.side (X.proj p)) X.domain :=
  X.isCompactSide.contMDiff.continuous.comp_continuousOn X.contMDiffOn_proj.continuousOn

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
variable (X) in
/-- Near the unit tori of the tubes the side is small. -/
theorem exists_tube_side_lt {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ i (s : ℝ) (w : ℂ), |‖w‖ - 1| < δ →
      |X.side (X.proj (X.tube i (s, w)))| < η := by
  have key : ∀ i, ∃ δ > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, |‖w‖ - 1| < δ →
      |X.side (X.proj (X.tube i (s, w)))| < η := fun i => by
    set K : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ sphere 0 1
    set T : Set (ℝ × ℂ) :=
      X.tube i ⁻¹' (X.domain ∩ (fun p => X.side (X.proj p)) ⁻¹' Ioo (-η) η)
    have hTo : IsOpen T := (X.continuousOn_side_proj.isOpen_inter_preimage X.isOpen_domain
      isOpen_Ioo).preimage (X.contDiff_tube i).continuous
    have hKT : K ⊆ T := fun q hq => by
      have hq1 : ‖q.2‖ = 1 := mem_sphere_zero_iff_norm.1 hq.2
      have hd := X.tube_mem_domain i (q := q) (by rw [hq1]; norm_num)
        (norm_ne_zero_iff.1 (by rw [hq1]; exact one_ne_zero))
      refine ⟨hd, ?_⟩
      show X.side (X.proj (X.tube i q)) ∈ Ioo (-η) η
      rw [(X.edge_iff _ (X.norm_tube_lt i q (by rw [hq1]; norm_num)).le hd.2).2
        (Or.inr ⟨i, q, hq1, rfl⟩)]
      exact ⟨neg_lt_zero.2 hη, hη⟩
    obtain ⟨δ, hδ, hδT⟩ := (isCompact_Icc.prod (isCompact_sphere _ _)).exists_thickening_subset_open
      hTo hKT
    refine ⟨min δ 1, lt_min hδ one_pos, fun s hs w hw => ?_⟩
    obtain ⟨hw1, hw2⟩ := lt_min_iff.1 hw
    have hw0 : (‖w‖ : ℝ) ≠ 0 := fun h => by rw [h] at hw2; norm_num at hw2
    refine abs_lt.2 (hδT (mem_thickening_iff.2
      ⟨(s, ((1 / ‖w‖ : ℝ) : ℂ) * w), ⟨hs, ?_⟩, ?_⟩)).2
    · rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (one_div_nonneg.2 (norm_nonneg w)), one_div_mul_cancel hw0]
    · rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, norm_sub_radial hw0]
      exact hw1
  choose δ hδ hδη using key
  obtain ⟨δ₀, hδ₀, hlt⟩ : ∃ d > (0 : ℝ), ∀ i, d ≤ δ i := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨1, one_pos, fun i => hn.elim i⟩
    · obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
      exact ⟨δ i, hδ i, fun j => hi j (Finset.mem_univ j)⟩
  refine ⟨δ₀, hδ₀, fun i s w hw => ?_⟩
  have h := hδη ((X.next ^ ⌊s⌋) i) (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ w
    (hw.trans_le (hlt _))
  rwa [← Int.fract_add_floor s, X.tube_add_int, X.proj_add_int]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
variable (X) in
/-- Near the wall the side is small. -/
theorem exists_wall_side_lt {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ (z : ℂ) (t : ℝ), |‖z‖ - X.radius| < δ → |X.side (X.proj (z, t))| < η := by
  set K : Set (ℂ × ℝ) := sphere (0 : ℂ) X.radius ×ˢ Icc (0 : ℝ) 1
  set T : Set (ℂ × ℝ) := X.domain ∩ (fun p => X.side (X.proj p)) ⁻¹' Ioo (-η) η
  have hKT : K ⊆ T := fun q hq => by
    have hq1 : ‖q.1‖ = X.radius := mem_sphere_zero_iff_norm.1 hq.1
    have hoff : ∀ i s, X.tube i (s, 0) ≠ q := fun i s he =>
      (X.norm_tube_lt i (s, 0) (by simp)).ne (he ▸ hq1)
    refine ⟨⟨hq1.trans_lt X.radius_lt_one, hoff⟩, ?_⟩
    show X.side (X.proj q) ∈ Ioo (-η) η
    rw [(X.edge_iff q hq1.le hoff).2 (Or.inl hq1)]
    exact ⟨neg_lt_zero.2 hη, hη⟩
  obtain ⟨δ, hδ, hδT⟩ := ((isCompact_sphere _ _).prod isCompact_Icc).exists_thickening_subset_open
    (X.continuousOn_side_proj.isOpen_inter_preimage X.isOpen_domain isOpen_Ioo) hKT
  refine ⟨min δ X.radius, lt_min hδ X.radius_pos, fun z t hz => ?_⟩
  obtain ⟨hz1, hz2⟩ := lt_min_iff.1 hz
  have hz0 : (‖z‖ : ℝ) ≠ 0 := fun h => by
    rw [h, zero_sub, abs_neg, abs_of_pos X.radius_pos] at hz2; exact lt_irrefl _ hz2
  have h : |X.side (X.proj (z, Int.fract t))| < η :=
    abs_lt.2 (hδT (mem_thickening_iff.2 ⟨(((X.radius / ‖z‖ : ℝ) : ℂ) * z, Int.fract t),
      ⟨by rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_norm, abs_of_pos X.radius_pos, div_mul_cancel₀ _ hz0],
        Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      rw [norm_sub_radial hz0]
      exact hz1⟩)).2
  rw [← X.proj_add_int (z, Int.fract t) ⌊t⌋] at h
  simpa [Int.fract_add_floor] using h

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A turn constant near the edge keeps a map straight. -/
theorem IsStraight.turn {f : N → ℂ} (hf : X.IsStraight f k ε) {u : N → ℝ}
    (hu : IsConstNearEdge X.side u) : X.IsStraight (Canon.Sutured.turn f u) k ε := by
  obtain ⟨η, hη, c, hc⟩ := hu
  have hmul : ∀ (a : ℝ) (W : ℂ), (Circle.exp (2 * π * a) : ℂ) * W * (Circle.exp (2 * π * c) : ℂ) =
      (Circle.exp (2 * π * (a + c)) : ℂ) * W := fun a W => by
    rw [mul_add, Circle.exp_add, Circle.coe_mul]; ring
  obtain ⟨δ₁, hδ₁, ht⟩ := hf.exists_tube
  obtain ⟨δ₂, hδ₂, α₀, hw⟩ := hf.exists_wall
  obtain ⟨δ₃, hδ₃, hts⟩ := X.exists_tube_side_lt hη
  obtain ⟨δ₄, hδ₄, hws⟩ := X.exists_wall_side_lt hη
  refine ⟨⟨min δ₁ δ₃, lt_min hδ₁ hδ₃, fun i => ?_⟩,
    ⟨min δ₂ δ₄, lt_min hδ₂ hδ₄, α₀ + c, fun z t hz => ?_⟩⟩
  · obtain ⟨α, hα⟩ := ht i
    refine ⟨α + c, fun s w hw' => ?_⟩
    obtain ⟨h1, h3⟩ := lt_min_iff.1 hw'
    show f _ * (Circle.exp (2 * π * u _) : ℂ) = _
    rw [hα s w h1, hc _ (hts i s w h3), hmul, add_assoc]
  · obtain ⟨h2, h4⟩ := lt_min_iff.1 hz
    show f _ * (Circle.exp (2 * π * u _) : ℂ) = _
    rw [hw z t h2, hc _ (hws z t h4), hmul, add_assoc]

/-- **A straight pair reduced inside.**  The classes and Euler bounds are kept and the pair stays
straight. -/
theorem IsStraightPair.exists_reduced (hN : IsOrientableManifold 3 N)
    (h : X.IsStraightPair φ ψ k ε) {a b : ℕ} (ha : EulerBound (sheet X.side φ) a)
    (hb : EulerBound (sheet X.side ψ) b) :
    ∃ u v : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v ∧
      IsConstNearEdge X.side u ∧ IsConstNearEdge X.side v ∧
      X.IsStraightPair (Canon.Sutured.turn φ u) (Canon.Sutured.turn ψ v) k ε ∧
      EulerBound (sheet X.side (Canon.Sutured.turn φ u)) a ∧
      EulerBound (sheet X.side (Canon.Sutured.turn ψ v)) b ∧
      IsReducedInside X.side (Canon.Sutured.turn φ u) (Canon.Sutured.turn ψ v) ∧
      IsReducedInside X.side (Canon.Sutured.turn ψ v) (Canon.Sutured.turn φ u) := by
  obtain ⟨u, v, hu, hv, hku, hkv, hc, hrest⟩ := exists_reducedInside hN h.isCrossing ha hb
  exact ⟨u, v, hu, hv, hku, hkv, ⟨h.pos, h.sign, hc, h.left.turn hku, h.right.turn hkv⟩, hrest⟩

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
