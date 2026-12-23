/-
Pieces of a straight pair that meet the edge.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.Reduced

/-!
# Pieces of a straight pair that meet the edge

If every crossing on the edge is joined within the crossings to a crossing on the wall and to one
on a tube, a piece that meets the edge has no positive weight: the edge of its double is connected,
so it has a zero on the edge, and the component of that zero meets two separated parts of the edge.
So a straight pair reduced inside is reduced.

## Main definitions

* `FloerLinks.GrigsbyNi.LiftedExterior.wallEdge`,
  `FloerLinks.GrigsbyNi.LiftedExterior.tubeEdge`
* `FloerLinks.GrigsbyNi.LiftedExterior.IsJoined`

## Main results

* `FloerLinks.GrigsbyNi.LiftedExterior.IsStraightPair.weight_nonpos_of_edge`
* `FloerLinks.GrigsbyNi.LiftedExterior.IsStraightPair.exists_isReduced`
-/

noncomputable section

open Set Metric Filter Topology Function Real
open scoped Manifold ContDiff

namespace FloerLinks

namespace GrigsbyNi

open Canon Canon.Sutured Manifold3.DoubleSum

namespace LiftedExterior

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  (X : LiftedExterior N n)

/-- The wall as a part of the edge of the exterior. -/
def wallEdge : Set N :=
  (fun q : ℂ × ℝ => X.proj q) '' (sphere (0 : ℂ) X.radius ×ˢ Icc (0 : ℝ) 1)

/-- The tori of the tubes as a part of the edge of the exterior. -/
def tubeEdge : Set N :=
  ⋃ i, (fun q : ℝ × ℂ => X.proj (X.tube i q)) '' (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1)

/-- Every crossing on the edge is joined within the crossings to one on the wall and to one on a
tube. -/
def IsJoined (φ ψ : N → ℂ) : Prop :=
  ∀ x ∈ sheet X.side φ ∩ sheet X.side ψ, X.side x = 0 →
    (connectedComponentIn (sheet X.side φ ∩ sheet X.side ψ) x ∩ X.wallEdge).Nonempty ∧
      (connectedComponentIn (sheet X.side φ ∩ sheet X.side ψ) x ∩ X.tubeEdge).Nonempty

/-- A point of the wall lies in the wall part of the edge. -/
theorem proj_mem_wallEdge {p : ℂ × ℝ} (hp : ‖p.1‖ = X.radius) : X.proj p ∈ X.wallEdge := by
  refine ⟨(p.1, Int.fract p.2),
    ⟨mem_sphere_zero_iff_norm.2 hp, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  show X.proj (p.1, Int.fract p.2) = X.proj p
  rw [← X.proj_add_int (p.1, Int.fract p.2) ⌊p.2⌋]
  show X.proj (p.1, Int.fract p.2 + ⌊p.2⌋) = _
  rw [Int.fract_add_floor]

/-- A point of a unit torus lies in the tube part of the edge. -/
theorem proj_tube_mem_tubeEdge (i : Fin n) {q : ℝ × ℂ} (hq : ‖q.2‖ = 1) :
    X.proj (X.tube i q) ∈ X.tubeEdge := by
  refine mem_iUnion.2 ⟨(X.next ^ ⌊q.1⌋) i, (Int.fract q.1, q.2),
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, mem_sphere_zero_iff_norm.2 hq⟩, ?_⟩
  have h := X.tube_add_int ⌊q.1⌋ i (Int.fract q.1) q.2
  rw [Int.fract_add_floor] at h
  show X.proj (X.tube ((X.next ^ ⌊q.1⌋) i) (Int.fract q.1, q.2)) = X.proj (X.tube i q)
  conv_rhs => rw [show X.tube i q = X.tube i (q.1, q.2) from rfl, h, X.proj_add_int]

/-- The unit tori are off the cores and inside the wall. -/
theorem tube_unit (i : Fin n) {q : ℝ × ℂ} (hq : ‖q.2‖ = 1) :
    ‖(X.tube i q).1‖ < X.radius ∧ ∀ j s, X.tube j (s, 0) ≠ X.tube i q :=
  ⟨X.norm_tube_lt i q (by rw [hq]; norm_num),
    (X.tube_mem_domain i (q := q) (by rw [hq]; norm_num)
      (norm_ne_zero_iff.1 (by rw [hq]; exact one_ne_zero))).2⟩

/-- The wall is off the cores. -/
theorem wall_off {p : ℂ × ℝ} (hp : ‖p.1‖ = X.radius) : ∀ j s, X.tube j (s, 0) ≠ p :=
  fun j s he => (X.norm_tube_lt j (s, 0) (by simp)).ne (he ▸ hp)

/-- The two parts of the edge are disjoint. -/
theorem disjoint_wallEdge_tubeEdge : Disjoint X.wallEdge X.tubeEdge := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ hx
  obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 hx
  have hp1 : ‖p.1‖ = X.radius := mem_sphere_zero_iff_norm.1 hp.1
  obtain ⟨hq1, hq0⟩ := X.tube_unit i (q := q) (mem_sphere_zero_iff_norm.1 hq.2)
  obtain ⟨j, hj⟩ := X.exists_raise _ p hq1.le hq0 hp1.le (X.wall_off hp1) he
  rw [hj] at hp1
  exact hq1.ne hp1

/-- The edge is covered by the wall part and the tube part. -/
theorem edge_subset {x : N} (hx : X.side x = 0) : x ∈ X.wallEdge ∪ X.tubeEdge := by
  obtain ⟨p, hp, hp0, rfl⟩ := X.exists_lift x hx.ge
  rcases (X.edge_iff p hp hp0).1 hx with h | ⟨i, q, hq, rfl⟩
  · exact Or.inl (X.proj_mem_wallEdge h)
  · exact Or.inr (X.proj_tube_mem_tubeEdge i hq)

/-- The two parts of the edge lie on the edge. -/
theorem side_eq_zero_of_mem {x : N} (hx : x ∈ X.wallEdge ∪ X.tubeEdge) : X.side x = 0 := by
  rcases hx with ⟨p, hp, rfl⟩ | hx
  · have hp1 : ‖p.1‖ = X.radius := mem_sphere_zero_iff_norm.1 hp.1
    exact (X.edge_iff p hp1.le (X.wall_off hp1)).2 (Or.inl hp1)
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
    have hq1 : ‖q.2‖ = 1 := mem_sphere_zero_iff_norm.1 hq.2
    obtain ⟨h1, h2⟩ := X.tube_unit i hq1
    exact (X.edge_iff _ h1.le h2).2 (Or.inr ⟨i, q, hq1, rfl⟩)

variable [T2Space N]

/-- The wall part of the edge is closed. -/
theorem isClosed_wallEdge : IsClosed X.wallEdge :=
  (((isCompact_sphere _ _).prod isCompact_Icc).image_of_continuousOn
    (X.contMDiffOn_proj.continuousOn.mono fun _ hp =>
      ⟨(mem_sphere_zero_iff_norm.1 hp.1).trans_lt X.radius_lt_one,
        X.wall_off (mem_sphere_zero_iff_norm.1 hp.1)⟩)).isClosed

/-- The tube part of the edge is closed. -/
theorem isClosed_tubeEdge : IsClosed X.tubeEdge :=
  isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.prod (isCompact_sphere _ _)).image_of_continuousOn
    (X.contMDiffOn_proj.continuousOn.comp (X.contDiff_tube i).continuous.continuousOn fun q hq => by
      obtain ⟨h1, h2⟩ := X.tube_unit i (q := q) (mem_sphere_zero_iff_norm.1 hq.2)
      exact ⟨h1.trans X.radius_lt_one, h2⟩)).isClosed

variable [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
  {X} {φ ψ : N → ℂ} {k : ℕ} {ε : ℤ}

/-- A piece of a straight pair that meets the edge and has zeros has no positive weight. -/
theorem IsStraightPair.weight_nonpos_of_edge (hN : IsOrientableManifold 3 N)
    (h : X.IsStraightPair φ ψ k ε)
    (hjoin : ∀ ψ', X.IsStraightPair φ ψ' k ε → X.IsJoined φ ψ') :
    ∃ ε₁ > (0 : ℝ), ∀ w ∈ Ioo 0 ε₁, ∀ x ∈ sheet X.side φ ∩ {x | 0 ≤ gap ψ w x},
      (∃ y ∈ connectedComponentIn (sheet X.side φ ∩ {x | 0 ≤ gap ψ w x}) x, X.side y = 0) →
      (connectedComponentIn (sheet X.side φ ∩ {x | 0 ≤ gap ψ w x}) x ∩
        {x | gap ψ w x = 0}).Nonempty →
      ∀ m, HasWeight (gap ψ w)
        (connectedComponentIn (sheet X.side φ ∩ {x | 0 ≤ gap ψ w x}) x) m → m ≤ 0 := by
  have hc := h.isCrossing
  obtain ⟨ε₀, hε₀, hε₀40, hcutw⟩ := hc.exists_width
  obtain ⟨ε₁, hε₁, hpar⟩ := hc.exists_parallel
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun w hw x₀ hx₀ ⟨y₀, hy₀, hy₀0⟩ hzero m hm => ?_⟩
  obtain ⟨hwε₀, hwε₁⟩ := lt_min_iff.1 hw.2
  by_contra! hpos
  have hcut := hcutw w ⟨hw.1, hwε₀⟩
  have hψn := hc.right.norm_eq_one
  set D := sheet X.side φ ∩ {x | 0 ≤ gap ψ w x}
  set P := connectedComponentIn D x₀
  have hgc := hcut.contMDiff.continuous
  have hPc : IsClosed P := TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
    (hc.left.isClosed_sheet.inter (isClosed_le continuous_const hgc)) _
  obtain ⟨V, hV, hPV⟩ := hcut.exists_isOpen_component hN hx₀
  have hPsub : P ⊆ D := connectedComponentIn_subset _ _
  set F : N → ℝ := fun y => nearTurn (φ y)
  obtain ⟨b, κ, hκ, hκr⟩ := hcut.exists_band
  obtain ⟨-, -, hE⟩ := hcut.simplyConnected_doubled b hκ hκr hN hPc hV hPV
    isPreconnected_connectedComponentIn hzero hm hpos
  set Q := doubled b κ (gap ψ w) P
  -- the two points of the double over a point of the piece
  have hlift : ∀ y ∈ P, ∀ s : ℝ, (s = 1 ∨ s = -1) → X.side y = 0 →
      ∃ z ∈ Q ∩ {z | X.side z = 0}, b.foot z = y ∧ F z = s * √(κ * gap ψ w y) := by
    intro y hy s hs hy0
    have hyL := (hPsub hy).1
    have ht : |s * √(κ * gap ψ w y)| < b.radius := by
      rcases hs with rfl | rfl <;> simpa using hκr y hyL
    obtain ⟨h1, h2⟩ := b.mem_band y hyL _ ht
    have hf := b.foot_flow hyL ht
    refine ⟨_, ⟨⟨h1, b.height_nonneg_flow hyL ht hy0.ge, hf.symm ▸ hy, ?_⟩, ?_⟩, hf, h2⟩
    · show F (b.flow (s * √(κ * gap ψ w y)) y) ^ 2 = _
      rw [hf, show F (b.flow (s * √(κ * gap ψ w y)) y) = _ from h2, mul_pow,
        Real.sq_sqrt (mul_nonneg hκ.le (hPsub hy).2)]
      rcases hs with rfl | rfl <;> norm_num
    · exact (b.sign_iff _ h1).1.2 ((congrArg X.side hf).trans hy0)
  -- so the piece has a connected edge
  have hedge : IsPreconnected (P ∩ {y | X.side y = 0}) := by
    convert hE.image b.foot (b.contMDiff_foot hcut.isLevelPart.contMDiff).continuous.continuousOn
      using 1
    ext y
    constructor
    · rintro ⟨hy, hy0⟩
      obtain ⟨z, hz, hzy, -⟩ := hlift y hy 1 (Or.inl rfl) hy0
      exact ⟨z, hz, hzy⟩
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      exact ⟨hz.2.2.1, (b.sign_iff z hz.1).1.1 hz0⟩
  -- with a zero on it
  obtain ⟨z, hz, hz0, hzg⟩ : ∃ z ∈ P, X.side z = 0 ∧ gap ψ w z = 0 := by
    by_contra! hno
    have hposg : 0 < gap ψ w y₀ := lt_of_le_of_ne (hPsub hy₀).2 (hno y₀ hy₀ hy₀0).symm
    have hs : 0 < √(κ * gap ψ w y₀) := Real.sqrt_pos.2 (mul_pos hκ hposg)
    obtain ⟨z₁, hz₁, -, h1⟩ := hlift y₀ hy₀ 1 (Or.inl rfl) hy₀0
    obtain ⟨z₂, hz₂, -, h2⟩ := hlift y₀ hy₀ (-1) (Or.inr rfl) hy₀0
    have hFc : Continuous F := hc.left.contMDiff_nearTurn.continuous
    have hsub : Q ∩ {z | X.side z = 0} ⊆ {z | 0 < F z} ∪ {z | F z < 0} := fun z hz => by
      rcases lt_trichotomy (F z) 0 with h0 | h0 | h0
      · exact Or.inr h0
      · obtain ⟨hzP, hzg⟩ := (hcut.doubled_inter_zero b hκ hPsub).subset ⟨hz.1, h0⟩
        exact absurd hzg (hno z hzP hz.2)
      · exact Or.inl h0
    obtain ⟨z₃, -, h3, h4⟩ := hE {z | 0 < F z} {z | F z < 0} (isOpen_lt continuous_const hFc)
      (isOpen_lt hFc continuous_const) hsub
      ⟨z₁, hz₁, show 0 < F z₁ by rw [h1]; linarith⟩ ⟨z₂, hz₂, show F z₂ < 0 by rw [h2]; linarith⟩
    exact lt_asymm (show (0 : ℝ) < F z₃ from h3) h4
  -- on which the second sheet turned by the width passes
  obtain ⟨hne, hor⟩ := nearTurn_of_gap_eq_zero hψn hw.1 (by linarith) hzg
  obtain ⟨c, hcw, hc1⟩ : ∃ c : ℝ, |c| = w ∧ turn ψ (fun _ => c) z = 1 := by
    have key : ∀ {c : ℝ}, (∃ j : ℤ, sheetTurn (ψ z) + c = j) → turn ψ (fun _ => c) z = 1 :=
      fun {c} ⟨j, hj⟩ => by
        rw [turn_apply_const]
        conv_lhs => rw [← exp_sheetTurn (hψn z) hne]
        rw [← Circle.coe_mul, ← Circle.exp_add, ← mul_add, hj]
        exact Circle.coe_eq_one.2 (Circle.exp_eq_one.2 ⟨j, by ring⟩)
    rcases hor with ⟨-, hs⟩ | ⟨-, hs⟩
    · exact ⟨-w, by rw [abs_neg, abs_of_pos hw.1], key ⟨0, by rw [hs]; simp⟩⟩
    · exact ⟨w, abs_of_pos hw.1, key ⟨1, by rw [hs]; simp⟩⟩
  obtain ⟨hc', -, -⟩ := hpar c (hcw ▸ hwε₁)
  set ψc := turn ψ fun _ => c
  have hjc := hjoin ψc ⟨h.pos, h.sign, hc', h.left, h.right.turn ⟨1, one_pos, c, fun _ _ => rfl⟩⟩
  have hzc : z ∈ sheet X.side φ ∩ sheet X.side ψc :=
    ⟨(hPsub hz).1, (hPsub hz).1.1, hc1⟩
  -- whose crossing component lies in the piece
  have hCP : connectedComponentIn (sheet X.side φ ∩ sheet X.side ψc) z ⊆ P := by
    rw [show P = connectedComponentIn D z from connectedComponentIn_eq hz]
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hzc) fun y hy => ?_
    obtain ⟨hyφ, -, hy1⟩ := connectedComponentIn_subset _ _ hy
    refine ⟨hyφ, show (0 : ℝ) ≤ gap ψ w y from le_of_eq ?_⟩
    have hy1' : ψ y * (Circle.exp (2 * π * c) : ℂ) = 1 := hy1
    have hre : ψ y = (Circle.exp (-(2 * π * c)) : ℂ) := by
      rw [Circle.exp_neg, Circle.coe_inv]
      exact eq_inv_of_mul_eq_one_left hy1'
    show 0 = cos (2 * π * w) - (ψ y).re
    rw [hre, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_neg, ← cos_abs (2 * π * c), abs_mul,
      abs_of_pos two_pi_pos, hcw, sub_self]
  obtain ⟨⟨p, hp, hpW⟩, q, hq, hqT⟩ := hjc z hzc hz0
  obtain ⟨r, -, hrW, hrT⟩ := isPreconnected_closed_iff.1 hedge _ _ X.isClosed_wallEdge
    X.isClosed_tubeEdge (fun y hy => X.edge_subset hy.2)
    ⟨p, ⟨hCP hp, X.side_eq_zero_of_mem (Or.inl hpW)⟩, hpW⟩
    ⟨q, ⟨hCP hq, X.side_eq_zero_of_mem (Or.inr hqT)⟩, hqT⟩
  exact disjoint_left.1 X.disjoint_wallEdge_tubeEdge hrW hrT

/-- A straight pair reduced inside is reduced. -/
theorem IsStraightPair.isReduced (hN : IsOrientableManifold 3 N) (h : X.IsStraightPair φ ψ k ε)
    (hjoin : ∀ ψ', X.IsStraightPair φ ψ' k ε → X.IsJoined φ ψ')
    (hin : IsReducedInside X.side φ ψ) : IsReduced X.side φ ψ := by
  obtain ⟨ε₁, hε₁, hedge⟩ := h.weight_nonpos_of_edge hN hjoin
  obtain ⟨ε₂, hε₂, hins⟩ := hin
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun w hw x hx hne m hm => ?_⟩
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hw.2
  by_cases he : ∃ y ∈ connectedComponentIn (sheet X.side φ ∩ {x | 0 ≤ gap ψ w x}) x, X.side y = 0
  · exact hedge w ⟨hw.1, h1⟩ x hx he hne m hm
  · push Not at he
    exact hins w ⟨hw.1, h2⟩ x hx he hne m hm

/-- **A straight pair in the same classes, with no larger Euler bounds, is reduced.** -/
theorem IsStraightPair.exists_isReduced (hN : IsOrientableManifold 3 N)
    (h : X.IsStraightPair φ ψ k ε)
    (hjoin : ∀ φ' ψ' e, X.IsStraightPair φ' ψ' k e → X.IsJoined φ' ψ')
    {a b : ℕ} (ha : EulerBound (sheet X.side φ) a) (hb : EulerBound (sheet X.side ψ) b) :
    ∃ φ' ψ' : N → ℂ, X.IsStraightPair φ' ψ' k ε ∧ EulerBound (sheet X.side φ') a ∧
      EulerBound (sheet X.side ψ') b ∧ IsReduced X.side φ' ψ' ∧ IsReduced X.side ψ' φ' := by
  obtain ⟨u, v, -, -, -, -, hs, ha', hb', h1, h2⟩ := h.exists_reduced hN ha hb
  exact ⟨_, _, hs, ha', hb', hs.isReduced hN (fun ψ' hψ' => hjoin _ ψ' ε hψ') h1,
    hs.symm.isReduced hN (fun ψ' hψ' => hjoin _ ψ' (-ε) hψ') h2⟩

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
