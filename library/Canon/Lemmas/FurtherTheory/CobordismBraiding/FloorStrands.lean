/-
Framed tangles which consist of graphs near the bottom of their box.
-/
import Canon.Lemmas.Tangle.GraphBraid.Product
import Canon.Lemmas.Tangle.SlabOf

/-!
# Strands near the floor

Near the bottom of its box a framed tangle may consist of the two ends of some of its arcs, each
running over a plane curve.  Then its oriented image and its framing are those of the graphs of
these curves.
-/

open Set TangleB
open scoped ContDiff

noncomputable section

namespace FurtherTheory.FootSlide

variable {n a k : ℕ}

/-- Below the height `ζ` the tangle `T` consists of the **ends of the arcs** `r`, the beginning of
arc `r i` lying over the curve `p i false` and its end over `p i true`, with the framing
`(0, -1, 0)`. -/
structure HasFloorStrands (T : FramedTangleB a k) (ζ : ℝ) (r : Fin n → Fin a)
    (p : Fin n → Bool → ℝ → ℝ × ℝ) : Prop where
  pos : 0 < ζ
  le_one : ζ ≤ 1
  contDiff : ∀ i b, ContDiff ℝ ∞ (p i b)
  start : ∀ i, ∀ z ∈ Icc 0 ζ, T.arc (r i) z = ((p i false z).1, (p i false z).2, z)
  last : ∀ i, ∀ z ∈ Icc 0 ζ, T.arc (r i) (1 - z) = ((p i true z).1, (p i true z).2, z)
  arc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc j t).2.2 < ζ →
    (∃ i, r i = j) ∧ (t ∈ Ico 0 ζ ∨ 1 - t ∈ Ico 0 ζ)
  circle : ∀ j t, ζ ≤ (T.circle j t).2.2
  frame : ∀ i, ∀ z ∈ Icc 0 ζ,
    T.arcFrame (r i) z = (0, -1, 0) ∧ T.arcFrame (r i) (1 - z) = (0, -1, 0)

variable {T : FramedTangleB a k} {ζ : ℝ} {r : Fin n → Fin a} {p : Fin n → Bool → ℝ → ℝ × ℝ}

/-- The velocities of the ends. -/
theorem HasFloorStrands.deriv_eq (h : HasFloorStrands T ζ r p) (i : Fin n) {z : ℝ}
    (hz : z ∈ Icc 0 ζ) :
    deriv (T.arc (r i)) z = ((deriv (p i false) z).1, (deriv (p i false) z).2, 1) ∧
      deriv (T.arc (r i)) (1 - z) =
        (-1 : ℝ) • ((deriv (p i true) z).1, (deriv (p i true) z).2, (1 : ℝ)) := by
  have hg : ∀ b, HasDerivAt (fun z => ((p i b z).1, (p i b z).2, z))
      ((deriv (p i b) z).1, (deriv (p i b) z).2, 1) z := fun b => by
    have hp := ((h.contDiff i b).differentiable (by norm_num) z).hasDerivAt
    exact hp.fst.prodMk (hp.snd.prodMk (hasDerivAt_id' z))
  have hT : ∀ t, DifferentiableAt ℝ (T.arc (r i)) t := fun t =>
    (T.arc_contDiff (r i)).differentiable (by norm_num) t
  constructor
  · rw [Curve.deriv_eq_of_eqOn_Icc h.pos hz (hT z) (hg false).differentiableAt (h.start i),
      (hg false).deriv]
  · have e := Curve.deriv_eq_of_eqOn_Icc h.pos hz
      ((hT (1 - z)).comp z ((hasDerivAt_id' z).const_sub 1).differentiableAt)
      (hg true).differentiableAt (h.last i)
    rw [(hg true).deriv] at e
    rw [← e, show T.arc (r i) ∘ (fun z => 1 - z) = fun z => T.arc (r i) (1 - z) from rfl,
      deriv_comp_const_sub, neg_smul, one_smul, neg_neg]

/-- **The oriented image near the floor** consists of the graphs. -/
theorem HasFloorStrands.mem_orientedCarrier_iff (h : HasFloorStrands T ζ r p)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q.1.2.2 < ζ) :
    q ∈ T.toTangleB.orientedCarrier ↔ ∃ i b, q ∈ Curve.graphRays ζ (p i b) b := by
  constructor
  · rintro (⟨j, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩)
    · obtain ⟨⟨i, rfl⟩, hz | hz⟩ := h.arc j t ht hq
      · refine ⟨i, false, t, ⟨hz.1, hz.2.le⟩, k, hk, ?_⟩
        rw [h.start i t ⟨hz.1, hz.2.le⟩, (h.deriv_eq i ⟨hz.1, hz.2.le⟩).1]
        rfl
      · have e1 := h.last i (1 - t) ⟨hz.1, hz.2.le⟩
        have e2 := (h.deriv_eq i (z := 1 - t) ⟨hz.1, hz.2.le⟩).2
        rw [sub_sub_cancel] at e1 e2
        refine ⟨i, true, 1 - t, ⟨hz.1, hz.2.le⟩, k, hk, ?_⟩
        rw [e1, e2, smul_smul, mul_neg_one]
        rfl
    · exact absurd hq (not_lt.2 (h.circle j t))
  · rintro ⟨i, b, z, hz, k, hk, rfl⟩
    refine Or.inl ⟨r i, ?_⟩
    cases b
    · refine ⟨z, ⟨hz.1, hz.2.trans h.le_one⟩, k, hk, ?_⟩
      rw [h.start i z hz, (h.deriv_eq i hz).1]
      rfl
    · refine ⟨1 - z, ⟨by linarith [hz.2, h.le_one], by linarith [hz.1]⟩, k, hk, ?_⟩
      rw [h.last i z hz, (h.deriv_eq i hz).2, smul_smul, mul_neg_one]
      rfl

/-- **The framing near the floor** is that of the graphs. -/
theorem HasFloorStrands.mem_framing_iff (h : HasFloorStrands T ζ r p)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q.1.2.2 < ζ) :
    q ∈ T.framing ↔ ∃ i b, q ∈ Curve.graphFrames ζ (p i b) fun _ => 0 := by
  have e0 : ((Real.sin 0, -Real.cos 0, 0) : ℝ × ℝ × ℝ) = (0, -1, 0) := by
    rw [Real.sin_zero, Real.cos_zero]
  constructor
  · rintro (⟨j, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · obtain ⟨⟨i, rfl⟩, hz | hz⟩ := h.arc j t ht hq
      · refine ⟨i, false, t, ⟨hz.1, hz.2.le⟩, ?_⟩
        rw [h.start i t ⟨hz.1, hz.2.le⟩, (h.frame i t ⟨hz.1, hz.2.le⟩).1, e0]
      · have e1 := h.last i (1 - t) ⟨hz.1, hz.2.le⟩
        have e2 := (h.frame i (1 - t) ⟨hz.1, hz.2.le⟩).2
        rw [sub_sub_cancel] at e1 e2
        refine ⟨i, true, 1 - t, ⟨hz.1, hz.2.le⟩, ?_⟩
        rw [e1, e2, e0]
    · exact absurd hq (not_lt.2 (h.circle j t))
  · rintro ⟨i, b, z, hz, rfl⟩
    refine Or.inl ⟨r i, ?_⟩
    cases b
    · refine ⟨z, ⟨hz.1, hz.2.trans h.le_one⟩, ?_⟩
      rw [h.start i z hz, (h.frame i z hz).1, e0]
    · refine ⟨1 - z, ⟨by linarith [hz.2, h.le_one], by linarith [hz.1]⟩, ?_⟩
      rw [h.last i z hz, (h.frame i z hz).2, e0]

/-- **The part of the tangle near the floor** is a braid of graphs. -/
theorem HasFloorStrands.eq_of_isSlabOf (h : HasFloorStrands T ζ r p) {ζ' : ℝ} (hζ' : ζ' < ζ)
    {a' k' : ℕ} {X : FramedTangleB a' k'} (hX : X.IsSlabOf T 0 ζ') :
    X.toTangleB.orientedCarrier = ⋃ (i) (b), Curve.graphRays ζ' (p i b) b ∧
      X.framing = ⋃ (i) (b), Curve.graphFrames ζ' (p i b) fun _ => 0 := by
  have hz : ∀ q : ℝ × ℝ × ℝ, q + (0, 0, (0 : ℝ)) = q := fun q => by simp
  constructor
  · ext ⟨q, v⟩
    rw [hX.2.2.1, hz, sub_zero]
    simp only [mem_iUnion]
    constructor
    · rintro ⟨hq, h0, h1⟩
      obtain ⟨i, b, z, -, k, hk, e⟩ := (h.mem_orientedCarrier_iff (h1.trans_lt hζ')).1 hq
      obtain rfl : q = _ := congrArg Prod.fst e
      exact ⟨i, b, z, ⟨h0, h1⟩, k, hk, e⟩
    · rintro ⟨i, b, z, h0, k, hk, e⟩
      obtain rfl : q = _ := congrArg Prod.fst e
      exact ⟨(h.mem_orientedCarrier_iff (h0.2.trans_lt hζ')).2
        ⟨i, b, z, ⟨h0.1, h0.2.trans hζ'.le⟩, k, hk, e⟩, h0⟩
  · ext ⟨q, v⟩
    rw [hX.2.2.2, hz, sub_zero]
    simp only [mem_iUnion]
    constructor
    · rintro ⟨hq, h0, h1⟩
      obtain ⟨i, b, z, -, e⟩ := (h.mem_framing_iff (h1.trans_lt hζ')).1 hq
      obtain rfl : q = _ := congrArg Prod.fst e
      exact ⟨i, b, z, ⟨h0, h1⟩, e⟩
    · rintro ⟨i, b, z, h0, e⟩
      obtain rfl : q = _ := congrArg Prod.fst e
      exact ⟨(h.mem_framing_iff (h0.2.trans_lt hζ')).2
        ⟨i, b, z, ⟨h0.1, h0.2.trans hζ'.le⟩, e⟩, h0⟩

/-- Where the curves rest on the line of middle depth the tangle is vertical. -/
theorem HasFloorStrands.vertical (h : HasFloorStrands T ζ r p) {η : ℝ} (hη : η ≤ ζ)
    (hp : ∀ i b, ∀ z < η, (p i b z).2 = 0 ∧ deriv (p i b) z = 0) :
    ∀ q ∈ T.toTangleB.orientedCarrier, q.1.2.2 < η → q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0 := by
  intro q hq hz
  obtain ⟨i, b, z, -, k, -, rfl⟩ := (h.mem_orientedCarrier_iff (hz.trans_le hη)).1 hq
  obtain ⟨h1, h2⟩ := hp i b z hz
  rw [h2]
  exact ⟨h1, mul_zero _, mul_zero _⟩

/-- The framing near the floor. -/
theorem HasFloorStrands.flat (h : HasFloorStrands T ζ r p) :
    ∀ q ∈ T.framing, q.1.2.2 < ζ → q.2 = (0, -1, 0) := by
  intro q hq hz
  obtain ⟨i, b, z, -, rfl⟩ := (h.mem_framing_iff hz).1 hq
  show ((Real.sin 0, -Real.cos 0, 0) : ℝ × ℝ × ℝ) = _
  rw [Real.sin_zero, Real.cos_zero]

end FurtherTheory.FootSlide

end
