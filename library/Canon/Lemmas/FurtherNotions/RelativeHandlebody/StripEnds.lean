/-
The arcs of a framed tangle, run at unit speed and extended beyond the faces of the box.
-/
import Canon.Lemmas.Tangle.FramedStacking
import Canon.Lemmas.Tangle.FramedStraighten
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Standard

/-!
# Arcs with unit speed near the faces

A framed tangle that is vertical with the framing `(0, -1, 0)` near its ends can be parametrised
such that its arcs run at unit speed near their ends.  They are extended beyond the faces of the box
by vertical segments with the same framing.

## Main definitions

* `FurtherNotions.RelativeHandlebody.IsUnitRun`: curves that run through the arcs at constant speed.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_isUnitRun`
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {a c : ℕ}

/-- The vertical direction into the box at a point of its faces: upwards at the bottom, downwards at
the top. -/
def inward (p : ℝ × ℝ × ℝ) : ℝ :=
  if p.2.2 = 0 then 1 else -1

/-- A smooth function that vanishes for `t ≤ δ / 2` and is `1` for `δ ≤ t`. -/
def endCut (δ t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t / δ - 1)

/-- The cut function is smooth. -/
theorem contDiff_endCut (δ : ℝ) : ContDiff ℝ ∞ (endCut δ) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const δ).sub contDiff_const)

/-- The cut function vanishes up to `δ / 2`. -/
theorem endCut_of_le {δ t : ℝ} (hδ : 0 < δ) (h : t ≤ δ / 2) : endCut δ t = 0 :=
  Real.smoothTransition.zero_of_nonpos <| by
    rw [sub_nonpos, div_le_one hδ]
    linarith

/-- The cut function is `1` from `δ` on. -/
theorem endCut_of_ge {δ t : ℝ} (hδ : 0 < δ) (h : δ ≤ t) : endCut δ t = 1 :=
  Real.smoothTransition.one_of_one_le <| by
    rw [le_sub_iff_add_le, le_div_iff₀ hδ]
    linarith

/-- Near an end a straight vertical arc runs into the box. -/
theorem deriv_arc_eq {S : TangleB a c} (hs : S.HasStraightEnds) (hv : S.HasVerticalEnds)
    (i : Fin a) : deriv (S.arc i) 0 = (0, 0, inward (S.arc i 0) * ‖deriv (S.arc i) 0‖) ∧
      deriv (S.arc i) 1 = (0, 0, -(inward (S.arc i 1) * ‖deriv (S.arc i) 0‖)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hs.deriv_snd_snd i
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := hv.deriv_ends i
  have hn : ∀ p : ℝ × ℝ × ℝ, p.1 = 0 → p.2.1 = 0 → ‖p‖ = |p.2.2| := fun p h h' => by
    simp [Prod.norm_def, h, h']
  have hspeed := (hs i).2
  rw [hn _ h7 h8] at hspeed
  constructor
  · refine Prod.ext h5 (Prod.ext h6 ?_)
    rw [hn _ h5 h6]
    show _ = inward (S.arc i 0) * _
    rcases (S.arc_zero_mem i).2.2.2 with hz | hz
    · rw [inward, if_pos hz, abs_of_pos (h1 hz), one_mul]
    · rw [inward, if_neg (by rw [hz]; exact S.height_pos.ne'), abs_of_neg (h2 hz)]
      ring
  · refine Prod.ext h7 (Prod.ext h8 ?_)
    rw [hspeed]
    show _ = -(inward (S.arc i 1) * _)
    rcases (S.arc_one_mem i).2.2.2 with hz | hz
    · rw [inward, if_pos hz, abs_of_neg (h3 hz)]
      ring
    · rw [inward, if_neg (by rw [hz]; exact S.height_pos.ne'), abs_of_pos (h4 hz)]
      ring

/-- The curves `A u`, with the fields `F u` along them, run through the components of the framed
tangle `S`: through the arcs at constant speed, in the times `ℓ i`, and through the closed
components as they are.  At the ends of the arcs, in times shorter than `ρ`, the curves run
vertically at unit speed, also beyond the faces, with the field `(0, -1, 0)`. -/
structure IsUnitRun (S : FramedTangleB a c) (ℓ : Fin a → ℝ)
    (A F : Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  two_mul_lt : ∀ i, 2 * ρ < ℓ i
  contDiff_curve : ∀ u, ContDiff ℝ ∞ (A u)
  contDiff_field : ∀ u, ContDiff ℝ ∞ (F u)
  eq_circle : ∀ j, A (.inr j) = S.circle j ∧ F (.inr j) = S.circleFrame j
  eq_arc : ∀ i, ∀ x ∈ Icc 0 (ℓ i),
    A (.inl i) x = S.arc i (x / ℓ i) ∧ F (.inl i) x = S.arcFrame i (x / ℓ i)
  eq_end : ∀ (e : Fin a × Bool) (x : ℝ), |x| < ρ →
    A (.inl e.1) (if e.2 then ℓ e.1 - x else x) =
        S.endPoint e + (0, 0, inward (S.endPoint e) * x) ∧
      F (.inl e.1) (if e.2 then ℓ e.1 - x else x) = (0, -1, 0)

/-- **Arcs of unit speed.**  The arcs of a framed tangle with straight vertical ends, and its
framing vectors, can be read at constant speed. -/
theorem exists_isUnitRun (S : FramedTangleB a c) (hs : S.toTangleB.HasStraightEnds)
    (hv : S.toTangleB.HasVerticalEnds) (hb : S.HasBlackboardEnds) :
    ∃ (ℓ : Fin a → ℝ) (A F : Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ) (ρ : ℝ), IsUnitRun S ℓ A F ρ := by
  obtain ⟨δ, hδ, hframe⟩ := hb.exists_forall
  let v : Fin a → ℝ := fun i => ‖deriv (S.arc i) 0‖
  have hv0 : ∀ i, 0 < v i := fun i =>
    norm_pos_iff.2 (S.arc_deriv_ne_zero i 0 ⟨le_rfl, zero_le_one⟩)
  choose ε hε hline using fun i => (hs i).1
  obtain ⟨ρ, hρ, hρ0⟩ : ∃ ρ : ℝ,
      (∀ i, ρ < v i * ε i ∧ ρ < v i * (δ / 2) ∧ 2 * ρ < v i) ∧ 0 < ρ := by
    refine (Filter.Eventually.and (Filter.eventually_all.2 fun i => ?_)
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
    have h1 := mul_pos (hv0 i) (hε i)
    have h2 := mul_pos (hv0 i) (half_pos hδ)
    filter_upwards [Ioo_mem_nhdsGT h1, Ioo_mem_nhdsGT h2, Ioo_mem_nhdsGT (half_pos (hv0 i))]
      with ρ a1 a2 a3
    exact ⟨a1.2, a2.2, by linarith [a3.2]⟩
  let A : Fin a → ℝ → ℝ × ℝ × ℝ := fun i x => S.arc i (x / v i)
  let F : Fin a → ℝ → ℝ × ℝ × ℝ := fun i x => (0, -1, 0) +
    (endCut δ (x / v i) * endCut δ (1 - x / v i)) • (S.arcFrame i (x / v i) - (0, -1, 0))
  have hdiv : ∀ i, ContDiff ℝ ∞ fun x => x / v i := fun i => contDiff_id.div_const _
  refine ⟨v, Sum.elim A S.circle, Sum.elim F S.circleFrame, ρ, hρ0, fun i => (hρ i).2.2,
    Sum.rec (fun i => (S.arc_contDiff i).comp (hdiv i)) S.circle_contDiff, Sum.rec (fun i =>
    contDiff_const.add ((((contDiff_endCut δ).comp (hdiv i)).mul ((contDiff_endCut δ).comp
      (contDiff_const.sub (hdiv i)))).smul (((S.arcFrame_contDiff i).comp (hdiv i)).sub
        contDiff_const))) S.circleFrame_contDiff, fun j => ⟨rfl, rfl⟩, fun i x hx => ⟨rfl, ?_⟩, ?_⟩
  · have hx' : x / v i ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hx.1 (hv0 i).le, (div_le_one (hv0 i)).2 hx.2⟩
    show (0, -1, 0) + _ = _
    rcases le_or_gt (x / v i) δ with h | h
    · rw [hframe i _ (Or.inl ⟨hx'.1, h⟩), sub_self, smul_zero, add_zero]
    rcases le_or_gt (1 - δ) (x / v i) with h' | h'
    · rw [hframe i _ (Or.inr ⟨h', hx'.2⟩), sub_self, smul_zero, add_zero]
    · rw [endCut_of_ge hδ h.le, endCut_of_ge hδ (by linarith), one_mul, one_smul, add_sub_cancel]
  rintro ⟨i, b⟩ x hx
  have hi := (hv0 i).ne'
  cases b
  · have h1 : |x / v i| < ε i := by
      rw [abs_div, abs_of_pos (hv0 i), div_lt_iff₀ (hv0 i)]
      linarith [(hρ i).1, mul_comm (v i) (ε i)]
    have h2 : x / v i ≤ δ / 2 := by
      rw [div_le_iff₀ (hv0 i)]
      linarith [(hρ i).2.1, (abs_lt.1 hx).2, mul_comm (v i) (δ / 2)]
    constructor
    · show S.arc i (x / v i) = S.arc i 0 + (0, 0, inward (S.arc i 0) * x)
      rw [(hline i _ h1).1, (deriv_arc_eq hs hv i).1]
      refine congrArg (S.arc i 0 + ·) (Prod.ext (by simp) (Prod.ext (by simp) ?_))
      show x / v i * (inward (S.arc i 0) * v i) = inward (S.arc i 0) * x
      field_simp
    · show (0, -1, 0) + (endCut δ (x / v i) * _) • _ = _
      rw [endCut_of_le hδ h2, zero_mul, zero_smul, add_zero]
  · have h1 : |-(x / v i)| < ε i := by
      rw [abs_neg, abs_div, abs_of_pos (hv0 i), div_lt_iff₀ (hv0 i)]
      linarith [(hρ i).1, mul_comm (v i) (ε i)]
    have h2 : (v i - x) / v i = 1 + -(x / v i) := by
      field_simp
      ring
    have h3 : 1 - (v i - x) / v i ≤ δ / 2 := by
      rw [h2, sub_add_cancel_left, neg_neg, div_le_iff₀ (hv0 i)]
      linarith [(hρ i).2.1, (abs_lt.1 hx).2, mul_comm (v i) (δ / 2)]
    constructor
    · show S.arc i ((v i - x) / v i) = S.arc i 1 + (0, 0, inward (S.arc i 1) * x)
      rw [h2, (hline i _ h1).2, (deriv_arc_eq hs hv i).2]
      refine congrArg (S.arc i 1 + ·) (Prod.ext (by simp) (Prod.ext (by simp) ?_))
      show -(x / v i) * -(inward (S.arc i 1) * v i) = inward (S.arc i 1) * x
      field_simp
    · show (0, -1, 0) + (_ * endCut δ (1 - (v i - x) / v i)) • _ = _
      rw [endCut_of_le hδ h3, mul_zero, zero_smul, add_zero]

end FurtherNotions.RelativeHandlebody

end
