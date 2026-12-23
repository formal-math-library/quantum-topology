/-
Outside the ball of the cut the tube does not show.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Push

/-!
# Outside the ball

Outside the open ball of the cut a base with the tube and the base alone have the same zeros,
crossed with the same sign, and the same fields; so the sheets agree there with their bases and
framings.

## Main results

* `Lasagna.TwistModel.zero_iff_base`: where the bump is gone.
* `Lasagna.TwistModel.cutPieces_outside`: the sheets outside the ball.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

variable {B : Slice → ℝ}

/-- Where the narrowed bump is gone, or right of `7/10`, the neck does not show. -/
theorem zero_iff_base (hB : IsCutBase B) {q : Slice} (hq : neckBump q.1 = 0 ∨ 7 / 10 < q.2) :
    (sheetOver B tubeProfile 1 q = 0 ↔ B q = 0) ∧ (B q = 0 → ∃ c : ℝ, 0 < c ∧
      ∀ v, fderiv ℝ (sheetOver B tubeProfile 1) q v = c * fderiv ℝ B q v) := by
  have hR := isNeckProfile_tubeProfile
  obtain ⟨k0, k1⟩ := cutWeight_mem_Icc q.1
  obtain ⟨f0, -⟩ := neckBump_mem_Icc q.1
  set k := cutWeight q.1 with hk
  set X := 3 * q.2 + 3 / 2 with hX
  have hx : HasFDerivAt (fun y : Slice => y.2) (ContinuousLinearMap.snd ℝ ℂ ℝ) q := hasFDerivAt_snd
  have hBd := (hB.contDiff.differentiable (by simp) q).hasFDerivAt
  have hfd := ((contDiff_neckBump.differentiable (by simp) q.1).hasFDerivAt).comp q hasFDerivAt_fst
  have hkd := ((contDiff_cutWeight.differentiable (by simp) q.1).hasFDerivAt).comp q hasFDerivAt_fst
  have hRd : HasDerivAt tubeProfile (deriv tubeProfile X) X :=
    (hR.contDiff.differentiable (by simp) X).hasDerivAt
  have hRc : HasFDerivAt (fun y : Slice => tubeProfile (3 * y.2 + 3 / 2))
      (deriv tubeProfile X • (3 : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℝ) q :=
    hRd.comp_hasFDerivAt_of_eq q ((hx.const_mul 3).add_const (3 / 2)) rfl
  have hG : HasFDerivAt (sheetOver B tubeProfile 1) _ q := hBd.add (hkd.mul
    (((hx.sub_const 1).mul ((hRc.sub_const 1).add (hfd.const_mul 1))).sub hBd))
  have hval : ∀ v : Slice, fderiv ℝ (sheetOver B tubeProfile 1) q v =
      fderiv ℝ B q v + fderiv ℝ cutWeight q.1 v.1 *
          ((q.2 - 1) * (tubeProfile X - 1 + neckBump q.1) - B q) +
        k * ((tubeProfile X - 1 + neckBump q.1) * v.2 + (q.2 - 1) *
          (deriv tubeProfile X * (3 * v.2) + fderiv ℝ neckBump q.1 v.1) - fderiv ℝ B q v) :=
    fun v => by
      rw [hG.fderiv]
      simp [← hk, ← hX]
      ring
  rcases le_or_gt (bump q.1) (5 / 8) with hlow | hlow
  · have hk0 : k = 0 := cutWeight_eq_zero hlow
    have hd0 : fderiv ℝ cutWeight q.1 = 0 := (show IsLocalMin cutWeight q.1 from
      Eventually.of_forall fun w => by rw [← hk, hk0]; exact (cutWeight_mem_Icc w).1).fderiv_eq_zero
    rw [sheetOver_of_le hlow]
    exact ⟨Iff.rfl, fun _ => ⟨1, one_pos, fun v => by simp [hval, hd0, hk0]⟩⟩
  have hBq := hB.eq_cubic q hlow
  have hsplit : sheetOver B tubeProfile 1 q = (q.2 - 1) *
      ((1 - k) * (q.2 * (q.2 + 1)) + k * (tubeProfile X - 1 + neckBump q.1)) := by
    rw [sheetOver, hBq, ← hk, ← hX]; ring
  have hmix : ∀ A C : ℝ, 0 < A → 0 < C → 0 < (1 - k) * A + k * C := fun A C hA hC => by
    rcases eq_or_lt_of_le k0 with e | e
    · rw [← e]; linarith
    · nlinarith [mul_pos e hC, mul_nonneg (sub_nonneg.2 k1) hA.le]
  have hlanes : B q = 0 → q.2 = 1 ∨ ((q.2 = 0 ∨ q.2 = -1) ∧ neckBump q.1 = 0) := fun h => by
    rw [hBq] at h
    have h' : (q.2 - 1) * (q.2 * (q.2 + 1)) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with e | e
    · exact Or.inl (by linarith)
    · have hx' : q.2 = 0 ∨ q.2 = -1 := (mul_eq_zero.1 e).imp_right fun e' => by linarith
      exact Or.inr ⟨hx', hq.resolve_right fun h7 => by rcases hx' with e' | e' <;> linarith⟩
  have hiff : sheetOver B tubeProfile 1 q = 0 ↔ B q = 0 := by
    constructor
    · intro h
      rw [hsplit] at h
      rw [hBq]
      rcases mul_eq_zero.1 h with e | e
      · rw [show q.2 = 1 by linarith]; norm_num
      · suffices hx' : q.2 * (q.2 + 1) = 0 by linear_combination (q.2 - 1) * hx'
        rw [show q.2 * (q.2 + 1) = (|X| ^ 2 - 9 / 4) / 9 by rw [hX, sq_abs]; ring] at e ⊢
        rcases hq with hf | h7
        · rw [hf, add_zero] at e
          rcases lt_trichotomy |X| (3 / 2) with hl | hl | hl
          · have := hmix (-((|X| ^ 2 - 9 / 4) / 9)) (1 - tubeProfile X)
              (by nlinarith [abs_nonneg X]) (by linarith [hR.lt_one_of_lt hl])
            linarith
          · rw [hl]; norm_num
          · have := hmix ((|X| ^ 2 - 9 / 4) / 9) (tubeProfile X - 1) (by nlinarith)
              (by linarith [hR.one_lt hl])
            linarith
        · have hl : 3 / 2 < |X| := by rw [hX, abs_of_pos (by linarith)]; linarith
          have := hmix ((|X| ^ 2 - 9 / 4) / 9) (tubeProfile X - 1 + neckBump q.1) (by nlinarith)
            (by linarith [hR.one_lt hl])
          linarith
    · intro h
      rw [hsplit]
      rcases hlanes h with e | ⟨e, hf⟩
      · rw [e]; ring
      · have habs : |X| = 3 / 2 := by rcases e with e | e <;> rw [hX, e] <;> norm_num
        rw [hf, hR.eq_one habs, show q.2 * (q.2 + 1) = 0 by rcases e with e | e <;> rw [e] <;> ring]
        ring
  refine ⟨hiff, fun h => ?_⟩
  have hB' : ∀ v : Slice, fderiv ℝ B q v = (3 * q.2 ^ 2 - 1) * v.2 := fun v =>
    fderiv_of_eventuallyEq_snd (f := fun x => x ^ 3 - x)
      (eventually_of_mem ((contDiff_bump.continuous.comp continuous_fst).continuousAt
        |>.preimage_mem_nhds (Ioi_mem_nhds hlow)) fun y hy => hB.eq_cubic y hy)
      (((hasDerivAt_pow 3 q.2).sub (hasDerivAt_id q.2)).congr_deriv (by norm_num)) v
  rcases hlanes h with e | ⟨e, hf⟩
  · have hK : 0 < tubeProfile X - 1 + neckBump q.1 := by
      have := hR.one_lt (X := X) (by rw [hX, e]; norm_num)
      linarith
    refine ⟨(1 - k) * 1 + k * ((tubeProfile X - 1 + neckBump q.1) / 2),
      hmix _ _ one_pos (half_pos hK), fun v => ?_⟩
    rw [hval, hB', h, e]
    ring
  · have hd0 : fderiv ℝ neckBump q.1 = 0 := (show IsLocalMin neckBump q.1 from
      Eventually.of_forall fun w => by rw [hf]; exact (neckBump_mem_Icc w).1).fderiv_eq_zero
    have habs : |X| = 3 / 2 := by rcases e with e | e <;> rw [hX, e] <;> norm_num
    refine ⟨(1 - k) * 1 + k * 6, hmix _ _ one_pos (by norm_num), fun v => ?_⟩
    rw [hval, hB', h, hd0, hf, hR.eq_one habs,
      (hR.hasDerivAt (X := X) (by rw [habs]; norm_num)).deriv, habs, hX]
    rcases e with e | e <;> rw [e] <;> simp <;> ring

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {a : Strand k} {Φ : ℂ → ℂ} {ε : ℝ}
  {b : Ball (Manifold.Orientation.euclidean 4)}
  (hb : b.toFun = sheetMap T a.1 a.direction Φ ∘ cutCoord ε ∘ cutBend ∘ modelInv)

include hb

/-- A point of the slice in the fixed part of the open model lies in the open ball. -/
theorem mem_openBall_of_chart {q : Slice} (h : 3 / 5 < bump q.1)
    (hu : ‖neckCoord q.1‖ ^ 2 + (3 / 4 * (q.2 + 1 / 2)) ^ 2 < 1)
    (hfix : (3 / 4 * (q.2 + 1 / 2)) ^ 2 = 9 / 64 ∨ ‖neckCoord q.1‖ ^ 2 ≤ 3 / 10) :
    sheetMap T a.1 a.direction Φ (lift q) ∈ b.toFun '' Metric.ball 0 1 := by
  set y : Slice := (neckCoord q.1, 3 / 4 * (q.2 + 1 / 2))
  refine ⟨modelCoord (lift y), mem_ball_zero_iff.2 ?_, ?_⟩
  · have e := norm_sq_modelCoord (lift y)
    simp only [lift_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs] at e
    exact (sq_lt_one_iff₀ (norm_nonneg _)).1 (e.trans_lt hu)
  · rw [cutBall_apply hb, cutBend_lift, bendSlice_eq_self (y := y) hfix, cutCoord_lift,
      cutSlice_neckCoord h]

variable {θ : Bool → ℝ} {p n : ℤ}

/-- Off the open ball the two sheets have the same zeros, germs and fields. -/
theorem zero_outside (hB : IsCutBase B) (hε : ε = 1 ∨ ε = -1) {q : Slice}
    (ho : sheetMap T a.1 a.direction Φ (lift q) ∉ b.toFun '' Metric.ball 0 1) :
    (sheetOver B tubeProfile 1 q = 0 ↔ B q = 0) ∧
      (B q = 0 → (∃ c : ℝ, 0 < c ∧ ∀ v,
          fderiv ℝ (sheetOver B tubeProfile 1) q v = c * fderiv ℝ B q v) ∧
        cutField Φ ε θ p n q = cutBaseField Φ p n q) := by
  have hin : 15 / 16 < bump q.1 → q.2 ≤ 7 / 10 → (sheetOver B tubeProfile 1 q = 0 ∨ B q = 0) →
      False := fun hb' hx h => by
    obtain ⟨-, hsq, -⟩ := neckPoint_neckCoord (show 3 / 5 < bump q.1 by linarith)
    have hu : ‖neckCoord q.1‖ ^ 2 < 1 / 4 := by rw [hsq]; linarith
    refine ho (mem_openBall_of_chart hb (by linarith) ?_ (Or.inr (by linarith)))
    suffices hx2 : q.2 * (q.2 + 1) ≤ 0 by nlinarith
    rcases h with h | h
    · rw [sheetOver_of_ge (by linarith), mul_eq_zero] at h
      have h' := h.resolve_left (by linarith)
      have hle : |3 * q.2 + 3 / 2| ≤ 3 / 2 := not_lt.1 fun hl => by
        linarith [isNeckProfile_tubeProfile.one_lt hl, (neckBump_mem_Icc q.1).1]
      obtain ⟨l, r⟩ := abs_le.1 hle
      nlinarith
    · rw [hB.eq_cubic q (by linarith)] at h
      have h' : (q.2 - 1) * (q.2 * (q.2 + 1)) = 0 := by linear_combination h
      exact ((mul_eq_zero.1 h').resolve_left (by linarith)).le
  by_cases hq : neckBump q.1 = 0 ∨ 7 / 10 < q.2
  swap
  · rw [not_or, not_lt] at hq
    have hb' : 15 / 16 < bump q.1 := not_le.1 fun h => hq.1 (neckBump_eq_zero h)
    exact ⟨⟨fun h => (hin hb' hq.2 (Or.inl h)).elim, fun h => (hin hb' hq.2 (Or.inr h)).elim⟩,
      fun h => (hin hb' hq.2 (Or.inr h)).elim⟩
  obtain ⟨hiff, hc⟩ := zero_iff_base hB hq
  refine ⟨hiff, fun h => ⟨hc h, ?_⟩⟩
  by_cases hout : 3 / 4 < bump q.1 → 7 / 10 < q.2
  · exact cutField_eq_base hB hε (hiff.2 h) hout
  rw [Classical.not_imp, not_lt] at hout
  obtain ⟨hb', hx⟩ := hout
  have h' : (q.2 - 1) * (q.2 * (q.2 + 1)) = 0 := by
    rw [hB.eq_cubic q (by linarith)] at h
    linear_combination h
  have hlane := (mul_eq_zero.1 h').resolve_left (by linarith)
  refine cutField_lane hε (by linarith) ?_
    ((mul_eq_zero.1 hlane).symm.imp_left fun e => by linarith)
  by_contra hu
  exact ho (mem_openBall_of_chart hb (by linarith) (by nlinarith)
    (Or.inl (by linear_combination (9 / 16 : ℝ) * hlane)))

/-- **The sheets outside the ball.** -/
theorem cutPieces_outside (hB : IsCutBase B) (hε : ε = 1 ∨ ε = -1) :
    (⋃ j, (cutPieces a Φ (sheetOver B tubeProfile 1) (cutField Φ ε θ p n) j).points T) \
        b.toFun '' Metric.ball 0 1 =
      (⋃ j, (cutPieces a Φ B (cutBaseField Φ p n) j).points T) \ b.toFun '' Metric.ball 0 1 ∧
    {x | x ∈ (⋃ j, (cutPieces a Φ (sheetOver B tubeProfile 1) (cutField Φ ε θ p n) j).frames T) ∧
        x.1.proj ∉ b.toFun '' Metric.ball 0 1} =
      {x | x ∈ (⋃ j, (cutPieces a Φ B (cutBaseField Φ p n) j).frames T) ∧
        x.1.proj ∉ b.toFun '' Metric.ball 0 1} ∧
    {x | x ∈ (⋃ j, (cutPieces a Φ (sheetOver B tubeProfile 1) (cutField Φ ε θ p n) j).normal T) ∧
        x.proj ∉ b.toFun '' Metric.ball 0 1} =
      {x | x ∈ (⋃ j, (cutPieces a Φ B (cutBaseField Φ p n) j).normal T) ∧
        x.proj ∉ b.toFun '' Metric.ball 0 1} := by
  have hz := fun (q : Slice) (ho : sheetMap T a.1 a.direction Φ (lift q) ∉
    b.toFun '' Metric.ball 0 1) => zero_outside (θ := θ) (p := p) (n := n) hb hB hε ho
  refine ⟨Set.ext fun x => ?_, Set.ext fun x => ?_, Set.ext fun x => ?_⟩
  · simp only [Set.mem_sdiff, mem_iUnion]
    refine and_congr_left fun ho => exists_congr fun j => ?_
    cases j with
    | some c => exact Iff.rfl
    | none =>
      constructor <;> rintro ⟨_, ⟨q, ⟨hq0, hw⟩, rfl⟩, rfl⟩
      · exact ⟨_, ⟨q, ⟨(hz q ho).1.1 hq0, hw⟩, rfl⟩, rfl⟩
      · exact ⟨_, ⟨q, ⟨(hz q ho).1.2 hq0, hw⟩, rfl⟩, rfl⟩
  · simp only [mem_iUnion]
    refine and_congr_left fun ho => exists_congr fun j => ?_
    cases j with
    | some c => exact Iff.rfl
    | none =>
      constructor <;> rintro ⟨_, ⟨q, u, v, ⟨hq0, hw⟩, -, hu, hv, hpos, rfl⟩, rfl⟩
      · have hB0 : B q = 0 := (hz q ho).1.1 hq0
        obtain ⟨c, hc, hd⟩ := ((hz q ho).2 hB0).1
        refine ⟨_, ⟨q, u, v, ⟨hB0, hw⟩, hB0, ?_, ?_, fun m hm => hpos m ?_, rfl⟩, rfl⟩
        · exact (mul_eq_zero.1 ((hd u).symm.trans hu)).resolve_left hc.ne'
        · exact (mul_eq_zero.1 ((hd v).symm.trans hv)).resolve_left hc.ne'
        · exact lt_of_lt_of_eq (mul_pos hc hm) (hd m).symm
      · obtain ⟨c, hc, hd⟩ := ((hz q ho).2 hq0).1
        refine ⟨_, ⟨q, u, v, ⟨(hz q ho).1.2 hq0, hw⟩, (hz q ho).1.2 hq0,
          (hd u).trans (mul_eq_zero_of_right c hu), (hd v).trans (mul_eq_zero_of_right c hv),
          fun m hm => hpos m (pos_of_mul_pos_right (hm.trans_eq (hd m)) hc.le), rfl⟩, rfl⟩
  · simp only [mem_iUnion]
    refine and_congr_left fun ho => exists_congr fun j => ?_
    cases j with
    | some c => exact Iff.rfl
    | none =>
      constructor <;> rintro ⟨q, ⟨hq0, hw⟩, rfl⟩
      · have hB0 : B q = 0 := (hz q ho).1.1 hq0
        exact ⟨q, ⟨hB0, hw⟩, congrArg
          (fun V => tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T a.1 a.direction Φ) ⟨lift q, V⟩)
          ((hz q ho).2 hB0).2.symm⟩
      · exact ⟨q, ⟨(hz q ho).1.2 hq0, hw⟩, congrArg
          (fun V => tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T a.1 a.direction Φ) ⟨lift q, V⟩)
          ((hz q ho).2 hq0).2⟩

end Lasagna.TwistModel

end
