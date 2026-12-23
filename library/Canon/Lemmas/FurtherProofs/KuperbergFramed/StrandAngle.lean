/-
The angle along a curve which is pushed over a zero.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SlitPlane

/-!
# Angles along a curve pushed over a zero

A curve runs through the plane along the imaginary axis, to the right of the only zero `b` of a
function, and is then pushed to the left over the zero. The angle of the function along the curve
changes by an integer after the passage.

## Main results

* `IsAngleOn.exists_pushed`: the new angle, after the passage and on the axis.
-/

open Set Filter Kuperberg
open scoped Topology Real

namespace FurtherProofs.KuperbergFramed

/-- **The angle along a curve pushed over a zero.** On the interval from `0` to `2π` the function
`w'` differs from `w` between the parameters `c (-Y)` and `c Y` only. There the angle of `w` is `δ`
plus the angle `aR` of `f` on the imaginary axis, and the angle of `w'` is `δ'` plus the angle `aL`
along the pushed curve. -/
theorem IsAngleOn.exists_pushed {aR aL : ℂ → ℝ} {nu nl : ℝ} {w w' : ℝ → ℂ} {ϑ : ℝ → ℝ}
    (hϑ : IsAngleOn w ϑ (Ioo 0 (2 * π))) (hw' : ContinuousOn w' (Ioo 0 (2 * π)))
    (h0 : ∀ τ ∈ Ioo 0 (2 * π), w' τ ≠ 0)
    (hnu : ∀ z : ℂ, 0 < z.im → aL z = aR z + nu) (hnl : ∀ z : ℂ, z.im < 0 → aL z = aR z + nl)
    {c X δ δ' : ℝ → ℝ} {Y : ℝ} (hY : 0 < Y) (hc : Continuous c)
    (hcI : ∀ y, c y ∈ Ioo 0 (2 * π))
    (hww : ∀ τ ∈ Ioo 0 (2 * π), τ ∉ Ioo (c (-Y)) (c Y) → w' τ = w τ)
    (hX : ∀ y, Y ≤ |y| → X y = 0 ∧ δ' y = δ y)
    (hR : IsAngleOn (fun y => w (c y)) (fun y => aR ⟨0, y⟩ + δ y) univ)
    (hL : IsAngleOn (fun y => w' (c y)) (fun y => aL ⟨X y, y⟩ + δ' y) univ) :
    ∃ ϑ', IsAngleOn w' ϑ' (Ioo 0 (2 * π)) ∧ (∀ τ ∈ Ioo 0 (2 * π), τ ≤ c (-Y) → ϑ' τ = ϑ τ) ∧
      (∀ τ ∈ Ioo 0 (2 * π), c Y ≤ τ → ϑ' τ = ϑ τ + (nu - nl)) ∧
      ϑ' (c 0) = ϑ (c 0) + (aL ⟨X 0, 0⟩ + δ' 0 - (aR 0 + δ 0) - nl) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨a, ha⟩ := exists_isAngleOn (isSimplyConnected_of_starConvex
    ((convex_Ioo (0 : ℝ) (2 * π)).starConvex ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩)
    ⟨π, Real.pi_pos, by linarith [Real.pi_pos]⟩) isOpen_Ioo hw' h0
  have hlow : IsAngleOn w' ϑ (Ioc 0 (c (-Y))) := (hϑ.mono fun τ hτ => ⟨hτ.1, hτ.2.trans_lt
    (hcI _).2⟩).congr fun τ hτ => hww τ ⟨hτ.1, hτ.2.trans_lt (hcI _).2⟩ fun h =>
      h.1.not_ge hτ.2
  have hupp : IsAngleOn w' ϑ (Ico (c Y) (2 * π)) := (hϑ.mono fun τ hτ => ⟨(hcI _).1.trans_le hτ.1,
    hτ.2⟩).congr fun τ hτ => hww τ ⟨(hcI _).1.trans_le hτ.1, hτ.2⟩ fun h => h.2.not_ge hτ.1
  obtain ⟨n, hn⟩ := (ha.mono fun τ (hτ : τ ∈ Ioc 0 (c (-Y))) => ⟨hτ.1, hτ.2.trans_lt
    (hcI _).2⟩).exists_int hlow isPreconnected_Ioc
  obtain ⟨m, hm⟩ := (ha.mono fun τ (hτ : τ ∈ Ico (c Y) (2 * π)) => ⟨(hcI _).1.trans_le hτ.1,
    hτ.2⟩).exists_int hupp isPreconnected_Ico
  obtain ⟨k, hk⟩ := (ha.comp hc.continuousOn fun y _ => hcI y).exists_int hL isPreconnected_univ
  obtain ⟨l, hl⟩ := (hϑ.comp hc.continuousOn fun y _ => hcI y).exists_int hR isPreconnected_univ
  have e1 := hn (c (-Y)) ⟨(hcI _).1, le_rfl⟩
  have e2 := hm (c Y) ⟨le_rfl, (hcI _).2⟩
  have e3 := hk (-Y) (mem_univ _)
  have e4 := hk Y (mem_univ _)
  have e5 := hl (-Y) (mem_univ _)
  have e6 := hl Y (mem_univ _)
  have hY1 := hX (-Y) (by rw [abs_neg, abs_of_pos hY])
  have hY2 := hX Y (by rw [abs_of_pos hY])
  simp only [hY1.1, hY1.2, hnl ⟨0, -Y⟩ (neg_neg_of_pos hY)] at e3
  simp only [hY2.1, hY2.2, hnu ⟨0, Y⟩ hY] at e4
  refine ⟨fun τ => a τ + n, ha.add_int n, fun τ hτ hτY => (hn τ ⟨hτ.1, hτY⟩).symm,
    fun τ hτ hτY => ?_, ?_⟩
  · have e7 := hm τ ⟨hτY, hτ.2⟩
    show a τ + n = _
    linarith
  · have e7 := hk 0 (mem_univ _)
    have e8 := hl 0 (mem_univ _)
    have e9 : aR (⟨0, 0⟩ : ℂ) = aR 0 := rfl
    show a (c 0) + n = _
    simp only [e9] at e8
    linarith

end FurtherProofs.KuperbergFramed
