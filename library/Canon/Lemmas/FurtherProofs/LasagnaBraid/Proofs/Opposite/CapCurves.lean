/-
The cap of a further pair with straight feet over the radii from `1/4`.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Cup.Layer

/-!
# A cap with feet

Over the radii from `1/2` the zigzag of a strand `P` is a cap, which joins `P` with the first new
strand, and the return of the other new strand.  Below that radius each of its three ends goes on
with constant slope of the radius down to `1/4`, the two new ones with the tails that follow the
arc for a short while.

## Main definitions and results

* `FurtherProofs.LasagnaBraid.Opposite.capPath`: the two curves, `false` for the cap.
* `FurtherProofs.LasagnaBraid.Opposite.capPath_cases`: their places below and above radius `1/2`.
* `FurtherProofs.LasagnaBraid.Opposite.capPath_injective`: they do not meet.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter
open Lasagna Lasagna.Cup

noncomputable section

namespace FurtherProofs.LasagnaBraid.Opposite

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} (P : Strand k)

/-- The zigzag at the angle parameter `t`. -/
def zigPath (β t : ℝ) : ℝ × ℂ := (1 / 2 + height β t / (6 * Real.pi), strandPlace P t)

/-- The cap with its feet (`false`) and the return with its foot (`true`). -/
def capPath (β δ : ℝ) : Bool → ℝ → ℝ × ℂ
  | false, t =>
      if t ≤ 0 then zigPath P β t else (1 / 2 + startSlope β * t / (6 * Real.pi),
        tail P δ (startSlope β) 0 (1 / 2 + startSlope β * t / (6 * Real.pi)))
  | true, t =>
      if Real.pi ≤ t then zigPath P β t else (1 / 2 + (t - Real.pi) / (6 * Real.pi),
        tail P δ 1 Real.pi (1 / 2 + (t - Real.pi) / (6 * Real.pi)))

/-- The first parameter of the curves. -/
def capLo : Bool → ℝ
  | false => -(5 * Real.pi / 2)
  | true => -(Real.pi / 2)

/-- The last parameter of the curves. -/
def capHi (β : ℝ) : Bool → ℝ
  | false => -(3 * Real.pi / 2) / startSlope β
  | true => 2 * Real.pi

variable {δ : ℝ} (hδ : 0 < δ) {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) (1 / 16)) (hδβ : δ ≤ β / 4)

include hβ in
/-- The parameter at which the start foot ends. -/
theorem capHi_start : 0 < capHi β false ∧ startSlope β * capHi β false = -(3 * Real.pi / 2) :=
  ⟨div_pos_of_neg_of_neg (by linarith [Real.pi_pos]) (startSlope_neg hβ).1,
    mul_div_cancel₀ _ (startSlope_neg hβ).1.ne⟩

include hβ in
/-- The parameters of each curve make an interval. -/
theorem capLo_lt_capHi (b : Bool) : capLo b < capHi β b := by
  cases b
  · linarith [(capHi_start hβ).1, Real.pi_pos, show capLo false = -(5 * Real.pi / 2) from rfl]
  · simp only [capLo, capHi]
    linarith [Real.pi_pos]

include hδ hβ hδβ in
/-- Near their crossings of the radius `1/2` the curves are the zigzag and linear. -/
theorem capPath_near {t : ℝ} :
    (-δ ≤ t → capPath P β δ false t = (1 / 2 + startSlope β * t / (6 * Real.pi),
      tail P δ (startSlope β) 0 (1 / 2 + startSlope β * t / (6 * Real.pi)))) ∧
    (t ≤ Real.pi + δ → capPath P β δ true t = (1 / 2 + (t - Real.pi) / (6 * Real.pi),
      tail P δ 1 Real.pi (1 / 2 + (t - Real.pi) / (6 * Real.pi)))) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases le_or_gt t 0 with h' | h'
    · have e := (layerPath_near P hδ hβ hδβ (t := t)).1 (abs_le.2 ⟨h, by linarith⟩)
      rw [capPath, if_pos h', zigPath, ← e.1, e.2]
    · rw [capPath, if_neg (not_le.2 h')]
  · rcases le_or_gt Real.pi t with h' | h'
    · have e := (layerPath_near P hδ hβ hδβ (t := t)).2 (abs_le.2 ⟨by linarith, by linarith⟩)
      rw [capPath, if_pos h', zigPath, ← e.1, e.2]
    · rw [capPath, if_neg (not_le.2 h')]

include hδ hβ hδβ in
/-- Off the crossing at the foot a curve is the zigzag. -/
theorem capPath_eventuallyEq {t : ℝ} :
    (t < 0 → capPath P β δ false =ᶠ[𝓝 t] zigPath P β) ∧
    (-δ < t → capPath P β δ false =ᶠ[𝓝 t] fun x => (1 / 2 + startSlope β * x / (6 * Real.pi),
      tail P δ (startSlope β) 0 (1 / 2 + startSlope β * x / (6 * Real.pi)))) ∧
    (Real.pi < t → capPath P β δ true =ᶠ[𝓝 t] zigPath P β) ∧
    (t < Real.pi + δ → capPath P β δ true =ᶠ[𝓝 t] fun x => (1 / 2 + (x - Real.pi) / (6 * Real.pi),
      tail P δ 1 Real.pi (1 / 2 + (x - Real.pi) / (6 * Real.pi)))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · filter_upwards [Iio_mem_nhds h] with x hx
    rw [capPath, if_pos (le_of_lt hx)]
  · filter_upwards [Ioi_mem_nhds h] with x hx using (capPath_near P hδ hβ hδβ).1 (le_of_lt hx)
  · filter_upwards [Ioi_mem_nhds h] with x hx
    rw [capPath, if_pos (le_of_lt hx)]
  · filter_upwards [Iio_mem_nhds h] with x hx using (capPath_near P hδ hβ hδβ).2 (le_of_lt hx)

/-- The zigzag is smooth. -/
theorem contDiff_zigPath (β : ℝ) : ContDiff ℝ ∞ (zigPath P β) :=
  (contDiff_const.add ((contDiff_height β).div_const _)).prodMk (contDiff_strandPlace P)

include hδ hβ hδβ in
/-- The curves of the cap with its feet are smooth. -/
theorem contDiff_capPath (b : Bool) : ContDiff ℝ ∞ (capPath P β δ b) := by
  have hlin : ∀ a c : ℝ, ContDiff ℝ ∞ fun x : ℝ => 1 / 2 + a * (x - c) / (6 * Real.pi) :=
    fun a c => contDiff_const.add
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _)
  obtain ⟨h1, h2⟩ : ContDiff ℝ ∞ (fun x : ℝ => 1 / 2 + startSlope β * x / (6 * Real.pi)) ∧
      ContDiff ℝ ∞ (fun x : ℝ => 1 / 2 + (x - Real.pi) / (6 * Real.pi)) :=
    ⟨by simpa using hlin (startSlope β) 0, by simpa using hlin 1 Real.pi⟩
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  cases b
  · rcases lt_or_ge t 0 with h | h
    · exact (contDiff_zigPath P β).contDiffAt.congr_of_eventuallyEq
        ((capPath_eventuallyEq P hδ hβ hδβ).1 h)
    · exact (h1.prodMk ((contDiff_tail P _ _ _).comp h1)).contDiffAt.congr_of_eventuallyEq
        ((capPath_eventuallyEq P hδ hβ hδβ).2.1 (by linarith))
  · rcases lt_or_ge Real.pi t with h | h
    · exact (contDiff_zigPath P β).contDiffAt.congr_of_eventuallyEq
        ((capPath_eventuallyEq P hδ hβ hδβ).2.2.1 h)
    · exact (h2.prodMk ((contDiff_tail P _ _ _).comp h2)).contDiffAt.congr_of_eventuallyEq
        ((capPath_eventuallyEq P hδ hβ hδβ).2.2.2 (by linarith))

include hδ in
/-- The feet of the new strands follow the arc no further than `2δ`. -/
theorem exists_angle_tail (β : ℝ) (hK : startSlope β < 0) {t : ℝ} :
    (0 ≤ t → ∃ θ ∈ Icc 0 (2 * δ),
      tail P δ (startSlope β) 0 (1 / 2 + startSlope β * t / (6 * Real.pi)) = strandPoint P θ) ∧
    (t ≤ Real.pi → ∃ θ ∈ Icc (Real.pi - 2 * δ) Real.pi,
      tail P δ 1 Real.pi (1 / 2 + (t - Real.pi) / (6 * Real.pi)) = strandPoint P θ) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ⟨excursion δ t, ⟨(excursion_mem hδ t).2.2 h, (excursion_mem hδ t).1.2⟩, ?_⟩
    rw [tail, zero_add, show 6 * Real.pi * (1 / 2 + startSlope β * t / (6 * Real.pi) - 1 / 2) /
      startSlope β = t by field_simp [hK.ne]; ring]
  · refine ⟨Real.pi + excursion δ (t - Real.pi),
      ⟨by linarith [(excursion_mem hδ (t - Real.pi)).1.1],
        by linarith [(excursion_mem hδ (t - Real.pi)).2.1 (sub_nonpos.2 h)]⟩, ?_⟩
    rw [tail, show 6 * Real.pi * (1 / 2 + (t - Real.pi) / (6 * Real.pi) - 1 / 2) / 1 =
      t - Real.pi by field_simp; ring]

/-- The height is at most that without the step. -/
theorem height_le (β t : ℝ) : height β t ≤ t + Real.pi := by
  have := mul_nonneg Real.pi_pos.le (step_mem β t).1
  unfold height
  linarith

include hδ hβ hδβ in
/-- **Where the curves are.**  The zigzag above the radius `1/2`; below it a place of `P` or a
point of the arc near a new strand. -/
theorem capPath_cases (b : Bool) {t : ℝ} (ht : t ∈ Icc (capLo b) (capHi β b)) :
    (capPath P β δ b t = zigPath P β t ∧ t ∈ Icc (-Real.pi) (2 * Real.pi) ∧
      height β t ∈ Icc 0 (3 * Real.pi) ∧
      (b = false → t ≤ 0 ∧ height β t ≤ Real.pi) ∧ (b = true → Real.pi ≤ t)) ∨
    ((capPath P β δ b t).1 ∈ Ico (1 / 4 : ℝ) (1 / 2) ∧
      ((b = false ∧ t < -Real.pi ∧ (capPath P β δ b t).2 = P.point ∧
          (capPath P β δ b t).1 = 1 / 2 + (t + Real.pi) / (6 * Real.pi)) ∨
        (b = false ∧ 0 < t ∧
          (capPath P β δ b t).1 = 1 / 2 + startSlope β * t / (6 * Real.pi) ∧
          ∃ θ ∈ Icc 0 (2 * δ), (capPath P β δ b t).2 = strandPoint P θ) ∨
        (b = true ∧ t < Real.pi ∧
          (capPath P β δ b t).1 = 1 / 2 + (t - Real.pi) / (6 * Real.pi) ∧
          ∃ θ ∈ Icc (Real.pi - 2 * δ) Real.pi, (capPath P β δ b t).2 = strandPoint P θ))) := by
  obtain ⟨hβ0, hβ'⟩ := id hβ
  obtain ⟨hK, -⟩ := startSlope_neg hβ
  have hπ := Real.pi_gt_three
  have h6 : (0 : ℝ) < 6 * Real.pi := by positivity
  have hle := height_le β t
  have hlow : ∀ x : ℝ, x ∈ Ico (-(3 * Real.pi / 2)) 0 →
      1 / 2 + x / (6 * Real.pi) ∈ Ico (1 / 4 : ℝ) (1 / 2) := fun x hx => by
    have := div_neg_of_neg_of_pos hx.2 h6
    have := (le_div_iff₀ h6).2 (show -(1 / 4 : ℝ) * (6 * Real.pi) ≤ x by linarith [hx.1])
    constructor <;> linarith
  cases b
  · obtain ⟨g1, g2⟩ := ht
    change -(5 * Real.pi / 2) ≤ t at g1
    rcases lt_or_ge t (-Real.pi) with h | h
    · right
      have e : capPath P β δ false t = (1 / 2 + (t + Real.pi) / (6 * Real.pi), P.point) := by
        rw [capPath, if_pos (by linarith), zigPath, height, step_of_le hβ0 (by linarith),
          strandPlace_of_outside P (.inl (by linarith))]
        simp
      rw [e]
      exact ⟨hlow _ ⟨by linarith, by linarith⟩, .inl ⟨rfl, h, rfl, rfl⟩⟩
    rcases le_or_gt t 0 with h' | h'
    · left
      refine ⟨by rw [capPath, if_pos h'], ⟨h, by linarith⟩, ⟨?_, by linarith⟩,
        fun _ => ⟨h', by linarith⟩, fun e => nomatch e⟩
      rcases eq_or_lt_of_le h with rfl | h1
      · rw [(height_zeros hβ0 hβ').1]
      rcases eq_or_lt_of_le h' with rfl | h2
      · rw [(height_zeros hβ0 hβ').2.1]
      exact ((height_sign hβ0 hβ' t).2.2.1 ⟨h1, h2⟩).le
    · right
      obtain ⟨θ, hθ, hθe⟩ := (exists_angle_tail P hδ β hK (t := t)).1 h'.le
      have e := (capPath_near P hδ hβ hδβ (t := t)).1 (by linarith)
      rw [e]
      refine ⟨hlow _ ⟨?_, mul_neg_of_neg_of_pos hK h'⟩, .inr (.inl ⟨rfl, h', rfl, θ, hθ, hθe⟩)⟩
      rw [← (capHi_start hβ).2]
      exact mul_le_mul_of_nonpos_left g2 hK.le
  · obtain ⟨g1, g2⟩ := ht
    change -(Real.pi / 2) ≤ t at g1
    change t ≤ 2 * Real.pi at g2
    rcases le_or_gt Real.pi t with h | h
    · left
      refine ⟨by rw [capPath, if_pos h], ⟨by linarith, g2⟩, ⟨?_, by linarith⟩,
        (fun e => nomatch e), fun _ => h⟩
      rcases eq_or_lt_of_le h with rfl | h1
      · rw [(height_zeros hβ0 hβ').2.2]
      exact ((height_sign hβ0 hβ' t).2.1 h1).le
    · right
      obtain ⟨θ, hθ, hθe⟩ := (exists_angle_tail P hδ β hK (t := t)).2 h.le
      have e := (capPath_near P hδ hβ hδβ (t := t)).2 (by linarith)
      rw [e]
      exact ⟨hlow _ ⟨by linarith, by linarith⟩, .inr (.inr ⟨rfl, h, rfl, θ, hθ, hθe⟩)⟩

include hδ hβ hδβ in
/-- **The curves do not meet** themselves or each other. -/
theorem capPath_injective
    (hinj : InjOn (zigCurve P β) (signedIcc P.direction (-(2 * Real.pi)) (2 * Real.pi)))
    {b b' : Bool} {s t : ℝ} (hs : s ∈ Icc (capLo b) (capHi β b))
    (ht : t ∈ Icc (capLo b') (capHi β b')) (h : capPath P β δ b s = capPath P β δ b' t) :
    b = b' ∧ s = t := by
  obtain ⟨hK, -⟩ := startSlope_neg hβ
  have hπ := Real.pi_gt_three
  have h6 : (6 : ℝ) * Real.pi ≠ 0 := by positivity
  have hδ' : δ ≤ 1 / 64 := by linarith [hβ.2]
  have hfst := congrArg Prod.fst h
  have hsnd := congrArg Prod.snd h
  have hP : ∀ θ ∈ Icc (0 : ℝ) Real.pi, P.point ≠ strandPoint P θ := fun θ hθ e =>
    point_notMem_arc P rfl (e ▸ strandPoint_image P ▸ mem_image_of_mem _ hθ)
  have harc : ∀ θ θ' : ℝ, θ ∈ Icc (0 : ℝ) Real.pi → θ' ∈ Icc (0 : ℝ) Real.pi →
      strandPoint P θ = strandPoint P θ' → θ = θ' := fun θ θ' g g' e =>
    point_injective (startRadius_mem P) (endRadius_mem P) P.direction_eq
      ⟨by linarith [g.1], by linarith [g.2]⟩ ⟨by linarith [g'.1], by linarith [g'.2]⟩ e
  rcases capPath_cases P hδ hβ hδβ b hs with ⟨e, g, gh, gf, gt⟩ | ⟨gl, gc⟩ <;>
    rcases capPath_cases P hδ hβ hδβ b' ht with ⟨e', g', gh', gf', gt'⟩ | ⟨gl', gc'⟩
  · have hmem : ∀ x ∈ Icc (-Real.pi) (2 * Real.pi), P.direction * x ∈
        signedIcc P.direction (-(2 * Real.pi)) (2 * Real.pi) := fun x hx =>
      mem_image_of_mem _ ⟨by linarith [hx.1], hx.2⟩
    have hz : ∀ x, zigCurve P β (P.direction * x) = zigPath P β x := fun x => by
      simp only [zigCurve, zigPath, direction_mul_cancel]
    have hst := hinj (hmem s g) (hmem t g') (by rw [hz, hz, ← e, ← e', h])
    have hst' := mul_left_cancel₀ P.direction_ne_zero hst
    refine ⟨?_, hst'⟩
    cases b <;> cases b' <;> first
      | rfl
      | (exfalso; linarith [(gf rfl).1, gt' rfl])
      | (exfalso; linarith [gt rfl, (gf' rfl).1])
  · rw [e] at hfst
    simp only [zigPath] at hfst
    linarith [gl'.2, div_nonneg gh.1 (by positivity : (0 : ℝ) ≤ 6 * Real.pi)]
  · rw [e'] at hfst
    simp only [zigPath] at hfst
    linarith [gl.2, div_nonneg gh'.1 (by positivity : (0 : ℝ) ≤ 6 * Real.pi)]
  · rcases gc with ⟨rfl, -, ep, e1⟩ | ⟨rfl, -, e1, θ, hθ, eθ⟩ | ⟨rfl, -, e1, θ, hθ, eθ⟩ <;>
      rcases gc' with ⟨rfl, -, ep', e1'⟩ | ⟨rfl, -, e1', θ', hθ', eθ'⟩ | ⟨rfl, -, e1', θ', hθ', eθ'⟩
    · rw [e1, e1', add_right_inj, div_left_inj' h6, add_left_inj] at hfst
      exact ⟨rfl, hfst⟩
    · exact absurd (ep ▸ eθ' ▸ hsnd) (hP θ' ⟨hθ'.1, by linarith [hθ'.2]⟩)
    · exact absurd (ep ▸ eθ' ▸ hsnd) (hP θ' ⟨by linarith [hθ'.1], hθ'.2⟩)
    · exact absurd (ep' ▸ eθ ▸ hsnd).symm (hP θ ⟨hθ.1, by linarith [hθ.2]⟩)
    · rw [e1, e1', add_right_inj, div_left_inj' h6] at hfst
      exact ⟨rfl, mul_left_cancel₀ hK.ne hfst⟩
    · have := harc θ θ' ⟨hθ.1, by linarith [hθ.2]⟩ ⟨by linarith [hθ'.1], hθ'.2⟩
        (eθ ▸ eθ' ▸ hsnd)
      linarith [hθ.2, hθ'.1]
    · exact absurd (ep' ▸ eθ ▸ hsnd).symm (hP θ ⟨by linarith [hθ.1], hθ.2⟩)
    · have := harc θ θ' ⟨by linarith [hθ.1], hθ.2⟩ ⟨hθ'.1, by linarith [hθ'.2]⟩
        (eθ ▸ eθ' ▸ hsnd)
      linarith [hθ.1, hθ'.2]
    · rw [e1, e1', add_right_inj, div_left_inj' h6, sub_left_inj] at hfst
      exact ⟨rfl, hfst⟩

end FurtherProofs.LasagnaBraid.Opposite

end
