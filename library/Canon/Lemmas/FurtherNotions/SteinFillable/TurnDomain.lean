/-
The periodic domain of a wound longitude and the lower circle of angle one.
-/
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FrameAngle

/-!
# The domain of a wound longitude

On a winding frame with an angle the lower circle of angle one and the longitude, a level of the
angle too, bound the part of the surface between them.  When the longitude is wound along the
meridian, the number of turns over a point is added to the multiplicity there.  The sum is a
function that jumps across these two circles alone.

## Main definitions

* `FurtherNotions.SteinFillable.sheet`: the multiplicity of the part between the two circles.
* `FurtherNotions.SteinFillable.turnDomain`: the multiplicities after the winding.

## Main results

* `FurtherNotions.SteinFillable.turnDomain_band`: the multiplicities in the band of the meridian.
* `FurtherNotions.SteinFillable.isSplit_turnDomain`: it is a periodic domain up to a constant.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Surgery
open Manifold3 (circleSet)
open FurtherProofs.ContactClass (IsFrameAngle)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherNotions.SteinFillable

/-- The integer part is constant near a number that is no integer. -/
theorem eventually_floor_eq {x : ℝ} (hx : ∀ k : ℤ, x ≠ k) : ∀ᶠ y in 𝓝 x, ⌊y⌋ = ⌊x⌋ := by
  filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne (Int.floor_le x) (hx _).symm)
    (Int.lt_floor_add_one x)] with y hy
  exact Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩

/-- The multiplicity of the arc of the circle from the angle `s₀` to one whole turn. -/
def sheet (s₀ : ℝ) (u : Circle) : ℤ :=
  1 + ⌊(Complex.arg u - s₀) / (2 * π)⌋ - ⌊Complex.arg u / (2 * π)⌋

/-- The integer part of the turns made, after whole turns. -/
theorem floor_add_int_mul_div (x : ℝ) (k : ℤ) :
    ⌊(x + k * (2 * π)) / (2 * π)⌋ = ⌊x / (2 * π)⌋ + k := by
  rw [add_div, mul_div_cancel_right₀ _ Real.two_pi_pos.ne', Int.floor_add_intCast]

/-- The multiplicity at an angle. -/
theorem sheet_exp (s₀ s : ℝ) :
    sheet s₀ (Circle.exp s) = 1 + ⌊(s - s₀) / (2 * π)⌋ - ⌊s / (2 * π)⌋ := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s))
  rw [sheet, hk, floor_add_int_mul_div, show s + k * (2 * π) - s₀ = s - s₀ + k * (2 * π) by ring,
    floor_add_int_mul_div]
  ring

/-- The multiplicity is constant near the other points of the circle. -/
theorem continuousAt_sheet {s₀ : ℝ} {u : Circle} (hu : u ≠ 1) (hu' : u ≠ Circle.exp s₀) :
    ContinuousAt (sheet s₀) u := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  have hq : IsOpenQuotientMap Circle.exp :=
    ⟨Circle.exp_surjective, Circle.exp.continuous, Circle.isCoveringMap_exp.isOpenMap⟩
  refine hq.continuousAt_comp_iff.1 ?_
  have hπ := Real.two_pi_pos.ne'
  have h1 : ∀ k : ℤ, s / (2 * π) ≠ k := fun k hk => hu (Circle.exp_eq_one.2 ⟨k, by
    rw [← hk, div_mul_cancel₀ _ hπ]⟩)
  have h2 : ∀ k : ℤ, (s - s₀) / (2 * π) ≠ k := fun k hk => hu' (Circle.exp_eq_exp.2 ⟨k, by
    rw [← hk, div_mul_cancel₀ _ hπ]
    ring⟩)
  refine (continuousAt_const (y := sheet s₀ (Circle.exp s))).congr ?_
  filter_upwards [(show ContinuousAt (fun r : ℝ => r / (2 * π)) s by fun_prop).eventually
    (eventually_floor_eq h1), (show ContinuousAt (fun r : ℝ => (r - s₀) / (2 * π)) s by
      fun_prop).eventually (eventually_floor_eq h2)] with r hr hr'
  rw [comp_apply, sheet_exp, sheet_exp, hr, hr']

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)

open Classical in
/-- The number of turns over a point that the longitude makes when it is shifted by `h` in the band
of the meridian. -/
def turnCount (h : ℝ → ℝ) (p : S) : ℤ :=
  if hp : ∃ q : ℝ × ℝ, |q.2| < 1 ∧ F.band F.μ q = p then
    ⌊(hp.choose.1 - h hp.choose.2 - F.s₀) / (2 * π)⌋ - ⌊(hp.choose.1 - F.s₀) / (2 * π)⌋
  else 0

/-- The turns in the band. -/
theorem turnCount_band (h : ℝ → ℝ) {q : ℝ × ℝ} (hq : |q.2| < 1) : turnCount F h (F.band F.μ q) =
    ⌊(q.1 - h q.2 - F.s₀) / (2 * π)⌋ - ⌊(q.1 - F.s₀) / (2 * π)⌋ := by
  have hp : ∃ r : ℝ × ℝ, |r.2| < 1 ∧ F.band F.μ r = F.band F.μ q := ⟨q, hq, rfl⟩
  rw [turnCount, dif_pos hp]
  obtain ⟨h2, k, hk⟩ := (F.isBand F.μ).injective _ q hp.choose_spec.1 hq hp.choose_spec.2
  rw [h2, show hp.choose.1 = q.1 + k * (2 * π) by linarith, add_sub_right_comm, add_sub_right_comm,
    add_sub_right_comm, floor_add_int_mul_div, floor_add_int_mul_div]
  ring

/-- Outside the middle of the band there are no turns. -/
theorem turnCount_eq_zero {δ : ℝ} {h : ℝ → ℝ} (hh : ∀ t, δ ≤ |t| → h t = 0) {p : S}
    (hp : ∀ q : ℝ × ℝ, |q.2| < δ → F.band F.μ q ≠ p) : turnCount F h p = 0 := by
  by_cases hb : ∃ q : ℝ × ℝ, |q.2| < 1 ∧ F.band F.μ q = p
  · obtain ⟨q, hq, rfl⟩ := hb
    rw [turnCount_band F h hq, hh _ (not_lt.1 fun hlt => hp q hlt rfl), sub_zero, sub_self]
  · exact dif_neg hb

/-- The multiplicities of the part of the surface from the longitude, shifted by `h` in the band of
the meridian, to the lower circle of angle one. -/
def turnDomain (A : S → Circle) (h : ℝ → ℝ) (p : S) : ℤ :=
  sheet F.s₀ (A p) + turnCount F h p

variable {F} {i₀ : Fin d} {A : C(S, Circle)} {δ : ℝ} {h : ℝ → ℝ}

/-- In the band of the meridian the multiplicity before the winding depends on the angle of the
meridian alone. -/
theorem sheet_band (hA : IsFrameAngle F i₀ A)
    (hl : ∀ p, A p = Circle.exp F.s₀ ↔ p ∈ range F.long) {q : ℝ × ℝ} (hq : |q.2| < 1) :
    sheet F.s₀ (A (F.band F.μ q)) = sheet F.s₀ (Circle.exp q.1) := by
  obtain ⟨s, t⟩ := q
  have h0 : |((s, 0) : ℝ × ℝ).2| < 1 := by simp
  have hcore : A (F.band F.μ (s, 0)) = Circle.exp s := by
    rw [← F.core_exp, hA.core_self]
  have h1 : ∀ r : ℝ, |r| < 1 → (A (F.band F.μ (s, r)) = 1 ↔ Circle.exp s = 1) := fun r hr => by
    rw [← hcore, hA.eq_one_iff, hA.eq_one_iff, (F.isRadial F.μ).mem_iff i₀ (s, r) hr,
      (F.isRadial F.μ).mem_iff i₀ (s, 0) h0]
  have hlong : ∀ r : ℝ, |r| < 1 → (F.band F.μ (s, r) ∈ range F.long ↔
      ∃ k : ℤ, s - F.s₀ = k * (2 * π)) := fun r hr => by
    constructor
    · rintro ⟨u, hu⟩
      exact (F.eq_of_long_eq (p := (s, r)) hr hu).2
    · rintro ⟨k, hk⟩
      refine ⟨Circle.exp r, ?_⟩
      rw [F.isRadius.apply_exp r hr, ← (F.isBand F.μ).periodic_int k, ← hk]
      congr 2
      ring
  have h2 : ∀ r : ℝ, |r| < 1 → (A (F.band F.μ (s, r)) = Circle.exp F.s₀ ↔
      Circle.exp s = Circle.exp F.s₀) := fun r hr => by
    rw [← hcore, hl, hl, hlong r hr, hlong 0 h0]
  by_cases e1 : Circle.exp s = 1
  · rw [(h1 t hq).2 e1, e1]
  by_cases e2 : Circle.exp s = Circle.exp F.s₀
  · rw [(h2 t hq).2 e2, e2]
  have hc : ContinuousOn (fun r => sheet F.s₀ (A (F.band F.μ (s, r)))) (Ioo (-1) 1) :=
    fun r hr => by
      have hr' := abs_lt.2 hr
      refine (ContinuousAt.comp (f := fun r => A (F.band F.μ (s, r)))
        (continuousAt_sheet (mt (h1 r hr').1 e1) (mt (h2 r hr').1 e2)) ?_).continuousWithinAt
      exact (A.continuous.comp ((F.isBand F.μ).contMDiff.continuous.comp
        (Continuous.prodMk_right s))).continuousAt
  rw [isPreconnected_Ioo.constant hc (abs_lt.1 hq) (y := 0) (by simp), hcore]

/-- **The multiplicities in the band of the meridian.** -/
theorem turnDomain_band (hA : IsFrameAngle F i₀ A)
    (hl : ∀ p, A p = Circle.exp F.s₀ ↔ p ∈ range F.long) (h : ℝ → ℝ) {q : ℝ × ℝ}
    (hq : |q.2| < 1) : turnDomain F A h (F.band F.μ q) =
      1 + ⌊(q.1 - h q.2 - F.s₀) / (2 * π)⌋ - ⌊q.1 / (2 * π)⌋ := by
  rw [turnDomain, sheet_band hA hl hq, sheet_exp, turnCount_band F h hq]
  ring

/-- A function is continuous at a point of the band if it is constant near it in the coordinates. -/
theorem continuousAt_of_band {f : S → ℤ} {q : ℝ × ℝ} (hq : |q.2| < 1)
    (hf : ∀ᶠ r in 𝓝 q, f (F.band F.μ r) = f (F.band F.μ q)) : ContinuousAt f (F.band F.μ q) := by
  refine (continuousAt_const (y := f (F.band F.μ q))).congr ?_
  rw [EventuallyEq, ← ((F.isBand F.μ).isLocalDiffeomorphAt q hq).map_nhds_eq', eventually_map]
  exact hf.mono fun r hr => hr.symm

/-- Near a point of the band off the wound longitude the turns up to it are constant. -/
theorem eventually_floor_wound (hh : IsShift δ h) {q : ℝ × ℝ} (hq : |q.2| < 1)
    (hp : F.band F.μ q ∉ circleSet (F.wound h)) : ∀ᶠ r in 𝓝 q,
      ⌊(r.1 - h r.2 - F.s₀) / (2 * π)⌋ = ⌊(q.1 - h q.2 - F.s₀) / (2 * π)⌋ := by
  have hc : Continuous h := hh.contDiff.continuous
  refine (show ContinuousAt (fun r : ℝ × ℝ => (r.1 - h r.2 - F.s₀) / (2 * π)) q by
    fun_prop).eventually (eventually_floor_eq fun k hk => hp ?_)
  refine (F.band_mem_wound_iff hh hq).2 ⟨k, ?_⟩
  rw [← hk, div_mul_cancel₀ _ Real.two_pi_pos.ne']
  ring

/-- A point is in the band of the meridian, or near it no turns are made. -/
theorem exists_band_or [T2Space S] (hh : IsShift δ h) (h0 : ∀ t, δ ≤ |t| → h t = 0) (p : S) :
    (∃ q : ℝ × ℝ, |q.2| < 1 ∧ F.band F.μ q = p) ∨ ∀ᶠ y in 𝓝 p, turnCount F h y = 0 := by
  refine or_iff_not_imp_left.2 fun hb => ?_
  have hp : p ∉ F.band F.μ '' (univ ×ˢ Icc (-δ) δ) := fun ⟨q, hq, e⟩ =>
    hb ⟨q, (abs_le.2 hq.2).trans_lt hh.lt_one, e⟩
  filter_upwards [(F.isBand F.μ).isClosed_image_middle.isOpen_compl.mem_nhds hp] with y hy
  exact turnCount_eq_zero F h0 fun q hq e => hy ⟨q, ⟨mem_univ _, abs_le.1 hq.le⟩, e⟩

/-- The turns over a point change only at the longitude and at the wound longitude. -/
theorem continuousAt_turnCount [T2Space S] (hh : IsShift δ h) (h0 : ∀ t, δ ≤ |t| → h t = 0) {p : S}
    (hp : p ∉ range F.long) (hp' : p ∉ circleSet (F.wound h)) : ContinuousAt (turnCount F h) p := by
  rcases exists_band_or (F := F) hh h0 p with ⟨q, hq, rfl⟩ | h1
  · have hk : ∀ k : ℤ, (q.1 - F.s₀) / (2 * π) ≠ k := fun k hk => hp ⟨Circle.exp q.2, by
      rw [F.isRadius.apply_exp _ hq, ← (F.isBand F.μ).periodic_int k, ← hk,
        div_mul_cancel₀ _ Real.two_pi_pos.ne', add_sub_cancel]⟩
    refine continuousAt_of_band hq ?_
    filter_upwards [eventually_floor_wound hh hq hp',
      (continuous_snd.abs.tendsto q).eventually (eventually_lt_nhds hq),
      (show ContinuousAt (fun r : ℝ × ℝ => (r.1 - F.s₀) / (2 * π)) q by fun_prop).eventually
        (eventually_floor_eq hk)] with r hr hr1 hr2
    rw [turnCount_band F h hr1, turnCount_band F h hq, hr, hr2]
  · exact continuousAt_const.congr (h1.mono fun y hy => hy.symm)

/-- Outside the middle of the band the longitude is not moved. -/
theorem mem_wound_of_notMem_band (hh : IsShift δ h) {p : S} (hp : p ∈ range F.long)
    (hb : ∀ q : ℝ × ℝ, |q.2| < 1 → F.band F.μ q ≠ p) : p ∈ circleSet (F.wound h) := by
  obtain ⟨u, rfl⟩ := hp
  refine mem_iUnion.2 ⟨F.μ, u, F.wound_self_eq_long hh fun θ hθ e => ?_⟩
  exact hb (F.s₀, θ) (hθ.trans hh.lt_one) (by rw [e, F.isRadius.apply_exp _ (hθ.trans hh.lt_one)])

/-- The multiplicities change only at the circle of angle one and at the wound longitude. -/
theorem continuousAt_turnDomain [T2Space S] (hA : IsFrameAngle F i₀ A)
    (hl : ∀ p, A p = Circle.exp F.s₀ ↔ p ∈ range F.long) (hh : IsShift δ h)
    (h0 : ∀ t, δ ≤ |t| → h t = 0) {p : S} (hp : p ∉ range (F.lower i₀))
    (hp' : p ∉ circleSet (F.wound h)) : ContinuousAt (turnDomain F A h) p := by
  by_cases hb : ∃ q : ℝ × ℝ, |q.2| < 1 ∧ F.band F.μ q = p
  · obtain ⟨q, hq, rfl⟩ := hb
    have hk : ∀ k : ℤ, q.1 / (2 * π) ≠ k := fun k hk => by
      have e : F.band F.μ (q.1, 0) ∈ range (F.lower i₀) := by
        rw [← hA.eq_one_iff, ← F.core_exp, hA.core_self]
        exact Circle.exp_eq_one.2 ⟨k, by rw [← hk, div_mul_cancel₀ _ Real.two_pi_pos.ne']⟩
      exact hp (((F.isRadial F.μ).mem_iff i₀ q hq).2
        (((F.isRadial F.μ).mem_iff i₀ (q.1, 0) (by simp)).1 e))
    refine continuousAt_of_band hq ?_
    filter_upwards [eventually_floor_wound hh hq hp',
      (continuous_snd.abs.tendsto q).eventually (eventually_lt_nhds hq),
      (show ContinuousAt (fun r : ℝ × ℝ => r.1 / (2 * π)) q by fun_prop).eventually
        (eventually_floor_eq hk)] with r hr hr1 hr2
    rw [turnDomain_band hA hl h hr1, turnDomain_band hA hl h hq, hr, hr2]
  · have hl' : p ∉ range F.long := fun hm => hp' (mem_wound_of_notMem_band hh hm
      fun q hq e => hb ⟨q, hq, e⟩)
    exact ((continuousAt_sheet (mt (hA.eq_one_iff p).1 hp) (mt (hl p).1 hl')).comp
      A.continuous.continuousAt).add (continuousAt_turnCount hh h0 hl' hp')

/-- **The multiplicities split** into jumps across the circle of angle one and across the wound
longitude. -/
theorem isSplit_turnDomain [T2Space S] (hA : IsFrameAngle F i₀ A)
    (hl : ∀ p, A p = Circle.exp F.s₀ ↔ p ∈ range F.long) (hh : IsShift δ h)
    (h0 : ∀ t, δ ≤ |t| → h t = 0) :
    IsSplit (range (F.lower i₀)) (circleSet (F.wound h)) (turnDomain F A h) := by
  have hc₁ : IsClosed (range (F.lower i₀)) :=
    (isCompact_range (F.lower_isSmoothEmbedding i₀).contMDiff.continuous).isClosed
  have hc₂ : IsClosed (range F.long) :=
    (isCompact_range F.isRadius.isSmoothEmbedding.contMDiff.continuous).isClosed
  intro p
  by_cases hp : p ∈ range F.long
  · have hp' : p ∉ range (F.lower i₀) := fun hm => by
      obtain ⟨u, rfl⟩ := hp
      exact hA.long_notMem u hm
    exact ⟨_, hc₁.isOpen_compl, hp', 0, turnDomain F A h, continuousOn_const, fun y hy =>
      (continuousAt_turnDomain hA hl hh h0 hy.1 hy.2).continuousWithinAt, fun y _ => by simp⟩
  · exact ⟨_, hc₂.isOpen_compl, hp, fun y => sheet F.s₀ (A y), turnCount F h, fun y hy =>
      ((continuousAt_sheet (mt (hA.eq_one_iff y).1 hy.2) (mt (hl y).1 hy.1)).comp
        A.continuous.continuousAt).continuousWithinAt, fun y hy =>
      (continuousAt_turnCount hh h0 hy.1 hy.2).continuousWithinAt, fun y _ => rfl⟩

end FurtherNotions.SteinFillable

end
