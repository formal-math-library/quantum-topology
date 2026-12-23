/-
The point measures of the domain of a wound longitude.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.WoundRadius
import Canon.Lemmas.FloerAnalysis.NICE.CellsDomain
import Canon.Lemmas.FurtherNotions.SteinFillable.TurnDomain

/-!
# The point measures of the domain of a wound longitude

Over the least generator of a frame with an angle there are two generators of the wound longitude
for each number `m` of full turns.  Off the meridian the domain of the longitude has multiplicity
one about their points.  At the point on the meridian the values on the four quarters have mean
`m + 1`.

## Main results

* `FurtherNotions.SteinFillable.TurnPoints.pointMeasureAt_of_coordinates`: a point measure in
  coordinates.
* `FurtherNotions.SteinFillable.sum_pointMeasureAt_turnDomain`: the sum over a generator.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Surgery HeegaardFloer
open HeegaardFloer.CurveFamily
open Manifold3 (circleSet)
open FurtherProofs.ContactClass (IsFrameAngle IsLeastTuple)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherNotions.SteinFillable

namespace TurnPoints

open Cells (sgn)

/-- **The point measure in coordinates.**  In coordinates `G` near a crossing let the two families
be the zeros of `g` and `k`, and let a function on the regions be the sum of values attached to the
signs of `g` and `k`.  Then its point measure is half the sum of these values. -/
theorem pointMeasureAt_of_coordinates {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S}
    {f : S → ℤ} (hf : ∀ x ∈ offCurves a b, ∀ y ∈ connectedComponentIn (offCurves a b) x, f y = f x)
    {G : ℝ × ℝ → S} (hG : Continuous G) {B : Set (ℝ × ℝ)} (hB : IsOpen B)
    (hGo : ∀ O ⊆ B, IsOpen O → IsOpen (G '' O)) (hGi : InjOn G B) {x t : ℝ} (hx : (x, t) ∈ B)
    (hp : IsCrossing a b (G (x, t))) {g k : ℝ × ℝ → ℝ} (hg : Continuous g) (hk : Continuous k)
    (hgx : ∀ η, g (x + η, t) = η) (hkx : ∀ η, k (x + η, t) = η)
    (ha : ∀ p ∈ B, G p ∈ curveUnion a ↔ g p = 0) (hb : ∀ p ∈ B, G p ∈ curveUnion b ↔ k p = 0)
    {u v : Bool → ℤ} (h : ∀ i j, ∀ p ∈ B, 0 < sgn i * g p → 0 < sgn j * k p →
      f (G p) = u i + v j) :
    pointMeasureAt a b f (G (x, t)) = ((u false + u true + v false + v true : ℤ) : ℚ) / 2 := by
  let P : (ℝ × ℝ → ℝ) → Bool → Set S := fun g i => G '' (B ∩ {p | 0 < sgn i * g p})
  have ho : ∀ {g : ℝ × ℝ → ℝ}, Continuous g → ∀ i, IsOpen (P g i) := fun hg i =>
    hGo _ inter_subset_left (hB.inter (isOpen_lt continuous_const (continuous_const.mul hg)))
  have hd : ∀ g, Disjoint (P g false) (P g true) := fun g => disjoint_left.2 fun _ ⟨p, hp, e⟩
      ⟨q, hq, e'⟩ => by
    have h1 := hp.2
    have h2 := hq.2
    rw [hGi hq.1 hp.1 (e'.trans e.symm)] at h2
    simp only [mem_ofPred_eq, sgn, Bool.false_eq_true, if_true, if_false] at h1 h2
    linarith
  have hC : ∀ {g : ℝ × ℝ → ℝ} {C : Set S}, (∀ p ∈ B, G p ∈ C ↔ g p = 0) →
      (∀ i, Disjoint (P g i) C) ∧ ∀ y ∈ G '' B, y ∉ C → ∃ i, y ∈ P g i := fun hC =>
    ⟨fun i => disjoint_left.2 fun _ ⟨p, hp, e⟩ hm => by
      have h1 := hp.2
      rw [mem_ofPred_eq, (hC p hp.1).1 (e ▸ hm), mul_zero] at h1
      exact lt_irrefl _ h1, fun _ ⟨p, hp, e⟩ hm => by
      obtain ⟨i, hi⟩ := Cells.exists_sgn_mul_pos (mt (hC p hp).2 (e ▸ hm))
      exact ⟨i, p, ⟨hp, hi⟩, e⟩⟩
  have hcl : ∀ {g : ℝ × ℝ → ℝ}, (∀ η, g (x + η, t) = η) → ∀ i, G (x, t) ∈ closure (P g i) :=
    fun {g} hgx i => by
      have hc : Continuous fun η : ℝ => (x + sgn i * η, t) := by fun_prop
      have ht : Tendsto (fun η : ℝ => G (x + sgn i * η, t)) (𝓝[>] 0) (𝓝 (G (x, t))) := by
        simpa [comp_def] using ((hG.comp hc).tendsto 0).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [nhdsWithin_le_nhds ((hB.preimage hc).mem_nhds
        (show (0 : ℝ) ∈ _ by simpa using hx)), self_mem_nhdsWithin] with η hη hpos
      refine ⟨_, ⟨hη, ?_⟩, rfl⟩
      rw [mem_ofPred_eq, hgx, ← mul_assoc, Cells.sgn_mul_self, one_mul]
      exact hpos
  refine pointMeasureAt_of_sides hf hp (U := G '' B) ((hGo B subset_rfl hB).mem_nhds ⟨_, hx, rfl⟩)
    (ho hg) (ho hk) (hd g) (hd k) (hC ha).1 (hC hb).1 (hC ha).2 (hC hb).2 (hcl hgx) (hcl hkx) ?_
  rintro i j _ - ⟨p, hp, rfl⟩ ⟨q, hq, e⟩ -
  obtain rfl := hGi hq.1 hp.1 e
  exact h i j q hq.1 hp.2 hq.2

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {F : WindingFrame S d} {i₀ : Fin d} {A : C(S, Circle)} {δ : ℝ} {h : ℝ → ℝ}

/-- The multiplicities are constant on the regions. -/
theorem turnDomain_eq_of_mem_component [T2Space S] (hA : IsFrameAngle F i₀ A)
    (hl : ∀ p, A p = Circle.exp F.s₀ ↔ p ∈ range F.long) (hh : IsShift δ h)
    (h0 : ∀ t, δ ≤ |t| → h t = 0) :
    ∀ x ∈ offCurves (range ∘ F.lower) (range ∘ F.wound h),
      ∀ y ∈ connectedComponentIn (offCurves (range ∘ F.lower) (range ∘ F.wound h)) x,
        turnDomain F A h y = turnDomain F A h x := fun x hx y hy => by
  refine isPreconnected_connectedComponentIn.constant (fun z hz => ?_) hy
    (mem_connectedComponentIn hx)
  have hz' := connectedComponentIn_subset _ _ hz
  exact (continuousAt_turnDomain hA hl hh h0
    (fun hm => hz' (Or.inl (mem_iUnion.2 ⟨i₀, hm⟩))) fun hm => hz' (Or.inr hm)).continuousWithinAt

variable [RiemannSurface S]

/-- The common points of the two families are crossings. -/
theorem isCrossing_wound (hh : F.IsWoundProfile δ h) {p : S} (hp : p ∈ circleSet F.lower)
    (hp' : p ∈ circleSet (F.wound h)) : IsCrossing (range ∘ F.lower) (range ∘ F.wound h) p := by
  let P : Cells.CurvePair S d := ⟨fun c => if c then F.wound h else F.lower,
    fun c => by cases c; exacts [F.isCurveFamily_lower, F.isCurveFamily_wound hh.isShift],
    hh.crosses_lower⟩
  exact (Cells.CurvePair.isCrossing_iff P).2 ⟨hp, hp'⟩

/-- A point of a core in the lower half of the circle has multiplicity one. -/
theorem sheet_eq_one {s₀ : ℝ} (hs : s₀ ∈ Ioc 0 π) {u : Circle} (hu : (u : ℂ).im < 0) :
    sheet s₀ u = 1 := by
  have hπ := Real.two_pi_pos
  have h1 := Complex.neg_pi_lt_arg (u : ℂ)
  have h2 := Complex.arg_neg_iff.2 hu
  have e1 : ⌊(Complex.arg u - s₀) / (2 * π)⌋ = -1 := by
    rw [Int.floor_eq_iff, le_div_iff₀ hπ, div_lt_iff₀ hπ]
    push_cast
    constructor <;> linarith [hs.1, hs.2]
  have e2 : ⌊Complex.arg u / (2 * π)⌋ = -1 := by
    rw [Int.floor_eq_iff, le_div_iff₀ hπ, div_lt_iff₀ hπ]
    push_cast
    constructor <;> linarith
  rw [sheet, e1, e2]
  norm_num

/-- A crossing off the meridian in the lower half of the circle has point measure one. -/
theorem pointMeasureAt_turnDomain_of_ne (hA : IsFrameAngle F i₀ A)
    (hl : ∀ p, A p = Circle.exp F.s₀ ↔ p ∈ range F.long) (hs₀ : F.s₀ ≤ π)
    (hh : F.IsWoundProfile δ h) (h0 : ∀ t, δ ≤ |t| → h t = 0) {i j : Fin d} (hj : j ≠ F.μ)
    {u : Circle} (hu : F.core j u ∈ range (F.lower i)) (him : (A (F.core j u) : ℂ).im < 0) :
    pointMeasureAt (range ∘ F.lower) (range ∘ F.wound h) (turnDomain F A h) (F.wound h j u) =
      1 := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  have hi : i ≠ i₀ := by
    rintro rfl
    rw [(hA.eq_one_iff _).2 hu] at him
    simp at him
  have ht := (translateHeight_spec.2.2 s).trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
  rw [F.core_exp] at hu him
  -- on the radius of the crossing the angle is neither `1` nor that of the longitude
  have hlow : ∀ r : ℝ, |r| < 1 → F.band j (s, r) ∈ range (F.lower i) := fun r hr =>
    ((F.isRadial j).mem_iff i (s, r) hr).2 (((F.isRadial j).mem_iff i (s, 0) (by simp)).1 hu)
  have h1 : ∀ r : ℝ, |r| < 1 → A (F.band j (s, r)) ≠ 1 := fun r hr he =>
    disjoint_left.1 (F.lower_disjoint hi) (hlow r hr) ((hA.eq_one_iff _).1 he)
  have h2 : ∀ r : ℝ, |r| < 1 → A (F.band j (s, r)) ≠ Circle.exp F.s₀ := fun r hr he => by
    obtain ⟨v, hv⟩ := (hl _).1 he
    exact F.long_notMem_band j (s, r) v hj hr hv
  have hc : ContinuousOn (fun r => sheet F.s₀ (A (F.band j (s, r)))) (Ioo (-1) 1) := fun r hr => by
    have hr' := abs_lt.2 hr
    exact (ContinuousAt.comp (f := fun r => A (F.band j (s, r)))
      (continuousAt_sheet (h1 r hr') (h2 r hr')) (A.continuous.comp
        ((F.isBand j).contMDiff.continuous.comp
          (Continuous.prodMk_right s))).continuousAt).continuousWithinAt
  have hone : sheet F.s₀ (A (F.band j (s, translateHeight s))) = 1 := by
    rw [isPreconnected_Ioo.constant hc (abs_lt.1 ht) (y := 0) (by simp),
      sheet_eq_one ⟨hA.s₀_mem.1, hs₀⟩ him]
  rw [F.wound_exp h hj]
  have hcr : IsCrossing (range ∘ F.lower) (range ∘ F.wound h)
      (F.band j (s, translateHeight s)) :=
    isCrossing_wound hh (mem_iUnion.2 ⟨i, hlow _ ht⟩)
      (mem_iUnion.2 ⟨j, Circle.exp s, F.wound_exp h hj s⟩)
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (abs_pointMeasureAt_sub_le
    (turnDomain_eq_of_mem_component hA hl hh.isShift h0) hcr ?_))
  have hsheet : ∀ᶠ y in 𝓝 (F.band j (s, translateHeight s)), sheet F.s₀ (A y) = 1 :=
    ((continuousAt_sheet (h1 _ ht) (h2 _ ht)).comp A.continuous.continuousAt).eventually
      ((isOpen_discrete {(1 : ℤ)}).mem_nhds hone)
  have hturn : ∀ᶠ y in 𝓝 (F.band j (s, translateHeight s)), turnCount F h y = 0 :=
    (exists_band_or hh.isShift h0 _).resolve_left fun ⟨q, hq, e⟩ =>
      hj (F.band_disjoint F.μ j q _ hq ht e).symm
  filter_upwards [hsheet, hturn] with y hy hy' _
  rw [turnDomain, hy, hy']
  norm_num

/-- **A crossing on the meridian's radius of angle one** after `m` full turns has point measure
`m + 1`. -/
theorem pointMeasureAt_turnDomain_self (hA : IsFrameAngle F i₀ A)
    (hl : ∀ p, A p = Circle.exp F.s₀ ↔ p ∈ range F.long) (hh : F.IsWoundProfile δ h)
    (h0 : ∀ t, δ ≤ |t| → h t = 0) {t : ℝ} (ht : |t| < 1) {m : ℤ}
    (hm : F.s₀ + h t = (-m : ℤ) * (2 * π)) :
    pointMeasureAt (range ∘ F.lower) (range ∘ F.wound h) (turnDomain F A h)
      (F.band F.μ (F.s₀ + h t, t)) = m + 1 := by
  have hπ := Real.pi_gt_three
  have hG := F.isBand F.μ
  have hc : Continuous h := hh.isShift.contDiff.continuous
  have hlow : ∀ p : ℝ × ℝ, |p.2| < 1 →
      (F.band F.μ p ∈ range (F.lower i₀) ↔ ∃ k : ℤ, p.1 = k * (2 * π)) := fun p hp => by
    rw [(F.isRadial F.μ).mem_iff i₀ p hp, ← (F.isRadial F.μ).mem_iff i₀ (p.1, 0) (by simp),
      ← F.core_exp, ← hA.eq_one_iff, hA.core_self, Circle.exp_eq_one]
  set C : Set S := ⋃ i ∈ {i | i ≠ i₀}, range (F.lower i)
  have hC : IsClosed C := (toFinite _).isClosed_biUnion fun i _ =>
    F.isCurveFamily_lower.isClosed_range i
  set x := F.s₀ + h t with hx
  set B : Set (ℝ × ℝ) := {p | |p.1 - x| < 1 ∧ |p.2| < 1 ∧ |h p.2 - h t| < 1 ∧ F.band F.μ p ∉ C}
  have hlt : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → IsOpen {p | |f p| < 1} := fun hf =>
    isOpen_lt hf.abs continuous_const
  have hB : IsOpen B := (hlt (f := fun p => p.1 - x) (by fun_prop)).inter
    ((hlt continuous_snd).inter ((hlt (f := fun p => h p.2 - h t) (by fun_prop)).inter
      (hC.isOpen_compl.preimage hG.contMDiff.continuous)))
  -- the integer part near a whole number of turns
  have hfloor : ∀ (i : Bool) (y : ℝ) (l : ℤ), |y| < 2 → 0 < sgn i * y →
      ⌊(y + l * (2 * π)) / (2 * π)⌋ = l + if i then 0 else -1 := fun i y l hy hi => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hy
    rw [floor_add_int_mul_div, add_comm, add_right_inj, Int.floor_eq_iff,
      le_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
    cases i <;> simp only [sgn, Bool.false_eq_true, if_true, if_false] at hi ⊢ <;> push_cast <;>
      constructor <;> linarith
  have hk : ∀ p ∈ B, |p.1 - h p.2 - F.s₀| < 2 := fun p hp => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hp.1
    obtain ⟨h3, h4⟩ := abs_lt.1 hp.2.2.1
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hone : ∀ (y : ℝ) (l : ℤ), |y| < 2 → y = l * (2 * π) → y = 0 := fun y l hy he => by
    have hl0 : l = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      rw [he, abs_mul, abs_of_pos Real.two_pi_pos] at hy
      nlinarith
    rw [he, hl0, Int.cast_zero, zero_mul]
  have hxB : (x, t) ∈ B := by
    refine ⟨by simp, ht, by simp, fun hm' => ?_⟩
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 hm'
    exact disjoint_left.1 (F.lower_disjoint hi) hi' ((hlow (x, t) ht).2 ⟨-m, hm⟩)
  refine (pointMeasureAt_of_coordinates (turnDomain_eq_of_mem_component hA hl hh.isShift h0)
    hG.contMDiff.continuous hB (fun O hO ho => hG.isOpen_image ho fun p hp => (hO hp).2.1)
    (hG.injOn (fun p hp => hp.2.1) fun p hp q hq => ?_) hxB (isCrossing_wound hh
      (mem_iUnion.2 ⟨i₀, (hlow (x, t) ht).2 ⟨-m, hm⟩⟩)
      (mem_iUnion.2 ⟨F.μ, Circle.exp t, F.wound_self_exp h ht⟩))
    (g := fun p => p.1 - x) (k := fun p => p.1 - h p.2 - F.s₀) (by fun_prop) (by fun_prop)
    (fun η => by simp) (fun η => by simp only [hx]; ring) (fun p hp => ?_) (fun p hp => ?_)
    (u := fun i => 1 + m - if i then 0 else -1) (v := fun i => if i then 0 else -1)
    fun i j p hp hi hj => ?_).trans ?_
  · obtain ⟨h1, h2⟩ := abs_lt.1 hp.1
    obtain ⟨h3, h4⟩ := abs_lt.1 hq.1
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · constructor
    · intro hm'
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm'
      obtain rfl : i = i₀ := by
        by_contra hne
        exact hp.2.2.2 (mem_iUnion₂.2 ⟨i, hne, hi⟩)
      obtain ⟨l, hl'⟩ := (hlow p hp.2.1).1 hi
      exact hone _ (l + m) (hp.1.trans one_lt_two) (by rw [hl', hm]; push_cast; ring)
    · exact fun h' => mem_iUnion.2 ⟨i₀, (hlow p hp.2.1).2 ⟨-m, (sub_eq_zero.1 h').trans hm⟩⟩
  · refine (F.band_mem_wound_iff hh.isShift hp.2.1).trans ⟨fun ⟨l, hl'⟩ => ?_, fun h' => ⟨0, ?_⟩⟩
    · exact hone _ l (hk p hp) (by rw [hl']; ring)
    · rw [Int.cast_zero]
      linarith
  · have h1 := hfloor j _ 0 (hk p hp) hj
    have h2 := hfloor i _ (-m) (hp.1.trans one_lt_two) hi
    rw [← hm, sub_add_cancel] at h2
    rw [Int.cast_zero, zero_mul, add_zero, zero_add] at h1
    rw [turnDomain_band hA hl h hp.2.1, h1, h2]
    ring
  · simp only [Bool.false_eq_true, if_true, if_false]
    push_cast
    ring

end TurnPoints

open TurnPoints in
/-- **The point measures of the domain of a wound longitude** at the two generators with `m` full
turns over the least one. -/
theorem sum_pointMeasureAt_turnDomain {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {d : ℕ}
    {F : WindingFrame S d} {i₀ : Fin d} {A : C(S, Circle)} (hA : IsFrameAngle F i₀ A)
    (hl : ∀ p, A p = Circle.exp F.s₀ ↔ p ∈ range F.long) (hs₀ : F.s₀ ≤ π) {c : Fin d → Circle}
    (hc : IsLeastTuple F A c) {n m : ℕ} (hm : m < n) {τ : Fin d → Circle}
    (hτ : τ = F.fallTuple n c m ∨ τ = F.returnTuple n c m) :
    ∑ j, pointMeasureAt (range ∘ F.lower) (range ∘ F.wound (bumpShift n))
      (turnDomain F A (bumpShift n)) (F.wound (bumpShift n) j (τ j)) = d + m := by
  have hh := F.isWoundProfile_bumpShift n
  have h0 : ∀ t, 7 / 8 ≤ |t| → bumpShift n t = 0 := fun t ht => by
    have h : bumpTurns n t = 0 := (le_abs'.1 ht).elim
      (fun h => bumpTurns_of_nonpos n (by linarith)) (bumpTurns_of_seven_eighths_le n)
    rw [bumpShift, h, mul_zero, neg_zero]
  have hμ : c F.μ = 1 := hA.apply_eq_one hc.isCrossingTuple hc.im_neg
  obtain ⟨e, he⟩ := hc.isCrossingTuple
  have hv := F.turnsAt_mem_Ioo (he F.μ) hm
  obtain ⟨t, ht, hτt, htv⟩ : ∃ t : ℝ, |t| < 1 ∧ τ = update c F.μ (Circle.exp t) ∧
      bumpTurns n t = F.turnsAt (c F.μ) m := by
    rcases hτ with rfl | rfl
    · obtain ⟨h1, h2⟩ := fallHeight_spec hv
      exact ⟨_, abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩, rfl, h2⟩
    · obtain ⟨h1, h2⟩ := returnHeight_spec hv
      exact ⟨_, abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩, rfl, h2⟩
  have hx : F.s₀ + bumpShift n t = (-(m : ℤ) : ℤ) * (2 * π) := by
    have h1 : coreLevel F.s₀ 1 = 0 := by
      rw [← Circle.exp_zero]
      exact coreLevel_exp ⟨by linarith [hA.s₀_mem.2], hA.s₀_mem.1⟩
    rw [bumpShift, htv, ← sub_eq_add_neg, F.sub_turnsAt, hμ, h1]
    push_cast
    ring
  have hj : ∀ j, pointMeasureAt (range ∘ F.lower) (range ∘ F.wound (bumpShift n))
      (turnDomain F A (bumpShift n)) (F.wound (bumpShift n) j (τ j)) =
        1 + if j = F.μ then (m : ℚ) else 0 := fun j => by
    split_ifs with hj
    · subst hj
      rw [hτt, update_self, F.wound_self_exp _ ht,
        pointMeasureAt_turnDomain_self hA hl hh h0 ht hx, Int.cast_natCast, add_comm]
    · rw [hτt, update_of_ne hj, pointMeasureAt_turnDomain_of_ne hA hl hs₀ hh h0 hj (he j)
        (hc.im_neg j hj), add_zero]
  simp [hj, Finset.sum_add_distrib]

end FurtherNotions.SteinFillable
