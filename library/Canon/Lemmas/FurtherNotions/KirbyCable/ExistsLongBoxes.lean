/-
Boxes along a component over which another one slides.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.ExistsArcs
import Canon.Lemmas.FurtherNotions.KirbyCable.FiniteCrossings
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideBeside
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideBox
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideCover
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideFeet
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideFrames
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideLegs

/-!
# Existence of long boxes

Between the coupons of a picture there are long boxes along the component over which another one
slides.

## Main result

* `FurtherNotions.KirbyCable.exists_isLongBoxes`
-/

open Set Filter Topology RibbonGraphB
open FurtherNotions.RelativeHandlebody FurtherNotions.KirbySlide

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings

open FurtherNotions.KirbyCable

variable {s t : ℕ} {V : OneHandlebody s t} {S : V.StraightSlide} (C : S.Crossings)

/-- The end of an arc lies in the box of the slide or at a crossing. -/
theorem side_eq_or (x : Fin (C.count + 1) × Bool) :
    (C.side x = .inr (!x.2) ∧ C.endPlace x = 3 / 4 ∧ C.endWidth x = 1 / 2) ∨
      ∃ i, C.side x = .inl (C.handle i, xor x.2 (C.foot i)) ∧
        C.endPlace x = level x.2 + outward (!x.2) * C.place i ∧ C.endWidth x = |C.width i| := by
  obtain ⟨k, _ | _⟩ := x
  · refine Fin.cases (.inl ⟨rfl, rfl, rfl⟩) (fun i => .inr ⟨i, ?_, ?_, rfl⟩) k <;>
      simp [side, endPlace, level, outward]
  · refine Fin.lastCases (.inl ?_) (fun i => .inr ⟨i, ?_⟩) k <;>
      simp [side, endPlace, endWidth, level, outward, sub_eq_add_neg]

/-- The places of the tube at a crossing. -/
theorem endRange_subset (hup : ∀ φ ∈ V.region.feet, IsUpright φ) {x : Fin (C.count + 1) × Bool}
    {φ : AttachingMap} {e : Bool} (hx : C.side x = .inl (φ, e)) :
    endRange (xor x.2 (V.legSide φ)) (C.endPlace x) (C.endWidth x) ⊆ Ioo (1 / 4) (3 / 4) := by
  obtain ⟨h, -⟩ | ⟨i, h, hy, hη⟩ := C.side_eq_or x
  · simp [h] at hx
  obtain ⟨rfl, -⟩ : C.handle i = φ ∧ _ := by simpa [h] using hx
  have h0 := (C.isCrossing i).place_mem 0 (by simp)
  have h1 := (C.isCrossing i).place_mem 1 (by simp)
  have hw := (C.isCrossing i).width_pos hup
  rw [hy, hη]
  obtain ⟨k, _ | _⟩ := x <;> cases hl : V.legSide (C.handle i) <;>
    simp only [hl, outward, level, endRange, Bool.not_true, Bool.not_false, Bool.xor_true,
      Bool.xor_false, if_true, if_false, Bool.false_eq_true, one_mul, neg_one_mul, neg_pos,
      zero_add] at hw ⊢ <;>
    intro z hz
  all_goals
    first | rw [abs_of_pos hw] at hz | rw [abs_of_neg hw] at hz
    constructor <;> linarith [hz.1, hz.2, h0.1, h0.2, h1.1, h1.2]

end FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings

namespace FurtherNotions.KirbyCable

variable {s t : ℕ} {V : OneHandlebody s t} (S : V.StraightSlide)

/-- **There are boxes along the component over which another one slides**, with ends in arbitrarily
small shells round the feet. -/
theorem exists_isLongBoxes (hup : ∀ φ ∈ V.region.feet, IsUpright φ)
    {r : AttachingMap → Bool → ℝ} (hr : ∀ φ ∈ V.region.feet, ∀ e, IsUprightFoot φ e (r φ e))
    {δ : ℝ} (hδ : 0 < δ) : ∃ (a b : AttachingMap → Bool → ℝ) (κ : Type) (_ : Finite κ)
      (side : κ × Bool → CouponSide) (y η : κ × Bool → ℝ) (ε : CouponSide → ℝ)
      (Ψ : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), IsLongBoxes S r a b side y η ε Ψ ∧
        ∀ φ ∈ V.region.feet, ∀ e, S.radii φ e < a φ e ∧ a φ e < b φ e ∧
          b φ e < S.radii φ e + δ := by
  obtain ⟨C⟩ := S.nonempty_crossings
  obtain ⟨δ₁, hδ₁, h₁⟩ := C.exists_isArcs hup hr
  obtain ⟨δ₂, hδ₂, h₂⟩ := C.exists_foot hr
  obtain ⟨δ₃, hδ₃, h₃⟩ := C.exists_mem_box hr
  obtain ⟨δ₄, hδ₄, h₄⟩ := C.legPlaces_eq hup
  obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ > 0, ∀ δ' ∈ ({δ, δ₁, δ₂, δ₃, δ₄} : Finset ℝ), δ₀ ≤ δ' := by
    refine ⟨Finset.min' _ ⟨δ, Finset.mem_insert_self _ _⟩, ?_, fun δ' h => Finset.min'_le _ _ h⟩
    simp [*]
  let a : AttachingMap → Bool → ℝ := fun φ e => S.radii φ e + δ₀ / 3
  let b : AttachingMap → Bool → ℝ := fun φ e => S.radii φ e + 2 * δ₀ / 3
  have hab : ∀ δ' ∈ ({δ, δ₁, δ₂, δ₃, δ₄} : Finset ℝ), S.IsNear δ' a b := fun δ' h φ _ e => by
    have := hle δ' h
    refine ⟨?_, ?_, ?_⟩ <;> simp only [a, b] <;> linarith
  obtain ⟨L, hL⟩ := h₁ a b (hab δ₁ (by simp))
  have hK : ∀ e, IsCompact (Icc (0 : ℝ) 1 ×ˢ endHeights e) := fun e =>
    isCompact_Icc.prod (by cases e <;> exact isCompact_Icc)
  obtain ⟨ε, ⟨Ψ, hΨ⟩, hend, hfoot, hbox⟩ := (hL.exists_isThin.and ((eventually_all.2
    fun x : Fin (C.count + 1) × Bool => OneHandlebody.StraightSlide.Crossings.eventually_thin
      (hK x.2) (hL.eq_end x).eventually_nhdsSet).and ((h₂ a b (hab δ₂ (by simp)) L hL).and
        hL.exists_box))).exists
  refine ⟨a, b, Fin (C.count + 1), inferInstance, C.side, C.endPlace, C.endWidth,
    fun x => depthScale x * ε, Ψ, ?_, hab δ (by simp)⟩
  have h34 : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h14 : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have e34 : (3 / 4 : ℝ) - 3 / 4 = 0 := sub_self _
  have e14 : (3 / 4 : ℝ) - 1 / 4 = 1 / 2 := by norm_num
  have hb4 : ∀ φ ∈ V.region.feet, ∀ e, ∀ R ∈ Icc (S.radii φ e) (b φ e),
      R ∈ Ico (S.radii φ e) (S.radii φ e + δ₄) := fun φ hφ e R hR =>
    ⟨hR.1, hR.2.trans_lt (hab δ₄ (by simp) φ hφ e).2.2⟩
  exact {
    isCubes := hΨ.isCubes
    mem_cut := fun k q hq => ⟨_, OneHandlebody.StraightSlide.drawn_mem (hΨ.mem_free k q hq),
      (hΨ.eq k q hq).self_of_nhds.symm⟩
    mem_feet := fun _ _ _ => C.mem_feet_of_side_eq
    eq_not := fun x top hx => by
      obtain ⟨h, hy⟩ | ⟨i, h, -⟩ := C.side_eq_or x
      · exact ⟨by simpa [h, eq_comm] using hx, hy⟩
      · simp [h] at hx
    width_pos := C.endWidth_pos hup
    range_subset := fun _ _ _ => C.endRange_subset hup
    thickness_mem := fun x => by
      have h1 := hΨ.pos
      have h2 := hΨ.le
      obtain x | x := x <;> constructor <;> simp only [depthScale] <;> linarith
    eq_end := fun x q hq => by
      have hz : q.2.2 ∈ endHeights x.2 := by
        obtain ⟨⟨⟨-, -, h0⟩, -, -, h1⟩, h2⟩ := hq
        change 0 ≤ q.2.2 at h0
        change q.2.2 ≤ 1 at h1
        cases hx : x.2 <;> simp only [hx, endHeights, outward, level, Bool.not_true, Bool.not_false,
          if_true, if_false, Bool.false_eq_true] at h2 ⊢ <;> constructor <;> linarith
      have h := hend x q.1 ⟨hq.1.1.1, hq.1.2.1⟩ q.2 ⟨⟨hq.1.1.2.1, hq.1.2.2.1⟩, hz⟩
      have hc : Continuous fun q : ℝ × ℝ × ℝ => (ε * (q.1 - 1 / 2), q.2) := by fun_prop
      filter_upwards [hΨ.eq x.1 q hq.1, hc.continuousAt.eventually h] with q' h1 h2
      refine h1.trans (h2.trans ?_)
      simp only [OneHandlebody.StraightSlide.Crossings.endChart, Function.comp_apply, endMap,
        add_sub_cancel_right, mul_assoc]
    exists_foot := hfoot Ψ hΨ
    exists_box := hbox Ψ hΨ
    core_eq := fun k => by
      simpa [outward, e34] using hΨ.frameFigure_eq k h34 true
    parallel_eq := fun k => by
      have h := hΨ.frameFigure_eq k h14 false
      rw [e14] at h
      simpa only [outward, Bool.false_eq_true, if_false, neg_one_mul] using h
    beside_notMem := fun k p τ ν => hΨ.beside_notMem k
    exists_mem := fun p τ ν hp => by
      obtain hp | hp := hp
      · exact h₃ a b (hab δ₃ (by simp)) L hL ε Ψ hΨ _ h34 true p τ ν (by rwa [e34])
      · exact h₃ a b (hab δ₃ (by simp)) L hL ε Ψ hΨ _ h14 false p τ ν (by rwa [e14])
    legPlaces_core := fun φ hφ e R hR => by
      simpa [outward, e34] using h₄ φ hφ e R (hb4 φ hφ e R hR) _ h34 true
    legPlaces_parallel := fun φ hφ e R hR => by
      have h := h₄ φ hφ e R (hb4 φ hφ e R hR) _ h14 false
      have e0 : ∀ u v : ℝ, u * (v * (1 / 4 - 3 / 4)) = -(u * (v / 2)) := fun u v => by ring
      rw [e14] at h
      simpa only [outward, Bool.false_eq_true, if_false, e0, ← sub_eq_add_neg, Bool.not_false,
        Bool.true_xor] using h
    exists_box_side := fun d => by
      cases d
      · exact ⟨0, rfl⟩
      · exact ⟨Fin.last _, by simp [OneHandlebody.StraightSlide.Crossings.side]⟩ }

end FurtherNotions.KirbyCable

end
