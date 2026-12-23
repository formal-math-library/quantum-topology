/-
The top annular degree of a code that runs like a braid around the puncture.
-/
import Canon.Diagram.SeifertCircles
import Canon.Khovanov.AnnularHomology
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.Diagram.SeifertState
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# The top annular degree of a braid-like code

The path `γ` of an annular code has at least as many meetings as a state has essential circles,
so the annular degree is at most the number `n` of meetings.  Suppose that the code runs like a braid:
a height `φ` on the crossings increases along every arc that the path does not meet, the path
meets every component without crossings, and there are `n` Seifert circles.  Then the only
generator of degree `n` is the oriented resolution with all circles labelled `v₊`.

For this, let the weight of an arc be the increase of `φ` along it plus a large multiple `N` of
the number of its meetings; it is positive.  If a state has `n` essential circles, each meets the
path once, so the signed sum of the weights along it is `±N` or `0`, the increases of `φ`
telescoping.  As all weights together sum to `N` times the meetings, no circle has weights of both
signs, which says that the state is the oriented resolution.

## Main results

* `Diagram.AnnularPD.card_isEssential_le`: at most as many essential circles as meetings.
* `KhovanovB.kDegree_le_length_gamma`: the annular degree is at most the number of meetings.
* `Diagram.AnnularPD.RunsLikeBraid.eq_seifertResolution_of_injective`: the only state in which no
  two meetings lie on one circle.
* `KhovanovB.nonempty_skhWeightPiece_linearEquiv`: the homology in degree `n` is free of rank one.
-/

namespace Diagram

namespace AnnularPD

variable (A : AnnularPD)

/-- A state has at most as many essential circles as the path has meetings. -/
theorem card_isEssential_le (s : A.toPD.State) :
    (Finset.univ.filter fun C => A.IsEssential s C).card ≤ A.gamma.length := by
  calc (Finset.univ.filter fun C => A.IsEssential s C).card
      ≤ ((Finset.univ : Finset (Fin A.gamma.length)).image (A.meetingCircle s)).card := by
        refine Finset.card_le_card fun C hC => ?_
        obtain ⟨i, hi⟩ := Finset.card_pos.1 (Finset.mem_filter.1 hC).2.pos
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
    _ ≤ _ := Finset.card_image_le.trans (by simp)

/-- A circle that is met exactly once is essential. -/
theorem isEssential_of_bijective {s : A.toPD.State}
    (h : Function.Bijective (A.meetingCircle s)) (C : A.toPD.Circle s) : A.IsEssential s C := by
  obtain ⟨i, rfl⟩ := h.2 C
  have h1 : (Finset.univ.filter fun j => A.meetingCircle s j = A.meetingCircle s i) = {i} := by
    ext j
    simp [h.1.eq_iff]
  unfold IsEssential
  rw [h1, Finset.card_singleton]
  exact odd_one

/-- The number of meetings of the path with the arc at a dart. -/
def arcMeetings (d : A.toPD.Dart) : ℕ :=
  (Finset.univ.filter fun i => A.toPD.sideEdge (A.gamma.get i) = A.toPD.edgeOf d).card

/-- Both ends of an arc see the same meetings. -/
theorem arcMeetings_edge (d : A.toPD.Dart) : A.arcMeetings (A.toPD.edge d) = A.arcMeetings d := by
  have h : A.toPD.edgeOf (A.toPD.edge d) = A.toPD.edgeOf d :=
    congrArg Sum.inl (Quotient.sound (Or.inr (A.toPD.edge_edge d).symm))
  simp [arcMeetings, h]

/-- The code `(A, o)` runs like a braid with the height `φ`: along every arc without meetings `φ`
increases in the direction of the strand, every component without crossings is met, and there are
as many Seifert circles as meetings. -/
structure RunsLikeBraid (o : A.toPD.Orientation) (φ : A.toPD.Crossing → ℝ) : Prop where
  lt_of_arcMeetings_eq_zero : ∀ d, o.out d = true → A.arcMeetings d = 0 →
    φ d.1 < φ (A.toPD.edge d).1
  exists_loop_meeting : ∀ l : Fin A.toPD.loops, ∃ i,
    A.toPD.sideEdge (A.gamma.get i) = Sum.inr l
  numSeifertCircles_eq : A.toPD.numSeifertCircles o = A.gamma.length

/-- The increase of the height along the arc at a dart, seen from that dart. -/
def rise (φ : A.toPD.Crossing → ℝ) (d : A.toPD.Dart) : ℝ :=
  φ (A.toPD.edge d).1 - φ d.1

/-- The increases of the height along the arcs of a circle of a state telescope. -/
theorem sum_rise_eq_zero {χ : A.toPD.Dart → Bool}
    (h1 : ∀ d, χ (A.toPD.rot (A.toPD.edge d)) = χ d) (h2 : ∀ d, χ (A.toPD.edge d) = !χ d)
    (φ : A.toPD.Crossing → ℝ) (s : A.toPD.State) (C : A.toPD.Circle s) :
    ∑ d, (if A.toPD.dartCircle s d = C ∧ χ d = true then A.rise φ d else 0) = 0 := by
  have he : ∑ d, (if A.toPD.dartCircle s d = C ∧ χ d = true then φ (A.toPD.edge d).1 else 0) =
      ∑ d, (if A.toPD.dartCircle s d = C ∧ χ d = false then φ d.1 else 0) := by
    rw [← Equiv.sum_comp A.toPD.edgePerm
      (fun d => if A.toPD.dartCircle s d = C ∧ χ d = false then φ d.1 else 0)]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [PD.edgePerm_apply, A.toPD.dartCircle_edge, h2]
  have hs : ∑ d, (if A.toPD.dartCircle s d = C ∧ χ d = true then φ d.1 else 0) =
      ∑ d, (if A.toPD.dartCircle s d = C ∧ χ d = false then φ d.1 else 0) := by
    rw [← Equiv.sum_comp (A.toPD.smoothPerm s)
      (fun d => if A.toPD.dartCircle s d = C ∧ χ d = false then φ d.1 else 0)]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [PD.smoothPerm_apply, A.toPD.dartCircle_smooth, A.toPD.checkerboard_smooth h1 h2, A.toPD.smooth_fst]
  have hsplit : ∀ d, (if A.toPD.dartCircle s d = C ∧ χ d = true then A.rise φ d else 0) =
      (if A.toPD.dartCircle s d = C ∧ χ d = true then φ (A.toPD.edge d).1 else 0) -
        if A.toPD.dartCircle s d = C ∧ χ d = true then φ d.1 else 0 := by
    intro d
    split_ifs <;> simp [rise]
  rw [Finset.sum_congr rfl fun d _ => hsplit d, Finset.sum_sub_distrib, he, hs, sub_self]

/-- The increases of the height along all arcs, in the directions of the strands, sum to zero. -/
theorem sum_rise_out_eq_zero (o : A.toPD.Orientation) (φ : A.toPD.Crossing → ℝ) :
    ∑ d, (if o.out d = true then A.rise φ d else 0) = 0 := by
  have he : ∑ d, (if o.out d = true then φ (A.toPD.edge d).1 else 0) =
      ∑ d, (if o.out d = false then φ d.1 else 0) := by
    rw [← Equiv.sum_comp A.toPD.edgePerm (fun d => if o.out d = false then φ d.1 else 0)]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [PD.edgePerm_apply, o.out_edge]
  have hs : ∑ d, (if o.out d = true then φ d.1 else 0) =
      ∑ d, (if o.out d = false then φ d.1 else 0) := by
    rw [← Equiv.sum_comp A.toPD.oppPerm (fun d => if o.out d = false then φ d.1 else 0)]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [PD.oppPerm_apply, o.out_opp, show ∀ d, (A.toPD.opp d).1 = d.1 from fun _ => rfl]
  have hsplit : ∀ d, (if o.out d = true then A.rise φ d else 0) =
      (if o.out d = true then φ (A.toPD.edge d).1 else 0) - if o.out d = true then φ d.1 else 0 := by
    intro d
    split_ifs <;> simp [rise]
  rw [Finset.sum_congr rfl fun d _ => hsplit d, Finset.sum_sub_distrib, he, hs, sub_self]

variable {A} {o : A.toPD.Orientation} {φ : A.toPD.Crossing → ℝ}

/-- On a circle of the oriented resolution the direction of the strands agrees with a
checkerboard colouring everywhere or nowhere. -/
theorem beq_checkerboard_eq_of_dartCircle_eq {χ : A.toPD.Dart → Bool}
    (h2 : ∀ d, χ (A.toPD.edge d) = !χ d) {s : A.toPD.State}
    (hs : ∀ d, o.out (A.toPD.smooth s d) = !o.out d)
    (hsm : ∀ d, χ (A.toPD.smooth s d) = !χ d) {d d' : A.toPD.Dart}
    (h : A.toPD.dartCircle s d = A.toPD.dartCircle s d') :
    (o.out d == χ d) = (o.out d' == χ d') := by
  have h' := (A.toPD.dartCircle_eq_iff_circleSetoid s d d').1 h
  induction h' with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · rw [o.out_edge, h2]; cases o.out x <;> cases χ x <;> rfl
    · rw [hs, hsm]; cases o.out x <;> cases χ x <;> rfl
  | refl x => rfl
  | symm x y hxy ih =>
    exact (ih ((A.toPD.dartCircle_eq_iff_circleSetoid s x y).2 hxy)).symm
  | trans x y z hxy hyz ih ih' =>
    exact (ih ((A.toPD.dartCircle_eq_iff_circleSetoid s x y).2 hxy)).trans
      (ih' ((A.toPD.dartCircle_eq_iff_circleSetoid s y z).2 hyz))

/-- **In the oriented resolution of a code that runs like a braid every circle is met exactly
once.** -/
theorem RunsLikeBraid.bijective_meetingCircle (h : A.RunsLikeBraid o φ) :
    Function.Bijective (A.meetingCircle (A.toPD.seifertResolution o)) := by
  set s := A.toPD.seifertResolution o
  obtain ⟨χ, h1, h2⟩ := A.toPD.isPlanar.exists_checkerboard
  have hsurj : Function.Surjective (A.meetingCircle s) := by
    intro C
    rcases A.toPD.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
    swap
    · obtain ⟨i, hi⟩ := h.exists_loop_meeting l
      exact ⟨i, by rw [meetingCircle, hi]; rfl⟩
    by_contra hno
    push Not at hno
    -- no arc of the circle is met, and the rises do not sum to zero
    have h0 : ∀ x, A.toPD.dartCircle s x = A.toPD.dartCircle s d → A.arcMeetings x = 0 := by
      intro x hx
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi => hno i ?_)
      rw [meetingCircle, hi]
      exact hx
    have hconst : ∀ x, A.toPD.dartCircle s x = A.toPD.dartCircle s d →
        (o.out x == χ x) = (o.out d == χ d) := fun x hx =>
      beq_checkerboard_eq_of_dartCircle_eq h2 (A.toPD.out_smooth_seifert o)
        (A.toPD.checkerboard_smooth h1 h2 _) hx
    have hne : ∃ x, A.toPD.dartCircle s x = A.toPD.dartCircle s d ∧ χ x = true := by
      by_cases hd : χ d = true
      · exact ⟨d, rfl, hd⟩
      · exact ⟨A.toPD.edge d, A.toPD.dartCircle_edge s d, by rw [h2]; simpa using hd⟩
    obtain ⟨x₀, hx₀, hχ₀⟩ := hne
    have hz := A.sum_rise_eq_zero h1 h2 φ s (A.toPD.dartCircle s d)
    have hout : ∀ x, o.out x = true → A.arcMeetings x = 0 → 0 < A.rise φ x := fun x hx hm =>
      sub_pos.2 (h.lt_of_arcMeetings_eq_zero x hx hm)
    have hin : ∀ x, o.out x = false → A.arcMeetings x = 0 → A.rise φ x < 0 := fun x hx hm => by
      have := hout (A.toPD.edge x) (by rw [o.out_edge, hx]; rfl) (by rwa [A.arcMeetings_edge])
      simp only [rise, A.toPD.edge_edge] at this
      simp only [rise]
      linarith
    cases hb : (o.out d == χ d)
    · refine absurd hz (ne_of_lt (Finset.sum_neg' (fun x _ => ?_) ⟨x₀, Finset.mem_univ _, ?_⟩))
      · split_ifs with hx
        · have := hconst x hx.1
          rw [hb, hx.2] at this
          exact (hin x (by simpa using this) (h0 x hx.1)).le
        · exact le_rfl
      · rw [if_pos ⟨hx₀, hχ₀⟩]
        have := hconst x₀ hx₀
        rw [hb, hχ₀] at this
        exact hin x₀ (by simpa using this) (h0 x₀ hx₀)
    · refine absurd hz (ne_of_gt (Finset.sum_pos' (fun x _ => ?_) ⟨x₀, Finset.mem_univ _, ?_⟩))
      · split_ifs with hx
        · have := hconst x hx.1
          rw [hb, hx.2] at this
          exact (hout x (by simpa using this) (h0 x hx.1)).le
        · exact le_rfl
      · rw [if_pos ⟨hx₀, hχ₀⟩]
        have := hconst x₀ hx₀
        rw [hb, hχ₀] at this
        exact hout x₀ (by simpa using this) (h0 x₀ hx₀)
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, ?_⟩
  rw [Fintype.card_fin, PD.card_circle]
  exact h.numSeifertCircles_eq.symm

/-- A positive constant that dominates all rises of the height. -/
theorem exists_bound_rise (φ : A.toPD.Crossing → ℝ) :
    ∃ N : ℝ, 0 < N ∧ ∀ d : A.toPD.Dart, |A.rise φ d| < N := by
  refine ⟨1 + ∑ d, |A.rise φ d|, ?_, fun d => ?_⟩
  · have := Finset.sum_nonneg fun d (_ : d ∈ Finset.univ) => abs_nonneg (A.rise φ d)
    linarith
  · have := Finset.single_le_sum (fun d _ => abs_nonneg (A.rise φ d)) (Finset.mem_univ d)
    linarith

/-- **A state whose circles are each met exactly once is the oriented resolution.** -/
theorem RunsLikeBraid.eq_seifertResolution_of_injective (h : A.RunsLikeBraid o φ)
    {s : A.toPD.State} (hinj : Function.Injective (A.meetingCircle s)) :
    s = A.toPD.seifertResolution o := by
  obtain ⟨χ, h1, h2⟩ := A.toPD.isPlanar.exists_checkerboard
  obtain ⟨N, hN, hbound⟩ := exists_bound_rise φ
  -- the weight of an arc, seen from a dart
  set w : A.toPD.Dart → ℝ := fun d =>
    A.rise φ d + N * (if o.out d = true then (A.arcMeetings d : ℝ) else -(A.arcMeetings d : ℝ))
    with hw
  have hwedge : ∀ d, w (A.toPD.edge d) = -w d := fun d => by
    simp only [hw, rise, A.toPD.edge_edge, o.out_edge, A.arcMeetings_edge]
    cases o.out d <;> simp <;> ring
  have hwpos : ∀ d, o.out d = true → 0 < w d := fun d hd => by
    simp only [hw, if_pos hd]
    rcases Nat.eq_zero_or_pos (A.arcMeetings d) with h0 | h0
    · have := h.lt_of_arcMeetings_eq_zero d hd h0
      simp only [h0, rise, Nat.cast_zero, mul_zero, add_zero]
      linarith
    · have h1 : (1 : ℝ) ≤ A.arcMeetings d := by exact_mod_cast h0
      have := mul_le_mul_of_nonneg_left h1 hN.le
      linarith [(abs_lt.1 (hbound d)).1]
  have hwneg : ∀ d, o.out d = false → w d < 0 := fun d hd => by
    have := hwpos (A.toPD.edge d) (by rw [o.out_edge, hd]; rfl)
    rw [hwedge] at this
    linarith
  have habs : ∀ d, |w d| = if o.out d = true then w d else w (A.toPD.edge d) := fun d => by
    cases hd : o.out d
    · simp [abs_of_neg (hwneg d hd), hwedge]
    · simp [abs_of_pos (hwpos d hd)]
  -- the meetings of a circle
  set H : A.toPD.Circle s → ℝ := fun C =>
    ∑ d, if A.toPD.dartCircle s d = C ∧ χ d = true then (A.arcMeetings d : ℝ) else 0 with hH
  have hone : ∀ d₁ d₂, A.toPD.dartCircle s d₁ = A.toPD.dartCircle s d₂ → χ d₁ = true →
      χ d₂ = true → 0 < A.arcMeetings d₁ → 0 < A.arcMeetings d₂ →
        d₁ = d₂ ∧ A.arcMeetings d₁ = 1 := by
    intro d₁ d₂ hc hχ₁ hχ₂ hm₁ hm₂
    obtain ⟨i₁, hi₁⟩ := Finset.card_pos.1 hm₁
    obtain ⟨i₂, hi₂⟩ := Finset.card_pos.1 hm₂
    have e₁ := (Finset.mem_filter.1 hi₁).2
    have e₂ := (Finset.mem_filter.1 hi₂).2
    obtain rfl : i₁ = i₂ := hinj (by
      simp only [meetingCircle, e₁, e₂]
      exact hc)
    refine ⟨?_, le_antisymm (Finset.card_le_one.2 fun a ha b hb => hinj ?_) hm₁⟩
    · rcases Quotient.exact (Sum.inl.inj (e₁.symm.trans e₂) :
        Quotient.mk A.toPD.edgeSetoid d₁ = Quotient.mk A.toPD.edgeSetoid d₂) with he | he
      · exact he.symm
      · rw [he, h2, hχ₁] at hχ₂
        simp at hχ₂
    · simp only [meetingCircle, (Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]
  have hsum : ∀ C, |∑ d, if A.toPD.dartCircle s d = C ∧ χ d = true then w d else 0| = N * H C := by
    intro C
    have hsplit : ∀ d, (if A.toPD.dartCircle s d = C ∧ χ d = true then w d else 0) =
        (if A.toPD.dartCircle s d = C ∧ χ d = true then A.rise φ d else 0) + N *
          (if A.toPD.dartCircle s d = C ∧ χ d = true then
            (if o.out d = true then (A.arcMeetings d : ℝ) else -(A.arcMeetings d : ℝ)) else 0) := by
      intro d
      split_ifs <;> simp [*]
    rw [Finset.sum_congr rfl fun d _ => hsplit d, Finset.sum_add_distrib,
      A.sum_rise_eq_zero h1 h2, zero_add, ← Finset.mul_sum, abs_mul, abs_of_pos hN]
    congr 1
    by_cases hm : ∃ d, (A.toPD.dartCircle s d = C ∧ χ d = true) ∧ 0 < A.arcMeetings d
    · obtain ⟨d, ⟨hdC, hdχ⟩, hdm⟩ := hm
      have hz : ∀ x, x ≠ d → A.toPD.dartCircle s x = C ∧ χ x = true → A.arcMeetings x = 0 := by
        intro x hx hxC
        by_contra hxm
        exact hx (hone x d (hxC.1.trans hdC.symm) hxC.2 hdχ (Nat.pos_of_ne_zero hxm) hdm).1
      simp only [hH]
      rw [Finset.sum_eq_single d, Finset.sum_eq_single d]
      · simp only [hdC, hdχ, and_self, if_true]
        split_ifs <;> simp
      · intro x _ hx
        split_ifs with hxC
        · simp [hz x hx hxC]
        · rfl
      · simp
      · intro x _ hx
        split_ifs with hxC <;> simp [hz x hx, *]
      · simp
    · push Not at hm
      simp only [hH]
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero, abs_zero]
      · intro x _
        split_ifs with hxC
        · simpa using hm x hxC
        · rfl
      · intro x _
        split_ifs with hxC <;> simp_all
  -- the totals
  set T : A.toPD.Circle s → ℝ := fun C =>
    ∑ d, if A.toPD.dartCircle s d = C ∧ χ d = true then |w d| else 0 with hT
  have hle : ∀ C, N * H C ≤ T C := fun C => by
    rw [← hsum C]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun d _ => ?_))
    split_ifs <;> simp
  have hcollect : ∀ f : A.toPD.Dart → ℝ,
      ∑ C, ∑ d, (if A.toPD.dartCircle s d = C ∧ χ d = true then f d else 0) =
        ∑ d, if χ d = true then f d else 0 := fun f => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single (A.toPD.dartCircle s d)]
    · simp
    · exact fun C _ hC => if_neg fun h => hC h.1.symm
    · simp
  -- a symmetric function has the same sum over the ends chosen by `χ` and over the leaving ends
  have hends : ∀ f : A.toPD.Dart → ℝ, (∀ d, f (A.toPD.edge d) = f d) →
      ∑ d, (if χ d = true then f d else 0) = ∑ d, if o.out d = true then f d else 0 := by
    intro f hf
    have key : ∀ (g : A.toPD.Dart → Bool), (∀ d, g (A.toPD.edge d) = !g d) →
        2 * ∑ d, (if g d = true then f d else 0) = ∑ d, f d := by
      intro g hg
      have he := Equiv.sum_comp A.toPD.edgePerm (fun d => if g d = true then f d else 0)
      simp only [PD.edgePerm_apply, hg, hf] at he
      rw [two_mul]
      nth_rewrite 2 [← he]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by cases g d <;> simp
    linarith [key χ h2, key o.out o.out_edge]
  have htotal : ∑ C, T C = ∑ C, N * H C := by
    simp only [hT, hH]
    rw [← Finset.mul_sum, hcollect, hcollect, hends (fun d => |w d|) fun d => by
      simp only [hwedge, abs_neg], hends (fun d => (A.arcMeetings d : ℝ)) fun d => by
      simp only [A.arcMeetings_edge], Finset.mul_sum]
    have hsplit : ∀ d, (if o.out d = true then |w d| else 0) =
        (if o.out d = true then A.rise φ d else 0) +
          N * if o.out d = true then (A.arcMeetings d : ℝ) else 0 := by
      intro d
      split_ifs with hd
      · rw [habs, if_pos hd]
        simp [hw, hd]
      · simp
    rw [Finset.sum_congr rfl fun d _ => hsplit d, Finset.sum_add_distrib, A.sum_rise_out_eq_zero,
      zero_add]
  have heq : ∀ C, T C = N * H C := fun C =>
    ((Finset.sum_eq_sum_iff_of_le fun C _ => hle C).1 htotal.symm C (Finset.mem_univ _)).symm
  -- no circle has weights of both signs
  have hsign : ∀ d d', A.toPD.dartCircle s d = A.toPD.dartCircle s d' → χ d = true → χ d' = true →
      o.out d = o.out d' := by
    intro d d' hc hd hd'
    set C := A.toPD.dartCircle s d'
    have key : ∀ (sg : ℝ), sg = 1 ∨ sg = -1 →
        sg * (∑ x, if A.toPD.dartCircle s x = C ∧ χ x = true then w x else 0) = T C →
        ∀ x, A.toPD.dartCircle s x = C → χ x = true → 0 ≤ sg * w x := by
      intro sg hsg hS x hx hxχ
      rw [Finset.mul_sum, hT] at hS
      have hall := (Finset.sum_eq_sum_iff_of_le fun y _ => ?_).1 hS x (Finset.mem_univ _)
      · rw [if_pos ⟨hx, hxχ⟩, if_pos ⟨hx, hxχ⟩] at hall
        rw [hall]
        exact abs_nonneg _
      · split_ifs
        · rcases hsg with rfl | rfl
          · simpa using le_abs_self (w y)
          · simpa using neg_le_abs (w y)
        · simp
    have hS := (hsum C).trans (heq C).symm
    have hboth : ∀ sg : ℝ, (∀ x, A.toPD.dartCircle s x = C → χ x = true → 0 ≤ sg * w x) →
        sg = 1 ∨ sg = -1 → o.out d = o.out d' := by
      intro sg hx hsg
      have a := hx d hc hd
      have b := hx d' rfl hd'
      cases ha : o.out d <;> cases hb : o.out d' <;> first | rfl | skip
      · rcases hsg with rfl | rfl <;> linarith [hwneg d ha, hwpos d' hb]
      · rcases hsg with rfl | rfl <;> linarith [hwpos d ha, hwneg d' hb]
    rcases abs_choice (∑ x, if A.toPD.dartCircle s x = C ∧ χ x = true then w x else 0) with e | e
    · exact hboth 1 (key 1 (Or.inl rfl) (by rw [one_mul, ← e, hS])) (Or.inl rfl)
    · exact hboth (-1) (key (-1) (Or.inr rfl) (by rw [neg_one_mul, ← e, hS])) (Or.inr rfl)
  -- so every smoothing joins an arriving end to a leaving end
  refine PD.eq_seifertResolution_iff.2 fun d => ?_
  have hsm := A.toPD.checkerboard_smooth h1 h2 s d
  cases hd : χ d
  · have := hsign (A.toPD.smooth s d) (A.toPD.edge d)
      (by rw [A.toPD.dartCircle_smooth, A.toPD.dartCircle_edge]) (by rw [hsm, hd]; rfl)
      (by rw [h2, hd]; rfl)
    rw [this, o.out_edge]
  · have := hsign d (A.toPD.edge (A.toPD.smooth s d))
      (by rw [A.toPD.dartCircle_edge, A.toPD.dartCircle_smooth]) hd
      (by rw [h2, hsm, hd]; rfl)
    rw [this, o.out_edge, Bool.not_not]

end AnnularPD

end Diagram

namespace KhovanovB

open Diagram

variable (A : AnnularPD)

/-- The annular degree of a generator is at most the number of meetings of the path. -/
theorem kDegree_le_length_gamma (x : EnhancedState A.toPD) :
    kDegree A x ≤ A.gamma.length := by
  have h1 := A.card_isEssential_le x.state
  have h2 : (Finset.univ.filter fun C => A.IsEssential x.state C ∧ x.label C = false).card ≤
      (Finset.univ.filter fun C => A.IsEssential x.state C).card :=
    Finset.card_le_card fun C hC => by
      rw [Finset.mem_filter] at hC ⊢
      exact ⟨hC.1, hC.2.1⟩
  unfold kDegree
  omega

variable {A}

/-- A generator whose annular degree is the number of meetings labels all essential circles
`v₊`, and no two meetings lie on one circle. -/
theorem injective_meetingCircle_of_kDegree_eq {x : EnhancedState A.toPD}
    (hx : kDegree A x = A.gamma.length) :
    Function.Injective (A.meetingCircle x.state) ∧
      ∀ C, A.IsEssential x.state C → x.label C = false := by
  classical
  have h1 := A.card_isEssential_le x.state
  have hsub : (Finset.univ.filter fun C => A.IsEssential x.state C ∧ x.label C = false) ⊆
      Finset.univ.filter fun C => A.IsEssential x.state C := fun C hC => by
    rw [Finset.mem_filter] at hC ⊢
    exact ⟨hC.1, hC.2.1⟩
  have h2 := Finset.card_le_card hsub
  unfold kDegree at hx
  have hpos : (Finset.univ.filter fun C => A.IsEssential x.state C ∧ x.label C = false).card =
      A.gamma.length := by omega
  have hcard : (Finset.univ.filter fun C => A.IsEssential x.state C).card = A.gamma.length := by
    omega
  refine ⟨?_, fun C hC => ?_⟩
  · have hle : (Finset.univ.filter fun C => A.IsEssential x.state C).card ≤
        ((Finset.univ : Finset (Fin A.gamma.length)).image (A.meetingCircle x.state)).card := by
      refine Finset.card_le_card fun C hC => ?_
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (Finset.mem_filter.1 hC).2.pos
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
    have hcard' : ((Finset.univ : Finset (Fin A.gamma.length)).image
        (A.meetingCircle x.state)).card = (Finset.univ : Finset (Fin A.gamma.length)).card :=
      le_antisymm Finset.card_image_le (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    have := Finset.card_image_iff.1 hcard'
    exact fun i j hij => this (Finset.mem_univ i) (Finset.mem_univ j) hij
  · have := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hC' : C ∈ Finset.univ.filter fun C => A.IsEssential x.state C ∧ x.label C = false := by
      rw [this]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hC⟩
    exact (Finset.mem_filter.1 hC').2.2

/-- **The top annular degree of a code that runs like a braid has exactly one generator**: the
oriented resolution with all circles labelled `v₊`. -/
theorem kDegree_eq_length_gamma_iff {o : A.toPD.Orientation} {φ : A.toPD.Crossing → ℝ}
    (h : A.RunsLikeBraid o φ) (x : EnhancedState A.toPD) :
    kDegree A x = A.gamma.length ↔ x = ⟨A.toPD.seifertResolution o, fun _ => false⟩ := by
  classical
  constructor
  · intro hx
    obtain ⟨hinj, hlab⟩ := injective_meetingCircle_of_kDegree_eq hx
    obtain ⟨s, lab⟩ := x
    obtain rfl := h.eq_seifertResolution_of_injective hinj
    simp only [EnhancedState.mk.injEq, heq_eq_eq, true_and]
    funext C
    exact hlab C (A.isEssential_of_bijective h.bijective_meetingCircle C)
  · rintro rfl
    have he : ∀ C, A.IsEssential (A.toPD.seifertResolution o) C :=
      A.isEssential_of_bijective h.bijective_meetingCircle
    unfold kDegree
    simp only [he, true_and, Bool.false_eq_true, Finset.filter_false, Finset.filter_true,
      Finset.card_empty, Nat.cast_zero, sub_zero, Finset.card_univ]
    rw [← Fintype.card_of_bijective h.bijective_meetingCircle, Fintype.card_fin]

/-- **The sutured annular homology of a code that runs like a braid is free of rank one in the
top annular degree.** -/
theorem nonempty_skhWeightPiece_linearEquiv {o : A.toPD.Orientation} {φ : A.toPD.Crossing → ℝ}
    (h : A.RunsLikeBraid o φ) (R : Type*) [CommRing R] :
    Nonempty (R ≃ₗ[R] skhWeightPiece R A A.gamma.length) := by
  classical
  set x₀ : EnhancedState A.toPD := ⟨A.toPD.seifertResolution o, fun _ => false⟩ with hx₀
  have hiff := kDegree_eq_length_gamma_iff h
  have hself : ∀ y, kDegree A y = kDegree A x₀ → cubeIncidence mulCoeff comulCoeff A.toPD x₀ y = 0 ∧
      cubeIncidence mulCoeff comulCoeff A.toPD y x₀ = 0 := by
    intro y hy
    obtain rfl : y = x₀ := (hiff y).1 (hy.trans ((hiff x₀).2 rfl))
    refine ⟨?_, ?_⟩ <;>
    · refine Finset.sum_eq_zero fun c _ => ?_
      rw [edgeIncidence, if_neg, mul_zero]
      rintro ⟨hc, hupd, -, -⟩
      have := congrFun hupd c
      rw [Function.update_self, hc] at this
      exact Bool.false_ne_true this
  set e : EnhancedState A.toPD → R := Pi.single x₀ 1 with he
  have hcycle : annularDifferential R A e = 0 := by
    funext y
    simp only [annularDifferential, kComponent, Matrix.vecMulLinear_apply, he,
      Matrix.single_vecMul, one_smul, Matrix.row_apply, Matrix.of_apply, Pi.zero_apply, add_zero]
    split_ifs with hk
    · rw [(hself y hk).1, Int.cast_zero]
    · rfl
  have hbound : ∀ f, annularDifferential R A f x₀ = 0 := by
    intro f
    simp only [annularDifferential, kComponent, Matrix.vecMulLinear_apply, Matrix.vecMul,
      dotProduct, Matrix.of_apply, add_zero]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with hk
    · rw [(hself x hk.symm).2, Int.cast_zero, mul_zero]
    · rw [mul_zero]
  let z : LinearMap.ker (annularDifferential R A) := ⟨e, hcycle⟩
  have hmem : ∀ r : R, SKh.class R A (r • z) ∈ skhWeightPiece R A A.gamma.length := fun r => by
    refine ⟨r • z, ?_, rfl⟩
    refine Submodule.smul_mem _ r (Submodule.subset_span ?_)
    exact ⟨x₀, (hiff x₀).2 rfl, by simp [z, he, Pi.basisFun_apply]⟩
  let g : R →ₗ[R] skhWeightPiece R A A.gamma.length :=
    LinearMap.codRestrict _ ((SKh.class R A).comp (LinearMap.toSpanSingleton R _ z)) fun r => by
      simpa using hmem r
  refine ⟨LinearEquiv.ofBijective g ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro r hr
    have h0 : SKh.class R A (r • z) = 0 := by
      simpa [g] using congrArg Subtype.val (LinearMap.mem_ker.1 hr)
    obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
    have := congrFun hu x₀
    rw [hbound] at this
    simpa [z, he] using this.symm
  · rintro ⟨c, w, hw, rfl⟩
    refine ⟨(w : EnhancedState A.toPD → R) x₀, Subtype.ext ?_⟩
    have hwe : ((w : EnhancedState A.toPD → R) x₀) • z = w := by
      have hw' : (w : EnhancedState A.toPD → R) ∈ Submodule.span R
          (Pi.basisFun R (EnhancedState A.toPD) '' {x | kDegree A x = A.gamma.length}) := hw
      rw [(Pi.basisFun R (EnhancedState A.toPD)).mem_span_image] at hw'
      refine Subtype.ext (funext fun x => ?_)
      by_cases hx : x = x₀
      · subst hx
        simp [z, he]
      · have : (w : EnhancedState A.toPD → R) x = 0 := by
          by_contra hne
          exact hx ((hiff x).1 (hw' (by simpa using hne)))
        simp [z, he, this, hx]
    simp only [g, LinearMap.codRestrict_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, hwe]

end KhovanovB
