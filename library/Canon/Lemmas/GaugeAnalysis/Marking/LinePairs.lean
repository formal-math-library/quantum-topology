/-
Lifts of the trivial bundle off two lines of space.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.CodimTwo
import Canon.Lemmas.GaugeAnalysis.Marking.CrossingLines
import Canon.Lemmas.GaugeAnalysis.Marking.HeightLift

/-!
# Lifts off two lines

Off two lines that cross there is a lift of the trivial bundle with monodromy `-1` around each of
the four rays.  It is no marking by the two lines, which are no submanifold at the crossing.  Off
two parallel lines there is a lift with monodromy `-1` around one of them only, which is no marking
by the two.

## Main definitions

* `GaugeAnalysis.Marking.crossingLift`, `GaugeAnalysis.Marking.parallelLift`: the two lifts.

## Main results

* `GaugeAnalysis.Marking.not_isCompatible_crossingLift`: the first extends across no point.
* `GaugeAnalysis.Marking.not_isMarking_crossing`: no lift is a marking by crossing lines.
* `GaugeAnalysis.Marking.not_isMarking_parallelLift`: the second is no marking.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric Complex InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace GaugeAnalysis.Marking

/-- No lift is a marking by two lines that cross. -/
theorem not_isMarking_crossing {P : BifoldBundle (smoothAtlas 3)} {U R : Set (Coord 3)} (hU : 0 ∈ U)
    (L : SpinLift P R) : ¬ L.IsMarking U crossing := fun h => by
  obtain ⟨-, k, hk, hf⟩ := (h.2 0 ⟨⟨by simp [crossing], hU⟩, id⟩).1
  obtain rfl : k = 1 := by omega
  exact not_hasFlatChartAt_crossing hf

/-- Space less two opposite quarters of the plane of height zero. -/
def quarterSlit (σ : ℝ) : Set (Coord 3) := {x | x 2 ≠ 0 ∨ 0 < σ * (x 0 * x 1)}

theorem isOpen_quarterSlit (σ : ℝ) : IsOpen (quarterSlit σ) :=
  have h : ∀ k, Continuous fun x : Coord 3 => x k := PiLp.continuous_apply 2 _
  (isOpen_ne_fun (h 2) continuous_const).union
    (isOpen_lt continuous_const (continuous_const.mul ((h 0).mul (h 1))))

/-- The lift of the trivial bundle off two crossing lines with monodromy `-1` around each ray. -/
def crossingLift : SpinLift trivialBundle (univ \ (∅ ∪ crossing)) :=
  heightLift (isOpen_quarterSlit 1) (isOpen_quarterSlit (-1))
    (fun x hx h => by
      have h1 := hx.1.resolve_left (not_not.2 h)
      have h2 := hx.2.resolve_left (not_not.2 h)
      linarith)
    (by
      ext x
      simp only [crossing, quarterSlit, mem_union, mem_ofPred_eq, mem_sdiff, mem_univ,
        mem_empty_iff_false, one_mul, neg_one_mul, neg_pos]
      have h := ne_iff_lt_or_gt (a := x 0 * x 1) (b := 0)
      tauto)

theorem continuous_pt {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun x => pt (f x) (g x) (h x) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by fin_cases k <;> assumption)

/-- It extends across no point of the two lines. -/
theorem not_isCompatible_crossingLift {N : Set (Coord 3)} (hN : IsOpen N) {m : Coord 3}
    (hm : m ∈ N ∩ crossing) (L : SpinLift trivialBundle N) :
    ¬ crossingLift.IsCompatible L (N \ crossing) fun _ _ => 1 := by
  have hT : N ∩ (univ \ (∅ ∪ crossing)) ⊆ N \ crossing :=
    fun x hx => ⟨hx.1, fun h => hx.2.2 (.inr h)⟩
  obtain ⟨a, ha, h⟩ : ∃ a ≠ 0, pt a 0 0 ∈ N ∨ pt 0 a 0 ∈ N := by
    rcases eq_or_ne (m 0) 0 with h0 | h0
    · rcases eq_or_ne (m 1) 0 with h1 | h1
      · have hc := continuous_pt continuous_id (continuous_const (y := 0))
          (continuous_const (y := 0))
        have h : pt 0 0 0 ∈ N := by
          convert hm.1 using 1; ext k; fin_cases k <;> simp [h0, h1, hm.2.2]
        obtain ⟨a, ha, ha'⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := {(0 : ℝ)}ᶜ)
          ((hN.preimage hc).eventually_mem h)).and self_mem_nhdsWithin).exists
        exact ⟨a, ha', .inl ha⟩
      · exact ⟨m 1, h1, .inr (by convert hm.1 using 1; ext k; fin_cases k <;> simp [h0, hm.2.2])⟩
    · have h1 : m 1 = 0 := (mul_eq_zero.1 hm.2.1).resolve_left h0
      exact ⟨m 0, h0, .inl (by convert hm.1 using 1; ext k; fin_cases k <;> simp [h1, hm.2.2])⟩
  have hr : ∀ z : ℂ, a * (z.re / a) = z.re := fun z => mul_div_cancel₀ _ ha
  rcases h with h | h
  · refine not_isCompatible_heightLift (κ := fun z => pt a (z.re / a) z.im)
      (continuous_pt (by fun_prop) (by fun_prop) (by fun_prop)) (by simpa using h) hT
      (fun z hz => ?_) (fun z hz => ?_) fun z => rfl
    · simpa [quarterSlit, hr, or_comm, mem_slitPlane_iff] using hz
    · simpa [quarterSlit, hr, or_comm, mem_slitPlane_iff] using hz
  · refine not_isCompatible_heightLift (κ := fun z => pt (z.re / a) a z.im)
      (continuous_pt (by fun_prop) (by fun_prop) (by fun_prop)) (by simpa using h) hT
      (fun z hz => ?_) (fun z hz => ?_) fun z => rfl
    · simpa [quarterSlit, mul_comm _ a, hr, or_comm, mem_slitPlane_iff] using hz
    · simpa [quarterSlit, mul_comm _ a, hr, or_comm, mem_slitPlane_iff] using hz

/-- The line above the axis. -/
def upperLine : Set (Coord 3) := {x | x 1 = 0 ∧ x 2 = 1}

theorem isClosed_upperLine : IsClosed upperLine :=
  (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const).inter
    (isClosed_eq (PiLp.continuous_apply 2 _ 2) continuous_const)

/-- The lift of the trivial bundle off two parallel lines with monodromy `-1` around the axis and
none around the other. -/
def parallelLift : SpinLift trivialBundle (univ \ (∅ ∪ (FlatModel.axis ∪ upperLine))) :=
  heightLift ((isOpen_slit 1).sdiff isClosed_upperLine)
    ((isOpen_slit (-1)).sdiff isClosed_upperLine) (fun x hx => height_ne_zero hx.1.1 hx.2.1)
    (by
      ext x
      simp only [FlatModel.axis, slit, mem_union, mem_ofPred_eq, mem_sdiff, mem_univ,
        mem_empty_iff_false, one_mul, neg_one_mul, neg_pos]
      have h := ne_iff_lt_or_gt (a := x 1) (b := 0)
      tauto)

/-- The two lines are a submanifold of codimension two. -/
theorem isCodimTwoAt_parallel {m : Coord 3} (hm : m ∈ FlatModel.axis ∪ upperLine) :
    IsCodimTwoAt 3 univ (FlatModel.axis ∪ upperLine) m := by
  have h2 : ContinuousAt (fun x : Coord 3 => x 2) m := (PiLp.continuous_apply 2 _ 2).continuousAt
  refine isCodimTwoAt_of_coordinates (.refl _) (mem_univ _) (i := 1) (j := 2) (by decide) ?_
    Filter.univ_mem
  rcases hm with hm | hm
  · filter_upwards [h2.eventually_lt continuousAt_const (show m 2 < 1 by simp [hm.2])] with z hz
    simp [FlatModel.axis, upperLine, hm.1, hm.2, hz.ne]
  · filter_upwards [continuousAt_const.eventually_lt h2 (show 0 < m 2 by simp [hm.2])] with z hz
    simp [FlatModel.axis, upperLine, hm.1, hm.2, hz.ne']

/-- The lift is no marking by the two lines: it extends across the second. -/
theorem not_isMarking_parallelLift :
    ¬ parallelLift.IsMarking univ (FlatModel.axis ∪ upperLine) := by
  intro h
  have hN : IsOpen {x : Coord 3 | 0 < x 2} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2)
  refine (h.2 (pt 0 0 1) ⟨⟨.inr ⟨rfl, rfl⟩, mem_univ _⟩, id⟩).2 {x | 0 < x 2} hN (by simp)
    (fun x _ => ⟨mem_univ _, id⟩) (flatLift hN) ⟨fun _ _ _ _ => 1,
      fun p _ q _ x _ y _ _ _ => ?_, ?_, fun _ _ _ _ _ _ _ => continuousOn_const⟩
  · simpa [trivialBundle] using liftsRotation_one
  · intro p _ p' _ q _ q' _ x _ x' _ y _ y' _ _ _ _ hT
    have hx : 0 < x 2 := hT.1
    show 1 * parallelLift.lift p p' x x' = (flatLift hN).lift q q' y y' * 1
    simp [parallelLift, heightLift, flatLift, heightSign, hx]

end GaugeAnalysis.Marking

end
