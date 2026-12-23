/-
Maps of the disc with a clock.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.BrokenNhds
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Maps of the disc with a clock

The solutions of an equation that depends on the time of the strip are not preserved by its
translations.  Paired with the clock of the disc, a function that grows from `0` at `-i` to `1` at
`i` along the strip, and moved to all places, they make an invariant set of maps without constant
members, whose orbits are the solutions.  So what is known on orbit spaces applies to them.

## Main definitions

* `FloerAnalysis.Orbits.clock`: the clock.
* `FloerAnalysis.Orbits.timed`: the maps with the clock, moved to all places.
* `FloerAnalysis.Orbits.heights`: the clocks of a pair of which one member stands still.

## Main results

* `FloerAnalysis.Orbits.translate_mem_timed`, `FloerAnalysis.Orbits.exists_ne_of_mem_timed`.
* `FloerAnalysis.Orbits.timedHomeomorph`: the orbits are the maps.
-/

open Metric Set Filter
open scoped Topology unitInterval

noncomputable section

namespace FloerAnalysis.Orbits

open StripPath (stripPoint topPoint bottomPoint)

/-- There is a function of the disc that depends on the time of the strip alone and grows. -/
theorem exists_clock : ∃ h : C(closedBall (0 : ℂ) 1, I),
    (∀ p, h (stripPoint p) = unitInterval.sigmoid p.1) ∧ h bottomPoint = 0 ∧ h topPoint = 1 := by
  have hc : Continuous fun x : I => ContinuousMap.const I x := ContinuousMap.continuous_const'
  obtain ⟨h, h₁, h₂, h₃⟩ := StripPath.exists_stripArc_eq
    (⟨fun t => ContinuousMap.const I (unitInterval.sigmoid t),
      hc.comp unitInterval.continuous_sigmoid⟩ : C(ℝ, C(I, I)))
    ((hc.tendsto 0).comp unitInterval.tendsto_sigmoid_atBot)
    ((hc.tendsto 1).comp unitInterval.tendsto_sigmoid_atTop)
  exact ⟨h, fun p => DFunLike.congr_fun (DFunLike.congr_fun h₁ p.1) p.2, h₂, h₃⟩

/-- The clock of the disc: it grows along the strip from `0` at `-i` to `1` at `i`. -/
def clock : C(closedBall (0 : ℂ) 1, I) := exists_clock.choose

/-- The clock along the strip. -/
theorem clock_stripPoint (p : ℝ × I) : clock (stripPoint p) = unitInterval.sigmoid p.1 :=
  exists_clock.choose_spec.1 p

/-- The clock starts at `0`. -/
theorem clock_bottomPoint : clock bottomPoint = 0 := exists_clock.choose_spec.2.1

/-- The clock ends at `1`. -/
theorem clock_topPoint : clock topPoint = 1 := exists_clock.choose_spec.2.2

/-- The heights of two members of which the member `k` stands still, at `0` below the other or at
`1` above it. -/
def heights (k : Fin 2) : Fin 2 → C(closedBall (0 : ℂ) 1, I) :=
  ![![ContinuousMap.const _ 0, clock], ![clock, ContinuousMap.const _ 1]] k

variable {X : Type*} [TopologicalSpace X]

/-- The maps of a set together with the clock, moved to all places. -/
def timed (M : Set C(closedBall (0 : ℂ) 1, X)) : Set C(closedBall (0 : ℂ) 1, X × I) :=
  {f | ∃ τ, ∃ w ∈ M, translate τ (w.prodMk clock) = f}

variable {M : Set C(closedBall (0 : ℂ) 1, X)}

/-- Pairing with the clock is continuous. -/
theorem continuous_prodMk_clock :
    Continuous fun w : C(closedBall (0 : ℂ) 1, X) => w.prodMk clock :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_eval.prodMk (clock.continuous.comp continuous_snd))

/-- A map with the clock. -/
def withClock (w : M) : timed M := ⟨w.1.prodMk clock, 0, w.1, w.2, translate_zero _⟩

/-- Translations act on the maps with the clock. -/
theorem translate_mem_timed (τ : ℝ) : ∀ f ∈ timed M, translate τ f ∈ timed M := by
  rintro _ ⟨a, w, hw, rfl⟩
  exact ⟨a + τ, w, hw, (translate_translate _ _ _).symm⟩

/-- The value of a translate on the strip. -/
theorem translate_stripPoint (τ : ℝ) (f : C(closedBall (0 : ℂ) 1, X)) (p : ℝ × I) :
    translate τ f (stripPoint p) = f (stripPoint (p.1 + τ, p.2)) :=
  GLUB.translate_stripPointIn τ f p.2 p.1

/-- The clock of a moved map. -/
theorem snd_translate_prodMk (τ : ℝ) (w : C(closedBall (0 : ℂ) 1, X)) (p : ℝ × I) :
    (translate τ (w.prodMk clock) (stripPoint p)).2 = unitInterval.sigmoid (p.1 + τ) := by
  rw [translate_stripPoint]
  exact clock_stripPoint _

/-- No map with the clock is constant. -/
theorem exists_ne_of_mem_timed : ∀ f ∈ timed M, ∃ z z', f z ≠ f z' := by
  rintro _ ⟨τ, w, -, rfl⟩
  refine ⟨stripPoint (0, 0), stripPoint (1, 0), fun h => ?_⟩
  have h' := congrArg Prod.snd h
  rw [snd_translate_prodMk, snd_translate_prodMk, unitInterval.sigmoid_inj] at h'
  norm_num at h'

/-- The time by which a map with the clock is moved. -/
def timeOf (f : C(closedBall (0 : ℂ) 1, X × I)) : ℝ :=
  Function.invFun unitInterval.sigmoid (f (stripPoint (0, 0))).2

/-- The time of a moved map. -/
theorem timeOf_translate (τ : ℝ) (w : C(closedBall (0 : ℂ) 1, X)) :
    timeOf (translate τ (w.prodMk clock)) = τ := by
  rw [timeOf, snd_translate_prodMk, zero_add]
  exact Function.leftInverse_invFun unitInterval.sigmoid_injective τ

/-- The time depends continuously on the map. -/
theorem continuous_timeOf : Continuous fun f : timed M => timeOf f.1 := by
  refine Topology.isEmbedding_sigmoid.continuous_iff.2 ?_
  refine (continuous_snd.comp ((continuous_eval_const (stripPoint (0, 0))).comp
    continuous_subtype_val)).congr ?_
  rintro ⟨_, τ, w, -, rfl⟩
  simp only [Function.comp_apply, timeOf_translate, snd_translate_prodMk, zero_add]

/-- The map, moved back, without the clock. -/
def dropClock (f : timed M) : M :=
  ⟨(⟨Prod.fst, continuous_fst⟩ : C(X × I, X)).comp (translate (-timeOf f.1) f.1), by
    obtain ⟨_, τ, w, hw, rfl⟩ := f
    rw [timeOf_translate, translate_translate, add_neg_cancel, translate_zero]
    exact hw⟩

/-- The map of a moved map. -/
theorem coe_dropClock_translate (τ : ℝ) {w : C(closedBall (0 : ℂ) 1, X)} (hw : w ∈ M) :
    dropClock (⟨translate τ (w.prodMk clock), τ, w, hw, rfl⟩ : timed M) = ⟨w, hw⟩ := by
  refine Subtype.ext ?_
  simp only [dropClock]
  rw [timeOf_translate, translate_translate, add_neg_cancel, translate_zero]
  rfl

/-- It depends continuously on the map with the clock. -/
theorem continuous_dropClock : Continuous (dropClock : timed M → M) := by
  refine Continuous.subtype_mk ((ContinuousMap.continuous_postcomp _).comp ?_) _
  exact (continuous_comp_diskShift.comp
    (continuous_timeOf.neg.prodMk continuous_subtype_val)).congr fun f =>
      (translate_eq_comp_diskShift _ _).symm

variable (M) in
/-- **The orbits of the maps with the clock are the maps.** -/
def timedHomeomorph : M ≃ₜ Space (timed M) where
  toFun w := mk _ (withClock w)
  invFun := Quotient.lift dropClock <| by
    rintro ⟨_, a, w, hw, rfl⟩ ⟨_, a', w', hw', rfl⟩ ⟨r, hr⟩
    rw [coe_dropClock_translate a hw, coe_dropClock_translate a' hw']
    simp only [translate_translate] at hr
    have ha := congrArg timeOf hr
    rw [timeOf_translate, timeOf_translate] at ha
    have h := congrArg (fun f => (translate (-a') f)) hr
    simp only [translate_translate, ha, add_neg_cancel, translate_zero] at h
    exact Subtype.ext (ContinuousMap.ext fun z => congrArg Prod.fst (DFunLike.congr_fun h z))
  left_inv w := by
    have h := coe_dropClock_translate 0 w.2
    simp only [translate_zero] at h
    exact h
  right_inv p := by
    obtain ⟨⟨_, a, w, hw, rfl⟩, rfl⟩ := Quotient.mk_surjective p
    show mk _ (withClock (dropClock _)) = _
    rw [coe_dropClock_translate a hw]
    exact mk_eq_mk_iff.2 ⟨a, rfl⟩
  continuous_toFun := continuous_quotient_mk'.comp <| Continuous.subtype_mk
    (continuous_prodMk_clock.comp continuous_subtype_val) _
  continuous_invFun := continuous_dropClock.quotient_lift _

end FloerAnalysis.Orbits
