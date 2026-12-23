/-
Functions that order the points near a point in the same way.
-/
import Mathlib.Topology.UnitInterval

/-!
# Functions with the same order

Two functions have the same order at a point if they order the points near it in the same way.  The
heights of a co-oriented foliation of codimension one are determined up to this relation.

## Main definitions

* `SameOrder x f g`: near the point `x` the functions `f` and `g` order the points in the same way.

## Main results

* `strictMonoOn_of_sameOrder`: a function that increases near each point increases.
-/

open Filter Set Topology

namespace FurtherProofs.GraphManifold

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Near the point `x` the functions `f` and `g` order the points in the same way. -/
def SameOrder (x : X) (f g : X → ℝ) : Prop :=
  ∀ᶠ p in 𝓝 (x, x), f p.1 < f p.2 ↔ g p.1 < g p.2

theorem SameOrder.refl (x : X) (f : X → ℝ) : SameOrder x f f :=
  .of_forall fun _ => .rfl

theorem SameOrder.symm {x : X} {f g : X → ℝ} (h : SameOrder x f g) : SameOrder x g f :=
  h.mono fun _ => .symm

theorem SameOrder.trans {x : X} {f g k : X → ℝ} (h : SameOrder x f g) (h' : SameOrder x g k) :
    SameOrder x f k := by
  filter_upwards [h, h'] with p hp hp' using hp.trans hp'

/-- Functions with the same order can be composed with a continuous map. -/
theorem SameOrder.comp {x : X} {q : X → Y} (hq : ContinuousAt q x) {f g : Y → ℝ}
    (h : SameOrder (q x) f g) : SameOrder x (f ∘ q) (g ∘ q) :=
  (ContinuousAt.prodMap (p := (x, x)) hq hq).eventually h

/-- A strictly increasing function keeps the order. -/
theorem SameOrder.of_strictMono {u : ℝ → ℝ} (hu : StrictMono u) (x : X) (f : X → ℝ) :
    SameOrder x (u ∘ f) f :=
  .of_forall fun _ => hu.lt_iff_lt

/-- Functions that agree near a point have the same order there. -/
theorem SameOrder.of_eventuallyEq {x : X} {f g : X → ℝ} (h : f =ᶠ[𝓝 x] g) : SameOrder x f g := by
  filter_upwards [continuousAt_fst.eventually h, continuousAt_snd.eventually h] with p h1 h2
  rw [h1, h2]

/-- The same order at a point is the same order near it. -/
theorem SameOrder.eventually {x : X} {f g : X → ℝ} (h : SameOrder x f g) :
    ∀ᶠ y in 𝓝 x, SameOrder y f g :=
  (continuous_id.prodMk continuous_id).continuousAt.eventually (eventually_eventually_nhds.2 h)

/-- A function on the unit interval that increases near each point increases. -/
theorem apply_zero_lt_of_sameOrder {g : unitInterval → ℝ}
    (h : ∀ s, SameOrder s g fun r => (r : ℝ)) : g 0 < g 1 := by
  have hU : ∀ s : unitInterval, ∃ U, IsOpen U ∧ s ∈ U ∧ StrictMonoOn g U := fun s => by
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (h s)
    obtain ⟨O, hO, hOo, hvO⟩ := mem_nhds_iff.1 (inter_mem hU hV)
    exact ⟨O, hOo, hvO, fun x hx y hy hxy => (@hUV (x, y) ⟨(hO hx).1, (hO hy).2⟩).2 hxy⟩
  choose U hUo hvU hU using hU
  obtain ⟨t, ht0, ht, ⟨m, hm⟩, htU⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hUo
    fun s _ => mem_iUnion.2 ⟨s, hvU s⟩
  have key : ∀ n, t n = 0 ∨ g 0 < g (t n) := by
    intro n
    induction n with
    | zero => exact .inl ht0
    | succ n ih =>
      rcases (ht n.le_succ).eq_or_lt with he | hl
      · rwa [← he]
      · obtain ⟨v, hv⟩ := htU n
        have := hU v (hv ⟨le_rfl, hl.le⟩) (hv ⟨hl.le, le_rfl⟩) hl
        rcases ih with ih | ih
        · exact .inr (by rwa [ih] at this)
        · exact .inr (ih.trans this)
  have := key m
  rw [hm m le_rfl] at this
  exact this.resolve_left one_ne_zero

/-- A function on an interval that increases near each point increases. -/
theorem strictMonoOn_of_sameOrder {g : ℝ → ℝ} {J : Set ℝ} (hJ : OrdConnected J)
    (h : ∀ v ∈ J, SameOrder v g id) : StrictMonoOn g J := by
  intro a ha b hb hab
  have hl : Continuous fun r : unitInterval => a + r * (b - a) := by fun_prop
  have hr : ∀ r : unitInterval, a + r * (b - a) ∈ J := fun r => hJ.out ha hb
    ⟨by nlinarith [r.2.1], by nlinarith [r.2.2]⟩
  have := apply_zero_lt_of_sameOrder (g := fun r => g (a + r * (b - a))) fun r =>
    ((h _ (hr r)).comp hl.continuousAt).trans
      (.of_strictMono (u := fun v => a + v * (b - a)) (fun v w h => by nlinarith) r _)
  simpa using this

end FurtherProofs.GraphManifold
