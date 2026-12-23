/-
Locally constant cocycles on a topological space and the triviality of flat bundles.
-/
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Flat cocycles

A principal bundle with a discrete abelian group `A` over a set `U` in a topological space is given,
after a choice of one point in every fibre, by the transport between points that are close to each
other: a function `c` of two points that satisfies the cocycle identity on a neighbourhood of every
point.  It is trivial when some function `b` has `b p * c p q = b q` for close points.

## Main definitions

* `FurtherTheory.Faithful.IsFlatCocycle`: these functions.
* `FurtherTheory.Faithful.IsFlatFrame`: the trivialisations.
* `FurtherTheory.Faithful.IsFlatAcyclic`: every flat cocycle is trivial.

## Main results

* `FurtherTheory.Faithful.isCoveringMap_cocycleCore`: a cocycle on a whole space defines a
  covering.
* `FurtherTheory.Faithful.continuous_cocycleCore_iff`: its continuous sections are the frames.
-/

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace FurtherTheory.Faithful

variable {X Y A : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CommGroup A]

/-- The function `c` of two points satisfies the cocycle identity near every point of `U`. -/
def IsFlatCocycle (c : X → X → A) (U : Set X) : Prop :=
  ∀ x ∈ U, ∃ O ∈ 𝓝[U] x, ∀ p ∈ O, ∀ q ∈ O, ∀ r ∈ O, c p q * c q r = c p r

/-- The function `b` trivialises `c` near every point of `U`. -/
def IsFlatFrame (c : X → X → A) (U : Set X) (b : X → A) : Prop :=
  ∀ x ∈ U, ∃ O ∈ 𝓝[U] x, ∀ p ∈ O, ∀ q ∈ O, b p * c p q = b q

variable (A) in
/-- Every flat cocycle on `U` with values in `A` is trivial. -/
def IsFlatAcyclic (U : Set X) : Prop :=
  ∀ c : X → X → A, IsFlatCocycle c U → ∃ b, IsFlatFrame c U b

section Basic

variable {c : X → X → A} {U V : Set X} {b b' : X → A}

/-- A flat cocycle is one on every subset. -/
theorem IsFlatCocycle.mono (h : IsFlatCocycle c U) (hVU : V ⊆ U) : IsFlatCocycle c V :=
  fun x hx => let ⟨O, hO, h⟩ := h x (hVU hx); ⟨O, nhdsWithin_mono x hVU hO, h⟩

/-- A frame is one on every subset. -/
theorem IsFlatFrame.mono (h : IsFlatFrame c U b) (hVU : V ⊆ U) : IsFlatFrame c V b :=
  fun x hx => let ⟨O, hO, h⟩ := h x (hVU hx); ⟨O, nhdsWithin_mono x hVU hO, h⟩

/-- A flat cocycle pulled back along a continuous map is one. -/
theorem IsFlatCocycle.comp (h : IsFlatCocycle c U) {f : Y → X} {W : Set Y} (hf : ContinuousOn f W)
    (hfW : MapsTo f W U) : IsFlatCocycle (fun p q => c (f p) (f q)) W := fun y hy =>
  let ⟨O, hO, h⟩ := h (f y) (hfW hy)
  ⟨f ⁻¹' O, (hf y hy).tendsto_nhdsWithin hfW hO, fun _ hp _ hq _ hr => h _ hp _ hq _ hr⟩

/-- A frame pulled back along a continuous map is one. -/
theorem IsFlatFrame.comp (h : IsFlatFrame c U b) {f : Y → X} {W : Set Y} (hf : ContinuousOn f W)
    (hfW : MapsTo f W U) : IsFlatFrame (fun p q => c (f p) (f q)) W fun p => b (f p) := fun y hy =>
  let ⟨O, hO, h⟩ := h (f y) (hfW hy)
  ⟨f ⁻¹' O, (hf y hy).tendsto_nhdsWithin hfW hO, fun _ hp _ hq => h _ hp _ hq⟩

/-- The transport from a point to itself is trivial. -/
theorem IsFlatCocycle.self (h : IsFlatCocycle c U) {x : X} (hx : x ∈ U) : c x x = 1 := by
  obtain ⟨O, hO, h⟩ := h x hx
  have hxO := mem_of_mem_nhdsWithin hx hO
  exact mul_eq_left.1 (h x hxO x hxO x hxO)

end Basic

/-! ### The covering of a cocycle -/

section Covering

variable [TopologicalSpace A] [DiscreteTopology A]

/-- The bundle of a flat cocycle on the whole space. -/
def cocycleCore (c : X → X → A) (hc : IsFlatCocycle c univ) : FiberBundleCore X X A where
  baseSet x := interior (hc x (mem_univ x)).choose
  isOpen_baseSet _ := isOpen_interior
  indexAt x := x
  mem_baseSet_at x := mem_interior_iff_mem_nhds.2 <| by
    simpa only [nhdsWithin_univ] using (hc x (mem_univ x)).choose_spec.1
  coordChange x y q a := a * (c x q * (c y q)⁻¹)
  coordChange_self x q _ a := by rw [mul_inv_cancel, mul_one]
  continuousOn_coordChange x y := by
    have key : ∀ z : X, ∀ q ∈ interior (hc z (mem_univ z)).choose,
        ∀ r ∈ interior (hc z (mem_univ z)).choose, c z q * c q r = c z r := fun z q hq r hr =>
      (hc z (mem_univ z)).choose_spec.2 z
        (mem_of_mem_nhdsWithin (mem_univ z) (hc z (mem_univ z)).choose_spec.1) q
        (interior_subset hq) r (interior_subset hr)
    rintro p ⟨hp, -⟩
    have h : ∀ q ∈ (interior (hc x (mem_univ x)).choose ∩ interior (hc y (mem_univ y)).choose) ×ˢ
        (univ : Set A), q.2 * (c x q.1 * (c y q.1)⁻¹) = q.2 * (c x p.1 * (c y p.1)⁻¹) := by
      rintro q ⟨hq, -⟩
      rw [← key x p.1 hp.1 q.1 hq.1, ← key y p.1 hp.2 q.1 hq.2]
      congr 1
      rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    exact ContinuousWithinAt.congr (f := fun q : X × A => q.2 * (c x p.1 * (c y p.1)⁻¹))
      ((continuous_of_discreteTopology (f := fun a : A => a * (c x p.1 * (c y p.1)⁻¹))).comp
        continuous_snd).continuousWithinAt h (h p ⟨hp, mem_univ _⟩)
  coordChange_comp x y z q _ a := by
    rw [mul_assoc, mul_assoc, inv_mul_cancel_left]

/-- The points of the covering of a cocycle over a continuous family of points of the base form a
continuous family exactly when they are a frame. -/
theorem continuous_cocycleCore_iff {c : X → X → A} (hc : IsFlatCocycle c univ) {f : Y → X}
    (hf : Continuous f) (b : Y → A) :
    Continuous (fun y => (⟨f y, b y⟩ : (cocycleCore c hc).TotalSpace)) ↔
      IsFlatFrame (fun p q => c (f p) (f q)) univ b := by
  have hself : ∀ x, c x x = 1 := fun x => hc.self (mem_univ x)
  have htriv : ∀ y z : Y, ((trivializationAt A (cocycleCore c hc).Fiber (f y))
      (⟨f z, b z⟩ : (cocycleCore c hc).TotalSpace)).2 = b z * (c (f y) (f z))⁻¹ := fun y z => by
    change b z * (c (f z) (f z) * (c (f y) (f z))⁻¹) = _
    rw [hself, one_mul]
  rw [continuous_iff_continuousAt]
  refine ⟨fun h y _ => ?_, fun h y => ?_⟩
  · have h1 := ((FiberBundle.continuousAt_totalSpace _ _).1 (h y)).2
    simp only [htriv] at h1
    have h2 : ∀ᶠ z in 𝓝 y, b z * (c (f y) (f z))⁻¹ = b y := by
      have := h1.eventually_mem ((isOpen_discrete {b y * (c (f y) (f y))⁻¹}).mem_nhds rfl)
      filter_upwards [this] with z hz
      rw [mem_singleton_iff.1 hz, hself, inv_one, mul_one]
    obtain ⟨O, hO, hOc⟩ := hc (f y) (mem_univ _)
    rw [nhdsWithin_univ] at hO ⊢
    refine ⟨_, inter_mem h2 (hf.continuousAt hO), fun p hp q hq => ?_⟩
    change b p * c (f p) (f q) = b q
    rw [mul_inv_eq_iff_eq_mul.1 hp.1, mul_inv_eq_iff_eq_mul.1 hq.1, mul_assoc,
      hOc _ (mem_of_mem_nhds hO) _ hp.2 _ hq.2]
  · refine (FiberBundle.continuousAt_totalSpace _ _).2 ⟨hf.continuousAt, ?_⟩
    simp only [htriv]
    obtain ⟨O, hO, hOb⟩ := h y (mem_univ _)
    rw [nhdsWithin_univ] at hO
    refine ContinuousAt.congr (f := fun _ => b y) continuousAt_const ?_
    filter_upwards [hO] with z hz
    rw [← hOb y (mem_of_mem_nhds hO) z hz, mul_inv_cancel_right]

/-- The covering of a cocycle. -/
theorem isCoveringMap_cocycleCore {c : X → X → A} (hc : IsFlatCocycle c univ) :
    IsCoveringMap (Bundle.TotalSpace.proj : (cocycleCore c hc).TotalSpace → X) :=
  FiberBundle.isCoveringMap

end Covering

/-- A frame on a subspace gives one on the subset. -/
theorem exists_isFlatFrame_of_subtype {c : X → X → A} {V : Set X} {b : V → A}
    (hb : IsFlatFrame (fun p q : V => c p q) univ b) : ∃ b', IsFlatFrame c V b' := by
  classical
  refine ⟨fun x => if hx : x ∈ V then b ⟨x, hx⟩ else 1, fun x hx => ?_⟩
  obtain ⟨O, hO, h⟩ := hb ⟨x, hx⟩ (mem_univ _)
  rw [nhdsWithin_univ] at hO
  refine ⟨(↑) '' O, ?_, ?_⟩
  · rw [nhdsWithin_eq_map_subtype_coe hx]
    exact image_mem_map hO
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    simpa only [p.2, q.2, dif_pos] using h p hp q hq

end FurtherTheory.Faithful
