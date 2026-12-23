/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Colouring

/-!
# Upright graphs

An upright graph consists of coupons with as many inputs as outputs and of arcs that run down: one
from every input and one to every output.  The other ends of the arcs are on the boundary, and both
ends of an arc may be there.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph`: upright graphs.
* `FurtherTheorems.GraphHQFT.UprightGraph.support`: the points of the graph, without its thickening.
* `FurtherTheorems.GraphHQFT.UprightGraph.front`, `couponFront`: points of the parallel copy.
* `FurtherTheorems.GraphHQFT.CutGraph.toUpright`: the strands of a graph with cut arcs.
-/

open Set RibbonGraphB
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT (IsThick within)
open FurtherTheory.GraphHQFT.RibbonGraph (portPlace_mem level_mem meridian_mem_box)
open FieldTheoryResults.SurgeryHQFT (box portPlace meridianLoop)

/-- An **upright graph** in the compact oriented 3-manifold `W`: thickened coupons and arcs.  At
every place `a` on the bottom of a coupon the arc `leg false a` starts, with `t = 1`, and at every
place on its top the arc `leg true a` ends, with `t = 0`.  The other ends of the arcs are on the
boundary. -/
structure UprightGraph (W : HQFT.Cobordism.{0} 2) where
  /-- The arcs. -/
  Arc : Type
  /-- The coupons. -/
  Coupon : Type
  finite_arc : Finite Arc
  finite_coupon : Finite Coupon
  /-- The number of inputs, and of outputs, of a coupon. -/
  size : Coupon → ℕ
  size_pos : ∀ c, 0 < size c
  /-- The arc at a place on the bottom (`false`) or the top of a coupon. -/
  leg : Bool → (c : Coupon) × Fin (size c) → Arc
  injective_leg : ∀ top, (leg top).Injective
  /-- The thickened arc. -/
  arc : Arc → ℝ × ℝ × ℝ → W.W
  /-- The thickened coupon. -/
  coupon : Coupon → ℝ × ℝ × ℝ → W.W
  isThick_coupon : ∀ c, IsThick W ∅ (coupon c)
  isThick_arc : ∀ r, IsThick W {e | r ∉ range (leg !e)} (arc r)
  /-- An arc continues its coupon straight. -/
  arc_eq_coupon : ∀ top a, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
    arc (leg top a) (s, level (!top) + t, z) =
      coupon a.1 (portPlace (size a.1) a.2 s, level top + 3 * t, z)
  coupon_disjoint : ∀ c c', c ≠ c' → Disjoint (coupon c '' box) (coupon c' '' box)
  arc_disjoint : ∀ r r', r ≠ r' → Disjoint (arc r '' box) (arc r' '' box)
  /-- An arc meets a coupon only where it starts or ends. -/
  arc_coupon : ∀ r c, ∀ p ∈ box, ∀ q ∈ box, arc r p = coupon c q →
    ∃ top i, leg top ⟨c, i⟩ = r ∧ p.2.1 = level !top

/-- The middle of the unit interval. -/
def unitHalf : I :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- The end `true` or the start `false` of the unit interval. -/
def unitLevel (e : Bool) : I :=
  ⟨level e, level_mem e⟩

namespace UprightGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : UprightGraph W)

instance : Finite Γ.Arc :=
  Γ.finite_arc

instance : Finite Γ.Coupon :=
  Γ.finite_coupon

/-- A place on the bottom of a coupon, and also the place above it on the top. -/
abbrev Slot : Type :=
  (c : Γ.Coupon) × Fin (Γ.size c)

/-- The points of the graph: the coupons and the arcs, without their thickening. -/
def support : Set W.W :=
  (⋃ c, Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) ∪
    ⋃ r, Γ.arc r '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})

theorem continuousOn_arc (r : Γ.Arc) : ContinuousOn (Γ.arc r) box := by
  obtain ⟨U, -, hU, hs, -⟩ := Γ.isThick_arc r
  exact hs.continuousOn.mono fun _ hp => ⟨hU hp, fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩

theorem continuousOn_coupon (c : Γ.Coupon) : ContinuousOn (Γ.coupon c) box := by
  obtain ⟨U, -, hU, hs, -⟩ := Γ.isThick_coupon c
  exact hs.continuousOn.mono fun _ hp => ⟨hU hp, fun h => h.elim, fun h => h.elim⟩

/-- An attached end of an arc is on the coupon. -/
theorem arc_level (top : Bool) (a : Γ.Slot) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) : Γ.arc (Γ.leg top a) (s, level (!top), z) =
      Γ.coupon a.1 (portPlace (Γ.size a.1) a.2 s, level top, z) := by
  obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon top a
  simpa using H s hs z hz 0 (by simpa using hδ)

/-- A point of a thickened arc is on a coupon only at the same height. -/
theorem height_eq {r : Γ.Arc} {c : Γ.Coupon} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : Γ.arc r p = Γ.coupon c q) : p.2.2 = q.2.2 := by
  obtain ⟨top, i, rfl, he⟩ := Γ.arc_coupon r c p hp q hq h
  have h' := Γ.arc_level top ⟨c, i⟩ hp.1 hp.2.2
  rw [← he] at h'
  have hq' := (Γ.isThick_coupon c).injOn_box hq (show (_, level top, p.2.2) ∈ box from
    ⟨portPlace_mem i hp.1, level_mem top, hp.2.2⟩) (h.symm.trans h')
  exact (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hq').symm

/-- A point of a thickened coupon above or below the coupon is off the graph. -/
theorem coupon_notMem (c : Γ.Coupon) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (hz : p.2.2 ≠ 0) :
    Γ.coupon c p ∈ Γ.supportᶜ := by
  rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨c', ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, e⟩ := h
    have hq : (s, t, (0 : ℝ)) ∈ box := ⟨hs, ht, by norm_num⟩
    by_cases hc : c' = c
    · subst hc
      exact hz (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2)
        ((Γ.isThick_coupon c').injOn_box hq hp e)).symm
    · exact (Γ.coupon_disjoint c' c hc).ne_of_mem (mem_image_of_mem _ hq) (mem_image_of_mem _ hp) e
  · obtain ⟨r, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, e⟩ := h
    exact hz (Γ.height_eq ⟨by norm_num, ht, by norm_num⟩ hp e).symm

/-- A point of a thickened arc above or below the middle line is off the graph. -/
theorem arc_notMem (r : Γ.Arc) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (hz : p.2.2 ≠ 0) :
    Γ.arc r p ∈ Γ.supportᶜ := by
  rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, e⟩ := h
    exact hz (Γ.height_eq hp ⟨hs, ht, by norm_num⟩ e.symm)
  · obtain ⟨r', ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, e⟩ := h
    have hq : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := ⟨by norm_num, ht, by norm_num⟩
    by_cases hr : r' = r
    · subst hr
      exact hz (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2)
        ((Γ.isThick_arc r').injOn_box hq hp e)).symm
    · exact (Γ.arc_disjoint r' r hr).ne_of_mem (mem_image_of_mem _ hq) (mem_image_of_mem _ hp) e

/-- A point of a thickened arc between its ends is off the graph, unless it is on the middle
line. -/
theorem arc_notMem_of_ne (r : Γ.Arc) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (ht : p.2.1 ∈ Ioo (0 : ℝ) 1)
    (hs : (p.1, p.2.2) ≠ (1 / 2, 0)) : Γ.arc r p ∈ Γ.supportᶜ := by
  rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht', rfl : z = 0⟩, h⟩ := h
    obtain ⟨top, -, -, ha⟩ := Γ.arc_coupon r c p hp _ ⟨hs, ht', by norm_num⟩ h.symm
    cases top <;> simp [level] at ha <;> simp [ha] at ht
  · obtain ⟨r', ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, h⟩ := h
    have hq : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := ⟨by norm_num, ht, by norm_num⟩
    by_cases hr : r' = r
    · subst hr
      exact hs (by rw [← (Γ.isThick_arc r').injOn_box hq hp h])
    · exact (Γ.arc_disjoint r' r hr).ne_of_mem (mem_image_of_mem _ hq) (mem_image_of_mem _ hp) h

/-- A point of the parallel copy of an arc. -/
def front (r : Γ.Arc) : C(I, ↥Γ.supportᶜ) where
  toFun t := ⟨Γ.arc r (1 / 2, t, 1), Γ.arc_notMem r ⟨by norm_num, t.2, by norm_num⟩ one_ne_zero⟩
  continuous_toFun := ((Γ.continuousOn_arc r).comp_continuous
    (f := fun t : I => (1 / 2, (t : ℝ), (1 : ℝ))) (by fun_prop)
    fun t => ⟨by norm_num, t.2, by norm_num⟩).subtype_mk _

/-- A point of the parallel copy of a coupon. -/
def couponFront (c : Γ.Coupon) : C(I × I, ↥Γ.supportᶜ) where
  toFun p := ⟨Γ.coupon c (p.1, p.2, 1), Γ.coupon_notMem c ⟨p.1.2, p.2.2, by norm_num⟩ one_ne_zero⟩
  continuous_toFun := ((Γ.continuousOn_coupon c).comp_continuous
    (f := fun p : I × I => ((p.1 : ℝ), (p.2 : ℝ), (1 : ℝ))) (by fun_prop)
    fun p => ⟨p.1.2, p.2.2, by norm_num⟩).subtype_mk _

/-- The loop around an arc that starts at the middle of its parallel copy and goes first to the
left. -/
def meridian (r : Γ.Arc) : Path (Γ.front r unitHalf) (Γ.front r unitHalf) where
  toFun s := ⟨Γ.arc r (meridianLoop s), Γ.arc_notMem_of_ne r (meridian_mem_box s)
    (by norm_num [meridianLoop]) fun h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      have h₁ : Real.sin (2 * Real.pi * s) = 0 := by simpa [meridianLoop] using h₁
      have h₂ : Real.cos (2 * Real.pi * s) = 0 := h₂
      simpa [h₁, h₂] using Real.sin_sq_add_cos_sq (2 * Real.pi * s)⟩
  continuous_toFun := ((Γ.continuousOn_arc r).comp_continuous
    (f := fun s : I => meridianLoop s) (by unfold meridianLoop; fun_prop)
    fun s => meridian_mem_box s).subtype_mk _
  source' := Subtype.ext (congrArg (Γ.arc r) (by simp [meridianLoop, unitHalf]))
  target' := Subtype.ext (congrArg (Γ.arc r) (by simp [meridianLoop, unitHalf]))

end UprightGraph

namespace CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

theorem strand_eq_iff {a : Γ.Arc} {e : Bool} {r : Γ.Strand} :
    Γ.strand a e = r ↔ a = r.1.1 ∧ (a ∈ Γ.cut → e = r.1.2) := by
  obtain ⟨⟨b, i⟩, h⟩ := r
  rw [strand]
  split_ifs with ha
  · simp [ha]
  · refine ⟨fun H => ⟨congrArg (fun r : Γ.Strand => r.1.1) H, fun h => (ha h).elim⟩, ?_⟩
    rintro ⟨rfl, -⟩
    obtain rfl : i = false := Bool.eq_false_iff.2 fun hi => ha (h hi)
    rfl

/-- The strand at a place on the bottom (`false`) or the top of a coupon. -/
def legStrand (top : Bool) (a : Γ.Arc) : Γ.Strand :=
  cond top (Γ.strand (Γ.perm.symm a) true) (Γ.strand a false)

/-- The end `e` of a strand is attached to a coupon unless the strand is cut there. -/
theorem exists_legStrand_iff {r : Γ.Strand} {e : Bool} :
    (∃ a, Γ.legStrand (!e) a = r) ↔ (r.1.1 ∈ Γ.cut → r.1.2 ≠ e) := by
  cases e
  · refine ⟨?_, fun h => ⟨Γ.perm r.1.1, Γ.strand_eq_iff.2 ⟨Γ.perm.symm_apply_apply _, ?_⟩⟩⟩
    · rintro ⟨a, h⟩ hr
      obtain ⟨h₁, h₂⟩ := Γ.strand_eq_iff.1 h
      exact (h₂ (h₁ ▸ hr)).symm.trans_ne Bool.true_eq_false.mp
    · rw [Γ.perm.symm_apply_apply]
      exact fun hr => (Bool.eq_true_of_not_eq_false (h hr)).symm
  · refine ⟨?_, fun h => ⟨r.1.1, Γ.strand_eq_iff.2 ⟨rfl, ?_⟩⟩⟩
    · rintro ⟨a, h⟩ hr
      obtain ⟨h₁, h₂⟩ := Γ.strand_eq_iff.1 h
      rw [← h₂ (h₁ ▸ hr)]
      exact Bool.false_ne_true
    · exact fun hr => (Bool.eq_false_of_not_eq_true (h hr)).symm

/-- The strands of a graph with cut arcs are the arcs of an upright graph. -/
def toUpright : UprightGraph W where
  Arc := Γ.Strand
  Coupon := Fin Γ.coupons
  finite_arc := inferInstance
  finite_coupon := inferInstance
  size := Γ.size
  size_pos := Γ.size_pos
  leg := Γ.legStrand
  injective_leg top a b h := by
    cases top
    · exact (Γ.strand_eq_iff.1 h).1.trans (Γ.strand_eq_iff.1 rfl).1.symm
    · exact Γ.perm.symm.injective ((Γ.strand_eq_iff.1 h).1.trans (Γ.strand_eq_iff.1 rfl).1.symm)
  arc := Γ.thick
  coupon := Γ.coupon
  isThick_coupon := Γ.isThick_coupon
  isThick_arc r := by
    have h := Γ.isThick_arc r.1.1 r.1.2
    rwa [show {i | r.1.1 ∈ Γ.cut ∧ i = r.1.2} = {e | r ∉ range (Γ.legStrand !e)} from
      ext fun e => Iff.trans (by simp [eq_comm]) (not_congr Γ.exists_legStrand_iff).symm] at h
  arc_eq_coupon top a := by
    cases top
    · obtain ⟨δ, hδ, H⟩ := Γ.arc_start a
      refine ⟨δ, hδ, fun s hs z hz t ht => ?_⟩
      have := H s hs z hz t ht
      rw [← thick_strand] at this
      simpa [level, legStrand] using this
    · obtain ⟨δ, hδ, H⟩ := Γ.arc_end (Γ.perm.symm a)
      refine ⟨δ, hδ, fun s hs z hz t ht => ?_⟩
      have := H s hs z hz t ht
      rw [← thick_strand, Γ.perm.apply_symm_apply] at this
      simpa [level, legStrand] using this
  coupon_disjoint := Γ.coupon_disjoint
  arc_disjoint r r' h := by
    obtain ⟨⟨a, e⟩, hr⟩ := r
    obtain ⟨⟨a', e'⟩, hr'⟩ := r'
    by_cases ha : a = a'
    · subst ha
      have h : e ≠ e' := fun he => h (Subtype.ext (congrArg (Prod.mk a) he))
      cases e <;> cases e'
      exacts [(h rfl).elim, Γ.cut_disjoint a (hr' rfl), (Γ.cut_disjoint a (hr rfl)).symm,
        (h rfl).elim]
    · exact Γ.arc_disjoint a a' e e' ha
  arc_coupon r c p hp q hq h := by
    rcases Γ.arc_coupon r.1.1 r.1.2 c p hp q hq h with ⟨ht, rfl, he⟩ | ⟨ht, rfl, he⟩
    · exact ⟨false, _, Γ.strand_eq_iff.2 ⟨rfl, fun h => (he h).symm⟩, ht⟩
    · refine ⟨true, (Γ.perm r.1.1).2, Γ.strand_eq_iff.2 ⟨Γ.perm.symm_apply_apply _, ?_⟩, ht⟩
      rw [Sigma.eta, Γ.perm.symm_apply_apply]
      exact fun h => (he h).symm

end CutGraph

end FurtherTheorems.GraphHQFT

end
