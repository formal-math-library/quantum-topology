/-
Motions of the coordinates about the discs of a rounded handle, as diffeomorphisms.
-/
import Canon.Lemmas.Kirby.SlideHandlebody.DiscCoordinates
import Canon.Lemmas.Kirby.ZeroTrace.Transport
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Pushes across the discs of a rounded handle

A compactly supported isotopy of the space of the coordinates `(Z, tan θ)`, made full at depth
`0` and cut off at depth `1/10`, gives a diffeomorphism of `ℂ × ℂ` that keeps the depth and the
slab `‖a‖ < 2`, so the rounded handle with its collar, and that moves only points of the sector.

## Main definitions

* `Kirby.SlideHandlebody.DiscIsotopy`: compactly supported isotopies of the coordinates.
* `Kirby.SlideHandlebody.DiscIsotopy.push`: the diffeomorphism of `ℂ × ℂ`.

## Main results

* `Kirby.SlideHandlebody.DiscIsotopy.contDiff_push`,
  `Kirby.SlideHandlebody.DiscIsotopy.symm_push`: it is a diffeomorphism.
* `Kirby.SlideHandlebody.DiscIsotopy.depth_push`: it keeps the depth.
* `Kirby.SlideHandlebody.DiscIsotopy.push_of_norm_fst_eq_one`: its effect on the attaching torus.
-/

open Set Metric Filter Function
open scoped ContDiff Topology

noncomputable section

namespace Kirby.SlideHandlebody

open HandleRounding

/-- A smooth isotopy from the identity of the coordinates `(Z, tan θ)`, with smooth inverse,
fixed outside one compact set. -/
structure DiscIsotopy where
  /-- The stages. -/
  toFun : ℝ → ℂ × ℝ → ℂ × ℝ
  /-- The inverse stages. -/
  invFun : ℝ → ℂ × ℝ → ℂ × ℝ
  /-- A compact set outside which nothing moves. -/
  support : Set (ℂ × ℝ)
  contDiff : ContDiff ℝ ∞ (uncurry toFun)
  contDiff_inv : ContDiff ℝ ∞ (uncurry invFun)
  left_inv : ∀ t x, invFun t (toFun t x) = x
  right_inv : ∀ t x, toFun t (invFun t x) = x
  zero : ∀ x, toFun 0 x = x
  isCompact_support : IsCompact support
  eq_self : ∀ t, ∀ x ∉ support, toFun t x = x

namespace DiscIsotopy

/-- The inverse isotopy. -/
@[simps]
def symm (I : DiscIsotopy) : DiscIsotopy where
  toFun := I.invFun
  invFun := I.toFun
  support := I.support
  contDiff := I.contDiff_inv
  contDiff_inv := I.contDiff
  left_inv := I.right_inv
  right_inv := I.left_inv
  zero x := by
    conv_lhs => rw [← I.zero x]
    rw [I.left_inv]
  isCompact_support := I.isCompact_support
  eq_self t x hx := by
    conv_lhs => rw [← I.eq_self t x hx]
    rw [I.left_inv]

/-- The cut-off in the depth: one at `0`, zero from `1/10` on. -/
def cutOff : ContDiffBump (0 : ℝ) := ⟨1 / 20, 1 / 10, by norm_num, by norm_num⟩

/-- The cut-off is one at depth `0`. -/
theorem cutOff_zero : cutOff 0 = 1 :=
  cutOff.one_of_mem_closedBall (mem_closedBall_self cutOff.rIn_pos.le)

variable (I : DiscIsotopy)

/-- The isotopy made full at depth `0`, in coordinates. -/
def move (p : ℂ × ℝ × ℝ) : ℂ × ℝ × ℝ :=
  ((I.toFun (cutOff p.2.2) (p.1, p.2.1)).1, (I.toFun (cutOff p.2.2) (p.1, p.2.1)).2, p.2.2)

open Classical in
/-- The push across the discs. -/
def push (q : ℂ × ℂ) : ℂ × ℂ :=
  if q ∈ sector then discPoint (I.move (discCoord q)) else q

/-- The set outside which the push moves nothing. -/
def pushSupport : Set (ℂ × ℂ) :=
  (fun x : (ℂ × ℝ) × ℝ => discPoint (x.1.1, x.1.2, x.2)) ''
    (I.support ×ˢ Icc (-(1 / 10)) (1 / 10))

/-- On the sector the push is the isotopy in coordinates. -/
theorem push_of_mem {q : ℂ × ℂ} (hq : q ∈ sector) :
    I.push q = discPoint (I.move (discCoord q)) := if_pos hq

/-- Off the sector nothing moves. -/
theorem push_of_notMem {q : ℂ × ℂ} (hq : q ∉ sector) : I.push q = q := if_neg hq

/-- The support is compact and lies in the sector. -/
theorem isCompact_pushSupport : IsCompact I.pushSupport ∧ I.pushSupport ⊆ sector := by
  have habs : ∀ x : (ℂ × ℝ) × ℝ, x ∈ I.support ×ˢ Icc (-(1 / 10)) (1 / 10) → |x.2| < 1 / 4 :=
    fun x hx => by
      rw [abs_lt]; constructor <;> linarith [hx.2.1, hx.2.2]
  refine ⟨(I.isCompact_support.prod isCompact_Icc).image_of_continuousOn fun x hx => ?_, ?_⟩
  · exact ((contDiffAt_discPoint (p := (x.1.1, x.1.2, x.2)) (habs x hx)).continuousAt.comp
      (f := fun x : (ℂ × ℝ) × ℝ => (x.1.1, x.1.2, x.2)) (by fun_prop)).continuousWithinAt
  · rintro _ ⟨x, hx, rfl⟩
    exact (discPoint_mem_sector (p := (x.1.1, x.1.2, x.2)) (habs x hx)).1

/-- Off the support nothing moves. -/
theorem push_eq_self {q : ℂ × ℂ} (hq : q ∉ I.pushSupport) : I.push q = q := by
  by_cases hs : q ∈ sector
  · suffices h : I.move (discCoord q) = discCoord q by
      rw [I.push_of_mem hs, h, discPoint_discCoord hs]
    by_contra hne
    refine hq ⟨(((discCoord q).1, (discCoord q).2.1), (discCoord q).2.2), ⟨?_, ?_⟩,
      discPoint_discCoord hs⟩
    · by_contra h
      exact hne (by rw [move, I.eq_self _ _ h])
    · by_contra h
      refine hne ?_
      have h0 : cutOff (discCoord q).2.2 = 0 := cutOff.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero]
        rw [mem_Icc, ← abs_le] at h
        exact (not_le.1 h).le)
      rw [move, h0, I.zero]
  · exact I.push_of_notMem hs

/-- The push keeps the sector. -/
theorem push_mem_sector {q : ℂ × ℂ} (hq : q ∈ sector) :
    I.push q ∈ sector ∧ depth (I.push q) = depth q := by
  rw [I.push_of_mem hq]
  exact discPoint_mem_sector (p := I.move (discCoord q)) hq.2.1

/-- **The push keeps the depth.** -/
theorem depth_push (q : ℂ × ℂ) : depth (I.push q) = depth q := by
  by_cases hq : q ∈ sector
  · exact (I.push_mem_sector hq).2
  · rw [I.push_of_notMem hq]

/-- The push keeps the slab `‖a‖ < 2`. -/
theorem norm_fst_push_lt {q : ℂ × ℂ} (hq : ‖q.1‖ < 2) : ‖(I.push q).1‖ < 2 := by
  by_cases h : q ∈ sector
  · exact (I.push_mem_sector h).1.2.2
  · rwa [I.push_of_notMem h]

/-- The coordinates of a pushed point. -/
theorem discCoord_push {q : ℂ × ℂ} (hq : q ∈ sector) :
    discCoord (I.push q) = I.move (discCoord q) := by
  rw [I.push_of_mem hq]
  exact discCoord_discPoint (p := I.move (discCoord q)) hq.2.1

/-- **The push is undone by that of the inverse isotopy.** -/
theorem symm_push (q : ℂ × ℂ) : I.symm.push (I.push q) = q := by
  by_cases hq : q ∈ sector
  · rw [I.symm.push_of_mem (I.push_mem_sector hq).1, I.discCoord_push hq]
    conv_rhs => rw [← discPoint_discCoord hq]
    simp only [move, symm_toFun, Prod.mk.eta, I.left_inv]
  · rw [I.push_of_notMem hq, I.symm.push_of_notMem hq]

/-- The push undoes that of the inverse isotopy. -/
theorem push_symm (q : ℂ × ℂ) : I.push (I.symm.push q) = q := I.symm.symm_push q

/-- **The push is smooth.** -/
theorem contDiff_push : ContDiff ℝ ∞ I.push := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q ∈ sector
  · have hc := contDiffAt_discCoord hq
    have hm : ContDiff ℝ ∞ I.move := by
      have h : ContDiff ℝ ∞ fun p : ℂ × ℝ × ℝ => I.toFun (cutOff p.2.2) (p.1, p.2.1) :=
        I.contDiff.comp ((cutOff.contDiff.comp (contDiff_snd.comp contDiff_snd)).prodMk
          (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
      exact h.fst.prodMk (h.snd.prodMk (contDiff_snd.comp contDiff_snd))
    refine ((contDiffAt_discPoint (p := I.move (discCoord q)) hq.2.1).comp q
      (hm.contDiffAt.comp q hc)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_sector.mem_nhds hq] with x hx using I.push_of_mem hx
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [I.isCompact_pushSupport.1.isClosed.isOpen_compl.mem_nhds
      fun h => hq (I.isCompact_pushSupport.2 h)] with x hx using I.push_eq_self hx

/-- The differential of the push is bijective. -/
theorem bijective_fderiv_push (q : ℂ × ℂ) : Bijective (fderiv ℝ I.push q) :=
  bijective_fderiv_of_inverse I.contDiff_push I.symm.contDiff_push I.symm_push I.push_symm q

/-- **The push on the attaching torus.** A point `(a, b)` with `‖a‖ = 1` goes where the last
stage takes `(b.re • a, b.im / b.re)`, as long as that stays outside the disc of radius `21/20`. -/
theorem push_of_norm_fst_eq_one {q : ℂ × ℂ} (hb : 0 < q.2.re) (hx : ‖q.1‖ = 1)
    (hy : 21 / 20 ≤ ‖q.2‖) {Z : ℂ} {u : ℝ}
    (hmove : I.toFun 1 (q.2.re • q.1, q.2.im / q.2.re) = (Z, u))
    (hR : 21 / 20 ≤ discRadius (Z, u, 0)) :
    0 < (I.push q).2.re ∧ ‖(I.push q).1‖ = 1 ∧ ‖(I.push q).2‖ = discRadius (Z, u, 0) ∧
      (I.push q).2.re • (I.push q).1 = Z ∧ (I.push q).2.im / (I.push q).2.re = u := by
  obtain ⟨hs, hc⟩ := discCoord_of_norm_fst_eq_one hb hx hy
  have hm : I.move (discCoord q) = (Z, u, 0) := by
    simp only [hc, move, cutOff_zero, hmove]
  have hp : I.push q = discPoint (Z, u, 0) := by rw [I.push_of_mem hs, hm]
  obtain ⟨h1, h2⟩ := discPoint_of_discRadius_ge hR
  have hre : 0 < (I.push q).2.re := (I.push_mem_sector hs).1.1
  obtain ⟨-, hc'⟩ := discCoord_of_norm_fst_eq_one hre (hp ▸ h1) (hp ▸ h2.symm ▸ hR)
  rw [I.discCoord_push hs, hm] at hc'
  simp only [Prod.mk.injEq] at hc'
  exact ⟨hre, hp ▸ h1, hp ▸ h2, hc'.1.symm, hc'.2.1.symm⟩

end DiscIsotopy

end Kirby.SlideHandlebody

end
