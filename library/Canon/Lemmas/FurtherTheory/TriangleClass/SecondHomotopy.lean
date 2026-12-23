/-
With one point for the three subsets the classes of triangles are the second homotopy group.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Classes of triangles over one point

When the three subsets are one point, a Whitney triangle is a map of the disk that is constant on
the circle.  Composed with a homeomorphism of the square to the disk these are the loops of
Mathlib's second homotopy group, and the classes are its elements.

## Main results

* `FurtherTheory.exists_square_homeomorph`: the square is a disk.
* `FurtherTheory.exists_equiv_homotopyGroup`: the classes over a point are `π₂`.
-/

noncomputable section

open Set Metric FloerAnalysis
open scoped unitInterval Topology Topology.Homotopy

namespace FurtherTheory

/-- The square is homeomorphic to the disk, its boundary corresponding to the circle. -/
theorem exists_square_homeomorph : ∃ e : (Fin 2 → I) ≃ₜ closedBall (0 : ℂ) 1,
    ∀ s, ‖(e s : ℂ)‖ = 1 ↔ s ∈ Cube.boundary (Fin 2) := by
  set Q : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 with hQ
  have hint : interior Q = Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1 := by
    rw [hQ, Complex.interior_reProdIm, interior_Icc]
  have hcl : closure Q = Q := (isClosed_Icc.reProdIm isClosed_Icc).closure_eq
  obtain ⟨h, hi, hc, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall (s := Q)
    (((convex_Icc 0 1).linear_preimage Complex.reLm).inter
      ((convex_Icc 0 1).linear_preimage Complex.imLm))
    (by rw [hint]; exact ⟨⟨1 / 2, 1 / 2⟩, by norm_num [Complex.mem_reProdIm]⟩)
    ((isBounded_Icc 0 1).reProdIm (isBounded_Icc 0 1))
  rw [hcl] at hc
  let j : (Fin 2 → I) → ℂ := fun s => (s 0 : ℝ) + (s 1 : ℝ) * Complex.I
  have hre : ∀ s, (j s).re = s 0 := fun s => by simp [j]
  have him : ∀ s, (j s).im = s 1 := fun s => by simp [j]
  have hjQ : ∀ s, j s ∈ Q := fun s => by
    rw [hQ, Complex.mem_reProdIm, hre, him]
    exact ⟨(s 0).2, (s 1).2⟩
  let f : (Fin 2 → I) → closedBall (0 : ℂ) 1 := fun s => ⟨h (j s), hc ▸ mem_image_of_mem h (hjQ s)⟩
  have hf : Continuous f := by fun_prop
  have hbij : Function.Bijective f := by
    refine ⟨fun s t e => ?_, fun z => ?_⟩
    · have e' : j s = j t := h.injective (congrArg Subtype.val e)
      refine funext fun i => Subtype.ext ?_
      match i with
      | 0 => rw [← hre, e', hre]
      | 1 => rw [← him, e', him]
    · obtain ⟨q, hq, hqz⟩ : (z : ℂ) ∈ h '' Q := by rw [hc]; exact z.2
      refine ⟨![⟨q.re, hq.1⟩, ⟨q.im, hq.2⟩], Subtype.ext ?_⟩
      rw [← hqz]
      exact congrArg h (Complex.ext (by simp [j]) (by simp [j]))
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf, fun s => ?_⟩
  show ‖h (j s)‖ = 1 ↔ _
  have h1 : ‖h (j s)‖ ≤ 1 := mem_closedBall_zero_iff.1 (f s).2
  have h2 : ‖h (j s)‖ < 1 ↔ j s ∈ interior Q := by
    rw [← mem_ball_zero_iff, ← hi, h.injective.mem_set_image]
  rw [← h1.not_lt_iff_eq, h2, hint, Complex.mem_reProdIm, hre, him]
  have h3 : ∀ r : I, (r : ℝ) ∈ Ioo (0 : ℝ) 1 ↔ ¬ (r = 0 ∨ r = 1) := fun r => by
    rw [not_or, mem_Ioo, unitInterval.coe_pos, unitInterval.coe_lt_one,
      unitInterval.pos_iff_ne_zero, unitInterval.lt_one_iff_ne_one]
  rw [h3, h3, not_and_or, not_not, not_not]
  exact (Fin.exists_fin_two (p := fun i => s i = 0 ∨ s i = 1)).symm

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- A Whitney triangle over one point is a map of the disk that is constant on the circle. -/
theorem isWhitneyTriangle_singleton_iff {u : C(closedBall (0 : ℂ) 1, X)} :
    IsWhitneyTriangle {x} {x} {x} x x x u ↔
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u z = x := by
  refine ⟨fun h z hz => ?_, fun h => ⟨fun z hz => h z (by simp [hz]),
    fun z hz => h z (by simp [hz]), fun z hz => h z (by simp [hz]), fun z hz _ => h z hz,
    fun z hz _ _ => h z hz, fun z hz _ _ => h z hz⟩⟩
  rcases le_total 0 (z : ℂ).re with hr | hr
  · exact h.2.2.2.1 z hz hr
  · exact (le_total (z : ℂ).im 0).elim (h.2.2.2.2.1 z hz hr) (h.2.2.2.2.2 z hz hr)

/-- **The classes over a point are the second homotopy group.**  Composition with a homeomorphism
of the square to the disk is a bijection from the classes of triangles to `π₂`. -/
theorem exists_equiv_homotopyGroup (x : X) :
    ∃ (e : (Fin 2 → I) ≃ₜ closedBall (0 : ℂ) 1)
      (F : TriangleClass {x} {x} {x} x x x ≃ HomotopyGroup (Fin 2) X x),
      ∀ (u : C(closedBall (0 : ℂ) 1, X)) (h : IsWhitneyTriangle {x} {x} {x} x x x u)
        (g : Ω^ (Fin 2) X x), (∀ s, g s = u (e s)) → F (Quot.mk _ ⟨u, h⟩) = Quotient.mk _ g := by
  obtain ⟨e, he⟩ := exists_square_homeomorph
  let G : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyTriangle {x} {x} {x} x x x u} →
      Ω^ (Fin 2) X x := fun u => ⟨u.1.comp ⟨e, e.continuous⟩, fun s hs =>
    isWhitneyTriangle_singleton_iff.1 u.2 _ ((he s).2 hs)⟩
  have hG : ∀ u u', ContinuousMap.HomotopicWith u.1 u'.1 (IsWhitneyTriangle {x} {x} {x} x x x) →
      GenLoop.Homotopic (G u) (G u') := by
    rintro u u' ⟨H⟩
    exact ⟨{ toFun := fun p => H (p.1, e p.2)
             continuous_toFun := by fun_prop
             map_zero_left := fun s => H.apply_zero _
             map_one_left := fun s => H.apply_one _
             prop' := fun t s hs => (isWhitneyTriangle_singleton_iff.1 (H.prop t) _
               ((he s).2 hs)).trans ((G u).2 s hs).symm }⟩
  have hbd : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → e.symm z ∈ Cube.boundary (Fin 2) :=
    fun z hz => (he _).1 (by rwa [e.apply_symm_apply])
  have hG' : ∀ u u', GenLoop.Homotopic (G u) (G u') →
      ContinuousMap.HomotopicWith u.1 u'.1 (IsWhitneyTriangle {x} {x} {x} x x x) := by
    rintro u u' ⟨H⟩
    refine ⟨{ toFun := fun p => H (p.1, e.symm p.2)
              continuous_toFun := by fun_prop
              map_zero_left := fun z => (H.apply_zero _).trans (congrArg u.1 (e.apply_symm_apply z))
              map_one_left := fun z => (H.apply_one _).trans (congrArg u'.1 (e.apply_symm_apply z))
              prop' := fun t => isWhitneyTriangle_singleton_iff.2 fun z hz => ?_ }⟩
    exact (H.eq_fst t (hbd z hz)).trans ((G u).2 _ (hbd z hz))
  refine ⟨e, Equiv.ofBijective (Quot.lift (fun u => Quotient.mk _ (G u))
    fun u u' h => Quotient.sound (hG u u' h)) ⟨?_, ?_⟩, fun u h g hg => ?_⟩
  · rintro ⟨u⟩ ⟨u'⟩ h
    exact Quot.sound (hG' u u' (Quotient.exact h))
  · rintro ⟨g⟩
    exact ⟨Quot.mk _ ⟨g.1.comp ⟨e.symm, e.symm.continuous⟩, isWhitneyTriangle_singleton_iff.2
      fun z hz => g.2 _ (hbd z hz)⟩, congrArg (Quotient.mk _) (GenLoop.ext _ _ fun s =>
        congrArg g.1 (e.symm_apply_apply s))⟩
  · exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun s => (hg s).symm)

end FurtherTheory
