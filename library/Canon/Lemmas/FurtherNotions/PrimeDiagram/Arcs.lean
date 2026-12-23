/-
The arcs of a plane diagram, from dart to dart.
-/
import Canon.Lemmas.Diagram.MarkedArcs
import Canon.Lemmas.Diagram.Raw.Drawing.InnerFace

/-!
# The arcs of a plane diagram

A code that is read off a plane diagram cuts the components with crossings into arcs.  Every dart
runs along its arc from its crossing to the other end; two arcs have at most ends in common, and
they cover all components that pass through a crossing.

## Main definitions and results

* `FurtherNotions.PrimeDiagram.Arcs P D`: the arcs, with their parametrisations.
* `FurtherNotions.PrimeDiagram.nonempty_arcs`: a code of a plane diagram has its arcs.

This file contains lemmas and auxiliary definitions only.
-/

open Diagram Set

noncomputable section

namespace FurtherNotions.PrimeDiagram

variable {n : ℕ} {P : PD} {D : PlaneDiagram n}

/-- The arcs of the plane diagram `D` with the code `P`: the dart `d` leaves its crossing at the
parameter `start d` of the component `comp d`, forwards or backwards according to the sign `dir d`,
and reaches the next crossing after the parameter has moved by `len d`. -/
structure Arcs (P : PD) (D : PlaneDiagram n) where
  /-- The component on which a dart lies. -/
  comp : P.Dart → Fin n
  /-- The parameter at which a dart leaves its crossing. -/
  start : P.Dart → ℝ
  /-- The direction in which a dart runs. -/
  dir : P.Dart → ℝ
  /-- The length of the parameter interval of an arc. -/
  len : P.Dart → ℝ
  dir_eq : ∀ d, dir d = 1 ∨ dir d = -1
  len_pos : ∀ d, 0 < len d
  len_edge : ∀ d, len (P.edge d) = len d
  edge : ∀ d θ, D (comp (P.edge d)) (start (P.edge d) + dir (P.edge d) * (len d - θ)) =
    D (comp d) (start d + dir d * θ)
  mem_crossings : ∀ d, D (comp d) (start d) ∈ D.crossings
  fst_eq_iff : ∀ d e : P.Dart, d.1 = e.1 ↔ D (comp d) (start d) = D (comp e) (start e)
  exists_dart : ∀ c ∈ D.crossings, ∃ d, D (comp d) (start d) = c
  simple : ∀ d, ∀ θ ∈ Ioo 0 (len d), ∀ j t, D j t = D (comp d) (start d + dir d * θ) →
    SameParam j (comp d) t (start d + dir d * θ)
  eq_or_eq_edge : ∀ d e, ∀ θ ∈ Ioo 0 (len d), ∀ θ' ∈ Icc 0 (len e),
    D (comp e) (start e + dir e * θ') = D (comp d) (start d + dir d * θ) →
      (e = d ∧ θ' = θ) ∨ (e = P.edge d ∧ θ' = len d - θ)
  cover : ∀ j t, (∃ u, D j u ∈ D.crossings) →
    ∃ d, ∃ θ ∈ Icc 0 (len d), D j t = D (comp d) (start d + dir d * θ)

/-- **A code of a plane diagram has its arcs.** -/
theorem nonempty_arcs {o : P.Orientation} (h : P.Presents o D) : Nonempty (Arcs P D) := by
  obtain ⟨comp, par, hm⟩ := h
  obtain ⟨A, hA, -, rfl, rfl⟩ := hm.toRaw.exists_complexDrawing
  have hpt : ∀ (d : P.Dart) θ, A.arcPoint d θ =
      planeToComplex (D (A.comp d) (A.par d + o.sgn d * θ)) := fun d θ => hA _ _
  have hcross : ∀ (d : P.Dart), ∀ θ ∈ Ioo 0 (A.len d), ∀ j t,
      D j t = D (A.comp d) (A.par d + o.sgn d * θ) →
        SameParam j (A.comp d) t (A.par d + o.sgn d * θ) := fun d θ hθ j t h =>
    A.isSimple_arc d hθ j t (by rw [hA, hA]; exact congrArg planeToComplex h)
  refine ⟨⟨A.comp, A.par, o.sgn, A.len, fun d => o.toRaw.sgn_eq_or d, A.len_pos, A.len_edge,
    fun d θ => (D.apply_eq_of_sameParam (A.sameParam_arc d θ)).symm, hm.mem_crossings,
    fun d e => hm.fst_eq_iff, fun c hc => ?_, hcross, fun d e θ hθ θ' hθ' he => ?_,
    fun j t hj => ?_⟩⟩
  · obtain ⟨c', -, rfl⟩ := hm.2.2.2.2.1.surjOn hc
    exact ⟨(c', 0), rfl⟩
  · exact RawPD.ComplexDrawing.eq_or_eq_edge (A := A) (d := d) (e := e) hθ hθ'
      ((hpt e θ').trans ((congrArg planeToComplex he).trans (hpt d θ).symm))
  · by_cases ht : D j t ∈ D.crossings
    · obtain ⟨c', -, hc⟩ := hm.2.2.2.2.1.surjOn ht
      exact ⟨(c', 0), 0, left_mem_Icc.2 (A.len_pos _).le, by simpa using hc.symm⟩
    obtain ⟨d, a, b, hat, htb, hdo, hda, hdb, hfree⟩ := hm.exists_free_Ioo ht hj
    have hat' : D j t = D (A.comp d) (A.par d + o.sgn d * (t - a)) := by
      rw [o.sgn_of_out hdo, one_mul, D.apply_eq_of_sameParam (hda.add_right (t - a)),
        add_sub_cancel]
    refine ⟨d, t - a, ⟨by linarith, ?_⟩, hat'⟩
    by_contra! hlt
    -- the other end of the arc would lie inside the free interval
    refine hfree (a + A.len d) ⟨by linarith [A.len_pos d], by linarith⟩ ?_
    have h1 := D.apply_eq_of_sameParam (A.sameParam_arc d (A.len d))
    have h2 : o.toRaw.sgn d = 1 := o.sgn_of_out hdo
    rw [sub_self, mul_zero, add_zero, h2, one_mul,
      D.apply_eq_of_sameParam (hda.add_right (A.len d))] at h1
    rw [h1]
    exact hm.mem_crossings _

namespace Arcs

variable (A : Arcs P D)

/-- The point of the arc of a dart at the distance `θ` from the dart, in the parameter. -/
def point (d : P.Dart) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := D (A.comp d) (A.start d + A.dir d * θ)

theorem continuous_point (d : P.Dart) : Continuous (A.point d) :=
  (D.contDiff _).continuous.comp (by fun_prop)

theorem point_zero (d : P.Dart) : A.point d 0 = D (A.comp d) (A.start d) := by simp [point]

theorem point_zero_mem (d : P.Dart) : A.point d 0 ∈ D.crossings :=
  A.point_zero d ▸ A.mem_crossings d

theorem fst_eq_iff_point {d e : P.Dart} : d.1 = e.1 ↔ A.point d 0 = A.point e 0 := by
  rw [point_zero, point_zero, A.fst_eq_iff]

theorem exists_point_zero {c : EuclideanSpace ℝ (Fin 2)} (hc : c ∈ D.crossings) :
    ∃ d, A.point d 0 = c :=
  (A.exists_dart c hc).imp fun d h => (A.point_zero d).trans h

theorem point_edge (d : P.Dart) (θ : ℝ) : A.point (P.edge d) (A.len d - θ) = A.point d θ :=
  A.edge d θ

theorem point_len (d : P.Dart) : A.point d (A.len d) = A.point (P.edge d) 0 := by
  rw [← A.point_edge, sub_self]

variable {A}

/-- The inner points of an arc are no crossings. -/
theorem point_notMem_crossings {d : P.Dart} {θ : ℝ} (hθ : θ ∈ Ioo 0 (A.len d)) :
    A.point d θ ∉ D.crossings := by
  rintro ⟨i, j, s, t, hs, ht, hne⟩
  exact hne ((A.simple d θ hθ i s hs).trans (A.simple d θ hθ j t ht).symm)

/-- Two arcs with a common inner point are one arc. -/
theorem eq_or_eq_edge_of_point {d e : P.Dart} {θ θ' : ℝ} (hθ : θ ∈ Ioo 0 (A.len d))
    (hθ' : θ' ∈ Icc 0 (A.len e)) (h : A.point e θ' = A.point d θ) :
    (e = d ∧ θ' = θ) ∨ (e = P.edge d ∧ θ' = A.len d - θ) :=
  A.eq_or_eq_edge d e θ hθ θ' hθ' h

end Arcs

end FurtherNotions.PrimeDiagram
