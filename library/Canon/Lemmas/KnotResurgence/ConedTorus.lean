import Canon.KnotResurgence.PeripheralCurve
import Canon.Lemmas.KnotResurgence.SimpleLoops
import Canon.Lemmas.TuraevViro.IdealExamples

/-!
# A torus beside finite vertices

Two tetrahedra glued so that their vertices `0` are ideal, with two truncation triangles forming a
torus, and their other vertices are finite.  Two loops of two steps generate the homology of that
torus, but the gluing is no one-cusped ideal triangulation.

## Main results

* `not_isOneCusped`: the gluing is not one-cusped.
* `isPeripheralCurve_firstLoop`, `isPeripheralCurve_secondLoop`, `generates_loops`: the two loops
  are peripheral simple closed curves that generate the homology of the torus.
-/

noncomputable section

namespace TuraevViro.GluedTetrahedra.ConedTorus

open Finset Equiv

/-- A permutation of the four vertices by its values and those of its inverse. -/
@[reducible] def ord (v w : Fin 4 → Fin 4) (h : ∀ i, w (v i) = i) (h' : ∀ i, v (w i) = i) :
    Perm (Fin 4) :=
  ⟨v, w, h, h'⟩

/-- The gluing maps, all fixing the vertex `0`. -/
@[reducible] def perm : Fin 4 → Perm (Fin 4) :=
  ![swap 2 3, swap 2 3, swap 1 3, swap 1 2]

/-- The side `f` of the first tetrahedron is glued to the side `f` of the second. -/
@[reducible] def side : Fin 4 × Bool ≃ Bool × Fin 4 := Equiv.prodComm _ _

/-- The gluing: the vertices `0` are ideal, the others finite. -/
abbrev gluing : GluedTetrahedra (GluedSpace side perm fun _ a => a = 0) where
  Tet := Bool
  Face := Fin 4
  side := side
  perm := perm
  perm_apex := by decide
  ideal _ a := a = 0
  ideal_perm := by decide
  homeo := Homeomorph.refl _

/-- It is no one-cusped ideal triangulation. -/
theorem not_isOneCusped : ¬gluing.IsOneCusped := fun h => absurd (h.1.1 false 1) (by decide)

/-- The loop through the sides in the faces `1` and `2`. -/
@[reducible] def firstLoop : gluing.CuspLoop where
  n := 1
  step := ![(false, ord ![0, 3, 2, 1] ![0, 3, 2, 1] (by decide) (by decide)),
    (true, ord ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide))]
  ideal_step := by decide +kernel
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- The loop through the sides in the faces `1` and `3`. -/
@[reducible] def secondLoop : gluing.CuspLoop where
  n := 1
  step := ![(false, ord ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide)),
    (true, ord ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide))]
  ideal_step := by decide +kernel
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- The flux with decidable equality of the tetrahedra. -/
theorem flux_eq (L : gluing.CuspLoop) :
    L.flux = fun t a b => ∑ i,
      ((if (L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 3 = b then (1 : ℤ) else 0) -
        if (L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 2 = b then 1 else 0) := by
  funext t a b
  simp only [CuspLoop.flux]
  congr!

/-- The corners of the torus lie at one vertex of its triangulation. -/
theorem vertexAt_eq (c c' : Fin 4) (hc : (0 : Fin 4) ≠ c) (hc' : (0 : Fin 4) ≠ c') :
    gluing.vertexAt ⟨(false, 0, c), hc⟩ = gluing.vertexAt ⟨(false, 0, c'), hc'⟩ := by
  have step : ∀ (f : Fin 4) (d : Fin 4) (h : (0 : Fin 4) ≠ d), f ≠ 0 → f ≠ d →
      gluing.vertexAt ⟨(false, 0, d), h⟩ = gluing.vertexAt
        ⟨(true, 0, perm f d), by revert f d; decide +kernel⟩ := fun f d h h0 hd =>
    Quot.sound ⟨f, rfl, Ne.symm h0, Ne.symm hd, by
      show ((true, 0, perm f d) : Bool × Fin 4 × Fin 4) = (true, perm f 0, perm f d)
      revert f d; decide +kernel⟩
  have h1 : gluing.vertexAt ⟨(false, 0, 1), by decide⟩ =
      gluing.vertexAt ⟨(false, 0, 2), by decide⟩ :=
    (step 2 1 (by decide) (by decide) (by decide)).trans
      (step 1 2 (by decide) (by decide) (by decide)).symm
  have h2 : gluing.vertexAt ⟨(false, 0, 2), by decide⟩ =
      gluing.vertexAt ⟨(false, 0, 3), by decide⟩ :=
    (step 3 2 (by decide) (by decide) (by decide)).trans
      (step 2 3 (by decide) (by decide) (by decide)).symm
  fin_cases c <;> fin_cases c' <;> first
    | exact absurd rfl hc
    | exact absurd rfl hc'
    | rfl
    | exact h1
    | exact h1.symm
    | exact h2
    | exact h2.symm
    | exact h1.trans h2
    | exact (h1.trans h2).symm

/-- A boundary has no flux on the torus at the first tetrahedron. -/
theorem boundary_apply {φ : Bool → Fin 4 → Fin 4 → ℤ} (h : φ ∈ gluing.peripheralBoundaries)
    (b : Fin 4) : φ false 0 b = 0 := by
  obtain ⟨u, rfl⟩ := h
  refine Finset.sum_eq_zero fun π hπ => ?_
  have h0 : π 0 = 0 := (Finset.mem_filter.1 hπ).2.2.1
  have h2 : (0 : Fin 4) ≠ π 2 := fun e => absurd (π.injective (h0.trans e)) (by decide)
  have h3 : (0 : Fin 4) ≠ π 3 := fun e => absurd (π.injective (h0.trans e)) (by decide)
  simp only [vertexWeight, dif_pos h2, dif_pos h3, vertexAt_eq _ _ h2 h3, sub_self]

/-- The first loop is a peripheral simple closed curve. -/
theorem isPeripheralCurve_firstLoop : firstLoop.IsPeripheralCurve := by
  obtain ⟨x, γ, hγ⟩ := firstLoop.exists_isRealization
  refine ⟨⟨x, γ, CuspLoop.isSimpleRealization_of_injective (by decide +kernel) hγ⟩, fun h => ?_⟩
  have := boundary_apply h 2
  revert this
  simp only [flux_eq]
  decide +kernel

/-- The second loop is a peripheral simple closed curve. -/
theorem isPeripheralCurve_secondLoop : secondLoop.IsPeripheralCurve := by
  obtain ⟨x, γ, hγ⟩ := secondLoop.exists_isRealization
  refine ⟨⟨x, γ, CuspLoop.isSimpleRealization_of_injective (by decide +kernel) hγ⟩, fun h => ?_⟩
  have := boundary_apply h 3
  revert this
  simp only [flux_eq]
  decide +kernel

/-- The two loops generate the homology of the torus. -/
theorem generates_loops : ∀ φ ∈ gluing.peripheralCycles, ∃ m n : ℤ,
    φ - (m • firstLoop.flux + n • secondLoop.flux) ∈ gluing.peripheralBoundaries := by
  rintro φ ⟨h1, h2, h3, h4⟩
  refine ⟨-φ false 0 2, -φ false 0 3, ?_⟩
  have key : φ = (-φ false 0 2) • firstLoop.flux + (-φ false 0 3) • secondLoop.flux := by
    have d := h2 false 0
    rw [Fin.sum_univ_four, h1] at d
    have g : ∀ b : Fin 4, b ≠ 0 → φ true 0 b = -φ false 0 b := fun b hb => by
      have := h3 b 0 hb.symm
      have e : perm b 0 = 0 := (show ∀ b : Fin 4, b ≠ 0 → perm b 0 = 0 by decide +kernel) b hb
      simpa [e] using this
    simp only [flux_eq]
    funext t a b
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ]
    cases t <;> fin_cases a <;> fin_cases b <;>
      simp +decide [h1, h4, g, Fin.ext_iff] <;> omega
  rw [← key, sub_self]
  exact zero_mem _

end TuraevViro.GluedTetrahedra.ConedTorus

end
