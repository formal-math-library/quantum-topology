/-
Peripheral curves, shapes and flattenings of a triangulation with other quad types.
-/
import Canon.KnotResurgence.TriangulationDatum
import Canon.Lemmas.KnotResurgence.FigureEightQuads

/-!
# Changing the quad types of a triangulation

An even renumbering of the vertices of each tetrahedron that fixes the first vertex turns the three
pairs of opposite edges.  The space, its cusp tori and the curves on them stay, and the shapes
become other parameters of the same tetrahedra.

## Main results

* `FurtherTheory.QuadType.isPeripheralCurve_relabel`: peripheral simple closed curves stay so.
* `FurtherTheory.QuadType.isMeridianLoop_relabel`: meridian loops stay meridian loops.
* `FurtherTheory.QuadType.isCompleteShape_turn`: the turned shapes are complete.
* `FurtherTheory.QuadType.isCombinatorialFlattening_turn`: so are the turned flattenings.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra UpperHalfSpace
open TuraevViro.GluedTetrahedra.FigureEightQuads (shift shift_spec)
open scoped Manifold

namespace FurtherTheory.QuadType

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {σ : T.Tet → Perm (Fin 4)}

/-- A point has the same place in the space after a renumbering. -/
theorem homeo_relabel {t : T.Tet} {p : truncatedTetrahedron (T.ideal t)}
    {q : truncatedTetrahedron ((T.relabel 1 σ).ideal t)} (h : ∀ a, q.1 (σ t a) = p.1 a) :
    (T.relabel 1 σ).homeo (Quot.mk _ ⟨t, q⟩) = T.homeo (Quot.mk _ ⟨t, p⟩) := by
  show T.homeo ((T.relabelHomeo 1 σ).symm (Quot.mk _ _)) = _
  refine congrArg T.homeo ((Homeomorph.symm_apply_eq _).2 ?_)
  refine congrArg (Quot.mk _) (Sigma.subtype_ext rfl (funext fun c => ?_))
  obtain ⟨d, rfl⟩ := (σ t).surjective c
  show q.1 (σ t d) = p.1 ((σ t).symm (σ t d))
  rw [h, Equiv.symm_apply_apply]

/-- A simple curve of a loop is one of the renumbered loop. -/
theorem isSimpleRealization_relabel {L : T.CuspLoop} {x : M} {γ : Path x x}
    (h : L.IsSimpleRealization γ) : (L.relabel 1 σ).IsSimpleRealization γ := by
  obtain ⟨hi, a, b, hab⟩ := h
  refine ⟨hi, a, b, fun i s => (hab i s).trans (homeo_relabel fun c => ?_).symm⟩
  simp [CuspLoop.chordPoint, Perm.mul_def]

/-- A peripheral simple closed curve stays one under even renumberings. -/
theorem isPeripheralCurve_relabel (hσ : ∀ t, Perm.sign (σ t) = 1) {L : T.CuspLoop}
    (h : L.IsPeripheralCurve) : (L.relabel 1 σ).IsPeripheralCurve := by
  obtain ⟨⟨x, γ, hγ⟩, hL⟩ := h
  refine ⟨⟨x, γ, isSimpleRealization_relabel hγ⟩, fun h => hL ?_⟩
  have := mem_peripheralBoundaries_of_relabel hσ h
  exact (funext fun t => funext fun a => funext fun b => CuspLoop.flux_relabel (e := 1) t a b :
    (fun t a b => (L.relabel 1 σ).flux ((1 : Perm T.Tet) t) (σ t a) (σ t b)) = L.flux) ▸ this

/-- A meridian loop stays one. -/
theorem isMeridianLoop_relabel
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {N : Knot.Tube K}
    {T : GluedTetrahedra ↥N.exterior} {σ : T.Tet → Perm (Fin 4)} {L : T.CuspLoop}
    (h : N.IsMeridianLoop T L) : N.IsMeridianLoop (T.relabel 1 σ) (L.relabel 1 σ) :=
  let ⟨x, γ, hγ, hw⟩ := h
  ⟨x, γ, isSimpleRealization_relabel hγ, hw⟩

/-- Every loop of a renumbered triangulation is a renumbered loop. -/
theorem exists_relabel_eq (L' : (T.relabel 1 σ).CuspLoop) :
    ∃ L : T.CuspLoop, L.relabel 1 σ = L' := by
  obtain ⟨n, step, hi, ht, hv⟩ := L'
  have key (t : T.Tet) (b : Fin 4) : (T.relabel 1 σ).neighbourSide t b =
      ((T.neighbourSide t ((σ t)⁻¹ b)).1,
        σ (T.neighbourSide t ((σ t)⁻¹ b)).1 (T.neighbourSide t ((σ t)⁻¹ b)).2) := by
    simpa using neighbourSide_relabel (e := 1) (σ := σ) t ((σ t)⁻¹ b)
  have key' (t : T.Tet) (b : Fin 4) : (T.relabel 1 σ).gluingPerm t b =
      σ (T.neighbourSide t ((σ t)⁻¹ b)).1 * T.gluingPerm t ((σ t)⁻¹ b) * (σ t)⁻¹ := by
    simpa using gluingPerm_relabel (e := 1) (σ := σ) t ((σ t)⁻¹ b)
  have h1 (i : Fin (n + 1)) := (congrArg Prod.fst ((ht i).trans (key _ _)) :
    (step (i + 1)).1 = (T.neighbourSide (step i).1 ((σ (step i).1)⁻¹ ((step i).2 3))).1)
  refine ⟨⟨n, fun i => ((step i).1, (σ (step i).1)⁻¹ * (step i).2), hi, fun i => ?_,
    fun i => ?_⟩, ?_⟩
  · have := congrArg Prod.snd ((ht i).trans (key _ _))
    refine Prod.ext (h1 i) ?_
    simp only [Perm.mul_apply, Perm.inv_eq_iff_eq]
    rw [h1 i]
    exact this
  · have := (hv i).trans (congrArg (· ((step i).2 0)) (key' _ _))
    simp only [Perm.mul_apply, Perm.inv_eq_iff_eq] at this ⊢
    rw [h1 i]
    exact this
  · simp [CuspLoop.relabel]

/-- The parameters of a turned shape are those of the shape, turned. -/
theorem edgeParameters_turn {z : ℂ} (h : z ≠ 0 ∧ z ≠ 1) (k j : Fin 3) :
    edgeParameters (edgeParameters z k) j = edgeParameters z (j + k) := by
  have h0 := h.1
  have h1 : 1 - z ≠ 0 := sub_ne_zero.2 h.2.symm
  have e : (1 - (1 - z)⁻¹) * (1 - z⁻¹) = 1 := by field_simp; ring
  fin_cases k <;> fin_cases j <;> simp [edgeParameters]
  · exact inv_eq_of_mul_eq_one_right e
  · rw [inv_eq_of_mul_eq_one_left e, sub_sub_cancel]

/-- A turned shape is not degenerate. -/
theorem edgeParameters_ne {z : ℂ} (h : z ≠ 0 ∧ z ≠ 1) (k : Fin 3) :
    edgeParameters z k ≠ 0 ∧ edgeParameters z k ≠ 1 := by
  have h0 := h.1
  have h1 : 1 - z ≠ 0 := sub_ne_zero.2 h.2.symm
  fin_cases k
  · exact h
  · simpa [edgeParameters, h1] using h0
  · simpa [edgeParameters, sub_eq_zero, eq_comm (a := (1 : ℂ)), h0] using h.2

variable (k : T.Tet → Fin 3)

/-- The incidence numbers with the quad types turned by `k`. -/
theorem edgeCount_turn (e : T.Edge) (t : T.Tet) (j : Fin 3) :
    (T.relabel 1 fun t => shift (k t)).edgeCount (T.relabelEdge 1 _ e) t j =
      T.edgeCount e t (j + k t) := by
  have h := incidence_relabel (T := T) (e := 1) (σ := fun t => shift (k t)) e t (j + k t)
  rw [(shift_spec (k t)).2, add_sub_cancel_right] at h
  exact Nat.cast_injective h

/-- The corner counts with the quad types turned by `k`. -/
theorem cornerCount_turn (L : T.CuspLoop) (t : T.Tet) (j : Fin 3) :
    (L.relabel 1 fun t => shift (k t)).cornerCount t j = L.cornerCount t (j + k t) := by
  rw [← L.cornerCount_relabel (e := 1) (σ := fun t => shift (k t))
    (fun t => (shift_spec (k t)).1) t (j + k t), (shift_spec (k t)).2, add_sub_cancel_right]
  rfl

/-- Even renumberings keep orientations. -/
theorem isOrientedIdeal_relabel (hσ : ∀ t, Perm.sign (σ t) = 1) (h : T.IsOrientedIdeal) :
    (T.relabel 1 σ).IsOrientedIdeal :=
  ⟨fun _ _ => h.1 _ _, fun f => by
    show Perm.sign (σ _ * T.perm f * (σ _)⁻¹) = -1
    simp [hσ, h.2 f]⟩

variable {k}

/-- The turned shapes of complete shapes are complete. -/
theorem isCompleteShape_turn {z : T.Tet → ℂ} (h : T.IsCompleteShape z) :
    (T.relabel 1 fun t => shift (k t)).IsCompleteShape fun t => edgeParameters (z t) (k t) := by
  obtain ⟨ho, hz, he, hL⟩ := h
  refine ⟨isOrientedIdeal_relabel (fun t => (shift_spec (k t)).1) ho,
    fun t => edgeParameters_ne (hz t) _, fun e' => ?_, fun L' => ?_⟩
  · obtain ⟨e, rfl⟩ := (T.relabelEdge 1 _).surjective e'
    refine Eq.trans (prod_congr rfl fun t _ => ?_) (he e)
    simp only [edgeCount_turn, edgeParameters_turn (hz t)]
    exact Equiv.prod_comp (Equiv.addRight (k t)) fun j => edgeParameters (z t) j ^ T.edgeCount e t j
  · obtain ⟨L, rfl⟩ := exists_relabel_eq L'
    refine Eq.trans (prod_congr rfl fun t _ => ?_) (hL L)
    simp only [cornerCount_turn, edgeParameters_turn (hz t)]
    exact Equiv.prod_comp (Equiv.addRight (k t)) fun j => edgeParameters (z t) j ^ L.cornerCount t j

/-- A turned flattening is a flattening. -/
theorem isCombinatorialFlattening_turn {L : T.CuspLoop} {F : T.Tet → Fin 3 → ℤ}
    (h : T.IsCombinatorialFlattening L F) :
    (T.relabel 1 fun t => shift (k t)).IsCombinatorialFlattening
      (L.relabel 1 fun t => shift (k t)) fun t j => F t (j + k t) := by
  obtain ⟨ho, h1, he, hL⟩ := h
  refine ⟨isOrientedIdeal_relabel (fun t => (shift_spec (k t)).1) ho,
    fun t => (Equiv.sum_comp (Equiv.addRight (k t)) (F t)).trans (h1 t), fun e' => ?_, ?_⟩
  · obtain ⟨e, rfl⟩ := (T.relabelEdge 1 _).surjective e'
    refine Eq.trans (sum_congr rfl fun t _ => ?_) (he e)
    simp only [edgeCount_turn]
    exact Equiv.sum_comp (Equiv.addRight (k t)) fun j => (T.edgeCount e t j : ℤ) * F t j
  · refine Eq.trans (sum_congr rfl fun t _ => ?_) hL
    simp only [cornerCount_turn]
    exact Equiv.sum_comp (Equiv.addRight (k t)) fun j => L.cornerCount t j * F t j

end FurtherTheory.QuadType

end
