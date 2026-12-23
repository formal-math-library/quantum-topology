import Canon.Published3.FactorizationHomology.DiskUnions

/-!
# The components of a disjoint union of disks

A disjoint union of finitely many copies of `ℝⁿ` has finitely many connected components.  They are
open, and each of them is homeomorphic to `ℝⁿ`.
-/

open Set

namespace Published3.IsDiskUnion

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

/-- Two points of a disjoint union of disks lie in the same component exactly if they lie in the
same disk. -/
theorem coe_eq_coe_iff {m : ℕ} (e : X ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) {x y : X} :
    (x : ConnectedComponents X) = y ↔ (e x).1 = (e y).1 := by
  refine ⟨fun h => congrArg (continuous_fst.comp e.continuous).connectedComponentsLift h,
    fun h => ?_⟩
  have h' : IsPreconnected (e ⁻¹' (Prod.mk (e x).1 '' univ)) :=
    e.isPreconnected_preimage.2 (isPreconnected_univ.image _ (by fun_prop))
  exact ConnectedComponents.coe_eq_coe'.2 (h'.subset_connectedComponent
    ⟨(e y).2, trivial, Prod.ext h rfl⟩ ⟨(e x).2, trivial, rfl⟩)

/-- There are finitely many components. -/
theorem finite_connectedComponents (h : IsDiskUnion n X) : Finite (ConnectedComponents X) := by
  obtain ⟨m, ⟨e⟩⟩ := h
  refine Finite.of_injective (continuous_fst.comp e.continuous).connectedComponentsLift fun c d =>
    ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
  exact (coe_eq_coe_iff e).2

/-- The components are open. -/
theorem isOpen_component (h : IsDiskUnion n X) (c : ConnectedComponents X) :
    IsOpen {x : X | (x : ConnectedComponents X) = c} := by
  obtain ⟨m, ⟨e⟩⟩ := h
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  simp only [coe_eq_coe_iff e]
  exact (isOpen_discrete {(e y).1}).preimage (continuous_fst.comp e.continuous)

/-- The components are disks. -/
theorem nonempty_homeomorph_component (h : IsDiskUnion n X) (c : ConnectedComponents X) :
    Nonempty ({x : X | (x : ConnectedComponents X) = c} ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨m, ⟨e⟩⟩ := h
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  exact ⟨{
    toFun x := (e x).2
    invFun v := ⟨e.symm ((e y).1, v), (coe_eq_coe_iff e).2 (by simp)⟩
    left_inv x := Subtype.ext ((congrArg (fun i => e.symm (i, (e x).2))
      ((coe_eq_coe_iff e).1 x.2).symm).trans (e.symm_apply_apply x.1))
    right_inv v := by simp }⟩

end Published3.IsDiskUnion
