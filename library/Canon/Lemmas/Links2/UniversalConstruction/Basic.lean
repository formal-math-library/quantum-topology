import Canon.Published2.UniversalConstruction

/-!
# Vectors of the universal construction

The vectors of the states span the state space of the universal construction, and the linear forms of the
tests separate its points.
-/

namespace Published2.UniversalConstruction

variable {X Y k M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {z : X → Y → k}

/-- The linear form of a test has the given value at the vector of a state. -/
@[simp]
theorem evaluate_vector (x : X) (y : Y) : evaluate z y (vector z x) = z x y :=
  ((kernel z).liftQ_apply ..).trans (by rw [Finsupp.linearCombination_single, one_smul])

/-- A vector that every test sends to zero is zero. -/
theorem eq_zero_of_forall_evaluate {v : Space z} (h : ∀ y, evaluate z y v = 0) : v = 0 := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (kernel z) v
  exact (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.mem_iInf _).2 h)

/-- Two linear maps that agree on the vectors of the states are equal. -/
theorem hom_ext {f g : Space z →ₗ[k] M} (h : ∀ x, f (vector z x) = g (vector z x)) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun x => LinearMap.ext_ring (h x))

end Published2.UniversalConstruction
