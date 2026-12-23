import Canon.MonopoleFloer.FloerComplex

/-!
# Homology with the action of `U` as a group

## Main results

* `FurtherProofs.MonopoleKnot.exists_polynomialHomology_addEquiv`: the action of the variable.
* `FurtherProofs.MonopoleKnot.nonempty_matrixModuleHomology_addEquiv`: the group of a complex.
-/

open HeegaardFloer Module MonopoleFloer Polynomial

namespace FurtherProofs.MonopoleKnot

section Endomorphism

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {U δ : End R M}

/-- Polynomials in an endomorphism preserve the submodules that it preserves. -/
theorem symm_smul_mem {N : Submodule R M} (h : ∀ x ∈ N, U x ∈ N) (P : R[X]) {v : AEval' U}
    (hv : (AEval'.of U).symm v ∈ N) : (AEval'.of U).symm (P • v) ∈ N :=
  (AEval.mem_mapSubmodule_apply R M U (p := ⟨N, h⟩)).1
    (Submodule.smul_mem _ P ((AEval.mem_mapSubmodule_apply R M U).2 hv))

/-- **The homology of an endomorphism as a module over polynomials** is the homology, on which the
variable acts as `U`, if `U` preserves cycles and boundaries. -/
theorem exists_polynomialHomology_addEquiv (h : ∀ x, δ x = 0 → δ (U x) = 0)
    (h' : ∀ x, ∃ y, U (δ x) = δ y) :
    ∃ e : (↥(LinearMap.ker δ) ⧸ (LinearMap.range δ).submoduleOf (LinearMap.ker δ)) ≃+
      polynomialHomology U δ, ∀ x (hx : δ x = 0), e (Submodule.Quotient.mk ⟨U x, h x hx⟩) =
        (X : R[X]) • e (Submodule.Quotient.mk ⟨x, hx⟩) := by
  have h1 : ∀ v, v ∈ stableCycles U δ ↔ (AEval'.of U).symm v ∈ LinearMap.ker δ := fun v =>
    ⟨fun hv => by simpa using hv 1, fun hv P => symm_smul_mem (N := LinearMap.ker δ) h P hv⟩
  have h2 : ∀ v, v ∈ Submodule.span R[X] (AEval'.of U '' (LinearMap.range δ : Set M)) ↔
      (AEval'.of U).symm v ∈ LinearMap.range δ := fun v => by
    refine ⟨fun hv => ?_, fun hv => Submodule.subset_span ⟨_, hv, by simp⟩⟩
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, hx, rfl⟩ := hv
      simpa using hx
    | zero => simp
    | add v w _ _ hv hw => simpa using add_mem hv hw
    | smul P v _ hv =>
      refine symm_smul_mem ?_ P hv
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := h' x
      exact ⟨y, hy.symm⟩
  let e : ↥(LinearMap.ker δ) ≃+ ↥(stableCycles U δ) :=
    { toFun := fun x => ⟨AEval'.of U x, (h1 _).2 (by simp)⟩
      invFun := fun v => ⟨(AEval'.of U).symm v, (h1 v).1 v.2⟩
      left_inv := fun x => by simp
      right_inv := fun v => by simp
      map_add' := fun v w => by simp }
  refine ⟨QuotientAddGroup.congr _ _ e (AddSubgroup.ext fun v => ⟨?_, fun hv => ?_⟩), fun x hx =>
    congrArg Submodule.Quotient.mk (Subtype.ext (AEval'.X_smul_of U x).symm)⟩
  · rintro ⟨x, hx, rfl⟩
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  · exact ⟨e.symm v, (h2 v).1 hv, e.apply_symm_apply v⟩

end Endomorphism

/-- **The homology with the action of `U` is the homology** if `U` preserves cycles and
boundaries. -/
theorem nonempty_matrixModuleHomology_addEquiv {R : Type*} [CommRing R] {G : Type*}
    {k v : G → G → R}
    (h : ∀ x, matrixEndomorphism k x = 0 → matrixEndomorphism k (matrixEndomorphism v x) = 0)
    (h' : ∀ x, ∃ y, matrixEndomorphism v (matrixEndomorphism k x) = matrixEndomorphism k y) :
    Nonempty (matrixModuleHomology k v ≃+ matrixHomology k) :=
  (exists_polynomialHomology_addEquiv h h').elim fun e _ => ⟨e.symm⟩

end FurtherProofs.MonopoleKnot
