/-
Koszul factorizations with a unit among their entries.
-/
import Canon.Lemmas.FoamCategories.Comparison.LiftFunctor

/-!
# Contractible Koszul factorizations

Contraction with the dual of the basis vector of a row, followed by the differential and preceded
by it, gives the raising entry of that row.  So a factorization with a unit among its raising
entries is contractible, and its homology modulo any ideal is zero.

## Main results

* `FoamCat.Koszul.contract_differential_add`: the identity.
* `FoamCat.Koszul.Stabilisation.subsingleton_homology`: the homology vanishes.
-/

noncomputable section

namespace FoamCat.Koszul

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Contractions anticommute with the lowering part. -/
theorem contract_lowering_add (b : Fin m → R) (r : Fin m) (x : Finset (Fin m) →₀ R) :
    contract r (lowering b x) + lowering b (contract r x) = 0 := by
  classical
  have hsingle : ∀ y, lowering (Pi.single r (1 : R)) y = contract r y := fun y => by
    simp [lowering, Pi.single_apply, ite_smul]
  have hadd : ∀ y, lowering (b + Pi.single r (1 : R)) y = lowering b y + contract r y := fun y => by
    rw [← hsingle, lowering, lowering, lowering]
    simp [add_smul, Finset.sum_add_distrib]
  have h := lowering_lowering (b + Pi.single r (1 : R)) x
  have h₁ := lowering_lowering (Pi.single r (1 : R)) x
  simp only [hsingle] at h₁
  simp only [hadd, map_add, lowering_lowering b x, h₁, zero_add, add_zero] at h
  exact (add_comm _ _).trans h

/-- **Contraction at a row is a homotopy from its raising entry to zero.** -/
theorem contract_differential_add (a b : Fin m → R) (r : Fin m) (x : Finset (Fin m) →₀ R) :
    contract r (differential a b x) + differential a b (contract r x) = a r • x := by
  rw [differential_eq, LinearMap.add_apply, LinearMap.add_apply, map_add,
    add_add_add_comm, contract_lowering_add, add_zero]
  simp only [raising, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    ← Finset.sum_add_distrib, ← smul_add]
  rw [Finset.sum_eq_single r, contract_wedge_add]
  · intro s _ hs
    rw [contract_wedge_of_ne (r := s) (s := r) (Ne.symm hs), smul_zero]
  · simp

namespace Stabilisation

variable {w : R} (C : Stabilisation w) (J : Ideal R)

/-- **A unit among the raising entries kills the homology.** -/
theorem subsingleton_homology {r : Fin C.rows} (hu : IsUnit (C.left r)) :
    Subsingleton (C.homology J) := by
  obtain ⟨u, hu⟩ := hu
  let h : C.Space →ₗ[R] C.Space :=
    ((↑u⁻¹ : C.P) • Koszul.contract r).restrictScalars R
  have hh : ∀ x, h (C.d x) + C.d (h x) = x := fun x => by
    simp only [h, d, LinearMap.restrictScalars_apply, LinearMap.smul_apply, map_smul, ← smul_add,
      contract_differential_add, ← hu, smul_smul, Units.inv_mul, one_smul]
  refine subsingleton_of_forall_eq 0 fun q => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨Submodule.Quotient.mk (h x), ?_⟩
  have hx : C.d x ∈ J • (⊤ : Submodule R C.Space) := (Submodule.Quotient.mk_eq_zero _).1 hz
  have hx' : h (C.d x) ∈ J • (⊤ : Submodule R C.Space) :=
    Submodule.smul_top_le_comap_smul_top J h hx
  simp only [Submodule.mapQ_apply, Submodule.subtype_apply]
  rw [Submodule.Quotient.eq]
  conv =>
    arg 2
    rw [show C.d (h x) - x = -h (C.d x) by
      nth_rw 2 [← hh x]
      abel]
  exact neg_mem hx'

end Stabilisation

end FoamCat.Koszul

end
