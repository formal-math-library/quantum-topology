/-
Exterior multiplications and contractions as a Clifford system.
-/
import Canon.Lemmas.FoamCategories.Comparison.Contraction
import Canon.Lemmas.FoamCategories.Comparison.Twist

/-!
# Koszul factorizations as Clifford systems

* `FoamCat.Koszul.isCliffordSystem`: exterior multiplications and contractions satisfy the
  relations.
* `FoamCat.Koszul.sum_smul_generator`: the differential is the operator of the entries.
-/

namespace FoamCat.Koszul

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The exterior multiplication or the contraction by a basis vector. -/
noncomputable def generator (z : Fin m ⊕ Fin m) : Module.End R (Finset (Fin m) →₀ R) :=
  Sum.elim wedge contract z

/-- Exterior multiplications square to zero and anticommute among themselves. -/
theorem wedge_wedge_add (r s : Fin m) (x : Finset (Fin m) →₀ R) :
    wedge r (wedge r x) = 0 ∧ wedge r (wedge s x) + wedge s (wedge r x) = 0 := by
  have key : ∀ a : Fin m → R, ∀ y, raising a (raising a y) = 0 := fun a y => by
    have h : differential a (0 : Fin m → R) (differential a 0 y) = (∑ t, a t * 0) • y :=
      linearCombination_linearCombination a 0 y
    simpa [differential_eq, lowering] using h
  have hsingle : ∀ (t : Fin m) (y : Finset (Fin m) →₀ R), raising (Pi.single t (1 : R)) y = wedge t y := fun t y => by
    simp [raising, Pi.single_apply, ite_smul]
  have hsq : ∀ (t : Fin m) (y : Finset (Fin m) →₀ R), wedge t (wedge t y) = 0 := fun t y => by
    simpa [hsingle] using key (Pi.single t (1 : R)) y
  have hadd : ∀ y : Finset (Fin m) →₀ R,
      raising (Pi.single r (1 : R) + Pi.single s 1) y = wedge r y + wedge s y :=
    fun y => by
      rw [← hsingle, ← hsingle, raising, raising, raising]
      simp [add_smul, Finset.sum_add_distrib]
  have h := key (Pi.single r (1 : R) + Pi.single s 1) x
  rw [hadd, hadd, map_add, map_add, hsq, hsq, zero_add, add_zero] at h
  exact ⟨hsq r x, h⟩

/-- Contractions square to zero and anticommute among themselves. -/
theorem contract_contract_add (r s : Fin m) (x : Finset (Fin m) →₀ R) :
    contract r (contract r x) = 0 ∧ contract r (contract s x) + contract s (contract r x) = 0 := by
  have hsingle : ∀ (t : Fin m) (y : Finset (Fin m) →₀ R), lowering (Pi.single t (1 : R)) y = contract t y := fun t y => by
    simp [lowering, Pi.single_apply, ite_smul]
  exact ⟨by simpa [hsingle] using lowering_lowering (Pi.single r (1 : R)) x,
    by simpa [hsingle] using contract_lowering_add (Pi.single s (1 : R)) r x⟩

/-- **Exterior multiplications and contractions form a Clifford system.** -/
theorem isCliffordSystem : IsCliffordSystem (generator : Fin m ⊕ Fin m → Module.End R _) where
  anticomm x y := by
    refine LinearMap.ext fun v => ?_
    rcases x with r | r <;> rcases y with s | s <;>
      simp only [generator, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr,
        LinearMap.add_apply, Module.End.mul_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        if_false, LinearMap.zero_apply]
    · exact (wedge_wedge_add r s v).2
    · by_cases h : s = r
      · subst h
        simpa [add_comm] using contract_wedge_add s v
      · simpa [h, add_comm] using contract_wedge_of_ne (r := r) h v
    · by_cases h : s = r
      · subst h
        simpa using contract_wedge_add s v
      · simpa [h] using contract_wedge_of_ne (r := s) (Ne.symm h) v
    · exact (contract_contract_add r s v).2
  sq x := by
    refine LinearMap.ext fun v => ?_
    rcases x with r | r
    · exact (wedge_wedge_add r r v).1
    · exact (contract_contract_add r r v).1

/-- The differential is the operator of its entries. -/
theorem sum_smul_generator (f : Fin m ⊕ Fin m → R) :
    ∑ z, f z • generator z = differential (fun r => f (Sum.inl r)) fun r => f (Sum.inr r) := by
  rw [differential_eq, Fintype.sum_sum_type]
  rfl

end FoamCat.Koszul
