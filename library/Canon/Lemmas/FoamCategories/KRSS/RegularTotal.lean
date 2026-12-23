import Canon.Lemmas.Soergel.HochschildOperators

/-!
# The regular bimodule with every variable in the base block

For the unknot as the closure of one strand, every variable of the cable lies in the base block,
so no variable is left for Hochschild cohomology. The Hochschild cohomology of a complex with
respect to no variables is the complex itself, in Hochschild degree zero; the polynomials modulo
all the variables are the coefficients.

## Main results

* `FoamCat.totalEmptyEquiv`: the cohomology with respect to no variables is the complex itself.
* `FoamCat.map_totalEmptyEquiv_hochschildPiece`: the equivalence respects the three degrees.
* `FoamCat.ker_constantCoeff_eq_iSup_range`: the polynomials without constant term are the span of
  the images of the variables.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex Soergel.TwistedAction

variable {k : Type} [CommRing k] {n : ℕ}

theorem koszulOn_empty (M : BimoduleComplex k n) : M.koszulOn (∅ : Finset (Fin n)) = 0 := by
  rw [koszulOn, Finset.sum_empty]

theorem eq_empty_subtype (I : {I : Finset (Fin n) // I ⊆ (∅ : Finset (Fin n))}) :
    I = ⟨∅, Finset.empty_subset _⟩ :=
  Subtype.ext (Finset.subset_empty.mp I.2)

/-- With respect to no variables the Hochschild cohomology of a complex is the complex. -/
def totalEmptyEquiv (M : BimoduleComplex k n) :
    M.HochschildTotal (∅ : Finset (Fin n)) ≃ₗ[k] M.carrier :=
  letI : Unique {I : Finset (Fin n) // I ⊆ (∅ : Finset (Fin n))} :=
    ⟨⟨⟨∅, Finset.empty_subset _⟩⟩, fun I => eq_empty_subtype I⟩
  (Submodule.quotEquivOfEqBot _ (by
      rw [BimoduleComplex.koszulBoundaries, koszulOn_empty, LinearMap.range_zero,
        Submodule.submoduleOf, Submodule.comap_bot, Submodule.ker_subtype])).trans
    ((LinearEquiv.ofTop _ (by rw [koszulOn_empty, LinearMap.ker_zero])).trans
      (LinearEquiv.funUnique {I : Finset (Fin n) // I ⊆ (∅ : Finset (Fin n))} k M.carrier))

/-- The equivalence carries the action of an endomorphism of the complex to the endomorphism. -/
theorem totalEmptyEquiv_hochschildEnd (M : BimoduleComplex k n) (f : M.biCentralizer)
    (z : M.HochschildTotal (∅ : Finset (Fin n))) :
    totalEmptyEquiv M (M.hochschildEnd ∅ f z) = (f : Module.End k M.carrier) (totalEmptyEquiv M z) := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
  rfl

/-- With respect to no variables the classes of Hochschild degree zero are those of the complex,
and there are no others. -/
theorem map_totalEmptyEquiv_hochschildPiece (M : BimoduleComplex k n) (a j b : ℤ) :
    (M.hochschildPiece (∅ : Finset (Fin n)) a j b).map (totalEmptyEquiv M).toLinearMap =
      if j = 0 then M.piece a b else ⊥ := by
  have hc : ((((⟨∅, Finset.empty_subset _⟩ :
      {I : Finset (Fin n) // I ⊆ (∅ : Finset (Fin n))})).1.card : ℕ) : ℤ) = 0 := rfl
  apply le_antisymm
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hv' := (M.mem_koszulPiece ∅).mp hv ⟨∅, Finset.empty_subset _⟩
    change v.1 ⟨∅, Finset.empty_subset _⟩ ∈ _
    split_ifs with hj
    · subst hj
      simpa using hv'.1
    · exact (Submodule.mem_bot k).mpr (hv'.2 (by rw [hc]; exact Ne.symm hj))
  · intro x hx
    refine ⟨Submodule.Quotient.mk ⟨fun _ => x,
      by rw [koszulOn_empty, LinearMap.ker_zero]; exact Submodule.mem_top⟩, ?_, rfl⟩
    refine ⟨_, (M.mem_koszulPiece ∅).mpr fun I => ?_, rfl⟩
    obtain rfl := eq_empty_subtype I
    rw [hc]
    split_ifs at hx with hj
    · subst hj
      exact ⟨by simpa using hx, fun h => absurd rfl h⟩
    · rw [Submodule.mem_bot] at hx
      exact ⟨by simp [hx], fun _ => hx⟩

/-- The polynomials without constant term are the sums of multiples of the variables. -/
theorem ker_constantCoeff_eq_iSup_range :
    (⨆ i : Fin n, LinearMap.range (LinearMap.mulLeft k (MvPolynomial.X i :
        MvPolynomial (Fin n) k))) =
      LinearMap.ker ((MvPolynomial.aeval fun _ : Fin n => (0 : k)).toLinearMap :
        MvPolynomial (Fin n) k →ₗ[k] k) := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rintro _ ⟨p, rfl⟩
    simp
  · intro p hp
    have key : ∀ p : MvPolynomial (Fin n) k,
        p - MvPolynomial.C (MvPolynomial.aeval (fun _ : Fin n => (0 : k)) p) ∈
          ⨆ i : Fin n, LinearMap.range (LinearMap.mulLeft k (MvPolynomial.X i :
            MvPolynomial (Fin n) k)) := fun p => by
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq =>
        rw [map_add, map_add, add_sub_add_comm]
        exact add_mem hp hq
      | mul_X p i _ =>
        refine Submodule.mem_iSup_of_mem i ⟨p, ?_⟩
        simp [mul_comm]
    have h := key p
    rwa [show MvPolynomial.aeval (fun _ : Fin n => (0 : k)) p = 0 from LinearMap.mem_ker.mp hp,
      map_zero, sub_zero] at h

end FoamCat
