/-
The crystal of an integrable highest weight module in the two parts of the library.
-/
import Canon.Crystal.HighestWeight
import Canon.Lemmas.Links2.Proofs.Crystal.CrystalBasis
import Canon.Lemmas.Links2.Proofs.QuantumGroup.HighestWeightModule
import Canon.Lemmas.Links2.Proofs.QuantumGroup.IntegrableModules

/-!
# The crystal `B(λ)` in the two parts of the library

For natural numbers `n i`, `Canon.QuantumGroup.highestWeightCrystalSet D n` is the set of the
non-zero classes of the vectors `f̃_{i₁} ⋯ f̃_{iᵣ} v_λ` in `L(λ) / q L(λ)`, for the module `V(λ)`
with `⟨h_i, λ⟩ = n i` that the proofs construct. The isomorphism
`Published2.Links.QuantumGroup.highestWeightModule` onto the official module `V(λ)` carries it to
the official crystal `B(λ)`, for every dominant weight `λ` of every weight lattice. This covers all
inputs, since all numbers `n i` belong to a dominant weight, by
`Published2.Links.QuantumGroup.exists_labels_eq`.

## Main definitions

* `Published2.Links.HighestWeightCrystal.reduction`: the isomorphism of the quotients
  `L(λ) / q L(λ)`.

## Main statements

* `Published2.Links.HighestWeightCrystal.highestWeightModule_kashiwaraF`: the operators `f̃_i`.
* `Published2.Links.HighestWeightCrystal.map_crystalLattice`: the lattices `L(λ)`.
* `Published2.Links.HighestWeightCrystal.image_crystalSet`: the crystals `B(λ)`.
-/

noncomputable section

namespace Published2.Links.HighestWeightCrystal

open _root_.QuantumGroup _root_.Published2.Links.QuantumGroup Crystals
open Canon.QuantumGroup (highestWeightModule_isIntegrable highestWeightCrystalLattice
  highestWeightCrystalSet highestWeightVector)
open Canon.CrystalLattice (Reduction reduce)
open scoped Pointwise

variable {I : Type*} {D : Canon.CartanDatum I} {P : Type*} [AddCommGroup P]
  (W : WeightLattice (cartanDatum D) P) (lam : P) (hlam : W.IsDominant lam)

/-- Kashiwara's operators `f̃_i` of `V(λ)` correspond. -/
theorem highestWeightModule_kashiwaraF (i : I)
    (v : Canon.QuantumGroup.HighestWeightModule D (IntegrableModule.labels W lam)) :
    highestWeightModule W lam hlam ((highestWeightModule_isIntegrable D _).kashiwaraF i v) =
      Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i (highestWeightModule W lam hlam v) := by
  rw [← IntegrableModule.kashiwaraF_rootLattice]
  exact IntegrableModules.map_kashiwaraF _ (highestWeightModule_smul W lam hlam) _ i v

/-- Kashiwara's operators `ẽ_i` of `V(λ)` correspond. -/
theorem highestWeightModule_kashiwaraE (i : I)
    (v : Canon.QuantumGroup.HighestWeightModule D (IntegrableModule.labels W lam)) :
    highestWeightModule W lam hlam ((highestWeightModule_isIntegrable D _).kashiwaraE i v) =
      Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i (highestWeightModule W lam hlam v) := by
  rw [← IntegrableModule.kashiwaraE_rootLattice]
  exact IntegrableModules.map_kashiwaraE _ (highestWeightModule_smul W lam hlam) _ i v

/-- The vectors `f̃_{i₁} ⋯ f̃_{iᵣ} v_λ` correspond. -/
theorem highestWeightModule_foldr_kashiwaraF (w : List I) :
    highestWeightModule W lam hlam (w.foldr
        (fun i => (highestWeightModule_isIntegrable D (IntegrableModule.labels W lam)).kashiwaraF i)
        (highestWeightVector D (IntegrableModule.labels W lam))) =
      (w.map (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam))).prod (IntegrableModule.vector W lam hlam) := by
  induction w with
  | nil => exact highestWeightModule_vector W lam hlam
  | cons i w ih =>
    rw [List.foldr_cons, List.map_cons, List.prod_cons, Module.End.mul_apply, ← ih]
    exact highestWeightModule_kashiwaraF W lam hlam i _

/-- **The crystal lattice `L(λ)`.** -/
theorem map_crystalLattice :
    (highestWeightCrystalLattice D (IntegrableModule.labels W lam)).map
        ((highestWeightModule W lam hlam).toLinearMap.restrictScalars Canon.regularAtZero) =
      latticeEquiv (IntegrableModule.crystalLattice W lam hlam) := by
  rw [highestWeightCrystalLattice, Canon.CrystalLattice.wordLattice, Submodule.map_span,
    IntegrableModule.crystalLattice, latticeEquiv_span, ← Set.range_comp]
  congr 2
  exact funext (highestWeightModule_foldr_kashiwaraF W lam hlam)

/-- The isomorphism of the two lattices `L(λ)`. -/
def latticeMap : highestWeightCrystalLattice D (IntegrableModule.labels W lam)
    ≃ₗ[Canon.regularAtZero] latticeEquiv (IntegrableModule.crystalLattice W lam hlam) :=
  ((highestWeightModule W lam hlam).restrictScalars Canon.regularAtZero).submoduleMap _ ≪≫ₗ
    LinearEquiv.ofEq _ _ (map_crystalLattice W lam hlam)

/-- The isomorphism of the two quotients `L(λ) / q L(λ)`. -/
def reduction : Reduction (highestWeightCrystalLattice D (IntegrableModule.labels W lam)) ≃+
    ↥(IntegrableModule.crystalLattice W lam hlam) ⧸
      Submodule.comap (IntegrableModule.crystalLattice W lam hlam).subtype
        ((RatFunc.X : RatFunc ℚ) • IntegrableModule.crystalLattice W lam hlam) :=
  (Submodule.Quotient.equiv _ _ (latticeMap W lam hlam) (by
      rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range])).toAddEquiv.trans
    (reductionEquiv _).symm

/-- The isomorphism of the quotients on the class of an element of `L(λ)`. -/
theorem reduction_reduce
    (x : highestWeightCrystalLattice D (IntegrableModule.labels W lam)) :
    reduction W lam hlam (reduce x) =
      Submodule.Quotient.mk ⟨highestWeightModule W lam hlam x, (latticeMap W lam hlam x).2⟩ := by
  rw [reduction, AddEquiv.trans_apply, AddEquiv.symm_apply_eq]
  rfl

/-- **The crystal `B(λ)`.** For every dominant weight `λ` of every weight lattice, the isomorphism
of the two versions of `L(λ) / q L(λ)` carries the set `Canon.QuantumGroup.highestWeightCrystalSet`
onto the official crystal `QuantumGroup.IntegrableModule.crystal`. -/
theorem image_crystalSet :
    reduction W lam hlam '' highestWeightCrystalSet D (IntegrableModule.labels W lam) =
      IntegrableModule.crystal W lam hlam := by
  ext b
  constructor
  · rintro ⟨_, ⟨h0, w, rfl⟩, rfl⟩
    exact ⟨(reduction W lam hlam).map_ne_zero_iff.2 h0, w, _,
      highestWeightModule_foldr_kashiwaraF W lam hlam w, (reduction_reduce W lam hlam _).symm⟩
  · rintro ⟨h0, w, x, hx, rfl⟩
    have h : reduction W lam hlam (reduce ⟨_, Canon.CrystalLattice.foldr_mem_wordLattice _ _ w⟩) =
        Submodule.Quotient.mk x :=
      (reduction_reduce W lam hlam _).trans (congrArg _ (Subtype.ext
        ((highestWeightModule_foldr_kashiwaraF W lam hlam w).trans hx.symm)))
    exact ⟨_, ⟨fun h1 => h0 (h.symm.trans ((congrArg _ h1).trans (map_zero _))), w, rfl⟩, h⟩

end Published2.Links.HighestWeightCrystal
