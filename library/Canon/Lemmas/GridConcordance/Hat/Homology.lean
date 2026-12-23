/-
The homology of the hat complex of a grid diagram.
-/
import Canon.Lemmas.Grid.Concordance.Endpoints
import Canon.Lemmas.GridConcordance.Hat.Basis

/-!
# The homology of `Ĉ(G)`

With the filtration forgotten every cycle of `Ĉ(G)` is homologous to a multiple of one cycle of
Maslov grading zero, and the coefficient at the state of the upper left corners of the `O`s
detects the class.

## Main definitions

* `GridConcordance.hatAugmentation G i`: this coefficient, on `Ĉ(G)`.

## Main results

* `GridConcordance.exists_cycle_hatAugmentation_eq_one`: a cycle of grading zero with value one.
* `GridConcordance.exists_differential_eq_iff`: a cycle bounds exactly if its value is zero.
-/

open Module MvPolynomial Grid

namespace GridConcordance

variable {m : ℕ} (G : Diagram (m + 2)) (i : Fin (m + 2))

/-- The functional on `Ĉ(G)` given by the coefficient at the top state. -/
noncomputable def hatAugmentation :
    ((Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)) ⧸
      Diagram.IsHatTau.varMultiples (m + 2) i) →ₗ[ZMod 2] ZMod 2 :=
  (hatBasis i).coord ⟨(G.topState, 0), rfl⟩

/-- On classes the functional is the coefficient at the top state. -/
theorem hatAugmentation_mkQ
    (c : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)) :
    hatAugmentation G i ((Diagram.IsHatTau.varMultiples (m + 2) i).mkQ c) = G.topCoeff c := by
  rw [hatAugmentation, Basis.coord_apply, hatBasis_repr_mkQ, Diagram.topCoeff_apply,
    constantCoeff_eq]
  congr 1
  ext j
  rfl

/-- The functional at the top state kills boundaries. -/
theorem hatAugmentation_differential
    (q : (Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)) ⧸
      Diagram.IsHatTau.varMultiples (m + 2) i) :
    hatAugmentation G i (Diagram.IsHatTau.differential G i q) = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [differential_mkQ, hatAugmentation_mkQ, Diagram.topCoeff_differential]

/-- Some cycle of `Ĉ(G)` of grading zero has the value one. -/
theorem exists_cycle_hatAugmentation_eq_one :
    ∃ z ∈ hatGrading G i 0,
      Diagram.IsHatTau.differential G i z = 0 ∧ hatAugmentation G i z = 1 := by
  obtain ⟨z, hz, hdz, hz1⟩ := G.exists_cycle_topCoeff_eq_one
  refine ⟨_, ⟨z, hz, rfl⟩, ?_, ?_⟩
  · rw [LinearMap.restrictScalars_apply, differential_mkQ, hdz, map_zero]
  · rw [LinearMap.restrictScalars_apply, hatAugmentation_mkQ, hz1]

/-- **A cycle of `Ĉ(G)` bounds exactly if its coefficient at the top state is zero.** -/
theorem exists_differential_eq_iff
    {q : (Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)) ⧸
      Diagram.IsHatTau.varMultiples (m + 2) i}
    (hq : Diagram.IsHatTau.differential G i q = 0) :
    (∃ b, Diagram.IsHatTau.differential G i b = q) ↔ hatAugmentation G i q = 0 := by
  refine ⟨fun ⟨b, hb⟩ => hb ▸ hatAugmentation_differential G i b, fun h => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [hatAugmentation_mkQ] at h
  rw [differential_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨f, hf⟩ := hq
  by_contra hne
  refine one_ne_zero ((G.topCoeff_eq_one_of_hatClass i hf.symm fun e g he => hne ?_).symm.trans h)
  refine ⟨(Diagram.IsHatTau.varMultiples (m + 2) i).mkQ e, ?_⟩
  rw [differential_mkQ, eq_comm, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact ⟨g, he.symm⟩

end GridConcordance
