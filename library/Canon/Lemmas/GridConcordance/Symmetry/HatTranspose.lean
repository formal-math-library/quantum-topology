/-
The hat complex of the transpose of a grid diagram.
-/
import Canon.Lemmas.Grid.SymmetryFiltered
import Canon.Lemmas.GridConcordance.Hat.Basis
import Canon.Lemmas.Grid.Transpose

/-!
# The hat complex of the transpose

The reflection of a grid diagram in its diagonal carries `Ĉ(G)`, with the variable of the column
`i` set to zero, isomorphically onto `Ĉ` of the transpose with the variable of the column `G.O i`
set to zero, matching differentials, Maslov gradings and levels.  As the transpose presents the
reverse, this is the invariance of the filtered complex under reversal of the orientation.

## Main results

* `GridConcordance.exists_hatEquiv_transpose`: the isomorphism.
-/

open MvPolynomial Grid

namespace GridConcordance

variable {n : ℕ}

/-- **The reflection in the diagonal on `Ĉ`.**  `Ĉ(G)` at the column `i` and `Ĉ` of the transpose
at the column `G.O i` are isomorphic by a map that commutes with the differentials and carries
each Maslov piece and each level onto the one of the same index. -/
theorem exists_hatEquiv_transpose (G : Diagram n) (i : Fin n) :
    ∃ Φ : ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸
          Diagram.IsHatTau.varMultiples n i) ≃ₗ[ZMod 2]
        ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸
          Diagram.IsHatTau.varMultiples n (G.O i)),
      (∀ v, Φ (Diagram.IsHatTau.differential G i v) =
        Diagram.IsHatTau.differential G.transpose (G.O i) (Φ v)) ∧
      (∀ d v, Φ v ∈ hatGrading G.transpose (G.O i) d ↔ v ∈ hatGrading G i d) ∧
      ∀ m v, Φ v ∈ hatFiltration G.transpose (G.O i) m ↔ v ∈ hatFiltration G i m := by
  obtain ⟨A⟩ := Grid.nonempty_signAssignment n
  obtain ⟨Φ, hs, hd, hM, hA⟩ := Diagram.exists_linearEquiv_of_inv (ZMod 2) (G := G)
    (G' := G.transpose) rfl rfl A A
  have hA' : ∀ (m : ℤ) v,
      Φ v ∈ G.transpose.alexanderFiltration (ZMod 2) (fun _ => (m : ℚ)) ↔
        v ∈ G.alexanderFiltration (ZMod 2) fun _ => (m : ℚ) := fun m => hA _ _ fun _ => rfl
  have hX : ∀ v, Φ ((X i : MvPolynomial (Fin n) (ZMod 2)) • v) =
      (X (G.O i) : MvPolynomial (Fin n) (ZMod 2)) • Φ v := fun v => by
    rw [hs, negVars_X, map_neg, rename_X, neg_smul]
    exact ZModModule.neg_eq_self _
  have hmap : ((Diagram.IsHatTau.varMultiples n i).restrictScalars (ZMod 2)).map
      (Φ : _ →ₗ[ZMod 2] _) =
        (Diagram.IsHatTau.varMultiples n (G.O i)).restrictScalars (ZMod 2) := by
    ext w
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨Φ v, (hX v).symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨_, ⟨Φ.symm v, rfl⟩, (hX _).trans (by rw [Φ.apply_symm_apply]; rfl)⟩
  have key : ∀ (P P' : Set (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))),
      (∀ v, Φ v ∈ P' ↔ v ∈ P) → ∀ v,
        ((Diagram.IsHatTau.varMultiples n (G.O i)).mkQ (Φ v) ∈
            (Diagram.IsHatTau.varMultiples n (G.O i)).mkQ '' P' ↔
          (Diagram.IsHatTau.varMultiples n i).mkQ v ∈
            (Diagram.IsHatTau.varMultiples n i).mkQ '' P) := by
    intro P P' hP v
    constructor
    · rintro ⟨w, hw, hwv⟩
      refine ⟨Φ.symm w, (hP _).1 (by rwa [Φ.apply_symm_apply]), (Submodule.Quotient.eq _).2 ?_⟩
      have h2 : w - Φ v ∈ Diagram.IsHatTau.varMultiples n (G.O i) :=
        (Submodule.Quotient.eq _).1 hwv
      rw [← Submodule.restrictScalars_mem (ZMod 2), ← hmap] at h2
      obtain ⟨u, hu, hu'⟩ := h2
      have hu2 : u = Φ.symm w - v := by
        rw [← Φ.symm_apply_apply v, ← map_sub, ← hu']
        exact (Φ.symm_apply_apply u).symm
      rw [← hu2]
      exact hu
    · rintro ⟨w, hw, hwv⟩
      refine ⟨Φ w, (hP w).2 hw, (Submodule.Quotient.eq _).2 ?_⟩
      rw [← map_sub, ← Submodule.restrictScalars_mem (ZMod 2), ← hmap]
      exact Submodule.mem_map_of_mem ((Submodule.Quotient.eq _).1 hwv)
  refine ⟨(Submodule.Quotient.restrictScalarsEquiv (ZMod 2) _).symm ≪≫ₗ
    (Submodule.Quotient.equiv _ _ Φ hmap ≪≫ₗ
      Submodule.Quotient.restrictScalarsEquiv (ZMod 2) _), fun q => ?_, fun d q => ?_,
    fun m q => ?_⟩
  · obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [differential_mkQ]
    refine Eq.trans ?_ (differential_mkQ G.transpose (G.O i) (Φ v)).symm
    change (Diagram.IsHatTau.varMultiples n (G.O i)).mkQ
      (Φ (G.differential (ZMod 2) (fun _ => 1) v)) = _
    rw [G.differential_eq_of_two_eq_zero rfl (fun _ => 1) A.sign,
      G.transpose.differential_eq_of_two_eq_zero rfl (fun _ => 1) A.sign, hd]
  · obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
    exact key _ _ (hM d) v
  · obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
    exact key _ _ (hA' m) v

end GridConcordance
