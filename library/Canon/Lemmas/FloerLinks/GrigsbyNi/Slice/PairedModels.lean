/-
Cyclic and vanishing homology through models of families with pairs.
-/
import Canon.Lemmas.Dowlin.PairChain
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FamilyModels
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.WingedContractible

/-!
# Homology through models with pairs

If a family is a model of a piece up to pairs of scalars, the homology of its constant terms
extended by the pairs is that of the piece: cyclic homology passes on
(`Dowlin.Family.MapsInto.exists_cyclic_of_hasPairsHomology`), and so does a contracting homotopy
(`Dowlin.Family.MapsInto.exists_contractingHomotopy`).

## Main results

* `Dowlin.Family.MapsInto.exists_cyclic_of_hasPairsHomology`,
  `Dowlin.Family.MapsInto.exists_contractingHomotopy`.
-/

open MvPolynomial LinearMap Matrix Function

namespace Grid

/-- The weighted boundary is its matrix acting on functions of the states. -/
theorem nonempty_equivalence_weightedMatrix {R : Type*} [CommRing R] {n : ℕ}
    (S : SignAssignment n) (w : Fin n × Fin n → R) :
    Nonempty (LinearMap.HomotopyEquivalence (weightedBoundary S w)
      (weightedMatrix S w).vecMulLinear) := by
  let u := Finsupp.linearEquivFunOnFinite R R (Equiv.Perm (Fin n))
  have hu : ∀ v, (weightedMatrix S w).vecMulLinear (u v) = u (weightedBoundary S w v) := fun v => by
    funext y
    rw [vecMulLinear_apply, vecMul_weightedMatrix,
      show Finsupp.equivFunOnFinite.symm (u v) = v from Finsupp.equivFunOnFinite.symm_apply_apply v]
    rfl
  exact ⟨{
    toMap := u.toLinearMap
    invMap := u.symm.toLinearMap
    homotopy := 0
    homotopy' := 0
    toMap_comm := hu
    invMap_comm := fun v => u.injective (by
      simp only [LinearEquiv.coe_coe, ← hu, LinearEquiv.apply_symm_apply])
    invMap_toMap := fun v => by simp
    toMap_invMap := fun v => by simp }⟩

end Grid

namespace Dowlin

/-- The extension of a matrix by a pair is the block matrix of the pair. -/
theorem nonempty_equivalence_fromBlocks {R : Type*} [CommRing R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι R) (f g : R) :
    Nonempty (HomotopyEquivalence (M.vecMulLinear.pairExtend f g)
      (fromBlocks M (f • 1) (g • 1) (-M)).vecMulLinear) := by
  let u := (LinearEquiv.sumArrowLequivProdArrow ι ι R R).symm
  have hu : ∀ v, (fromBlocks M (f • 1) (g • 1) (-M)).vecMulLinear (u v) =
      u (M.vecMulLinear.pairExtend f g v) := fun v => by
    rw [vecMulLinear_apply, vecMul_fromBlocks_pair]
    ext x
    rcases x with x | x <;> rfl
  exact ⟨{
    toMap := u.toLinearMap
    invMap := u.symm.toLinearMap
    homotopy := 0
    homotopy' := 0
    toMap_comm := hu
    invMap_comm := fun v => u.injective (by
      simp only [LinearEquiv.coe_coe, ← hu, LinearEquiv.apply_symm_apply])
    invMap_toMap := fun v => by simp
    toMap_invMap := fun v => by simp }⟩

namespace Family

variable {σ : Type} {m : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]
  {T : Family (MvPolynomial σ ℚ) m τ} {l : List (MvPolynomial σ ℚ × MvPolynomial σ ℚ)}
  {ι : Type} [Fintype ι] [DecidableEq ι] {F : Family (MvPolynomial σ ℚ) m ι}
  {c : Fin m → Bool}

/-- Homology of the extension by the pairs is cyclic homology of the paired family. -/
theorem pairsCyclic_of_hasPairsHomology {K : Ideal (MvPolynomial σ ℚ)} {e : ℤ}
    (h : HasPairsHomology (l.map fun p => (p.1, p.2, (1 : ℤ)))
      ((F.mat c).map constantCoeff).vecMulLinear (fun _ => AddMonoidHom.id _) ⊥ K e) :
    PairsCyclic K c l F := by
  induction l generalizing ι with
  | nil =>
    obtain ⟨z, -, hz⟩ := h
    exact ⟨z, hz⟩
  | cons p l ih =>
    refine ih ?_
    rw [List.map_cons, hasPairsHomology_cons] at h
    rw [map_constantCoeff_pair]
    obtain ⟨E⟩ := nonempty_equivalence_fromBlocks ((F.mat c).map constantCoeff) p.1 p.2
    exact h.of_homotopyEquivalence E fun _ _ => rfl

/-- **Cyclic homology of a paired model passes to the piece.** -/
theorem MapsInto.exists_cyclic_of_hasPairsHomology {K : Ideal (MvPolynomial σ ℚ)} {e : ℤ}
    (h : MapsInto T l F)
    (hF : HasPairsHomology (l.map fun p => (p.1, p.2, (1 : ℤ)))
      ((F.mat c).map constantCoeff).vecMulLinear (fun _ => AddMonoidHom.id _) ⊥ K e) :
    ∃ z, IsCyclicHomology ((T.mat c).map constantCoeff).vecMulLinear ⊥ K z :=
  h.exists_cyclic (pairsCyclic_of_hasPairsHomology hF)

/-- **A contracting homotopy of a model passes to the piece.** -/
theorem MapsInto.exists_contractingHomotopy (h : MapsInto T l F)
    (hF : ∃ H : (ι → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (ι → MvPolynomial σ ℚ),
      ∀ v, ((F.mat c).map constantCoeff).vecMulLinear (H v) +
        H (((F.mat c).map constantCoeff).vecMulLinear v) = v) :
    ∃ H : (τ → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (τ → MvPolynomial σ ℚ),
      ∀ v, ((T.mat c).map constantCoeff).vecMulLinear (H v) +
        H (((T.mat c).map constantCoeff).vecMulLinear v) = v := by
  induction l generalizing ι with
  | nil =>
    obtain ⟨E⟩ := h
    exact (E.homotopyEquivalence c).exists_contractingHomotopy hF
  | cons p l ih =>
    refine ih h ?_
    rw [map_constantCoeff_pair]
    obtain ⟨E⟩ := nonempty_equivalence_fromBlocks ((F.mat c).map constantCoeff) p.1 p.2
    exact E.exists_contractingHomotopy (LinearMap.exists_contractingHomotopy_pairExtend hF _ _)

end Family

end Dowlin

namespace LinearMap

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {D : M →ₗ[R] M}

/-- A map with a contracting homotopy has cyclic homology generated by zero. -/
theorem isCyclicHomology_of_contractingHomotopy
    (h : ∃ H : M →ₗ[R] M, ∀ v, D (H v) + H (D v) = v) : IsCyclicHomology D ⊥ ⊤ (0 : M) := by
  obtain ⟨H, hH⟩ := h
  refine ⟨by simp, fun v hv => ⟨0, Submodule.mem_sup_left ⟨H v, ?_⟩⟩, fun r => by simp⟩
  rw [Submodule.mem_bot] at hv
  conv_rhs => rw [zero_smul, sub_zero, ← hH v, hv, map_zero, add_zero]

end LinearMap
