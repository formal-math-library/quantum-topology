/-
The balanced exponents of an ideal triangulation by congruences.
-/
import Canon.Lemmas.QuantumTrace.SLn.Balanced
import Canon.FurtherTheorems.SLnQuantumTrace

/-!
# Balanced exponents by congruences

A function of the small vertices is balanced exactly when on each face it is, modulo `n`, an integer
combination of the three coordinates.

## Main results

* `FurtherTheorems.SLnQuantumTrace.mem_balancedExponents`: the congruences.
* `FurtherTheorems.SLnQuantumTrace.balancedExponents_eq_balancedLattice`: the balanced exponents are
  those of `SLnTriangle.balancedLattice`.
* `FurtherTheorems.SLnQuantumTrace.toSubmodule_balanced`: the balanced Fock–Goncharov algebra.
-/

open Surface Skein

namespace FurtherTheorems.SLnQuantumTrace

variable {n : ℕ}

/-- A function of the small vertices of a triangle is balanced exactly when it is, modulo `n`, an
integer combination of the coordinates. -/
theorem triangleBalancedExponents_eq (n : ℕ) :
    triangleBalancedExponents n = SLnTriangle.balancedExponents n := by
  refine le_antisymm (AddSubgroup.closure_le _ |>.2 ?_) ?_
  · rintro k (⟨i, rfl⟩ | hk)
    · exact ⟨Pi.single i 1, fun b => by simp [Pi.single_apply]⟩
    · exact ⟨0, fun b => by simpa using hk b⟩
  · rintro k ⟨c, hc⟩
    have h : k = (∑ i, c i • fun b : SmallVertex n => ((b.1 i : ℕ) : ℤ)) +
        fun b => k b - ∑ i, c i * ((b.1 i : ℕ) : ℤ) := by
      funext b
      simp [Finset.sum_apply]
    rw [h]
    refine add_mem (sum_mem fun i _ => zsmul_mem (AddSubgroup.subset_closure (.inl ⟨i, rfl⟩)) _)
      (AddSubgroup.subset_closure (.inr hc))

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- A function of the small vertices is balanced exactly when on each face it is, modulo `n`, an
integer combination of the three coordinates. -/
theorem mem_balancedExponents {k : lam.smallVertices n → ℤ} :
    k ∈ balancedExponents lam n ↔ ∀ f, ∃ c : Fin 3 → ℤ, ∀ b,
      (n : ℤ) ∣ k (lam.smallVertex f b) - ∑ i, c i * ((b.1 i : ℕ) : ℤ) := by
  change (∀ f, _ ∈ triangleBalancedExponents n) ↔ _
  rw [triangleBalancedExponents_eq]
  rfl

/-- The two descriptions of the balanced exponents agree. -/
theorem balancedExponents_eq_balancedLattice :
    balancedExponents lam n = SLnTriangle.balancedLattice n lam :=
  AddSubgroup.ext fun _ => mem_balancedExponents.trans SLnTriangle.mem_balancedLattice.symm

/-- **The balanced Fock–Goncharov algebra by congruences**: it is spanned by the Weyl normalised
monomials whose exponents are, on each face and modulo `n`, an integer combination of the three
coordinates. -/
theorem toSubmodule_balanced [Fintype F] {R : Type*} [CommRing R] {w : Rˣ} :
    Subalgebra.toSubmodule (balanced w lam n) = Submodule.span R
      {x | ∃ k : lam.smallVertices n → ℤ,
        (∀ f, ∃ c : Fin 3 → ℤ, ∀ b,
          (n : ℤ) ∣ k (lam.smallVertex f b) - ∑ i, c i * ((b.1 i : ℕ) : ℤ)) ∧
        QuantumTorus.e w (lam.nForm n) k = x} := by
  simp only [← mem_balancedExponents]
  rfl

end FurtherTheorems.SLnQuantumTrace
