/-
Khovanov homology graded by the difference of its two degrees, as the cohomology of one complex.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.FloerData
import Canon.Lemmas.Homology.DegreeRefine
import Canon.Lemmas.Khovanov.DeformedFirstPage

/-!
# Khovanov homology with one degree

Symplectic Khovanov cohomology has one degree, the difference of the homological and of the quantum
degree.  Graded by this difference, the chains of Khovanov's cube are one complex, and its
cohomology in the degree `k` is the sum of the Khovanov homology groups of bidegrees `(i, i - k)`.

## Main results

* `SymplecticKhovanov.nonempty_gradedCohomology_equiv_directSum_homology`
-/

open scoped DirectSum
open EmbeddedKahler KhovanovB

namespace SymplecticKhovanov

/-- **Khovanov homology with one degree.**  The cohomology of Khovanov's differential on the chains
graded by the homological degree minus the quantum degree is, in the degree `k`, the sum of the
Khovanov homology groups of bidegrees `(i, i - k)`. -/
theorem nonempty_gradedCohomology_equiv_directSum_homology {R : Type*} [CommRing R]
    {P : Diagram.PD} (o : P.Orientation)
    {C : ℤ → Submodule R (EnhancedState P → R)}
    (hC : ∀ k f, f ∈ C k ↔ ∀ x, f x ≠ 0 → x.homologicalDegree o - x.quantumDegree o = k) (k : ℤ) :
    Nonempty (gradedCohomology (differential R P) C k ≃ₗ[R] ⨁ i : ℤ, homology R P o i (i - k)) := by
  have h : ∀ k i j, i - j = k → C k ⊓ quantumGrading R P o j =
      homologicalGrading R P o i ⊓ quantumGrading R P o j := by
    intro k i j hk
    ext f
    rw [Submodule.mem_inf, Submodule.mem_inf, hC, mem_homologicalGrading_iff_forall,
      mem_quantumGrading_iff_forall, ← forall_and, ← forall_and]
    refine forall_congr' fun x => ?_
    rw [← imp_and, ← imp_and]
    exact imp_congr_right fun _ => by omega
  let e₁ := Submodule.Quotient.equiv (((C (k - 1)).map (differential R P)).comap
      (C k ⊓ LinearMap.ker (differential R P)).subtype) (((C (k - 1)).map (differential R P)).comap
      (LinearMap.ker (differential R P) ⊓ C k).subtype) (LinearEquiv.ofEq _ _ (inf_comm _ _))
    (Submodule.map_equiv_eq_comap_symm _ _)
  let e₂ := DegreeTotal.refineEquiv hC (fun _ _ => mem_quantumGrading_iff_forall o)
    (differential_mem_gradings P.isPlanar o).2 k
  let e₃ (i : ℤ) := (DegreeTotal.subquotientCongr (differential R P)
    (h k i (i - k) (by omega)) (h (k - 1) (i - 1) (i - k) (by omega))).trans
      (nonempty_bidegree_equiv_homology (R := R) (D := P) o i (i - k)).some
  exact ⟨e₁.trans (e₂.symm.trans ((DirectSum.lequivCongrLeft R (Equiv.addRight k)).trans
    (DFinsupp.mapRange.linearEquiv e₃)))⟩

end SymplecticKhovanov
