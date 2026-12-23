import Canon.Lemmas.FoamCategories.KRSS.BlockFinite
import Canon.Lemmas.FoamCategories.KRSS.BlockInvariance
import Canon.Lemmas.FoamCategories.KRSS.CablePermutation
import Canon.Lemmas.FoamCategories.KRSS.SymmetrizerBlock
import Canon.Lemmas.Braid.ClosedBraid.SumKnot
import Canon.Lemmas.Soergel.RightFreeCrossing
import Canon.Lemmas.Soergel.Symmetrizer.BlockCalculus

/-!
# Finiteness of reduced coloured homology

For a word whose permutation is one cycle, in particular for a word closing to a knot, and for
every family of symmetrizers, the reduced coloured homology is finite-dimensional in every
tridegree and vanishes in all but finitely many.

## Main results

* `FoamCat.finite_reducedBlockHomology_cable`.
* `FoamCat.finite_colouredHomology_of_isClosure`.
* `FoamCat.isReducedSymmetricSuperpolynomial_of_isClosure`: one word and one family give
  superpolynomials.
* `FoamCat.rightFreeUpToHtpy_colouredComplex`: the complex of a cable is free on the right.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex Soergel.TwistedAction KnotsQuivers
open scoped Manifold

/-- The reduced coloured homology of a word whose permutation is one cycle is finite. -/
theorem finite_reducedBlockHomology_cable {K : (l : ℕ) → BimoduleComplex ℚ l}
    (hK : IsSymmetrizerFamily K) {r : ℕ} (hr : 1 ≤ r) {n : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (n - 1) × Bool))
    (hw : ∀ i j : Fin n, (Braid.strandPerm w).SameCycle i j) :
    (∀ a j b, Module.Finite ℚ (ReducedBlockHomology (colouredComplex K r w) r a j b)) ∧
      {x : ℤ × ℤ × ℤ |
        Nontrivial (ReducedBlockHomology (colouredComplex K r w) r x.1 x.2.1 x.2.2)}.Finite := by
  obtain ⟨X, e, hX⟩ := exists_htpyEquiv_isRightFinite hK r hr
  have hrn : r ≤ n * r := Nat.le_mul_of_pos_left r hn
  have hkill : ∀ i : Fin (r - 1), Contractible (X.tensor (soergel ℚ r i)) := fun i =>
    Contractible.of_htpyEquiv (e.tensor (HtpyEquiv.refl _)) (hK.2.1 r i).2
  obtain ⟨E⟩ := (HtpyEquiv.refl (rouquierEH ℚ (n * r) (cableWord r w))).tensor
    (e.extendTo hrn)
  obtain ⟨h1, h2⟩ := finite_reducedBlockHomology (k := ℚ) (r := r)
    (M := (rouquierEH ℚ (n * r) (cableWord r w)).tensor (X.extendTo (n * r)))
    ((isRightFinite_rouquierEH _).tensor (isRightFinite_extendTo hX hrn)) fun i z hz =>
      hochschildEnd_xr_mem_blockBoundaries (TwistedAction.word ℚ (n * r) (cableWord r w))
        (fun i j hi hj => isNullHtpy_xr_sub_xr_extendTo hkill hrn i j hi hj)
        (fun j hj => xl_eq_xr_extendTo X hrn j hj) (exists_pow_strandPerm_cableWord hw) i hz
  have eqv : ∀ a j b, ReducedBlockHomology (colouredComplex K r w) r a j b ≃ₗ[ℚ] _ :=
    fun a j b => reducedBlockHomologyEquiv r E a j b
  refine ⟨fun a j b => ?_, h2.subset fun x (hx : Nontrivial _) => ?_⟩
  · have := h1 a j b
    exact Module.Finite.equiv (eqv a j b).symm
  · exact (eqv x.1 x.2.1 x.2.2).symm.toEquiv.nontrivial

/-- The reduced coloured homology of every word closing to a knot is finite, for every family of
symmetrizers. -/
theorem finite_colouredHomology_of_isClosure
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {K : (l : ℕ) → BimoduleComplex ℚ l}
    (hK : IsSymmetrizerFamily K) {r : ℕ} (hr : 1 ≤ r) {n : ℕ}
    (w : List (Fin (n - 1) × Bool))
    (hL : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) :
    (∀ a j b, Module.Finite ℚ (ReducedBlockHomology (colouredComplex K r w) r a j b)) ∧
      {x : ℤ × ℤ × ℤ |
        Nontrivial (ReducedBlockHomology (colouredComplex K r w) r x.1 x.2.1 x.2.2)}.Finite :=
  have hn : 1 ≤ n := by
    obtain ⟨-, -, -, ⟨f, -⟩, -⟩ := hL
    exact (f 0).pos
  finite_reducedBlockHomology_cable hK hr hn w hL.sameCycle_strandPerm

/-- A word closing to a knot and one family of symmetrizers give superpolynomials of the knot:
the value at every other family is the same. -/
theorem isReducedSymmetricSuperpolynomial_of_isClosure
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {K : (l : ℕ) → BimoduleComplex ℚ l}
    (hK : IsSymmetrizerFamily K) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (hL : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) {P : ℕ → AQTField}
    (h0 : P 0 = 1)
    (h : ∀ r : ℕ, 1 ≤ r → P r = ∑ᶠ x : ℤ × ℤ × ℤ,
      Module.finrank ℚ (ReducedBlockHomology (colouredComplex K r w) r x.1 x.2.1 x.2.2) •
        colouredMonomial n (Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
          (Braid.BraidGroup.mk n (FreeGroup.mk w)))) r x.1 x.2.1 x.2.2) :
    IsReducedSymmetricSuperpolynomial L P := by
  refine ⟨h0, ⟨K, hK⟩, n, w, hL, fun r hr S hS => ?_⟩
  obtain ⟨h1, h2⟩ := finite_colouredHomology_of_isClosure hS hr w hL
  have hn : 1 ≤ n := by
    obtain ⟨-, -, -, ⟨f, -⟩, -⟩ := hL
    exact (f 0).pos
  refine ⟨h1, h2, (h r hr).trans (finsum_congr fun x => ?_)⟩
  obtain ⟨e⟩ := reducedBlockHomology_equiv_of_isSymmetrizerFamily hK hS hr hn w x.1 x.2.1 x.2.2
  rw [e.finrank_eq]

/-- The complex of a cable with a symmetrizer that is free on the right is free on the right, up
to homotopy. -/
theorem rightFreeUpToHtpy_colouredComplex {K : (l : ℕ) → BimoduleComplex ℚ l} {r : ℕ}
    (hK : (K r).RightFree) {n : ℕ} (hn : 1 ≤ n) (w : List (Fin (n - 1) × Bool)) :
    (colouredComplex K r w).RightFreeUpToHtpy :=
  ((rightFree_rouquierEH _).tensor (hK.extendTo (Nat.le_mul_of_pos_left r hn))).upToHtpy

end FoamCat
