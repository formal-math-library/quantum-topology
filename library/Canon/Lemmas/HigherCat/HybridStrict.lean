import Canon.Lemmas.HigherCat.StrictModel

/-!
# Hybrid Segal spaces with sets of cells

In an m-hybrid n-fold Segal space the diagrams behind a `0` at the first `m` places are sets up to
weak equivalence.  It has a levelwise weak homotopy equivalence to one in which they are sets.

See more: Calaque and Scheimbauer, *A note on the `(∞, n)`-category of cobordisms*,
Definitions 2.7 and 2.8.

## Main results

* `HigherCat.isHybrid_iff_exists_iso_const`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- **Hybrid Segal spaces have sets of cells.**  A diagram of spaces is an m-hybrid n-fold Segal
space exactly when it has a levelwise weak homotopy equivalence to an n-fold Segal space `Y` for
which the diagrams `Y_{k_1, …, k_{j-1}, 0, •, …, •}` with `j ≤ m` are sets, viewed as constant
diagrams, and which is complete at the places `i > m`. -/
theorem isHybrid_iff_exists_iso_const {n m : ℕ} {X : NUpleSimplicialSpace.{u} n}
    (hX : ∀ K, SSet.KanComplex (X.obj K)) :
    IsHybrid m X ↔ ∃ (Y : NUpleSimplicialSpace.{u} n) (φ : X ⟶ Y),
      (∀ K, IsWeakEquivalence (φ.app K)) ∧ (∀ K, SSet.KanComplex (Y.obj K)) ∧ IsNFoldSegal Y ∧
        (∀ i : Fin n, m ≤ (i : ℕ) → SatisfiesCSS Y i) ∧
        ∀ j : Fin n, (j : ℕ) < m → ∀ k : Fin n → SimplexCategory, ∃ S : Type u,
          Nonempty ((freezeFunctor j k).op ⋙ Y ≅
            NUpleSimplicialSpace.const n (discrete.obj S)) := by
  constructor
  · intro h
    obtain ⟨Y, φ, hφ, hY, hd⟩ := IsKMonoidal.exists_discrete (k := 0) (m := m)
      ⟨h, fun j hj => absurd hj j.succ_ne_zero⟩
    refine ⟨Y, φ, hφ, fun K => hY.1.2.1 K.unop, hY.1.1, hY.1.2.2.1, fun j hj => ?_⟩
    refine (satisfiesSC_iff_iso_of_iso_discrete fun k x => hd _ j hj ?_).1 (hY.1.2.2.2 j hj)
    simp [freezeFunctor]
  · rintro ⟨Y, φ, hφ, kY, hY, hc, hd⟩
    exact (isHybrid_iff_of_levelwise φ hX kY hφ).2
      ⟨hY, fun K => kY _, hc, fun j hj => SatisfiesSC.of_iso (hd j hj)⟩

end HigherCat
