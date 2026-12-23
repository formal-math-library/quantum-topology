/-
Self-dual λ-lattices in the proofs and in the official definitions.
-/
import Canon.LambdaLattice.Dual
import Canon.Lemmas.LambdaLattice.ToCommutingSquares
import Canon.Lemmas.SmallIndexSubfactors.GHJ.NotSelfDual.Transfer

/-!
# Self-dual λ-lattices

For the proofs a tracial λ-lattice is self-dual through an injective endomorphism of its union that
moves the algebras and the Jones projections one step up and keeps the trace.  The official duality
`CommutingSquareLattice.IsDual` asks that the conditional expectations be carried along instead of
the trace.  For a tracial λ-lattice the same endomorphisms have both properties.

## Main results

* `Published2.Links.SelfDualLattice.isSelfDualVia_iff`: the two conditions on an endomorphism.
* `Published2.Links.SelfDualLattice.exists_isSelfDualVia_iff`: a tracial λ-lattice is self-dual for
  the proofs exactly when it is its own dual in the official sense.
-/

open SmallIndexSubfactors.GHJ

namespace Published2.Links.SelfDualLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  {ψ : 𝔄 →⋆ₐ[ℂ] 𝔄}

/-- An endomorphism that shows a tracial λ-lattice to be self-dual in the sense of the proofs
carries the trace-preserving expectations one step up. -/
theorem map_cond (h : IsSelfDualVia L ψ) (i j : ℕ) (x : 𝔄) :
    ψ (L.cond i j x) = L.cond (i + 1) (j + 1) (ψ x) := by
  refine (L.cond_eq_of_tr_mul_eq (h.mem i j _ (L.cond_mem i j x)) fun z hz => ?_).symm
  obtain ⟨w, hw, rfl⟩ := h.surj i j z hz
  rw [← map_mul, ← map_mul, h.tr_map, h.tr_map, L.tr_cond_mul i j x w hw]

/-- An endomorphism of the union of a tracial λ-lattice is an isomorphism with the dual in the sense
of the proofs exactly when it satisfies the conditions of the official duality. -/
theorem isSelfDualVia_iff :
    IsSelfDualVia L ψ ↔ Function.Injective ψ ∧
      (∀ i j x, x ∈ L.alg i j ↔ ψ x ∈ L.alg (i + 1) (j + 1)) ∧
      (∀ i j, ∀ y ∈ L.alg (i + 1) (j + 1), ∃ x, ψ x = y) ∧
      (∀ j, 1 ≤ j → ψ (L.e j) = L.e (j + 1)) ∧
      (∀ i j (x : L.alg i (j + 1)) (y : L.alg (i + 1) (j + 1 + 1)), ψ x = y →
        ψ (L.toCommutingSquareLattice.condR i j x) =
          L.toCommutingSquareLattice.condR (i + 1) (j + 1) y) ∧
      ∀ i j (x : L.alg i j) (y : L.alg (i + 1) (j + 1)), ψ x = y →
        ψ (L.toCommutingSquareLattice.condL i j x) =
          L.toCommutingSquareLattice.condL (i + 1) (j + 1) y := by
  constructor
  · refine fun h => ⟨h.injective, fun i j x => ⟨h.mem i j x, fun hx => ?_⟩, fun i j y hy => ?_,
      h.map_e, fun i j x y hxy => ?_, fun i j x y hxy => ?_⟩
    · obtain ⟨w, hw, hwx⟩ := h.surj i j _ hx
      rwa [← h.injective hwx]
    · obtain ⟨w, -, hw⟩ := h.surj i j y hy
      exact ⟨w, hw⟩
    · exact (map_cond h i j x).trans (by rw [hxy]; rfl)
    · exact (map_cond h (i + 1) j x).trans (by rw [hxy]; rfl)
  · rintro ⟨hψ, hmem, hsurj, he, hR, -⟩
    refine ⟨hψ, fun i j x hx => (hmem i j x).1 hx, fun i j y hy => ?_, he, fun x => ?_⟩
    · obtain ⟨x, rfl⟩ := hsurj i j y hy
      exact ⟨x, (hmem i j x).2 hy, rfl⟩
    · obtain ⟨n, hn⟩ := L.exists_mem_alg x
      induction n generalizing x with
      | zero =>
        rw [L.alg_eq_bot 0 0 le_rfl, StarSubalgebra.mem_bot] at hn
        obtain ⟨c, rfl⟩ := hn
        rw [AlgHomClass.commutes]
      | succ n ih =>
        have h := hR 0 n ⟨x, hn⟩ ⟨ψ x, (hmem 0 (n + 1) x).1 hn⟩ rfl
        rw [← L.tr_cond 1 (n + 1) (ψ x), ← L.tr_cond 0 n x, ← ih _ (L.cond_mem 0 n x)]
        exact congrArg L.tr h.symm

/-- A tracial λ-lattice is self-dual in the sense of the proofs exactly when the λ-lattice of
commuting squares under it is its own dual in the official sense. -/
theorem exists_isSelfDualVia_iff :
    (∃ ψ, IsSelfDualVia L ψ) ↔ L.toCommutingSquareLattice.IsDual L.toCommutingSquareLattice :=
  exists_congr fun _ => isSelfDualVia_iff

end Published2.Links.SelfDualLattice
