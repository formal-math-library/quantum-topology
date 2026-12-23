import Canon.Lemmas.FurtherTheorems.TriplyGraded.Comparison
import Canon.FurtherTheorems.TriplyGraded
import Canon.Soergel.HochschildHomology

/-!
# Triply graded homology and reduced homology of a braid word

The Hochschild homology of the Rouquier complex of a braid word is the reduced homology of Khovanov
and Rozansky, with other degrees.

## Main results

* `FurtherTheorems.TriplyGraded.nonempty_tripleHomology_linearEquiv_reducedHomology`: the isomorphism.
-/

open Soergel Soergel.BimoduleComplex
open KhovanovRozansky.Rasmussen (writhe)

namespace FurtherTheorems.TriplyGraded

/-- The reduced homology in terms of the word whose letters have the opposite signs. -/
theorem nonempty_homology_linearEquiv_reducedHomology {m : ℕ} (σ : List (Fin (m - 1) × Bool))
    (i j k : ℤ) :
    Nonempty (homology (fun j => ((σ.map fun l => (l.1, !l.2)).get j).1)
      (fun j => !((σ.map fun l => (l.1, !l.2)).get j).2)
        (differenceRing (σ.map fun l => (l.1, !l.2)).length m) i j k ≃ₗ[ℚ]
          reducedHomology m σ i j k) := by
  have h1 : List.equivSigmaTuple (σ.map fun l => (l.1, !l.2)) =
      ⟨σ.length, fun j => ((σ.get j).1, !(σ.get j).2)⟩ := by
    rw [← Equiv.eq_symm_apply]
    change _ = List.ofFn ((fun l => (l.1, !l.2)) ∘ σ.get)
    rw [← List.map_ofFn, List.ofFn_get]
  have h2 : ∀ x : Σ n, Fin n → Fin (m - 1) × Bool,
      x = List.equivSigmaTuple (σ.map fun l => (l.1, !l.2)) →
        Nonempty (homology (fun j => ((σ.map fun l => (l.1, !l.2)).get j).1)
          (fun j => !((σ.map fun l => (l.1, !l.2)).get j).2)
            (differenceRing (σ.map fun l => (l.1, !l.2)).length m) i j k ≃ₗ[ℚ]
              homology (fun j => (x.2 j).1) (fun j => !(x.2 j).2) (differenceRing x.1 m)
                i j k) := by
    rintro _ rfl
    exact ⟨LinearEquiv.refl _ _⟩
  have h3 := h2 _ h1.symm
  have h4 : (fun j => !!(σ.get j).2) = fun j => (σ.get j).2 := funext fun j => Bool.not_not _
  rw [h4] at h3
  exact h3

/-- The triply graded homology of a braid word on at least one strand is its reduced homology. -/
theorem nonempty_tripleHomology_linearEquiv_reducedHomology {m : ℕ} (hm : 1 ≤ m)
    (σ : List (Fin (m - 1) × Bool)) (i q k : ℤ) :
    Nonempty (Soergel.tripleHomology (rouquierComplex m σ) i q k ≃ₗ[ℚ]
      reducedHomology m σ (-1 - i) (q + i + 1) k) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hm
  set w : List (Fin (N + 1 - 1) × Bool) := σ.map fun l => (l.1, !l.2) with hw
  have hwr : writhe w = -writhe σ := by
    simp [hw, writhe, List.countP_map, Function.comp_def]
  obtain ⟨e₁⟩ := tripleHomology_equiv_of_homotopyEquivalent
    ((htpyEquiv_rouquierCartan_diffModel ℚ w).shift (writhe σ) 0).homotopyEquivalent i q k
  obtain ⟨e₂⟩ := nonempty_tripleHomology_shift (diffModel ℚ (N + 1) w) (writhe σ) i q k
  obtain ⟨e₃⟩ := nonempty_homology_linearEquiv_tripleHomology w i q k
  obtain ⟨e₄⟩ := nonempty_homology_linearEquiv_reducedHomology σ (-1 - i) (q + i + 1) k
  rw [hwr, ← sub_eq_add_neg] at e₃
  exact ⟨((e₁.trans e₂).trans e₃.symm).trans e₄⟩

end FurtherTheorems.TriplyGraded
