/-
Conormal contact homology from long braid words.
-/
import Canon.Braid.Alexander.Proofs
import Canon.KnotContact.Augmentation
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.GammaGroup.CycleBraid
import Canon.Lemmas.Braid.TwistGrid
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Invariant
import Canon.Lemmas.FurtherProofs.KnotContact.Top.Conormal

/-!
# Conormal contact homology of all knots

Each knot is the closure of a braid on an even number of strands, as many as one likes.

## Main results

* `Braid.exists_isClosure_even`: braids on many strands.
* `KnotContact.isStableTameIsomorphic_differential_of_words`: conormal contact homology agrees with
  the framed knot algebra.
-/

open scoped Manifold

noncomputable section

/-- Every knot is the closure of a braid on an even number of strands, not less than `k`. -/
theorem Braid.exists_isClosure_even (k : ℕ)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (n : ℕ) (β : BraidGroup n), k ≤ n ∧ Even n ∧ IsClosure β K := by
  obtain ⟨n, β, hβ⟩ := exists_isClosure_proved K
  have h0 : 0 < n := by
    obtain ⟨-, -, -, ⟨f, -⟩, -⟩ := hβ
    exact (f 0).pos
  have h1 (j : ℕ) : ∃ γ : BraidGroup (n + j), IsClosure γ K := by
    induction j with
    | zero => exact ⟨β, hβ⟩
    | succ j ih =>
      obtain ⟨γ, hγ⟩ := ih
      exact ⟨_, hγ.stabilise ⟨n + j - 1, by omega⟩ (by simp only; omega) true⟩
  obtain ⟨γ, hγ⟩ := h1 (n + 2 * k)
  exact ⟨_, γ, by omega, ⟨n + k, by omega⟩, hγ⟩

namespace KnotContact

/-- **Conormal contact homology agrees with the framed knot algebra**, if it gives the algebras of
the braid words on enough strands. -/
theorem isStableTameIsomorphic_differential_of_words
    (hword : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)}, Even n → 4 ≤ n → IsKnotWord n w →
      ∃ (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)
        (d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)),
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K ∧ IsFramedDifferential K J d ∧
        IsStableTameIsomorphic ReebChord.degree d Generator.degree
          (differentialGen n (-coefficientUnit 0) (-coefficientUnit 1) (coefficientUnit 2) 1
            w.reverse)) (K : SpaceKnot) :
    (∃ (K' : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)
      (d : ReebChord K' → FreeAlgebra Coefficient (ReebChord K')),
      K'.IsotopicB K ∧ IsStandardRegular K' J ∧ IsFramedDifferential K' J d) ∧
    ∀ (K' : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)
      (d : ReebChord K' → FreeAlgebra Coefficient (ReebChord K')),
      K'.IsotopicB K → IsFramedDifferential K' J d → ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K →
      IsStableTameIsomorphic ReebChord.degree d Generator.degree fun g =>
        differential n (-coefficientUnit 0) (-coefficientUnit 1) (coefficientUnit 2) 1 w.reverse
          (FreeAlgebra.ι Coefficient g) := by
  simp only [differential, NgDGA.signedDer_ι]
  refine conormal_of_invariance (fun _ _ _ _ _ _ h hd hd' =>
    isStableTameIsomorphic_of_relations h hd hd') (fun K => ?_) K
  obtain ⟨n, β, hn4, hn, hβ⟩ := Braid.exists_isClosure_even 4 K
  obtain ⟨w, rfl⟩ := Braid.BraidGroup.exists_word β
  obtain ⟨K', J, d, hK', hd, h⟩ := hword hn hn4 ⟨by omega, hβ.sameCycle_toPerm⟩
  exact ⟨n, w, K', J, d, hβ, Knot.Link.equivalent_iff_isotopic.1 (hK'.equivalent hβ), hd, h⟩

end KnotContact

end
