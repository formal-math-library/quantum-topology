/-
Triangular data for a family of thin knots.
-/
import Canon.Lemmas.NgDGA.KnotDifferential
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CrossingSums
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Family
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.LinearTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.TriangularCounts

/-!
# Triangular data for families of thin knots

The lists of words and the signs of the strips determine the discs of a letter up to a change of the
long chords: their number does not depend on the strand at rest.

## Main results

* `KnotContact.Thin.exists_isTriangular`
-/

noncomputable section

namespace KnotContact.Thin

open Braid NgDGA

variable {n : ℕ}

/-- A cord stays the same up to sign along a block. -/
theorem StepCounts.IsUnital.isUnit_multiple {D : StepCounts n} {N : ℤ} (hD : D.IsUnital N)
    (q j : ℕ) (g : Fin (n - 1) × Bool) (p : OffDiag (Fin n)) (k : ℕ) :
    IsUnit (D.multiple q j g p k) := by
  induction k with
  | zero => exact isUnit_one
  | succ k ih =>
    obtain ⟨x, y, hx, hy, -⟩ := hD.lift_short (j * q + k) g p
    rw [multiple, hx, hy]
    exact ((x.isUnit.mul y.isUnit).mul ih).neg

/-- **Triangular data for a family of thin knots.**  For the words with enough empty blocks at both
ends, other long chords make the numbers of each step independent of the strands at rest. -/
theorem exists_isTriangular (hn : 4 ≤ n) : ∃ K : ℕ, 0 < K ∧ ∀ {M q : ℕ} {D : StepCounts n} {N : ℤ}
    (_ : D.IsUnital N) (_ : N ≠ 0) (_ : 2 ≤ q) {R : Type*} [CommRing R] {lam μ U : Rˣ}
    (_ : ∀ a b c : ℤˣ, ∃ f : R →+* ℤ, f lam = a ∧ f μ = b ∧ f U = c)
    {d : Blocks n → SlicedChord n (M * q) → FreeAlgebra R (SlicedChord n (M * q))}
    (_ : ∀ β : Blocks n, β.IsClosed M → ∃ X Y ξ η, IsThin D q β U μ (longitudeUnit lam μ U 1 n
      (Multiplicative.toAdd (BraidGroup.exponentSum n
        (BraidGroup.mk n (FreeGroup.mk β.reduceOption))))) (d β) X Y ξ η),
    ∃ (D' : StepCounts n)
      (d' : Blocks n → SlicedChord n (M * q) → FreeAlgebra R (SlicedChord n (M * q))),
      D'.IsTriangular N ∧ ∀ β : Blocks n, β.length = M →
        (∀ k, k < K ∨ M ≤ k + K → β.getD k none = none) → (∀ i j, (β.slot M).SameCycle i j) →
        (∃ X Y ξ η, IsThin D' q β U μ (longitudeUnit lam μ U 1 n
          (Multiplicative.toAdd (BraidGroup.exponentSum n
            (BraidGroup.mk n (FreeGroup.mk β.reduceOption))))) (d' β) X Y ξ η) ∧
          ChainEquiv SlicedChord.degree (d β) SlicedChord.degree (d' β) := by
  classical
  obtain ⟨K, hK⟩ := Blocks.exists_forall_eq hn
  refine ⟨K + 1, K.succ_pos, fun {M q D N} hD hN hq {R _ lam μ U} hR {d} h => ?_⟩
  have hB : ∀ k ∈ {k | K + 1 ≤ k ∧ k + (K + 1) < M}, ∀ g i j,
      D.finishTotal q k g i = D.finishTotal q k g j ∧
        D.startTotal q k g i = D.startTotal q k g j := by
    rintro k ⟨hk, hk'⟩ g i j
    refine hK (M := M) (k := k) (fun k g p => hD.isUnit_multiple q k g p q) (hD.turn_α true)
      (hD.turn_β true) hN (fun β hβ p => ?_) (by omega) (by omega) g i j
    obtain ⟨X, Y, ξ, η, hβ'⟩ := h β hβ
    obtain rfl := hβ.length_eq
    have hl : 2 ≤ β.length := by omega
    refine hβ'.turn_sub hD hq hl hβ.first hβ.last rfl (fun δ => ?_) p
    obtain ⟨χ, hχ, hχ', hχ''⟩ := hR (δ ^ (-(Multiplicative.toAdd (BraidGroup.exponentSum n
      (BraidGroup.mk n (FreeGroup.mk β.reduceOption)))))) δ 1
    refine ⟨χ, by simpa using hχ'', hχ', ?_⟩
    have h1 : Units.map (χ : R →* ℤ) (longitudeUnit lam μ U 1 n (Multiplicative.toAdd
        (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk β.reduceOption))))) = 1 := by
      have h2 : Units.map (χ : R →* ℤ) lam = _ := Units.ext hχ
      have h3 : Units.map (χ : R →* ℤ) μ = _ := Units.ext hχ'
      have h4 : Units.map (χ : R →* ℤ) U = _ := Units.ext hχ''
      simp [longitudeUnit, h2, h3, h4]
    exact congrArg Units.val h1
  obtain ⟨D', hD', hd'⟩ := hD.exists_isTriangular hq (by simp) hB
  have key : ∀ β, ∃ e : SlicedChord n (M * q) → FreeAlgebra R (SlicedChord n (M * q)),
      β.length = M → (∀ k, k < K + 1 ∨ M ≤ k + (K + 1) → β.getD k none = none) →
      (∀ i j, (β.slot M).SameCycle i j) →
      (∃ X Y ξ η, IsThin D' q β U μ (longitudeUnit lam μ U 1 n
        (Multiplicative.toAdd (BraidGroup.exponentSum n
          (BraidGroup.mk n (FreeGroup.mk β.reduceOption))))) e X Y ξ η) ∧
      ChainEquiv SlicedChord.degree (d β) SlicedChord.degree e := fun β => by
    by_cases hβ : β.length = M ∧ (∀ k, k < K + 1 ∨ M ≤ k + (K + 1) → β.getD k none = none) ∧
      ∀ i j, (β.slot M).SameCycle i j
    · obtain ⟨X, Y, ξ, η, h1⟩ := h β
        ⟨hβ.1, hβ.2.1 _ (.inl K.succ_pos), hβ.2.1 _ (.inr (by omega)), hβ.2.2⟩
      obtain ⟨e, X', Y', h2, h3⟩ := hd'
        (fun k hk => by by_contra hc; exact hk (hβ.2.1 k (by simp at hc; omega)))
        (by rw [hβ.1]) h1
      exact ⟨e, fun _ _ _ => ⟨⟨X', Y', ξ, η, h2⟩, h3⟩⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hβ⟩
  choose e he using key
  exact ⟨D', e, hD', he⟩

end KnotContact.Thin

end
