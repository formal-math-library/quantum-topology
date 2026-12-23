import Canon.Lemmas.Links2.Proofs.Ptolemy.Coordinates
import Canon.Published2.Ptolemy.GenericCocycle

/-!
# The six frames of three generic cosets

The proofs place six matrices at the corners of a triangle with truncated vertices and call them
generic when they are corner frames of three cosets in general position. They are the matrices of an
official generic cocycle on the truncated triangle.

## Main results

* `Published2.Links.Ptolemy.hexagonIsGeneric_iff`
-/

open Matrix _root_.Ptolemy

namespace Published2.Links.Ptolemy

variable {n : ℕ}

/-- A matrix is antidiagonal in the proofs exactly when it is officially counter-diagonal. -/
theorem isAntiDiagonal_iff {R : Type*} [Zero R] (Z : Matrix (Fin n) (Fin n) R) :
    IsAntiDiagonal Z ↔ CounterDiagonal.IsCounterDiagonal Z :=
  forall₂_congr fun i k => by
    rw [Ne, Ne, Fin.ext_iff, Fin.val_rev]
    have := i.2
    have := k.2
    rw [show (i : ℕ) + k + 1 = n ↔ (k : ℕ) = n - (i + 1) by omega]

/-- The inverse of an invertible counter-diagonal matrix is counter-diagonal. -/
theorem isCounterDiagonal_inv {R : Type*} [CommRing R] {Z : Matrix (Fin n) (Fin n) R}
    (h : CounterDiagonal.IsCounterDiagonal Z) (hZ : IsUnit Z.det) :
    CounterDiagonal.IsCounterDiagonal Z⁻¹ := by
  have key (i k : Fin n) : Z⁻¹ i k.rev * Z k.rev k = if i = k then 1 else 0 := by
    rw [← Matrix.one_apply, ← Matrix.nonsing_inv_mul Z hZ, Matrix.mul_apply,
      Finset.sum_eq_single k.rev]
    · intro l _ hl
      rw [h l k fun e => hl (by rw [e, Fin.rev_rev]), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  intro i j hij
  have h1 := key j.rev j.rev
  have h2 := key i j.rev
  rw [Fin.rev_rev] at h1 h2
  rw [if_pos rfl] at h1
  rw [if_neg fun e => hij (by rw [e, Fin.rev_rev])] at h2
  exact (IsUnit.of_mul_eq_one_right _ h1).mul_left_eq_zero.1 h2

/-- **Six matrices are the corner frames of three generic cosets in the proofs exactly when they
define an official generic cocycle** on the truncated triangle. The diagonal entries of `F` play no
role. -/
theorem hexagonIsGeneric_iff (F : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) Jet) :
    Hexagon.IsGeneric ⟨F 0 1, F 1 0, F 1 2, F 2 1, F 2 0, F 0 2⟩ ↔
      Ptolemy.IsGenericCocycle (k := 2) F := by
  have hF : (fun i => F i (![1, 2, 0] i)) = ![F 0 1, F 1 2, F 2 0] := by
    funext i
    fin_cases i <;> rfl
  constructor
  · intro h
    obtain ⟨-, d10, -, d21, -, d02⟩ := h.isUnit_det
    have refl (A : Matrix (Fin n) (Fin n) Jet) : Jet.SameCoset A A :=
      ⟨1, ⟨Matrix.blockTriangular_one, fun _ => Matrix.one_apply_eq _⟩, (mul_one A).symm⟩
    have co (i j l : Fin 3) (hj : j ≠ i) (hl : l ≠ i) : Jet.SameCoset (F i j) (F i l) := by
      fin_cases i <;> fin_cases j <;> fin_cases l <;> first
        | exact absurd rfl hj
        | exact absurd rfl hl
        | exact refl _
        | exact h.coset₀
        | exact h.coset₀.symm
        | exact h.coset₁
        | exact h.coset₁.symm
        | exact h.coset₂
        | exact h.coset₂.symm
    have side {A B : Matrix (Fin n) (Fin n) Jet} (hB : IsUnit B.det)
        (h : ∃ Z, IsAntiDiagonal Z ∧ B = A * Z) :
        (∃ q, CounterDiagonal.IsCounterDiagonal q ∧ B = A * q) ∧
          ∃ q, CounterDiagonal.IsCounterDiagonal q ∧ A = B * q := by
      obtain ⟨Z, hZ, rfl⟩ := h
      rw [isAntiDiagonal_iff] at hZ
      have hd : IsUnit Z.det := (IsUnit.mul_iff.1 (Matrix.det_mul A Z ▸ hB)).2
      exact ⟨⟨Z, hZ, rfl⟩, Z⁻¹, isCounterDiagonal_inv hZ hd,
        (Matrix.mul_nonsing_inv_cancel_right _ _ hd).symm⟩
    refine ⟨fun i j l hj hl => ?_, fun i j hj => ?_, fun s hs t ht => ?_⟩
    · obtain ⟨u, hu, e⟩ := co i j l hj hl
      exact ⟨u, hu.1, hu.2, e⟩
    · have h₀ := side d10 h.side₀₁
      have h₁ := side d21 h.side₁₂
      have h₂ := side d02 h.side₂₀
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hj
        | exact h₀.1
        | exact h₀.2
        | exact h₁.1
        | exact h₁.2
        | exact h₂.1
        | exact h₂.2
    · choose u hu e using fun i => co i (![1, 2, 0] i) (s i) (by fin_cases i <;> decide) (hs i)
      rw [show (fun i => F i (s i)) = fun i => F i (![1, 2, 0] i) * u i from funext e,
        Ptolemy.minor_mul _ u (fun i a b hab => (hu i).1 hab) (fun i => (hu i).2), hF]
      obtain ⟨a, b, c, rfl⟩ : ∃ a b c, t = ![a, b, c] :=
        ⟨t 0, t 1, t 2, funext fun i => by fin_cases i <;> rfl⟩
      rw [← hexagonMinor_eq ⟨F 0 1, F 1 0, F 1 2, F 2 1, F 2 0, F 0 2⟩ ht]
      exact h.isUnit_minor a b c (by simpa [Fin.sum_univ_three] using ht)
  · intro h
    have co (i j l : Fin 3) (hj : j ≠ i) (hl : l ≠ i) : Jet.SameCoset (F i j) (F i l) := by
      obtain ⟨u, hu, hu', e⟩ := h.exists_unipotent i j l hj hl
      exact ⟨u, ⟨hu, hu'⟩, e⟩
    have side (i j : Fin 3) (hj : j ≠ i) : ∃ Z, IsAntiDiagonal Z ∧ F j i = F i j * Z := by
      simpa only [isAntiDiagonal_iff] using h.exists_isCounterDiagonal i j hj
    refine ⟨co 0 1 2 (by decide) (by decide), co 1 0 2 (by decide) (by decide),
      co 2 1 0 (by decide) (by decide), side 0 1 (by decide), side 1 2 (by decide),
      side 2 0 (by decide), fun a b c hn => ?_⟩
    have ht : ∑ i, ![a, b, c] i = n := by simpa [Fin.sum_univ_three] using hn
    rw [hexagonMinor_eq _ ht, ← hF]
    exact h.isUnit_minor ![1, 2, 0] (by decide) _ ht

end Published2.Links.Ptolemy
