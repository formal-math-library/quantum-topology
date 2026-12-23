/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Line

/-!
# The determinant of the differential

The determinant line of a complex `d : R^n → R^n` in degrees `0` and `1` has the element
`det (-d)`, in the standard generator of its dual.  A quasi-isomorphism takes these elements to one
another, so that the determinants of the differentials of two resolutions differ by the transition
scalar.

## Main definitions

* `DetCohomology.TwoTerm.squareDet`: the determinant of the differential.

## Main results

* `DetCohomology.TwoTerm.Hom.squareDet_eq`: quasi-isomorphisms.
* `DetCohomology.squareDet_eq_transition_mul`: resolutions.
-/

noncomputable section

open Matrix

namespace DetCohomology

universe u v

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Exchanging two blocks of rows of sizes `m` and `n` costs `(-1) ^ (m * n)`. -/
theorem numberedDet_swap_left {m n N : ℕ} {κ : Type*} (h : m + n = N) (h' : n + m = N)
    (e : κ ≃ Fin N) (M : Matrix (Fin n ⊕ Fin m) κ R) :
    numberedDet (numbering₂ h) e (M.submatrix Sum.swap id) =
      (-1) ^ (m * n) * numberedDet (numbering₂ h') e M := by
  have key : ∀ (a b : ℕ) (hab : a + b = N) (h₃ : 0 + a + b = N),
      numbering₃ h₃ = ((Equiv.emptySum (Fin 0) (Fin a)).sumCongr (Equiv.refl (Fin b))).trans
        (numbering₂ hab) := by
    intro a b hab h₃
    ext x
    rcases x with (x | x) | x
    · exact x.elim0
    · simp [numbering₃, numbering₂]
    · simp [numbering₃, numbering₂]
  have h₃ : 0 + m + n = N := by omega
  have h₃' : 0 + n + m = N := by omega
  have hs := numberedDet_swap₂₃_left h₃ h₃' e (M.submatrix
    ((Equiv.emptySum (Fin 0) (Fin n)).sumCongr (Equiv.refl (Fin m))) id)
  rw [key m n h h₃, key n m h' h₃'] at hs
  have e₁ := numberedDet_submatrix (numbering₂ h') e
    ((Equiv.emptySum (Fin 0) (Fin n)).sumCongr (Equiv.refl (Fin m))) (Equiv.refl κ) M
  have e₂ := numberedDet_submatrix (numbering₂ h) e
    ((Equiv.emptySum (Fin 0) (Fin m)).sumCongr (Equiv.refl (Fin n))) (Equiv.refl κ)
    (M.submatrix Sum.swap id)
  rw [Equiv.refl_trans, Equiv.coe_refl] at e₁ e₂
  rw [← e₂, ← e₁, ← hs]
  congr 1
  ext i j
  rcases i with (i | i) | i
  · exact i.elim0
  · rfl
  · rfl

namespace TwoTerm

/-- **The determinant of the differential** of a complex, up to the sign `(-1) ^ n`; zero if the two
ranks differ. -/
def squareDet (C : TwoTerm R) : R :=
  if h : C.rk₀ = C.rk₁ then (-C.d.submatrix (Fin.cast h) id).det else 0

/-- The determinant of the differential of a complex with one rank. -/
theorem squareDet_mk {n : ℕ} (d : Matrix (Fin n) (Fin n) R) :
    squareDet ⟨n, n, d⟩ = (-d).det :=
  dif_pos rfl

/-- Maps of rings commute with the determinant of the differential. -/
theorem squareDet_map (C : TwoTerm R) (φ : R →+* S) : (C.map φ).squareDet = φ C.squareDet := by
  obtain ⟨n, n', d⟩ := C
  by_cases h : n = n'
  · subst h
    rw [squareDet_mk, squareDet_mk, RingHom.map_det]
    congr 1
    ext i j
    simp
  · rw [squareDet, dif_neg h, squareDet, dif_neg h, map_zero]

/-- **The determinants of the differentials** of quasi-isomorphic complexes. -/
theorem Hom.squareDet_eq {C D : TwoTerm R} {f : Hom C D} (hf : f.IsQuis) :
    C.squareDet = f.det * D.squareDet := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  obtain ⟨s⟩ := hf
  have hrank := s.rank_eq
  rw [det_eq s]
  obtain ⟨n, n', d⟩ := C
  obtain ⟨m, m', d'⟩ := D
  dsimp only at hrank
  by_cases h : n = n'
  · subst h
    obtain rfl : m = m' := by omega
    rw [squareDet_mk, squareDet_mk, blockDet, dif_pos hrank]
    have hT : fromBlocks d' (-f.f₁) 0 1 * f.block s.u s.v =
        (fromBlocks d s.v 0 (-1)).submatrix Sum.swap id := by
      rw [Hom.block, fromBlocks_multiply]
      have h₁ : d' * f.f₀ + -f.f₁ * d = 0 := by rw [Matrix.neg_mul, f.comm, add_neg_cancel]
      have h₂ : d' * s.u + -f.f₁ * s.v = -1 := by
        rw [← s.section_eq, neg_sub, Matrix.neg_mul, sub_eq_add_neg]
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · exact congrFun (congrFun h₁ i) j
      · exact congrFun (congrFun h₂ i) j
      · simp
      · simp
    have hdet := congrArg (numberedDet (numbering₂ hrank) (numbering₂ rfl)) hT
    rw [numberedDet_mul _ (numbering₂ hrank), numberedDet_self, numberedDet_swap_left hrank rfl,
      numberedDet_self, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, mul_one] at hdet
    rw [det_neg, det_one, mul_one] at hdet
    rw [det_neg, det_neg]
    simp only [Fintype.card_fin] at hdet ⊢
    have h₁ : ∀ k : ℕ, ((-1) ^ k * (-1) ^ k : R) = 1 := fun k => by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [sign, Nat.mul_succ, pow_add, mul_comm n m]
    linear_combination (-(-1) ^ (m * n) * (-1) ^ n * (-1) ^ m : R) * hdet -
      ((-1) ^ n * d.det : R) * h₁ m - ((-1) ^ n * (-1) ^ m * (-1) ^ m * d.det : R) * h₁ (m * n)
  · have h' : ¬ m = m' := by omega
    rw [squareDet, dif_neg h, squareDet, dif_neg h', mul_zero]

end TwoTerm

variable {M₀ M₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁] [Module R M₀] [Module R M₁]
  {d : M₀ →ₗ[R] M₁}

/-- **The determinants of the differentials of two resolutions** differ by the transition scalar. -/
theorem squareDet_eq_transition_mul (a b : Res d) :
    a.1.cx.squareDet = transition a b * b.1.cx.squareDet := by
  obtain ⟨f, h, hf⟩ := Approx.exists_lift a.1 b.1 b.2
  rw [← det_eq_transition hf]
  exact TwoTerm.Hom.squareDet_eq (Approx.isQuis_of_isLift a.2 b.2 hf)

end DetCohomology

end
