/-
Kempe moves that negate the value of a colouring.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KempeSign
import Canon.Lemmas.LinkPoly.FoamEvaluation.Transposition

/-!
# Kempe moves that negate the value of a colouring

A Kempe move on a sphere that changes neither the numerator nor the Euler characteristic of any
bichrome surface negates the value of the colouring, for any two pigments: by the symmetry of the
values it suffices to know this for neighbouring pigments, where it is the sign rule.

* `GlFoam.DecoratedFoam.colourValue_permute`: renaming pigments renames variables.
* `GlFoam.DecoratedFoam.colourValue_kempe_eq_neg`: the move negates.
-/

namespace GlFoam

open Triangulation LinkPoly.FoamEvaluation

variable {α : Type} [DecidableEq α]

namespace Colouring

variable {N : ℕ} {F : Foam α} {c : Colouring N F} {a b : Fin N}
  {A : Finset (Fin F.numTriangles)}

/-- A union of components stays one when the pigments are renamed. -/
theorem IsKempeClosed.permute (hA : c.IsKempeClosed a b A) (π : Equiv.Perm (Fin N)) :
    (c.permute π).IsKempeClosed (π a) (π b) A := by
  rw [IsKempeClosed, bichrome_permute, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact hA

/-- Renaming pigments commutes with a Kempe move. -/
theorem permute_kempe (hA : c.IsKempeClosed a b A) (π : Equiv.Perm (Fin N)) :
    (c.kempe hA).permute π = (c.permute π).kempe (hA.permute π) := by
  refine ext_pigments fun t => ?_
  ext i
  rw [mem_pigments_permute, pigments_kempe, pigments_kempe]
  have hswap : π.symm (Equiv.swap (π a) (π b) i) = Equiv.swap a b (π.symm i) := by
    simp only [Equiv.swap_apply_def, ← Equiv.symm_apply_eq]
    split_ifs <;> simp
  split_ifs with h
  · simp [Finset.mem_map_equiv, mem_pigments_permute, hswap]
  · rw [mem_pigments_permute]

/-- The bichrome surfaces of two renamed colourings compare as those of the colourings. -/
theorem eulerChar_bichrome_permute_eq {d : Colouring N F}
    (h : ∀ i j, eulerChar F.vertex (d.bichrome i j) = eulerChar F.vertex (c.bichrome i j))
    (π : Equiv.Perm (Fin N)) (i j : Fin N) :
    eulerChar F.vertex ((d.permute π).bichrome i j) =
      eulerChar F.vertex ((c.permute π).bichrome i j) := by
  rw [bichrome_permute, bichrome_permute, h]

end Colouring

namespace DecoratedFoam

variable (F : DecoratedFoam α) {n : ℕ}

/-- Renaming pigments renames the variables in the value of a colouring. -/
theorem colourValue_permute (hF : F.toFoam.IsClosed) (π : Equiv.Perm (Fin (n + 1)))
    (c : Colouring (n + 1) F.toFoam) :
    permuteVars π (F.colourValue c) = F.colourValue (c.permute π) := by
  induction π using Submonoid.induction_of_closure_eq_top_left
    (Equiv.Perm.mclosure_swap_castSucc_succ n) generalizing c with
  | one =>
    rw [permuteVars_one]
    exact congrArg _ (Subtype.ext (funext fun f => by ext; simp [Colouring.permute, Equiv.Perm.one_def]))
  | mul_left ρ hρ π ih =>
    obtain ⟨i, rfl⟩ := hρ
    rw [permuteVars_mul, ih, F.colourValue_permute_swap hF]
    refine congrArg _ (Colouring.ext_pigments fun t => ?_)
    ext x
    simp [Colouring.mem_pigments_permute, Equiv.Perm.mul_def]

/-- A Kempe move of two neighbouring pigments on a sphere negates the value if it changes neither
the numerator nor the Euler characteristics of the bichrome surfaces. -/
theorem colourValue_kempe_eq_neg_of_adjacent {N : ℕ} (hF : F.toFoam.IsClosed)
    {c : Colouring N F.toFoam} {a b : Fin N} (hab : a < b)
    (hside : ∀ k, k ≠ a → k ≠ b → (a < k ↔ b < k)) {A : Finset (Fin F.numTriangles)}
    (hA : c.IsKempeClosed a b A) (hχ : eulerChar F.vertex A = 2)
    (hnum : F.numerator (c.kempe hA) = F.numerator c)
    (hsurf : ∀ i j, eulerChar F.vertex ((c.kempe hA).bichrome i j) =
      eulerChar F.vertex (c.bichrome i j)) :
    F.colourValue (c.kempe hA) = -F.colourValue c := by
  obtain ⟨m, hm⟩ := Colouring.even_sign_kempe hF hab hside hA
  rw [hχ] at hm
  have hden : (c.kempe hA).denominator = c.denominator := by
    unfold Colouring.denominator
    simp only [hsurf]
  have hs : (c.kempe hA).sign = c.sign + 1 + (m + m) := by omega
  unfold colourValue
  rw [hnum, hden, hs, zpow_add₀ (neg_ne_zero.2 one_ne_zero),
    zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_one, Even.neg_one_zpow ⟨m, rfl⟩]
  ring

/-- **A Kempe move on a sphere negates the value** if it changes neither the numerator nor the
Euler characteristics of the bichrome surfaces. -/
theorem colourValue_kempe_eq_neg {N : ℕ} (hF : F.toFoam.IsClosed)
    {c : Colouring N F.toFoam} {a b : Fin N} (hab : a ≠ b) {A : Finset (Fin F.numTriangles)}
    (hA : c.IsKempeClosed a b A) (hχ : eulerChar F.vertex A = 2)
    (hnum : F.numerator (c.kempe hA) = F.numerator c)
    (hsurf : ∀ i j, eulerChar F.vertex ((c.kempe hA).bichrome i j) =
      eulerChar F.vertex (c.bichrome i j)) :
    F.colourValue (c.kempe hA) = -F.colourValue c := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 + 1 := ⟨N - 2, by
    have := Fin.val_ne_of_ne hab
    omega⟩
  set π : Equiv.Perm (Fin (n + 1 + 1)) := Equiv.swap 1 (Equiv.swap a 0 b) * Equiv.swap a 0 with hπ
  have hb₀ : Equiv.swap a 0 b ≠ 0 := by
    intro e
    exact hab ((Equiv.swap a 0).injective (e.trans (Equiv.swap_apply_left a 0).symm)).symm
  have ha : π a = 0 := by
    rw [hπ, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (by simp) hb₀.symm]
  have hb : π b = 1 := by
    rw [hπ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have key := F.colourValue_kempe_eq_neg_of_adjacent hF (a := π a) (b := π b)
    (c := c.permute π) (by rw [ha, hb]; exact Fin.zero_lt_one)
    (fun k hka hkb => by
      rw [ha, hb] at *
      simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, ne_eq, Fin.ext_iff] at *
      omega) (hA.permute π) hχ
    (by rw [← Colouring.permute_kempe hA, F.numerator_permute, F.numerator_permute, hnum])
    (fun i j => by
      rw [← Colouring.permute_kempe hA]
      exact Colouring.eulerChar_bichrome_permute_eq hsurf π i j)
  rw [← Colouring.permute_kempe hA, ← F.colourValue_permute hF, ← F.colourValue_permute hF,
    ← map_neg] at key
  exact (permuteVars π).injective key

end DecoratedFoam

end GlFoam
