import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.TopPower
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Determinant

/-!
# The determinant of a module of constant rank

## Main results

* `LanglandsStatement.RelativeDet.determinant_eq`: it is the top exterior power.
-/

noncomputable section

universe u

namespace LanglandsStatement.RelativeDet

open ExteriorAlgebra

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

/-- The determinants of more forms and vectors than the rank vanish. -/
theorem det_eq_zero_of_rank_lt [Module.Finite R M] [Module.Projective R M] {n : ℕ}
    (hM : ∀ p, Module.rankAtStalk (R := R) M p = n) (ψ : Fin (n + 1) → Module.Dual R M)
    (u : Fin (n + 1) → M) : (Matrix.of fun i j => ψ j (u i)).det = 0 := by
  by_contra h
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ (mt (Ideal.torsionOf_eq_top_iff R _).1 h)
  obtain ⟨w, φ, -, hφ⟩ := LanglandsSpectral.exists_local_frame ⟨P, hP.isPrime⟩ (hM _)
  choose t ht c hc using fun j => hφ (ψ j)
  refine prod_mem (S := P.primeCompl) (fun j (_ : j ∈ Finset.univ) => ht j)
    (hle ((Ideal.mem_torsionOf_iff _ _).2 ?_))
  rw [smul_eq_mul, ← Matrix.det_mul_row]
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    .of fun i => Fin.cons 0 fun l => φ l (u i)
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    .of fun l j => (Fin.cons 0 (c j) : Fin (n + 1) → R) l
  have : (Matrix.of fun i j => t j * (Matrix.of fun i j => ψ j (u i)) i j) = A * B := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [A, B, hc, mul_comm]
  rw [this, Matrix.det_mul, Matrix.det_eq_zero_of_column_eq_zero 0 fun i => by simp [A], zero_mul]

/-- The determinant of a module of constant rank is its top exterior power. -/
theorem determinant_eq [Module.Finite R M] [Module.Projective R M] {n : ℕ}
    (hM : ∀ p, Module.rankAtStalk (R := R) M p = n) : determinant R M = ⋀[R]^n M := by
  have h₁ : ⋀[R]^n M ≤ determinant R M := by
    rw [← exteriorPower.ιMulti_span_fixedDegree, Submodule.span_le]
    rintro _ ⟨w, rfl⟩ v
    have h : exteriorPower.ιMulti R (n + 1) (Fin.cons v w : Fin (n + 1) → M) = 0 :=
      LanglandsSpectral.eq_zero_of_pairingDual_eq_zero _ fun ψ => by
        rw [exteriorPower.pairingDual_ιMulti_ιMulti]
        exact det_eq_zero_of_rank_lt hM ψ _
    have := congrArg Subtype.val h
    rw [exteriorPower.ιMulti_apply_coe, ιMulti_succ_apply] at this
    exact this
  refine le_antisymm (fun x hx => ?_) h₁
  obtain ⟨r, v, φ, hvφ⟩ := LanglandsSpectral.exists_topFrame hM
  let f (s : Fin r) : ExteriorAlgebra R M →ₗ[R] R := liftAlternating (Function.update 0 n
    ((exteriorPower.pairingDual R M n (exteriorPower.ιMulti R n (φ s))).compAlternatingMap
      (exteriorPower.ιMulti R n)))
  have h₂ : ∑ s, f s (ιMulti R n (v s)) = 1 := by
    rw [← hvφ]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [liftAlternating_apply_ιMulti, Function.update_self]
    rfl
  have h₃ (s) : ιMulti R n (v s) ∈ ⋀[R]^n M := (exteriorPower.ιMulti R n (v s)).2
  have h₄ : x = ∑ s, f s x • ιMulti R n (v s) := by
    conv_lhs => rw [← one_smul R x, ← h₂, Finset.sum_smul]
    exact Finset.sum_congr rfl fun s _ =>
      congrArg Subtype.val (apply_smul_comm (f s) ⟨_, h₁ (h₃ s)⟩ ⟨x, hx⟩)
  rw [h₄]
  exact sum_mem fun s _ => Submodule.smul_mem _ _ (h₃ s)

end LanglandsStatement.RelativeDet
