/-
Translation of multiples of the trivial theory of a line by a linear series.
-/
import Canon.Lemmas.FurtherTheory.GiventalAction.TranslationAdd
import Canon.Lemmas.FurtherTheory.Moduli.TautologicalRelations

/-!
# Translation by a linear series

On the Deligne–Mumford spaces the terms of the translation by `cz` of the classes
`a_{g,n} v₁ ⋯ v_n` of a line push forward, by the dilaton equation, to
`c^m (2g-2+n)(2g-1+n) ⋯ (2g-3+n+m) a_{g,n+m} v₁ ⋯ v_n`.

## Main results

* `FurtherTheory.Translation.derivative_pow_line`: the powers of the derivative.
* `FurtherTheory.Translation.isPushforward_translationTerm_line`: the terms.
-/

open AlgebraicTopology Finset ModuliIntersectionData StableMappingClass StableMappingClass.Recon

noncomputable section

namespace FurtherTheory.Translation

variable {M : ModuliIntersectionData.{1}}

/-- The derivative along `cz` of the classes `a_{g,n} v₁ ⋯ v_n` of a line. -/
theorem derivative_pow_line (hM : M.IsDeligneMumford) (c : ℂ) (a : ℕ → ℕ → ℂ) {g n : ℕ}
    (h : 2 < 2 * g + n) (m : ℕ) (v : Fin n → ℂ) :
    (derivative M (fun k => if k = 1 then c else 0) ^ m) (fun g n v => (a g n * ∏ i, v i) • 1)
        g n v =
      (c ^ m * (∏ j ∈ range m, (2 * (g : ℂ) - 2 + n + j)) * a g (n + m) * ∏ i, v i) • 1 := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    let Φ : M.ClassFamily ℂ := fun g k v =>
      (a g (k + 1) * (c * (2 * (g : ℂ) - 2 + k)) * ∏ i, v i) • 1
    have e : derivative M (fun k => if k = 1 then c else 0) (fun g n v => (a g n * ∏ i, v i) • 1)
        g (n + m) = Φ g (n + m) := funext fun x => by
      refine IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM (by omega))
        (isPushforward_derivative hM _ _ (by omega) le_rfl x) ?_
      have h1 := IsPushforward.smul (a g (n + m + 1) * (∏ i, x i) * c)
        (Moduli.kappa_zero hM (g := g) (n := n + m) (by omega))
      rw [Fin.sum_univ_eq_sum_range fun k => ((a g (n + m + 1) *
          ∏ i, (Fin.snoc x (if k = 1 then c else 0) : Fin (n + m + 1) → ℂ) i) •
            (1 : ComplexCohomology (M.space g (n + m + 1)))) * M.psiClass (Fin.last (n + m)) ^ k,
        Finset.sum_eq_single_of_mem 1 (mem_range.2 (by omega)) fun k _ hk => by
          simp [hk, Fin.prod_univ_castSucc]]
      refine Eq.mp ?_ h1
      congr 1
      · simp [Fin.prod_univ_castSucc, mul_assoc]
      · rw [smul_smul]
        congr 1
        push_cast
        ring
    rw [pow_succ, Module.End.mul_apply, derivative_pow_congr _ m e]
    refine (ih fun g k => a g (k + 1) * (c * (2 * (g : ℂ) - 2 + k))).trans ?_
    congr 1
    rw [Finset.prod_range_succ, pow_succ, add_assoc n m 1]
    push_cast
    ring

/-- **The terms of the translation by `cz` on a line** push forward to
`c^m (2g-2+n)(2g-1+n) ⋯ (2g-3+n+m) a_{g,n+m} v₁ ⋯ v_n`. -/
theorem isPushforward_translationTerm_line (hM : M.IsDeligneMumford) (c : ℂ) (a : ℕ → ℕ → ℂ)
    {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → ℂ) (m : ℕ) :
    IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n)
      (M.translationTerm (fun k => if k = 1 then c else 0) (fun g n v => (a g n * ∏ i, v i) • 1)
        g n m v)
      ((c ^ m * (∏ j ∈ range m, (2 * (g : ℂ) - 2 + n + j)) * a g (n + m) * ∏ i, v i) • 1) := by
  rw [← derivative_pow_line hM c a h m v]
  exact isPushforward_translationTerm hM (by simp) h v m _ fun k _ x ⟨i, hi⟩ => by
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero, zero_smul]

end FurtherTheory.Translation
