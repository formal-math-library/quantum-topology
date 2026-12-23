import Canon.FockGoncharov.DonaldsonThomas.Proofs.SignCoherence
import Canon.Published2.Cluster.SeedRun

/-!
# Sequences of seed mutations at real values

The proof of the sign coherence of Donaldson–Thomas transformations follows the values of the
variables of a seed along a sequence of exchanges.  The official sequence of seed mutations changes
a family in a field together with its matrix.  For real values the first entry is the same.

## Main results

* `Published2.Links.SeedRun.mutateAlong_comp`: for labels of any kind, numbered by a bijection.
* `Published2.Links.SeedRun.exchangeRun_eq`: for labels that are numbers.
-/

open GarsideBaxter.DonaldsonThomas Cluster

namespace Published2.Links.SeedRun

/-- **Sequences of mutations.**  A bijection of the labels with the first `m` numbers carries the
values after a sequence of exchanges to the official ones. -/
theorem mutateAlong_comp {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {m : ℕ}
    {ex' : Finset (Fin m)} (e : ι ≃ Fin m) (f : ex ≃ ex') (hf : ∀ k, (f k : Fin m) = e k)
    (ks : List ex) (B : Matrix ι ex ℤ) (x : ι → ℝ) :
    (Published2.SeedRun.mutateAlong (ks.map f) (x ∘ e.symm, B.submatrix e.symm f.symm)).1 =
      exchangeRun B ks x ∘ e.symm := by
  induction ks generalizing B x with
  | nil => rfl
  | cons k ks ih =>
    rw [exchangeRun, ← ih]
    refine congrArg (fun S => (Published2.SeedRun.mutateAlong (ks.map f) S).1) (Prod.ext ?_ ?_)
    · rw [exchangeValues, Function.update_comp_equiv, Equiv.symm_symm, ← hf,
        ← Equiv.prod_comp e.symm, ← Equiv.prod_comp e.symm]
      simp [SkewSymmetrizableSeed.mutationAt, hf]
    · ext i j
      simp [SkewSymmetrizableSeed.mutationAt, matrixMutation, hf, e.symm_apply_eq, f.symm_apply_eq]

/-- For labels that are numbers the values after a sequence of exchanges are the official ones. -/
theorem exchangeRun_eq {m : ℕ} {ex : Finset (Fin m)} (B : Matrix (Fin m) ex ℤ) (ks : List ex)
    (x : Fin m → ℝ) : exchangeRun B ks x = (Published2.SeedRun.mutateAlong ks (x, B)).1 := by
  simpa using (mutateAlong_comp (.refl _) (.refl _) (fun _ => rfl) ks B x).symm

end Published2.Links.SeedRun
