import Canon.Hecke.IsOcneanuTrace
import Canon.Lemmas.Hecke.Tower

/-!
# Ocneanu traces as functionals on the union of the Hecke algebras

An Ocneanu trace is given as a family of functionals, one on each algebra of the tower.  Such a
family is the same as one linear functional on the union of the tower with the values and the rule
of an Ocneanu trace.

## Main results

* `HeckeAlgebraB.isOcneanuTrace_iff_existsUnique_union`.
-/

namespace HeckeAlgebraB

/-- **Ocneanu traces on the union of the tower.**  A family of linear functionals `tr n` on the
Hecke algebras is an Ocneanu trace with parameter `z` exactly when one functional `Tr` on the union
of the algebras restricts to it such that `Tr 1 = 1`, `Tr (x * y) = Tr (y * x)`, and
`Tr (u * g * v) = z * Tr (u * v)` for `u` and `v` from the algebra on `n + 1` strands and the last
generator `g` on `n + 2` strands. -/
theorem isOcneanuTrace_iff_existsUnique_union {R : Type*} [CommRing R] {a b z : R}
    {tr : ∀ n : ℕ, HeckeAlgebraB R a b n →ₗ[R] R} :
    IsOcneanuTrace a b z tr ↔
      ∃! Tr : Limit R a b →ₗ[R] R, (∀ n x, Tr (toLimit a b n x) = tr n x) ∧
        Tr 1 = 1 ∧ (∀ x y, Tr (x * y) = Tr (y * x)) ∧
          ∀ n (u v : HeckeAlgebraB R a b (n + 1)),
            Tr (toLimit a b _ u * toLimit a b (n + 2) (T a b (Fin.last n)) * toLimit a b _ v) =
              z * Tr (toLimit a b _ u * toLimit a b _ v) := by
  constructor
  · intro h
    refine ⟨Limit.liftLinear a b tr h.map_incl, ⟨fun n x => Limit.liftLinear_toLimit a b tr _ n x,
      ?_, fun x y => ?_, fun n u v => ?_⟩, fun Tr hTr => LinearMap.ext fun y => ?_⟩
    · rw [← map_one (toLimit a b 0), Limit.liftLinear_toLimit, h.map_one]
    · obtain ⟨n, x, y, rfl, rfl⟩ := exists_toLimit_eq₂ a b x y
      simp only [← map_mul, Limit.liftLinear_toLimit, h.map_mul_comm n x y]
    · rw [← toLimit_incl a b (Nat.le_succ (n + 1)) u, ← toLimit_incl a b (Nat.le_succ (n + 1)) v]
      simp only [← map_mul, Limit.liftLinear_toLimit]
      rw [h.markov, h.map_incl]
    · obtain ⟨n, x, rfl⟩ := exists_toLimit_eq a b y
      rw [hTr.1, Limit.liftLinear_toLimit]
  · rintro ⟨Tr, ⟨hTr, h1, hc, hm⟩, -⟩
    refine ⟨fun n => ?_, fun n x => ?_, fun n x y => ?_, fun n u v => ?_⟩
    · rw [← hTr, map_one, h1]
    · rw [← hTr, toLimit_incl, hTr]
    · rw [← hTr, ← hTr, map_mul (toLimit a b _), map_mul (toLimit a b _), hc]
    · rw [← hTr, ← hTr, map_mul (toLimit a b _), map_mul (toLimit a b _), map_mul (toLimit a b _),
        toLimit_incl, toLimit_incl, hm]

end HeckeAlgebraB
