import Canon.Lemmas.Links2.Proofs.Subfactor.TraceSpace
import Canon.Published2.FiniteVonNeumann

/-!
# Finite von Neumann algebras

A finite von Neumann algebra is a C*-algebra with a faithful trace whose unit ball is complete for
the distance of the trace. The proofs measure this distance by its square, the official version by
the 2-norm, and the two structures on a C*-algebra are the same: they have the same trace and the
same 2-norm.

## Main results

* `Published2.Links.Subfactor.finiteEquiv M`: the two structures of a finite von Neumann algebra.
* `Published2.Links.Subfactor.finiteEquiv_apply`: the traces agree.
* `Published2.Links.Subfactor.finiteEquiv_twoNorm`: the 2-norms agree.
-/

open scoped ComplexOrder Topology
open Filter

universe u

namespace Published2.Links.Subfactor

/-- A sequence of nonnegative numbers tends to zero when its square roots do, and conversely. -/
theorem tendsto_sqrt_iff {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    Tendsto (fun n => √(f n)) atTop (𝓝 0) ↔ Tendsto f atTop (𝓝 0) := by
  refine ⟨fun h => ?_, fun h => by simpa using h.sqrt⟩
  simpa [Real.sq_sqrt, hf] using h.pow 2

/-- Numbers are uniformly small when their square roots are, and conversely. -/
theorem forall_sqrt_lt_iff {f : ℕ → ℕ → ℝ} :
    (∀ ε > 0, ∃ K, ∀ m ≥ K, ∀ n ≥ K, √(f m n) < ε) ↔
      ∀ ε > (0 : ℝ), ∃ K, ∀ m ≥ K, ∀ n ≥ K, f m n < ε := by
  refine ⟨fun h ε hε => ?_, fun h ε hε => ?_⟩
  · exact (h _ (Real.sqrt_pos.2 hε)).imp fun K hK m hm n hn =>
      (Real.sqrt_lt_sqrt_iff_of_pos hε).1 (hK m hm n hn)
  · exact (h _ (pow_pos hε 2)).imp fun K hK m hm n hn => (Real.sqrt_lt' hε).2 (hK m hm n hn)

variable (M : Type u) [CStarAlgebra M]

/-- **The finite von Neumann algebras of the proofs are the official ones**: on every C*-algebra the
two structures correspond to each other. -/
def finiteEquiv : Canon.FiniteVonNeumannAlgebra M ≃ FiniteVonNeumannAlgebra M where
  toFun V :=
    { traceState M with
      pos := V.tr_star_mul_self_pos
      complete := fun u hu h => (V.complete_unitBall u hu (forall_sqrt_lt_iff.1 h)).imp fun a ha =>
        ⟨ha.1, (tendsto_sqrt_iff fun n => V.tr_star_mul_self_re_nonneg (u n - a)).2 ha.2⟩ }
  invFun W :=
    { tr := W.toLinearMap
      tr_mul_comm := W.map_mul_comm
      tr_one := W.map_one
      tr_star_mul_self_pos := W.pos
      complete_unitBall := fun u hu h => (W.complete u hu (forall_sqrt_lt_iff.2 h)).imp fun a ha =>
        ⟨ha.1, (tendsto_sqrt_iff fun n => (Complex.le_def.1 (W.nonneg (u n - a))).1).1 ha.2⟩ }
  left_inv _ := rfl
  right_inv _ := rfl

variable {M}

/-- The two structures have the same trace. -/
theorem finiteEquiv_apply (V : Canon.FiniteVonNeumannAlgebra M) (a : M) :
    (finiteEquiv M V).toTracialState a = V.tr a :=
  rfl

/-- **The 2-norms agree**, for every element of every finite von Neumann algebra. -/
theorem finiteEquiv_twoNorm (V : Canon.FiniteVonNeumannAlgebra M) (a : M) :
    (finiteEquiv M V).twoNorm a = V.twoNorm a :=
  rfl

end Published2.Links.Subfactor
