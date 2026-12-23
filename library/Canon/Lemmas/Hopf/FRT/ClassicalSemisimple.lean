/-
Complete reducibility for the quantum groups of types B, C and D at parameters of infinite order.
-/
import Canon.Hopf.FRT.Classical.Datum
import Canon.Lemmas.Hopf.FRT.SemisimpleSeparation
import Canon.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.QuantumWeyl.SemisimpleDescent
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Lemmas.RootSystem.FiniteTypeExamples

/-!
# Separation data for types B, C and D

The quantum group of a classical series with a form is of finite type, so at a parameter that is
no root of unity its finite-dimensional modules are semisimple. This gives the invariant vectors
and the bicommutant for the tensor powers of every matrix representation.

## Main results

* `ClassicalSeries.isSemisimpleModule_columnRep`.
* `ClassicalSeries.exists_intertwines_mul_ne_zero`, `ClassicalSeries.mem_span_wordRep`.
-/

open Matrix QuantumGroup Bialgebra.FRT

universe u

namespace ClassicalSeries

variable {S : ClassicalSeries} {n : ℕ}

/-- The Cartan data of types B, C and D are of finite type. -/
theorem isFiniteType_cartanDatum (hS : S ≠ A) (hn : S.minParam ≤ n) :
    (S.cartanDatum n).IsFiniteType := by
  rcases S with _ | _ | _
  · exact absurd rfl hS
  · rename_i o
    cases o
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp only [minParam] at hn; omega⟩
      exact CartanDatum.FiniteTypes.isFiniteType_typeD m
    · exact CartanDatum.FiniteTypes.isFiniteType_typeB n
  · exact CartanDatum.FiniteTypes.isFiniteType_typeC n

variable {k : Type u} [Field k] {t : kˣ} (hS : S ≠ A) (hn : S.minParam ≤ n) (h2 : (2 : k) ≠ 0)
  (ht : ∀ m : ℕ, 0 < m → (t ^ S.scale) ^ m ≠ 1)
include hS hn h2 ht

/-- The matrix representations are semisimple. -/
theorem isSemisimpleModule_columnRep (σ : Type) [Fintype σ] [DecidableEq σ]
    (R : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k] Matrix σ σ k) :
    IsSemisimpleModule (Uq k t (RootDatum.rootLattice (S.cartanDatum n)))
      (RepModule (columnRep R)) := by
  have : FiniteDimensional k (RepModule (columnRep R)) :=
    inferInstanceAs (FiniteDimensional k (σ → k))
  exact Uq.isSemisimpleModule_of_two_ne_zero h2 (isFiniteType_cartanDatum hS hn)
    (fun m hm h => ht m (Nat.pos_of_ne_zero hm) (by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]))
    (addSubgroup_closure_range_single_one _)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (ρ : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k] Matrix ι ι k)

/-- Invariant vectors detect the invariant functions. -/
theorem exists_intertwines_mul_ne_zero (m : ℕ) (g : Matrix (Fin 0 → ι) (Fin m → ι) k)
    (hg : Intertwines (coordFun ρ) g) (hg0 : g ≠ 0) :
    ∃ v : Matrix (Fin m → ι) (Fin 0 → ι) k, Intertwines (coordFun ρ) v ∧ g * v ≠ 0 :=
  Bialgebra.FRT.exists_intertwines_mul_ne_zero (isSemisimpleModule_columnRep hS hn h2 ht) m g hg
    hg0

/-- The tensor powers span the commutant of their intertwiners. -/
theorem mem_span_wordRep (M : ℕ) (X : BlockIndex ι M → k)
    (hX : ∀ (a b : Fin (M + 1)) (g : Matrix (Fin b → ι) (Fin a → ι) k),
      (∀ x, wordRep ρ b x * g = g * wordRep ρ a x) →
      (Matrix.of fun I J => X ⟨b, I, J⟩) * g = g * Matrix.of fun I J => X ⟨a, I, J⟩) :
    X ∈ Submodule.span k (Set.range fun u => fun s : BlockIndex ι M =>
      wordRep ρ s.1 u s.2.1 s.2.2) :=
  mem_span_wordRep_of_forall_intertwiner (isSemisimpleModule_columnRep hS hn h2 ht) M X hX

end ClassicalSeries
