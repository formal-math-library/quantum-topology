/-
The signed count of holomorphic disks modulo two.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.HeegaardFloer.Holomorphic.Orientation

/-!
# The signed count modulo two

When every disk has a sign and finitely many of the counted classes have disks, the signed count
reduces modulo two to the count over the field with two elements.

## Main results

* `FurtherNotions.KnotFloer.intCast_signedCount`: the reduction.
-/

namespace FurtherNotions.KnotFloer

open HeegaardFloer

open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  (o : CoherentOrientation 𝒥 (torus a) (torus b))
  (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))

/-- **The signed count modulo two** is the count over the field with two elements. -/
theorem intCast_signedCount {x y : ↥(torus a ∩ torus b)}
    {P Q : WhitneyClass (torus a) (torus b) x.1 y.1 → Prop}
    (hPQ : ∀ φ, P φ ↔ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 ∧ Q φ)
    (hs : ∀ φ, P φ → ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x.1 y.1 φ,
      o.diskSign J φ O = 1 ∨ o.diskSign J φ O = -1)
    (hfin : {φ | P φ ∧ (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x.1 y.1
      φ).Nonempty}.Finite) :
    ((o.signedCount J x y P : ℤ) : ZMod 2) = diskCount SymmetricProductSpace.mk a b J x.1 y.1 Q := by
  classical
  refine ((Int.castAddHom (ZMod 2)).map_finsum (hfin.subset fun φ hφ => ?_)).trans
    (finsum_congr fun φ => ?_)
  · by_contra he
    apply hφ
    by_cases hP : P φ
    · have h0 := Set.not_nonempty_iff_eq_empty.1 fun h => he ⟨hP, h⟩
      exact (if_pos hP).trans (finsum_mem_eq_zero_of_forall_eq_zero fun O hO =>
        absurd hO (Set.eq_empty_iff_forall_notMem.1 h0 O))
    · exact if_neg hP
  by_cases hP : P φ
  · rw [if_pos hP, if_pos ((hPQ φ).1 hP), Int.coe_castAddHom]
    set M := unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x.1 y.1 φ with hM
    rcases M.finite_or_infinite with hf | hf
    · refine Eq.trans ?_
        (congrArg (fun n : ℕ => (n : ZMod 2)) (Set.ncard_eq_toFinset_card M hf).symm)
      beta_reduce
      rw [finsum_mem_eq_finite_toFinset_sum _ hf, Int.cast_sum,
        Finset.sum_congr rfl (g := fun _ => (1 : ZMod 2)) fun O hO => ?_, Finset.sum_const,
        nsmul_one]
      rcases hs φ hP O (hf.mem_toFinset.1 hO) with e | e <;> rw [e] <;> decide
    · refine Eq.trans ?_ (congrArg (fun n : ℕ => (n : ZMod 2)) hf.ncard.symm)
      beta_reduce
      rw [finsum_mem_eq_zero_of_infinite, Int.cast_zero, Nat.cast_zero]
      refine hf.mono fun O hO => ⟨hO, ?_⟩
      rcases hs φ hP O hO with e | e <;> simp [Function.mem_support, e]
  · rw [if_neg hP, if_neg fun h => hP ((hPQ φ).2 h), map_zero]

end FurtherNotions.KnotFloer
