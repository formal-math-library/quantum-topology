/-
Horizontal sections with values in noncommutative formal series, word by word.
-/
import Canon.Lemmas.KashiwaraVergne.AssExtend
import Canon.Published3.Analysis.FormalConnection
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Horizontal sections with values in noncommutative formal series

The algebra of formal series in finitely many noncommuting letters is the completion of a graded
algebra whose pieces have the words as bases.  A function with values in it is a horizontal section
of a connection exactly when the coefficients of all words satisfy the equation.

## Main result

* `Published3.isFormalHorizontalOn_iff_coeff`
-/

open KV.Ass
open scoped Manifold

namespace Published3

/-- The term of degree `d` of a series is the sum of its words of length `d`. -/
theorem component_eq_sum {K X : Type*} [Field K] [Fintype X] (d : ℕ) (f : KV.Ass K X) :
    GradedCompletion.component (FreeAlgebra.gradedPart K X) d f =
      ∑ v : Fin d → X, coeff (List.ofFn v) f •
        FreeAlgebra.basisFreeMonoid K X (FreeMonoid.ofList (List.ofFn v)) := by
  refine (FreeAlgebra.basisFreeMonoid K X).repr.injective (Finsupp.ext fun w => ?_)
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul]
  obtain ⟨w, rfl⟩ := FreeMonoid.ofList.surjective w
  by_cases hw : w.length = d
  · subst hw
    refine Eq.trans ?_ (Finset.sum_eq_single w.get (fun v _ hv => ?_)
      fun h => absurd (Finset.mem_univ _) h).symm
    · rw [List.ofFn_get, Finsupp.single_eq_same, mul_one]
      rfl
    · rw [Finsupp.single_eq_of_ne', mul_zero]
      exact fun h => hv (List.ofFn_injective
        ((FreeMonoid.ofList.injective h).trans (List.ofFn_get w).symm))
  · refine (repr_coeff_eq_zero f hw).trans (Finset.sum_eq_zero fun v _ => ?_).symm
    rw [Finsupp.single_eq_of_ne', mul_zero]
    exact fun h => hw (FreeMonoid.ofList.injective h ▸ List.length_ofFn)

/-- **Word by word.**  For finitely many letters a function with values in the formal series is a
horizontal section exactly when the coefficient of every word satisfies the equation. -/
theorem isFormalHorizontalOn_iff_coeff {𝕜 K E H M X : Type*} [NontriviallyNormedField 𝕜]
    [NormedField K] [NormedAlgebra 𝕜 K] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
    [Fintype X] {ω : (x : M) → TangentSpace I x →ₗ[𝕜] KV.Ass K X} {g : M → KV.Ass K X} {s : Set M} :
    IsFormalHorizontalOn I ω g s ↔ ∀ x ∈ s, ∀ w : List X, ∃ D : TangentSpace I x →L[𝕜] K,
      HasMFDerivWithinAt I 𝓘(𝕜, K) (fun y => coeff w (g y)) s x D ∧
        ∀ v, D v = coeff w (ω x v * g x) := by
  constructor
  · exact fun h x hx w => h x hx ((FreeAlgebra.basisFreeMonoid K X).coord (FreeMonoid.ofList w))
      w.length
  · intro h x hx φ d
    -- the words of length `d`, numbered
    let e := (Fintype.equivFin (Fin d → X)).symm
    choose D hD hD' using fun i => h x hx (List.ofFn (e i))
    let c (i : Fin (Fintype.card (Fin d → X))) : K :=
      φ (FreeAlgebra.basisFreeMonoid K X (FreeMonoid.ofList (List.ofFn (e i))))
    have key (f : KV.Ass K X) : φ (GradedCompletion.component (FreeAlgebra.gradedPart K X) d f) =
        ∑ i, c i * coeff (List.ofFn (e i)) f := by
      rw [component_eq_sum, map_sum, ← e.sum_comp]
      simp [c, mul_comm]
    refine ⟨∑ i, (ContinuousLinearMap.mul 𝕜 K (c i)).comp (D i), ?_, fun v => ?_⟩
    · have h1 := HasMFDerivWithinAt.sum (t := Finset.univ) fun i _ =>
        (ContinuousLinearMap.mul 𝕜 K (c i)).hasMFDerivAt.comp_hasMFDerivWithinAt x (hD i)
      have h2 : (fun y => φ (GradedCompletion.component (FreeAlgebra.gradedPart K X) d (g y))) =
          ∑ i, (ContinuousLinearMap.mul 𝕜 K (c i)) ∘ fun y => coeff (List.ofFn (e i)) (g y) :=
        funext fun y => by rw [key, Finset.sum_apply]; rfl
      exact h2 ▸ h1
    · rw [key]
      exact (sum_apply Finset.univ _ v).trans
        (Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (hD' i v))

end Published3
