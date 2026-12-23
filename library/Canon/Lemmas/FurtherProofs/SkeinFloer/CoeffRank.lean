/-
The rank of a skein module under an extension of the field of coefficients.
-/
import Canon.Lemmas.Skein.ModuleCoeffChange
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The rank of a skein module over a larger field

A homomorphism of fields `f : k → F` with `f a = A` carries a basis of the skein module over `k` at
`a` to a family which spans the skein module over `F` at `A`, so that the rank does not grow.

## Main results

* `FurtherProofs.SkeinFloer.rank_skeinModule_le`: this statement.
* `FurtherProofs.SkeinFloer.rank_skeinModule_le_ratFunc`: the same for `ℚ(A)`.
-/

open scoped Manifold ContDiff Polynomial
open Skein

noncomputable section

namespace FurtherProofs.SkeinFloer

universe v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] (o : Manifold.Orientation I M)

/-- **The rank does not grow** when the field of coefficients is extended. -/
theorem rank_skeinModule_le {k F : Type v} [Field k] [Field F] {a : kˣ} {A : Fˣ} (f : k →+* F)
    (hA : f a = A) :
    Module.rank F (SkeinModule o F A) ≤ Module.rank k (SkeinModule o k a) := by
  let b := Module.Basis.ofVectorSpace k (SkeinModule o k a)
  let c := SkeinModule.coeffChange o f hA
  have hc : ∀ v, c v ∈ Submodule.span F (Set.range (c ∘ b)) := fun v => by
    have hv : v ∈ Submodule.span k (Set.range b) := by
      rw [b.span_eq]
      trivial
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul r u _ hu => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hu
  have htop : Submodule.span F (Set.range (c ∘ b)) = ⊤ := Submodule.eq_top_iff'.2 fun v => by
    induction v using SkeinModule.induction_on with
    | hmk L => rw [← SkeinModule.coeffChange_mk o f hA L]; exact hc _
    | hadd u w hu hw => exact add_mem hu hw
    | hsmul r u hu => exact Submodule.smul_mem _ r hu
  rw [← rank_top F (SkeinModule o F A), ← htop, ← b.mk_eq_rank'']
  exact (rank_span_le _).trans Cardinal.mk_range_le

/-- **The rank over `ℚ(A)`** is at least the rank over every field of characteristic zero at a
transcendental parameter. -/
theorem rank_skeinModule_le_ratFunc {F : Type} [Field F] [CharZero F] {A : Fˣ}
    (hA : Function.Injective (Polynomial.aeval (A : F) : ℚ[X] →ₐ[ℚ] F)) :
    Module.rank F (SkeinModule o F A) ≤
      Module.rank (RatFunc ℚ) (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) :=
  rank_skeinModule_le o
    (IsFractionRing.lift (A := ℚ[X]) (K := RatFunc ℚ)
      (g := (Polynomial.aeval (A : F) : ℚ[X] →ₐ[ℚ] F).toRingHom) hA) (by
    rw [Units.val_mk0, ← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap]
    exact Polynomial.aeval_X _)

end FurtherProofs.SkeinFloer

end
