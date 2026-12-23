/-
Orientations of families of operators, multiplied by a sign.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Multiple
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Fields

/-!
# Orientations multiplied by a sign

## Main results

* `FurtherProofs.Orbifold.Problem.number_smul`: numbers of solutions.
-/

open scoped Manifold ContDiff
open Set Filter MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {Λ Φ Ψ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] [NormedAddCommGroup Ψ]
  [NormedSpace ℝ Ψ]

namespace Problem

variable {Q : Problem 𝒯 Λ Ψ} {K K' : Set (Λ × (M → V))} (o : Q.Signs K) (e : ℤˣ)

theorem Signs.smul_sgn (z : Λ × (M → V)) (L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) :
    (e • o).sgn z L = e * o.sgn z L := by
  unfold sgn
  split_ifs
  exacts [rfl, (mul_zero _).symm]

/-- **The number of solutions** for an orientation which is multiplied by a sign. -/
theorem number_smul (P : Problem 𝒯 Λ Φ) : P.number K' (e • o).sgn = e * P.number K' o.sgn := by
  classical
  refine Eq.trans (finsum_congr fun c => ?_) (smul_finsum (e : ℤ) _).symm
  rw [smul_ite, smul_zero]
  exact if_congr Iff.rfl (o.smul_sgn e _ _) rfl

end Problem

end FurtherProofs.Orbifold
