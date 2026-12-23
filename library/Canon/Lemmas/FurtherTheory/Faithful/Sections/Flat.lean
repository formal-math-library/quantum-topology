/-
Flat sections of the Verlinde bundles, and uniqueness of the heat equation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic
import Canon.Lemmas.FurtherNotions.ExplicitFormula.HeatLaws
import Canon.Lemmas.QuantumRep.HitchinOperator

/-!
# Flat sections of the Verlinde bundles

## Main definitions

* `FurtherTheory.Faithful.IsUniqueUpToScalars`: the operators of Hitchin's heat equation are unique
  up to scalars.
* `FurtherTheory.Faithful.HasSmoothFlatSections`: flat sections that are smooth along paths.
-/

open FlatConnection FurtherNotions.ExplicitFormula QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- The operators of the heat equation of level `k` are determined by its laws up to scalars on
holomorphic sections. -/
def IsUniqueUpToScalars (k : ℕ+) : Prop :=
  ∀ u u', HasHeatLaws Q k u → HasHeatLaws Q k u' →
    ∀ (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (hc : IsSmoothMarkingCurve c) (t : ℝ),
      ∃ a : ℂ, ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t), ∀ p,
        u' (c t) (markingVelocity c t) s p = u (c t) (markingVelocity c t) s p + a * s p

/-- Through every non-zero vector of every fibre of the Verlinde bundle passes a flat
section of the projectivised bundle that is smooth along paths, jointly in the time and in
the point of the circle bundle. -/
def HasSmoothFlatSections (k : ℕ+) (u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)) : Prop :=
  ∀ h hh, ∀ s ∈ Q.verlindeFibre k h hh, s ≠ 0 → ∃ T, Q.IsFlatSection k u T ∧ T h = s ∧
    ∀ c, IsSmoothMarkingCurve c →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
        fun q : ℝ × IrrTotal Q => T (c q.1) q.2

end FurtherTheory.Faithful

end
