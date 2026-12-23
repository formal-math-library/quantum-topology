/-
Comparisons of vacua with sections over open sets of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic
import Canon.Lemmas.FurtherProofs.LaszloSection.ConnectionForm
import Canon.Lemmas.FurtherProofs.LaszloSection.VacuumRatio

/-!
# Comparisons over open sets of the moduli space

## Main definitions

* `FurtherProofs.LaszloSection.IsSectionFamilyOn`: smooth families of holomorphic sections of the
  powers of the line bundle over an open set of the moduli space.
* `FurtherProofs.LaszloSection.IsComparisonOn`: factors that turn the values of vacua into such
  sections.
-/

open FurtherTheory.Faithful FlatConnection LaszloLoops LaszloRoute QuantumRep.SUn Set
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherProofs.LaszloSection

variable {g N : ℕ} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The functions `F t`, for the parameters `t` in `U`, are sections of the `k`-th power of the line
bundle over the open set `O` of the moduli space, holomorphic for the complex structure of `h t`.
They are smooth over the irreducible locus, in the point and the parameter together, and over all of
`O` they have continuous derivatives in the parameter. -/
structure IsSectionFamilyOn (Q : QuantumModuli g N 0) (k : ℕ+)
    (h : T → SurfaceGroupExtension g →* SL(2, ℝ)) (hh : ∀ t, IsTeichmullerPoint (h t)) (U : Set T)
    (O : Set (SpecialUnitaryModuli g N 0)) (F : T → Q.Total → ℂ) : Prop where
  continuousOn : ContinuousOn (fun q : T × Q.Total => F q.1 q.2) (U ×ˢ (Q.proj ⁻¹' O))
  smul_mul : ∀ t ∈ U, ∀ (c : Circle) p, Q.proj p ∈ O → F t (c • p) * (c : ℂ) ^ (k : ℕ) = F t p
  contMDiffAt : ∀ t ∈ U, ∀ p : IrrTotal Q, Q.proj p.1 ∈ O →
    ContMDiffAt (𝓘(ℝ, T).prod (𝓡 (moduliDim g N + 1))) 𝓘(ℝ, ℂ) ∞
      (fun q : T × IrrTotal Q => F q.1 q.2.1) (t, p)
  isHolomorphicAt : ∀ t ∈ U, ∀ p : IrrTotal Q, Q.proj p.1 ∈ O →
    Q.IsHolomorphicAt (h t) (hh t) k (fun q => F t q.1) p
  continuousOn_fderiv : ContinuousOn (fun q : T × Q.Total => fderiv ℝ (fun t => F t q.2) q.1)
    (U ×ˢ (Q.proj ⁻¹' O))

/-- The numbers `κ t p w`, for the points `p` of the circle bundle over the open set `O` and the
words `w` that glue the representation below `p`, turn the values of the vacua of all levels into
holomorphic sections over `O`.  The connection forms of these sections are those of the vacua. -/
structure IsComparisonOn (Q : QuantumModuli g N 0) (hN : 2 ≤ N)
    (h : T → SurfaceGroupExtension g →* SL(2, ℝ)) (hh : ∀ t, IsTeichmullerPoint (h t)) (U : Set T)
    (O : Set (SpecialUnitaryModuli g N 0)) (κ : T → Q.Total → List (RootFactor N) → ℂ) : Prop where
  ne_zero : ∀ t ∈ U, ∀ (ρ : Rep g N) (w : List (RootFactor N)) (p : Q.Total), Glues (h t) ρ w →
    Q.proj p = ρ.toModuli → ρ.toModuli ∈ O → κ t p w ≠ 0
  exists_section : ∀ (k : ℕ+) (V : Set T) (φ : T → Module.Dual ℂ (vacuumModule hN k)), IsOpen V →
    V ⊆ U → IsVacuaFamily hN k h V φ → ∃ F : T → Q.Total → ℂ, IsSectionFamilyOn Q k h hh V O F ∧
      (∀ t ∈ V, ∀ (ρ : Rep g N) (w : List (RootFactor N)) (p : Q.Total), Glues (h t) ρ w →
        Q.proj p = ρ.toModuli → ρ.toModuli ∈ O →
          F t p = κ t p w ^ (k : ℕ) * φ t (loopOrbitVector hN k w)) ∧
      ∀ t ∈ V, ∀ p : IrrTotal Q, Q.proj p.1 ∈ O → F t p.1 ≠ 0 → ∀ v,
        Q.cov k (fun q => F t q.1) p v =
          -(connectionForm Q hN (h t) (φ t) (Q.projIrr p) (Q.dproj p v) * F t p.1)

end FurtherProofs.LaszloSection
