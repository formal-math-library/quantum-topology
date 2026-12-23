/-
Coherent signs of linear equations on the cylinder and on punctured surfaces.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.LoopTerms
import Canon.Lemmas.FloerApplications.Taubes.Systems.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.ParallelMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexNormal

/-!
# Coherent signs

The operators `∂/∂s + i ∂/∂t + a` on the cylinder whose terms `a` tend to nondegenerate loops have
signs, once further unknowns and equations make them invertible. The signs multiply if the cylinder
is cut, and they are the complex ones for complex linear limits. There are signs for the linear
equations on a punctured surface, too, which multiply if an equation on the cylinder is attached to
an end.

## Main definitions

* `FarFloer.Taubes.AreLoopSigns σ d`: coherent signs on the cylinder, and degrees of the limits.
* `FarFloer.Taubes.CylinderSystem.signBy σ`: the sign of a system on the cylinder.
* `FarFloer.Taubes.AreSurfaceSigns σ d hY r ν`: coherent signs on a punctured surface.
-/

universe u

open Complex EmbeddedContact Filter Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot
open MetricFrame.End (laterPieces)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N] {n : ℕ} (T : MetricFrame J N n)

theorem isParallel_mulI :
    IsParallel (MetricBundle.trivial T ℂ) (.trivial T ℂ) mulI.toLinearMap :=
  ⟨fun _ _ => rfl, fun _ _ _ => (map_zero _).symm⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N]

/-- The multiplication by `i` on functions of class `L²_1`. -/
def jetsI : (MetricBundle.trivial T ℂ).jets →L[ℝ] (MetricBundle.trivial T ℂ).jets :=
  MetricBundle.mapJets (isParallel_mulI T)

/-- The multiplication by `i` on square integrable functions. -/
def squareI : Lp ℂ 2 T.volume →L[ℝ] Lp ℂ 2 T.volume := mulI.compLpL 2 T.volume

end Complex

/-- The symmetric loops without periodic solutions. -/
abbrev Loop : Type :=
  {A : ℝ → ℂ →L[ℝ] ℂ // Ends.IsSymmetricLoop A ∧ IsNondegeneratePotential A}

/-- A loop as a term of order zero over the circle. -/
def loopTerm : (ℝ → ℂ →L[ℝ] ℂ) → CircleTerm := exists_loopTerm.choose

/-- The operators over the cylinder that tend to `A` for large times and to `B` for small ones. -/
def loopOperators (A B : Loop) : Set (CylinderSobolev →L[ℝ] CylinderSquare) :=
  circleBundle.lineOperators (Ψ := circleEnd (-1)) (.trivial circleMetric.cylinder ℂ)
    ![.id ℝ ℂ, mulI] (.id ℝ ℂ) (.id ℝ ℂ) (loopTerm A.1) (loopTerm B.1)

variable (σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare)
  (d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2)

/-- The signs `σ₀` of the operators over the cylinder multiply if the cylinder is cut, and they are
the complex signs for complex linear limits. The parities are sums of the degrees `d` of the limits,
which are zero for complex linear ones. -/
structure AreLoopSigns : Prop where
  isNormalLine : IsNormalLine (Γ := (⊥ : Subgroup (Equiv.Perm Loop))) atTop
    (fun a : Ioi (0 : ℝ) => laterPieces (Ψ := circleEnd (-1)) ℂ
      (fun c => (circleMetric.isIdentification_translate c).trivial) a) loopOperators 1 1
    {A | ∀ t z, A.1 t (I * z) = I * A.1 t z}
    (fun _ _ => complexSigns (jetsI circleMetric.cylinder) (squareI circleMetric.cylinder))
    fun A B => σ₀ A.1 B.1
  hasParity (A B : Loop) : HasParity (loopOperators A B) (d A.1 + d B.1)
  eq_zero (A : Loop) : (∀ t z, A.1 t (I * z) = I * A.1 t z) → d A.1 = 0

/-- The sign of a system on the cylinder. -/
def CylinderSystem.signBy (ℓ : CylinderSystem) : ℤ := σ₀ (ℓ.limit 1) (ℓ.limit (-1)) ℓ.operator

variable {M : Type u} {v : Parametrisation M} [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Y : v.Domain → ℂ} (hY : IsSurfaceField v σ l Y)
  {R : Type*} [LinearOrder R] (r : v.Domain → R) (ν : SurfaceSystem v → ℤ)

/-- The signs `ν` of the regular systems on a surface have the relative signs of operators with the
same limits, they do not change along paths, and they multiply if systems on the cylinder are
attached to the ends, in the order `r` of the ends of each side. Complex linear systems have the
sign one. -/
structure AreSurfaceSigns : Prop where
  mul_eq_sign {S S' : SurfaceSystem v} {κ κ' : ℝ} (h : S.IsRegular hY κ) (h' : S'.IsRegular hY κ') :
    (∀ p ∈ v.punctures, S.limit p = S'.limit p) →
    (∀ z ∈ v.interior, ∀ P, S.term z (0, P) = S'.term z (0, P)) →
      ν S * ν S' = sign (S.operator hY h.isBoundedTerm) (S'.operator hY h'.isBoundedTerm)
  eq_of_norm_sub_le (m n : ℕ) {κ : ℝ} : 0 < κ → ∃ ε > 0, ∀ (A : v.Domain → ℝ → ℂ →L[ℝ] ℂ)
    (B B' : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ) (f f' : Fin m → v.Domain → ℂ)
    (g g' : Fin n → v.Domain → ℂ), SurfaceSystem.IsRegular ⟨B, A, m, n, f, g⟩ hY κ →
      IsBoundedTerm v B' → (∀ z ∈ v.interior, ∀ P, ‖B' z (0, P)‖ ≤ 1 / 4 * ‖P‖) →
      HasEndLoops σ l A B' → (∀ z ∈ v.interior, ‖B' z - B z‖ ≤ ε) →
      (∀ i, ‖squareVector hY (f' i) - squareVector hY (f i)‖ ≤ ε) →
      (∀ i, ‖squareVector hY (g' i) - squareVector hY (g i)‖ ≤ ε) →
      SurfaceSystem.IsRegular ⟨B', A, m, n, f', g'⟩ hY (κ / 2) ∧
        ν ⟨B', A, m, n, f', g'⟩ = ν ⟨B, A, m, n, f, g⟩
  attach {ℓ : CylinderSystem} {κ : ℝ} : ℓ.IsRegular → 0 < κ → ∃ ε > 0, ∃ κ' > 0, ∃ a : ℝ,
    ∀ (S : SurfaceSystem v) (p : v.Domain) (ρ x : ℝ), S.IsRegular hY κ → p ∈ v.punctures →
      S.limit p = ℓ.limit (-σ p) → S.IsClose σ l p ρ ε → a ≤ ρ → ρ + a ≤ x →
      (S.attach σ l p x ℓ).IsRegular hY κ' ∧
        ν (S.attach σ l p x ℓ) = (-1) ^ (ℓ.border.n * ((∑ j ∈ v.punctures with
          σ j = σ p ∧ r j < r p, d (S.limit j)).val + if σ p = 1 then S.border.n else 0)) *
            (ν S * ℓ.signBy σ₀)
  eq_one {S : SurfaceSystem v} {κ : ℝ} {b : ValueBorder v.Domain} : S.IsRegular hY κ →
    (∀ z ∈ v.interior, ∀ q : ℂ × ℂ × ℂ, S.term z (I • q) = I * S.term z q) → S.border = b.double →
      ν S = 1

end FarFloer.Taubes
