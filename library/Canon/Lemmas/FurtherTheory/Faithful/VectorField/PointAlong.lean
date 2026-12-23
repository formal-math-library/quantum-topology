/-
The vector fields of points along a torus of representations are holomorphic.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Dictionary
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HolomorphicPart
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.PointField
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusGauge

/-!
# The vector fields of points are holomorphic

Tangent vectors along a family of representations that comes from gauge transformations depend
holomorphically on the parameter when they have smooth one-forms whose antiholomorphic derivatives
are exact, up to the commutator with the connection.  The forms with support near a point of the
surface are of this kind.

## Main results

* `FurtherTheory.Faithful.IsGaugeFamily.isHolomorphicAlong`: the criterion;
* `FurtherTheory.Faithful.InducedTorus.isHolomorphicAlong_pointVector`: the vector fields of points.
-/

open Complex FlatConnection Function Matrix QuantumRep.SUn Set LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ι : RelatorGroup g →* SL(2, ℝ)} {σ : RelatorGroup g →* Equiv.Perm (Fin n)}
  {ρ₀ : IrreducibleRep g n d}
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] (hA : IsModuliAtlas g n d)
  (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
  {J : irreducibleModuli g n d →
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
  (hJ : ∀ m, IsRotationBy (IsHarmonicPair h hh m) (J m))
  (hC : ∀ m, HasHolomorphicFunctionsAt (𝓡 (moduliDim g n)) (fun m => J m) m)

include hA hg hJ hC

/-- **Tangent vectors with forms whose antiholomorphic derivatives are exact**, up to the commutator
with the connection, depend holomorphically on the parameter. -/
theorem IsGaugeFamily.isHolomorphicAlong {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {F : V → IrreducibleRep g n d} {u : V → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hu : IsGaugeFamily h ρ₀ F u)
    (hβ : ∀ z ∈ upperHalfPlaneSet, Differentiable ℂ fun a => (u a z)⁻¹ * dz (u a) z)
    {v : V → EuclideanSpace ℝ (Fin (moduliDim g n))} {b : V → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hb : ContDiffOn ℝ ∞ (uncurry b) (univ ×ˢ upperHalfPlaneSet))
    (hb0 : ∀ a, ∀ z ∈ upperHalfPlaneSet, Matrix.trace (b a z) = 0)
    (hbv : ∀ a, IsTangentForm h (F a) (v a) (b a))
    (hex : ∀ a w, ∃ e, IsAffineSection h (F a) 0 e ∧ ∀ z ∈ upperHalfPlaneSet,
      cderiv (w, I • w) (fun c => b c z) a - (gaugeVariation u (w, I • w) a z * b a z -
        b a z * gaugeVariation u (w, I • w) a z) = dz e z) :
    IsHolomorphicAlong (𝓡 (moduliDim g n)) (fun m => J m) (fun a => (F a).toModuli) v := by
  have hE0 : ∀ a w, ∀ z ∈ upperHalfPlaneSet, dz (gaugeVariation u (w, I • w) a) z = 0 :=
    fun a w z hz => by
      rw [hu.dz_gaugeVariation _ a hz, (differentiableAt_iff_cderiv_eq_zero
        ((hβ z hz a).restrictScalars ℝ)).1 (hβ z hz a), mul_zero, zero_mul]
  obtain ⟨φ, hφ, hφa, hφv, hφe⟩ := exists_holomorphicPart hg hh hu.isSmoothFamilyAt hb hb0 hbv
    (fun a w => hu.isAffineSection (w, I • w) a) hE0 hex
  exact isHolomorphicAlong_of_cderiv_eq hA hg hJ hC hu.isSmoothFamilyAt
    (hu.isHolomorphicInto hA hg hJ hβ) hφa hφv hφ (fun a w => hu.isAffineSection (w, I • w) a) hE0
    hφe

/-- **The vectors of a point depend holomorphically on the parameter** of the torus. -/
theorem InducedTorus.isHolomorphicAlong_pointVector (T : InducedTorus ι σ ρ₀)
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (hpc : IsProperCocompact ι)
    {i j : Fin n} (hij : i ≠ j) {x : ℂ} (hx : x ∈ upperHalfPlaneSet) :
    IsHolomorphicAlong (𝓡 (moduliDim g n)) (fun m => J m) (fun a => (T.rep a).toModuli)
      fun a => T.pointVector h a i j x := by
  refine (T.isGaugeFamily hι).isHolomorphicAlong hA hg hh hJ hC
    (fun _ hz => T.differentiable_inv_mul_dz_gauge hz)
    (b := fun a => T.pointSum a i j x)
    (fun p hp => (T.contDiffAt_pointSum p.1 i j hpc hx hp.2).contDiffWithinAt)
    (fun a z hz => T.trace_pointSum a i j hpc hx hij hz)
    (fun a => T.isTangentForm_pointVector a hA hg hh hι hpc hx hij)
    fun a w => ⟨0, ⟨contDiffOn_const, fun x z _ => by simp⟩, fun z hz => ?_⟩
  rw [gaugeVariation, Matrix.inv_eq_right_inv (T.gauge_mul_star a z)]
  refine (sub_eq_zero.2 (T.cderiv_pointSum a i j hpc hx hz w)).trans ?_
  simp [dz]

end FurtherTheory.Faithful
