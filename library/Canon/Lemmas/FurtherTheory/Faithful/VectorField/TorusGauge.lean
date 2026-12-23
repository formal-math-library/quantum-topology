/-
Tori of monomial representations are holomorphic in the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.GaugeFamily
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusSmooth

/-!
# The torus of monomial representations is holomorphic

The logarithmic derivative of the diagonal gauge transformations of a torus of monomial
representations is the diagonal matrix of the form of the parameter, which is complex linear in the
parameter.  So the torus is a holomorphic family of points of the moduli space.

## Main results

* `FurtherTheory.Faithful.InducedTorus.inv_mul_dz_gauge`: the logarithmic derivative.
* `FurtherTheory.Faithful.InducedTorus.isHolomorphicInto`: the torus is holomorphic.
-/

open Complex FlatConnection Function Matrix QuantumRep.SUn Set LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful.InducedTorus

variable {g n : ℕ} {d : ZMod n} {ι : RelatorGroup g →* SL(2, ℝ)}
  {σ : RelatorGroup g →* Equiv.Perm (Fin n)} {ρ₀ : IrreducibleRep g n d} (T : InducedTorus ι σ ρ₀)
  {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- The gauge transformations of a torus. -/
theorem isGaugeFamily (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) :
    IsGaugeFamily h ρ₀ T.rep T.gauge where
  isSmoothFamilyAt := T.isSmoothFamilyAt
  contDiffOn := fun p hp => (T.contDiffAt_gauge p.1 hp.2).contDiffWithinAt
  isUnit := fun a z _ => ⟨⟨T.gauge a z, star (T.gauge a z), T.gauge_mul_star a z,
    mul_eq_one_comm.1 (T.gauge_mul_star a z)⟩, rfl⟩
  apply_moebius := fun a x z hz => by
    rw [← hι]
    exact T.gauge_moebius a (FreeGroup.of x) hz

/-- The derivative of the gauge transformations. -/
theorem dz_gauge (a : Fin T.dim → ℂ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    dz (T.gauge a) z = T.gauge a z * diagonal ((T.form a).1 z) := by
  have h1 := hasFDerivAt_pi.2 fun k => ((ofRealCLM.hasFDerivAt.comp z ((imCLM.hasFDerivAt.comp z
    ((T.hasDerivAt_potential a hz k).hasFDerivAt.restrictScalars ℝ)).const_mul 2)).mul_const I).cexp
  have h2 := (diagonalLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp z h1
  have h3 : HasFDerivAt (T.gauge a) _ z := h2
  rw [dz, h3.fderiv]
  ext k j
  rw [gauge, phaseMatrix, diagonal_mul_diagonal]
  rcases eq_or_ne k j with rfl | hk
  · simp
    linear_combination cexp (2 * (T.potential a z k).im * I) * re_add_im ((T.form a).1 z k) -
      cexp (2 * (T.potential a z k).im * I) * ((T.form a).1 z k).re * I_sq
  · simp [hk]

/-- The logarithmic derivative of the gauge transformations is the form of the parameter. -/
theorem inv_mul_dz_gauge (a : Fin T.dim → ℂ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    (T.gauge a z)⁻¹ * dz (T.gauge a) z = diagonal ((T.form a).1 z) := by
  have h1 : star (T.gauge a z) * T.gauge a z = 1 := mul_eq_one_comm.1 (T.gauge_mul_star a z)
  rw [T.dz_gauge a hz, Matrix.inv_eq_left_inv h1, ← mul_assoc, h1, one_mul]

/-- It is holomorphic in the parameter. -/
theorem differentiable_inv_mul_dz_gauge {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    Differentiable ℂ fun a => (T.gauge a z)⁻¹ * dz (T.gauge a) z := by
  simp only [T.inv_mul_dz_gauge _ hz]
  let L : (Fin T.dim → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun a => diagonal ((T.form a).1 z)
      map_add' := fun a b => by rw [map_add]; exact (diagonal_add _ _).symm
      map_smul' := fun c a => by rw [map_smul]; exact diagonal_smul c ((T.form a).1 z) }
  exact L.toContinuousLinearMap.differentiable

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] (hA : IsModuliAtlas g n d)
  (hg : 2 ≤ g) {hh : IsTeichmullerPoint h}
  {J : irreducibleModuli g n d →
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
  (hJ : ∀ m, IsRotationBy (IsHarmonicPair h hh m) (J m))
  (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)

include hA hg hJ hι

/-- **The torus is a holomorphic family** of points of the moduli space. -/
theorem isHolomorphicInto :
    IsHolomorphicInto (𝓡 (moduliDim g n)) (fun m => J m) fun a => (T.rep a).toModuli :=
  (T.isGaugeFamily hι).isHolomorphicInto hA hg hJ fun _ hz => T.differentiable_inv_mul_dz_gauge hz

end FurtherTheory.Faithful.InducedTorus
