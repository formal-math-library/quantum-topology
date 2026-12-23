/-
The grading of the flat connection of the quaternion frame on the Poincaré sphere.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Grade
import Canon.Lemmas.FurtherNotions.PoincareGrade.RadialWindows

/-!
# The grading four on the Poincaré sphere

The binary icosahedral group contains `±1, ±i, ±j, ±k`, so along the radial path on the Poincaré
sphere four eigenvalues rise, and the flat connection `(i, j, k)` has the grading four.

## Main results

* `FurtherNotions.PoincareGrade.isGrade_unitForm_iff`: the grading.
-/

open Set Module Filter Topology InstantonFloer.Closed FarTopology.InstantonClosed GaugeAnalysis
  Manifold3 FurtherNotions.InstantonFloer BinaryIcosahedral
open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Manifold (RoundThree)

noncomputable section

namespace FurtherNotions.PoincareGrade

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- Translates by `±1, ±i, ±j, ±k` lie over one point of the Poincaré sphere. -/
theorem sphereCover_leftPoint (k : Fin 4) (x : RoundThree) :
    sphereCover Quaternion.binaryIcosahedral (leftPoint k x) =
        sphereCover Quaternion.binaryIcosahedral x ∧
      sphereCover Quaternion.binaryIcosahedral (-leftPoint k x) =
        sphereCover Quaternion.binaryIcosahedral x := by
  have key : ∀ X ∈ elems, ∀ y : RoundThree, unitPoint y = toQuat X * unitPoint x →
      sphereCover Quaternion.binaryIcosahedral y = sphereCover Quaternion.binaryIcosahedral x := by
    intro X hX y hy
    obtain ⟨g, hg, hgX⟩ := Quaternion.exists_mem_binaryIcosahedral_of_mem_elems hX
    obtain ⟨z, hz, hz'⟩ := sphereCover_translate hg x
    rw [hgX, ← hy] at hz'
    rw [← hz, Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective hz')]
  have hv : ∀ y : RoundThree, (unitPoint y).re = y.1 0 ∧ (unitPoint y).imI = y.1 1 ∧
      (unitPoint y).imJ = y.1 2 ∧ (unitPoint y).imK = y.1 3 := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  constructor
  · refine key (![c8 4 0 0 0 0 0 0 0, c8 0 0 4 0 0 0 0 0, c8 0 0 0 0 4 0 0 0,
      c8 0 0 0 0 0 0 4 0] k) (by revert k; decide +kernel) _ ?_
    fin_cases k <;> ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, hv] <;> simp [leftPoint, leftUnit, toQuat, c8]
  · refine key (![c8 (-4) 0 0 0 0 0 0 0, c8 0 0 (-4) 0 0 0 0 0, c8 0 0 0 0 (-4) 0 0 0,
      c8 0 0 0 0 0 0 (-4) 0] k) (by revert k; decide +kernel) _ ?_
    fin_cases k <;> ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, hv] <;> simp [leftPoint, leftUnit, toQuat, c8]

variable [MeasurableSpace (SphereQuotient Quaternion.binaryIcosahedral)]
  [BorelSpace (SphereQuotient Quaternion.binaryIcosahedral)]
  {e : OrientedFrame (SphereQuotient.orientation Quaternion.binaryIcosahedral)}

/-- **The grading on the Poincaré sphere.** -/
theorem isGrade_unitForm_iff
    (he : ∀ a x, mfderiv (𝓡 3) (𝓡 3) (sphereCover Quaternion.binaryIcosahedral) x
      (sphereModel.toFun a x) = e.toFun a (sphereCover Quaternion.binaryIcosahedral x))
    (π : (loopFreeFamily e).Element) (i : ZMod 8) :
    IsGrade (loopFreeFamily e) π (unitForm _) i ↔ i = 4 := by
  have hflow : ∀ᶠ δ in 𝓝[>] (0 : ℝ), SpectralFlow.IsSpectralFlow
      (fun t => shiftedHessian (loopFreeFamily e) π δ (t • unitForm _)) 0 1 4 := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 100 by norm_num)] with δ hδ
    exact isSpectralFlow_radial he sphereCover_leftPoint π hδ.1 hδ.2
  exact ⟨fun h => (eq_of_isGrade h isPath_radial hflow.frequently).symm,
    fun h => h ▸ (isGrade_iff_eventually _ π).2 ⟨_, 4, isPath_radial, hflow, rfl⟩⟩

end FurtherNotions.PoincareGrade
