/-
The complex structure of a point of Teichmüller space is determined by periods.
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.FuchsianQuotient
import Canon.Lemmas.FurtherProofs.LaszloSection.ComplexPeriods
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.Functions
import Canon.Lemmas.FurtherProofs.UnitaryBundles.PeriodMap

/-!
# Periods determine the complex structure

A point of Teichmüller space gives the tangent spaces of the moduli space of flat connections a
complex structure.  It takes the class of a cocycle `c` to the class of `c'` if `c' - √-1 c` are the
periods of a holomorphic function: a holomorphic function whose periods are skew-Hermitian is
constant, so these periods determine the class of `c'`.

## Main results

* `UnitaryBundles.isCoboundary_of_hasPeriods`: skew-Hermitian periods.
* `UnitaryBundles.apply_eq_of_hasPeriods`: the complex structure.
-/

noncomputable section

open Filter FlatConnection QuantumRep.SUn Topology UpperHalfPlane
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open LaszloLoops LaszloTheta Matrix
open scoped Manifold ContDiff MatrixGroups Matrix.Norms.L2Operator

namespace UnitaryBundles

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}

/-- A cocycle that gives the periods of a holomorphic function is a coboundary. -/
theorem isCoboundary_of_hasPeriods (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {c : ρ.tangentCocycles} {H : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hH : DifferentiableOn ℂ H upperHalfPlaneSet)
    (hp : HasPeriods h (fun x => ρ.holonomy (FreeGroup.of x)) (fun x => c.1 (FreeGroup.of x)) H) :
    IsCoboundary c := by
  have hR x : ρ.holonomy (FreeGroup.of x) ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    mem_unitaryGroup_iff.2 (ρ.holonomy_mul_star _)
  obtain ⟨_, _, _, P, _, _, _, hP⟩ := exists_isUniformisation_mirrorMarking hg hh
  -- the periods at all points
  have hc x (z : ℍ) : H (mirrorHom h (PresentedGroup.of x) • z : ℍ) =
      c.1 (.of x) + ρ.holonomy (.of x) * H z * star (ρ.holonomy (.of x)) := by
    rw [mirrorHom_of hg hh, ← moebius_coe]
    have hcont (w : ℂ) (hw : w ∈ upperHalfPlaneSet) : ContinuousAt H w :=
      (hH.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hw)).continuousAt
    have h1 : Tendsto (fun w => H (moebius (markedGenerator (mirrorMarking h) x) w)) (𝓝[≠] (z : ℂ))
        (𝓝 (H (moebius (markedGenerator (mirrorMarking h) x) z))) :=
      ((hcont _ (moebius_mem _ z.im_pos)).comp
        ((differentiableOn_halfPlane_moebius _).differentiableAt
          (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).continuousAt).tendsto.mono_left
            nhdsWithin_le_nhds
    refine tendsto_nhds_unique_of_eventuallyEq h1
      (((((hcont z z.im_pos).tendsto.const_mul _).mul_const _).const_add _).mono_left
        nhdsWithin_le_nhds) ?_
    filter_upwards [eventually_ne_notMem_markedOrbit hP z] with w hw
    exact (congrArg H (moebius_coe _ ⟨w, hw.1⟩)).trans (hp.map_generator x ⟨w, hw.1⟩ hw.2)
  obtain ⟨A, hA⟩ := exists_eq_of_mirror_periods hg hh hR (fun x => (c.2.1 _).1) hH hc
  -- the skew-Hermitian part of trace zero
  obtain ⟨B, hBA⟩ : ∃ B, B = (2⁻¹ : ℂ) • (A - star A) := ⟨_, rfl⟩
  have hB : star B = -B := by simp [hBA, ← smul_neg]
  let t := B.trace / n
  have ht : B.trace = t * n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [t, Matrix.trace]
    · exact (div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn)).symm
  have ht' : star t = -t := by
    have h1 : star B.trace = -B.trace := by rw [← trace_conjTranspose, ← star_eq_conjTranspose, hB,
      trace_neg]
    simp only [t, star_div₀, h1, star_natCast, neg_div]
  have hX : star (B - t • 1) = -(B - t • 1) := by
    rw [star_sub, hB, star_smul, ht', star_one]
    module
  have hX' : (B - t • 1).trace = 0 := by
    rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, ht, smul_eq_mul, sub_self]
  refine ⟨B - t • 1, hX, hX', fun w => ?_⟩
  refine congrArg (fun c : ρ.tangentCocycles => c.1 w)
    (tangentCocycles_ext (c' := coboundary ρ ⟨B - t • 1, hX, hX'⟩) fun x => ?_)
  change c.1 _ = B - t • 1 - ρ.holonomy _ * (B - t • 1) * star (ρ.holonomy _)
  have h1 : A = c.1 (.of x) + ρ.holonomy (.of x) * A * star (ρ.holonomy (.of x)) := by
    simpa only [hA] using hc x UpperHalfPlane.I
  have h2 : star A = -c.1 (.of x) + ρ.holonomy (.of x) * star A * star (ρ.holonomy (.of x)) := by
    simpa only [star_add, star_mul, star_star, (c.2.1 _).1, mul_assoc] using congrArg star h1
  have h3 : ρ.holonomy (.of x) * (B - t • 1) * star (ρ.holonomy (.of x)) =
      (2⁻¹ : ℂ) • (ρ.holonomy (.of x) * A * star (ρ.holonomy (.of x)) -
        ρ.holonomy (.of x) * star A * star (ρ.holonomy (.of x))) - t • 1 := by
    rw [mul_sub, sub_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, ρ.holonomy_mul_star, hBA,
      Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul]
  rw [h3, eq_sub_of_add_eq' h1.symm, eq_sub_of_add_eq' h2.symm, hBA]
  module

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))} {c c' : ρ.tangentCocycles}

/-- **The complex structure is determined by periods.** -/
theorem apply_eq_of_hasPeriods (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hL : IsTangentMap ρ L) {J} (hJ : IsRotationBy (IsHarmonicPair h hh ρ.toModuli) J)
    {H : ℂ → Matrix (Fin n) (Fin n) ℂ} (hH : DifferentiableOn ℂ H upperHalfPlaneSet)
    (hp : HasPeriods h (fun x => ρ.holonomy (FreeGroup.of x))
      (fun x => c'.1 (FreeGroup.of x) - Complex.I • c.1 (FreeGroup.of x)) H) : J (L c) = L c' := by
  obtain ⟨c'', hc''⟩ := hL.surjective (J (L c))
  obtain ⟨H', hH', hp'⟩ := exists_holomorphic_hasPeriods hg hh hL hJ hc''
  have h1 : IsCoboundary (c' - c'') := by
    refine isCoboundary_of_hasPeriods hg hh (hH.sub hH') ⟨fun i j => ?_, fun x z hz => ?_⟩
    · exact (hp.isHolomorphicOffOrbit i j).sub (hp'.isHolomorphicOffOrbit i j)
    · change H _ - H' _ = c'.1 _ - c''.1 _ + _ * (H z - H' z) * _
      rw [hp.map_generator x z hz, hp'.map_generator x z hz]
      noncomm_ring
  rw [← hc'', eq_comm, ← sub_eq_zero, ← map_sub]
  exact (hL.eq_zero_iff _).2 h1

end UnitaryBundles
