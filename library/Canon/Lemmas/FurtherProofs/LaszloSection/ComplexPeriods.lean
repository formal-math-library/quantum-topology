/-
Holomorphic functions on the conjugate curve with complex periods.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TangentForm
import Canon.Lemmas.FurtherProofs.LaszloSection.Periods

/-!
# Holomorphic functions with complex periods

The complex structure of a point of Teichmüller space multiplies the tangent vectors of the
irreducible locus by `√-1`.  If it takes the class of a cocycle `c` to the class of a cocycle `c'`,
then `c' - √-1 c` is the cocycle of periods of a holomorphic matrix function on the conjugate curve.

## Main results

* `FurtherProofs.LaszloSection.exists_holomorphic_hasPeriods`
-/

open Complex Set FlatConnection QuantumRep.SUn
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherProofs.LaszloSection

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}

/-- An antiholomorphic matrix function that the marked generators change by affine maps becomes a
holomorphic function on the conjugate curve. -/
theorem hasPeriods_comp_mirror {c : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ}
    {P : ℂ → Matrix (Fin n) (Fin n) ℂ} (hP : IsAffineSection h ρ c P)
    (hd : ∀ z ∈ upperHalfPlaneSet, dz P z = 0) :
    DifferentiableOn ℂ (fun z => P (mirror z)) upperHalfPlaneSet ∧
      HasPeriods h (fun x => ρ.holonomy (FreeGroup.of x)) c fun z => P (mirror z) := by
  have h1 : DifferentiableOn ℂ (fun z => P (mirror z)) upperHalfPlaneSet := fun z hz => by
    have h2 := (hP.differentiableAt (mirror_mem.2 hz)).hasFDerivAt.comp z
      mirror.toContinuousLinearEquiv.hasFDerivAt
    refine (differentiableAt_of_dzbar_eq_zero h2.differentiableAt ?_).differentiableWithinAt
    have h3 := hd _ (mirror_mem.2 hz)
    have h4 : mirror 1 = -1 := by simp [mirror_apply]
    have h5 : ∀ v, fderiv ℝ (P ∘ mirror) z v = fderiv ℝ P (mirror z) (mirror v) := fun v =>
      congrArg (· v) h2.fderiv
    rw [dz] at h3
    refine Eq.trans ?_ (neg_eq_zero.2 h3)
    change (2⁻¹ : ℂ) • (fderiv ℝ (P ∘ mirror) z 1 + I • fderiv ℝ (P ∘ mirror) z I) = _
    rw [h5, h5, h4, mirror_I, map_neg, ← smul_neg, neg_sub, neg_add_eq_sub]
  refine ⟨h1, fun i j => ?_, fun x z _ => ?_⟩
  · exact differentiableOn_pi.1 (differentiableOn_pi.1 (h1.mono sdiff_subset) i) j
  · refine Eq.trans ?_ (hP.apply_moebius x _ (mirror_mem.2 z.2))
    rw [← moebius_coe]
    change P (mirror (moebius (reflectConj (markedGenerator h x)) z)) = _
    rw [moebius_reflectConj, mirror_mirror]

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))} {c c' : ρ.tangentCocycles}

/-- A form of a tangent vector has a primitive with the periods of any cocycle of the vector. -/
theorem exists_isAffineSection (hL : IsTangentMap ρ L) {b : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hb : IsTangentForm h ρ (L c) b) : ∃ P, IsAffineSection h ρ (fun x => c.1 (FreeGroup.of x)) P ∧
      ∀ z ∈ upperHalfPlaneSet, dz P z = b z := by
  obtain ⟨L', c', P, hL', h1, hP, hd⟩ := hb
  obtain rfl := hL.unique hL'
  obtain ⟨X, -, -, hX⟩ := (hL.eq_zero_iff (c - c')).1 (by rw [map_sub, h1, sub_self])
  refine ⟨fun z => P z + X, ⟨hP.contDiffOn.add contDiffOn_const, fun x z hz => ?_⟩, fun z hz => ?_⟩
  · have h2 : c.1 (FreeGroup.of x) - c'.1 (FreeGroup.of x) = _ := hX (FreeGroup.of x)
    rw [hP.apply_moebius x z hz, mul_add, add_mul, sub_eq_iff_eq_add.1 h2]
    abel
  · rw [← hd z hz, dz, dz, fderiv_add_const]

/-- **Holomorphic functions with complex periods**: the complex structure takes the class of `c` to
the class of `c'`, and `c' - √-1 c` are the periods of a holomorphic function on the conjugate
curve. -/
theorem exists_holomorphic_hasPeriods (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hL : IsTangentMap ρ L) {J} (hJ : IsRotationBy (IsHarmonicPair h hh ρ.toModuli) J)
    (hc : L c' = J (L c)) : ∃ H : ℂ → Matrix (Fin n) (Fin n) ℂ,
      DifferentiableOn ℂ H upperHalfPlaneSet ∧ HasPeriods h (fun x => ρ.holonomy (FreeGroup.of x))
        (fun x => c'.1 (FreeGroup.of x) - I • c.1 (FreeGroup.of x)) H := by
  obtain ⟨f, -, hf, hfJ, -⟩ := IsTangentForm.exists_holomorphic hL hg hh hJ
  obtain ⟨P, hP, hPd⟩ := exists_isAffineSection hL (hf (L c))
  obtain ⟨P', hP', hPd'⟩ := exists_isAffineSection hL (hf (L c'))
  refine ⟨_, hasPeriods_comp_mirror (hP'.sub (hP.const_smul I)) fun z hz => ?_⟩
  have h1 := (dz_add (hP'.differentiableAt hz) ((hP.const_smul (-I)).differentiableAt hz)).1
  rw [(dz_const_smul (-I) (hP.differentiableAt hz)).1, hPd z hz, hPd' z hz, hc, hfJ _ z hz,
    ← add_smul, add_neg_cancel, zero_smul] at h1
  simpa [sub_eq_add_neg, Pi.add_def] using h1

end FurtherProofs.LaszloSection
