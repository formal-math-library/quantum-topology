/-
The pairing of the periods of two twisted forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Degree.Pairing
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Bracket

/-!
# The pairing of harmonic classes

The pairing of Atiyah and Bott of the periods of two twisted holomorphic forms is a multiple of the
imaginary part of the Hermitian product of the forms.

## Main results

* `FurtherTheory.Faithful.atiyahBottPairing_harmonicPeriod`
-/

open Complex Matrix MeasureTheory FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open scoped ComplexConjugate MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {ι : RelatorGroup g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}

/-- **The pairing of harmonic classes** is the imaginary part of the Hermitian product of the
twisted forms. -/
theorem atiyahBottPairing_harmonicPeriod (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    (hpc : IsProperCocompact ι) {χ : ℂ → ℝ} (hχ : IsCutoff ι χ)
    {f f' : ℂ → Matrix (Fin n) (Fin n) ℂ} (hf : IsAdjointDifferential h ρ f)
    (hf' : IsAdjointDifferential h ρ f') {c c' : ρ.tangentCocycles}
    (hc : ∀ x, c.1 (FreeGroup.of x) = harmonicPeriod h hh hf (PresentedGroup.of (some x)))
    (hc' : ∀ x, c'.1 (FreeGroup.of x) = harmonicPeriod h hh hf' (PresentedGroup.of (some x))) :
    atiyahBottPairing c c' =
      -(1 / (2 * π ^ 2)) * ∫ z, χ z * (inner ℂ (toVec (f' z)) (toVec (f z))).im := by
  obtain ⟨P, hPs, -, -, hPd, hPe⟩ := exists_skewPrimitive hh hf
  obtain ⟨Q, hQs, -, -, hQd, hQe⟩ := exists_skewPrimitive hh hf'
  have key := atiyahBottPairing_eq_integral_crossDensity hg hh hι hpc hχ (c := c) (c' := c')
    (hPs.of_le ENat.LEInfty.out) (hQs.of_le ENat.LEInfty.out)
    (fun x z hz => by rw [hι, hPe x z hz, hc]) fun x z hz => by rw [hι, hQe x z hz, hc']
  have e : ∀ z, χ z * crossDensity (vecTracePairing n) P Q z =
      -4 * (χ z * (inner ℂ (toVec (f' z)) (toVec (f z))).im) := fun z => by
    by_cases hz : χ z = 0
    · simp [hz]
    have hzU := hχ.tsupport_subset (subset_tsupport _ hz)
    rw [inner_toVec]
    have h1 : (star (f z) * f' z).trace = conj (star (f' z) * f z).trace := by
      rw [← star_def, ← trace_conjTranspose, ← star_eq_conjTranspose, star_mul, star_star]
    have h2 := trace_mul_comm (f z) (star (f' z))
    simp only [crossDensity, fderiv_apply_eq_dz, hPd z hzU, hQd z hzU, vecTracePairing_apply]
    simp [add_mul, mul_add, mul_sub, h1, h2]
    ring
  simp only [e, integral_const_mul] at key
  field_simp
  linarith

end FurtherTheory.Faithful
