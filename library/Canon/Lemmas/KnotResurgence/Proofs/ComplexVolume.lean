/-
The imaginary part of a complex volume of a Neumann–Zagier datum.
-/
import Canon.Bridge.Proofs.Hyperbolic.FiniteVolumeInvariance
import Canon.Hyperbolic.BlochInvariant.Proofs.Cusps
import Canon.KnotResurgence.ComplexVolume
import Canon.Lemmas.KnotResurgence.GeometricVolume
import Canon.Lemmas.KnotResurgence.VolumeData
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.CrossRatio

/-!
# The imaginary part of a complex volume

The real parts of the logarithms of the shapes solve the homogeneous gluing equations, and so do
their imaginary parts less the flattening.  Two such solutions pair to zero in the symplectic form,
so in the imaginary part of a complex volume only the Bloch–Wigner dilogarithms of the shapes
remain.  At the shapes of the complete hyperbolic structure their sum is the volume.

## Main results

* `NeumannZagierDatum.IsComplexVolume.im_eq_neg_sum_blochWigner`
* `NeumannZagierDatum.IsComplexVolume.im_eq_neg_volume`: the imaginary part is minus the
  hyperbolic volume.
-/

noncomputable section

open Complex Finset Hyperbolic

open scoped Real

namespace NeumannZagierDatum

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι} {V : ℂ}

/-- **The imaginary part of a complex volume** is minus the sum of the Bloch–Wigner dilogarithms of
the shapes. -/
theorem IsComplexVolume.im_eq_neg_sum_blochWigner (h : D.IsComplexVolume V) :
    V.im = -∑ j, blochWigner (D.z j) := by
  obtain ⟨m, Z, Z'', hZ, hA, rfl⟩ := h
  have hr : ∀ i, ∑ j, ((D.A i j : ℝ) * (Z j).re + D.B i j * (Z'' j).re) = 0 := fun i => by
    simpa using congrArg re (hA i)
  have hi : ∀ i, ∑ j, ((D.A i j : ℝ) * ((Z j).im - π * D.f j) +
      D.B i j * ((Z'' j).im - π * D.f'' j)) = 0 := fun i => by
    have h₁ : ∑ j, ((D.A i j : ℝ) * (Z j).im + D.B i j * (Z'' j).im) = π * D.ν i := by
      simpa using congrArg im (hA i)
    have h₂ : ∑ j, ((D.A i j : ℝ) * D.f j + D.B i j * D.f'' j) = D.ν i := by
      rw [← congrFun D.flattening i]
      simp [Matrix.mulVec, dotProduct, sum_add_distrib]
    rw [← sub_eq_zero.2 h₁, ← h₂, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hs : ∑ j, ((Z j).re * ((Z'' j).im - π * D.f'' j) -
      (Z'' j).re * ((Z j).im - π * D.f j)) = 0 := by
    exact_mod_cast D.sum_symplectic_eq_zero (x := fun j => ((Z j).re : ℂ))
      (y := fun j => ((Z'' j).re : ℂ)) (x' := fun j => (((Z j).im - π * D.f j : ℝ) : ℂ))
      (y' := fun j => (((Z'' j).im - π * D.f'' j : ℝ) : ℂ)) (fun i => mod_cast hr i)
      fun i => mod_cast hi i
  have key : ∀ j, (dilog (1 / D.z j) + (Z'' j - log (1 - 1 / D.z j)) * Z j -
      (Z j - π * I * D.f j) * (Z'' j + π * I * D.f'' j) / 2).im =
        -blochWigner (D.z j) + ((Z j).re * ((Z'' j).im - π * D.f'' j) -
          (Z'' j).re * ((Z j).im - π * D.f j)) / 2 := fun j => by
    have h₁ : Real.log ‖(D.z j)⁻¹‖ = -(Z j).re := by
      rw [← (hZ j).1, norm_inv, norm_exp, Real.log_inv, Real.log_exp]
    have h₂ : (log (1 - (D.z j)⁻¹)).re = (Z'' j).re := by
      rw [log_re, ← one_div, ← (hZ j).2, norm_exp, Real.log_exp]
    rw [← KashaevVolumeConjecture.blochWigner_inv, blochWigner, h₁, ← one_div, ← log_im]
    simp [h₂, div_ofNat_im]
    ring
  have h0 : ((m : ℂ) * ((π ^ 2 / 6 : ℝ) : ℂ)).im = 0 := by
    rw [← ofReal_intCast, ← ofReal_mul, ofReal_im]
  rw [add_im, h0, zero_add, im_sum, sum_congr rfl fun j _ => key j, sum_add_distrib, ← sum_div, hs,
    zero_div, add_zero, sum_neg_distrib]

end

variable {M : Type*} [TopologicalSpace M] {T : TuraevViro.GluedTetrahedra M} [DecidableEq T.Tet]
  {D : NeumannZagierDatum T.Tet} {V : ℂ}

/-- **The complex volume at the complete structure.** At the shapes of the complete hyperbolic
structure of an ideal triangulation the imaginary part of a complex volume is minus the hyperbolic
volume of the manifold, whichever complete structure measures it. -/
theorem IsComplexVolume.im_eq_neg_volume (h : D.IsComplexVolume V) (hz : T.IsGeometricShape D.z)
    (S : CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ) : V.im = -S.volume.toReal := by
  obtain ⟨S₀, x₀, ρ, hvol, hρ, -, hsum⟩ := hz.exists_sum_blochWigner
  rw [h.im_eq_neg_sum_blochWigner, hsum, S₀.volume_eq_of_isOrientableManifold S
    (CompleteStructure.isOrientableManifold_of_isOriented hρ.isOriented) hvol]

end NeumannZagierDatum

end
