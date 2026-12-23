import Canon.Lemmas.Analysis.StoneVonNeumann.Gaussian
import Canon.Published3.Analysis.WeylSystem

/-!
# Weyl systems of a complex structure

The proof of von Neumann's uniqueness theorem writes the symplectic form as `ω(u, v) = ⟪J u, v⟫`
with an orthogonal complex structure `J`. Its Weyl systems are the official ones for this form, with
the same phase and the same Gaussian average.

## Main results

* `Published3.Links.WeylSystem.phase_eq`: the phases.
* `Published3.Links.WeylSystem.isWeylSystem_iff`: the Weyl systems.
* `Published3.Links.WeylSystem.gaussianAverage_eq`: the Gaussian averages.
-/

open MeasureTheory Published.Quantum
open scoped InnerProductSpace

namespace Published3.Links.WeylSystem

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {J : V →ₗᵢ[ℝ] V}
  {ω : LinearMap.BilinForm ℝ V}

/-- **The phase of the proof is the Weyl multiplier** of the form `ω(u, v) = ⟪J u, v⟫`. -/
theorem phase_eq (hω : ∀ u v, ω u v = ⟪J u, v⟫_ℝ) (u v : V) :
    _root_.WeylSystem.phase J u v = weylMultiplier ω u v := by
  rw [_root_.WeylSystem.phase, weylMultiplier, hω, neg_mul]

variable [FiniteDimensional ℝ V] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {W : V → unitary (H →L[ℂ] H)}

/-- **The Weyl systems of the proof are the official ones** for the form `ω(u, v) = ⟪J u, v⟫` of an
orthogonal complex structure `J` on a finite-dimensional space. -/
theorem isWeylSystem_iff (hJ : ∀ v, J (J v) = -v) (hω : ∀ u v, ω u v = ⟪J u, v⟫_ℝ) :
    _root_.WeylSystem.IsWeylSystem J (fun v => (W v : H →L[ℂ] H)) ↔ IsWeylSystem ω W := by
  have he : ∀ u v, _root_.WeylSystem.phase J u v =
      Complex.exp (-(ω u v / 2 : ℝ) * Complex.I) := fun u v => by
    rw [phase_eq hω, weylMultiplier]
    congr 1
    push_cast
    ring
  refine ⟨fun h => ⟨fun v => ?_, fun u v => ?_, fun u x => ?_⟩, fun h => ⟨fun u v x => ?_,
    fun v => Unitary.norm_map (W v),
    ((Published.Links.WeylSystem.isWeylSystem_iff W).1 h).continuous_apply⟩⟩
  · exact (hω v v).trans (_root_.WeylSystem.inner_complexStructure_self hJ v)
  · ext x
    rw [← he]
    exact h.mul u v x
  · exact (h.cont x).comp (continuous_id.smul continuous_const)
  · rw [he]
    exact DFunLike.congr_fun (h.mul_eq u v) x

/-- **The Gaussian averages agree.** -/
theorem gaussianAverage_eq [MeasurableSpace V] [BorelSpace V]
    (h : _root_.WeylSystem.IsWeylSystem J fun v => (W v : H →L[ℂ] H)) (h' : IsWeylSystem ω W) :
    _root_.WeylSystem.gaussianAverage h = gaussianAverage h' := by
  ext x
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [_root_.WeylSystem.weight, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

end Published3.Links.WeylSystem
