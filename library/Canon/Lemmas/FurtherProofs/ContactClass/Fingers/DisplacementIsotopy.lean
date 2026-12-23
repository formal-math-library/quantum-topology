/-
The displacement of the binding of an open book is the end of an isotopy.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Displacement
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Feet

/-!
# The displacement of the binding is an isotopy

Displacements by shorter and shorter vectors join the displacement of the binding with the
identity.

## Main results

* `FurtherProofs.ContactClass.exists_displacement_isotopy`: the displacement in the direction of
  given phases, as the end of a smooth family of injective immersions.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- **The displacement of the binding is an isotopy.** -/
theorem exists_displacement_isotopy {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) {ψ : Fin n → ℝ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hper : ∀ i e, ψ i (e + 2 * Real.pi) = ψ i e) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : ℝ → M → M) (β : ℝ → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => f p.1 p.2) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Injective (f s) ∧ ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) (f s) x)) ∧
      (∀ x, f 0 x = x) ∧ IsDisplacement T ψ ε β (f 1) ∧
      ∀ s x, (∀ i e w, x = T i (e, w) → 16 * ε ≤ ‖w‖) → f s x = x := by
  obtain ⟨f, β, hf, hi, hβ, hβI, hβ1, hβ0, hT, hx⟩ := exists_tube_displacement_isotopy T
    (D := fun i e => ε * Complex.exp (ψ i e * Complex.I))
    (fun i => contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp (hψ i)).mul
      contDiff_const).cexp)) (fun i e => by rw [hper]) hε
    fun i e => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hε.le]
  refine ⟨f, β, hf, hi, fun x => ?_, ?_, hx⟩
  · by_cases h : ∃ i p, x = T i p
    · obtain ⟨i, ⟨e, w⟩, rfl⟩ := h
      rw [hT, Complex.ofReal_zero, zero_mul, mul_zero, add_zero]
    · exact hx 0 x fun i e w hw => absurd ⟨i, _, hw⟩ h
  · obtain ⟨h1, h1'⟩ := hi 1 (right_mem_Icc.2 zero_le_one)
    exact ⟨hε, hf.comp (contMDiff_const.prodMk contMDiff_id), h1, h1', hβ, hβI, hβ1, hβ0,
      fun i e w => by rw [hT, Complex.ofReal_one, one_mul], hx 1⟩

end FurtherProofs.ContactClass
