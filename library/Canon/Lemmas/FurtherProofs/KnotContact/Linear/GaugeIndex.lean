/-
The index of a linear problem with slow ends in weighted spaces.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugeEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugeEquiv

/-!
# The index of gauged problems

A gauged problem is Fredholm in the weighted spaces for all small weights, if its ends are slow.

## Main results

* `KnotContact.DiscProblem.IsGaugedBy.exists_index`
-/

open MeasureTheory Set

noncomputable section

namespace KnotContact

open Gluing (endWeight isWeight_endWeight)

namespace DiscProblem.IsGaugedBy

variable {P : DiscProblem} {Φ : ℂ → Vec →L[ℂ] Vec} {T : Option (Fin P.arity) → ℝ → Vec →L[ℝ] Vec}
  {X : Finset ℂ} (h : P.IsGaugedBy Φ T)
include h

/-- **The index** of a gauged problem with slow ends, for all small weights. -/
theorem exists_index (hX : P.IsMarkedBy X) {n : Option (Fin P.arity) → ℤ}
    (hT : ∀ e, IsSlowEnd (T e) (n e)) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ δ' : ℝ, |2 * δ' - δ| < δ₀ → 2 * δ' ≠ δ →
      let A :=
        ScaledHalfPlane.operator X (endWeight X δ δ') (fun s => (P.frame s).range) P.potential
      A.IsFredholm ∧ A.toLinearMap.index =
        (if 2 * δ' < δ then n none else n none - 1) - ∑ i, n (some i) := by
  have hinj : Function.Injective fun i => (P.puncture i : ℂ) :=
    Complex.ofReal_injective.comp h.injective_puncture
  have hXP : {a ∈ X | a.im = 0} = Finset.univ.image fun i => (P.puncture i : ℂ) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨ha, ha0⟩ => ?_, ?_⟩
    · have h1 : ((a.re : ℝ) : ℂ) = a := Complex.ext rfl ha0.symm
      obtain ⟨i, hi⟩ := (hX.2 a.re).1 (h1 ▸ ha)
      exact ⟨i, hi ▸ h1⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(hX.2 _).2 ⟨i, rfl⟩, Complex.ofReal_im _⟩
  obtain ⟨δ₀, hδ₀, hind⟩ := exists_index_endWeight hX.1 (B := gaugePotential Φ P.potential)
    (h.contDiffOn_gaugePotential hX).continuousOn
    (T := Function.extend (fun i => (P.puncture i : ℂ)) (fun i => T (some i)) 0)
    (n := Function.extend (fun i => (P.puncture i : ℂ)) (fun i => n (some i)) 0)
    (fun a ha ha0 => by
      have h1 : a ∈ {a ∈ X | a.im = 0} := Finset.mem_filter.2 ⟨ha, ha0⟩
      rw [hXP] at h1
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
      rw [hinj.extend_apply, hinj.extend_apply]
      exact ⟨h.hasEnd i, hT _⟩) h.hasTop (hT none)
  refine ⟨δ₀, hδ₀, fun δ hδ δ' h1 h2 => ?_⟩
  obtain ⟨C, hw⟩ := isWeight_endWeight hX.1 δ δ'
  obtain ⟨M, N, -, -, hMN⟩ := h.exists_equiv hX hw
  obtain ⟨h3, h4⟩ := hind δ hδ δ' h1 h2
  have h5 := FloerAnalysis.isFredholm_equiv_comp h3 M.symm N
  rw [h4, hXP, Finset.sum_image hinj.injOn] at h5
  simp only [hinj.extend_apply] at h5
  intro A
  have h6 : A = (N : _ →L[ℝ] _) ∘L ScaledHalfPlane.operator X (endWeight X δ δ')
      (ScaledHalfPlane.realBoundary 3) (gaugePotential Φ P.potential) ∘L (M.symm : _ →L[ℝ] _) :=
    ContinuousLinearMap.ext fun ξ => by
      simpa using hMN (M.symm ξ)
  exact h6 ▸ h5

end DiscProblem.IsGaugedBy

end KnotContact

end
