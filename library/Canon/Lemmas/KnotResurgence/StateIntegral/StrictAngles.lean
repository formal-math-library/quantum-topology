/-
State integrals converge for triangulations with a strict angle structure.
-/
import Canon.Lemmas.KnotResurgence.StateIntegral.ShapeForm

/-!
# State integrals and strict angle structures

If the gluing equations of a Neumann–Zagier datum have a strict angle structure, then its state
integral converges for every complex number `b` with positive real part.

## Main results

* `NeumannZagierDatum.exists_hasStateIntegral`
-/

open Complex FurtherTheorems.StateIntegral

open scoped Real

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι} {b : ℂ} {l m : ι → ℤ}

/-- **The state integral converges if there is a strict angle structure** with angles `θ`, `θ''` and
`θ'` such that `2 π Re (lⱼ b - mⱼ / b)` lies between `-Q θ''ⱼ` and `Q θ'ⱼ`, where `Q` is the real
part of `b + b⁻¹`.  Its analytic continuation is then the integral itself. -/
theorem exists_hasStateIntegral (hB : D.B.det ≠ 0) {θ θ'' : ι → ℝ}
    (hθ : ∀ j, 0 < θ j ∧ 0 < θ'' j ∧ θ j + θ'' j < π)
    (h : ∀ i, ∑ j, (D.A i j * θ j + D.B i j * θ'' j) = π * D.ν i) (hb : 0 < b.re)
    (hlm : ∀ j, 2 * π * (l j * b - m j / b).re ∈
      Set.Ioo (-((b + b⁻¹).re * θ'' j)) ((b + b⁻¹).re * (π - θ j - θ'' j))) :
    ∃ s, D.HasStateIntegral b l m s ∧ FurtherTheorems.StateIntegral.HasStateIntegral D.quadraticMatrix
      1 (fun j => l j + shift D j / 2) (fun j => m j - shift D j / 2) b s := by
  obtain ⟨s, hs⟩ := exists_hasShapeIntegral_iff.2 ⟨hb, hB, (θ, θ''), funext fun i => by
    rw [← h i, Finset.sum_add_distrib]
    rfl, fun j => ⟨hθ j, hlm j⟩⟩
  have hs' := hasReducedValue_of_hasShapeIntegral hs
  exact ⟨_, hs', (hasStateIntegral_iff hs).1 hs'⟩

end NeumannZagierDatum
