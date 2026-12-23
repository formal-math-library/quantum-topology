import Canon.Lemmas.Legendrian.FrontLinking
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Legendrian isotopy is symmetric and transitive

An isotopy run backwards is an isotopy, and two of them run one after the other with a smooth
change of time are one.  Hence Legendrian isotopic links have the same Thurston–Bennequin numbers,
and two links with different numbers are not Legendrian isotopic.

## Main statements

* `Knot.Link.LegendrianIsotopic.symm`, `Knot.Link.LegendrianIsotopic.trans`.
* `Knot.Link.IsThurstonBennequinNumber.of_legendrianIsotopic`: invariance of the number.
* `Knot.Link.not_legendrianIsotopic_of_number_ne`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.Link

variable {n : ℕ} {L L' L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Legendrian isotopy is symmetric. -/
theorem LegendrianIsotopic.symm (h : L.LegendrianIsotopic L') : L'.LegendrianIsotopic L := by
  obtain ⟨σ, F, hF, h0, h1, hL⟩ := h
  refine ⟨σ.symm, fun u => (F (1 - u)).reindex σ.symm, fun i => ?_, by simp [h1], ?_,
    fun u i t => hL (1 - u) (σ.symm i) t⟩
  · have hG := hF (σ.symm i)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hG ⊢
    exact (hG.contDiff.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)).contMDiff
  · simp only [sub_self, h0]
    ext i t
    simp [reindex, sublink]

/-- Legendrian isotopy is transitive. -/
theorem LegendrianIsotopic.trans (h : L.LegendrianIsotopic L') (h' : L'.LegendrianIsotopic L'') :
    L.LegendrianIsotopic L'' := by
  obtain ⟨σ, F, hF, hF0, hF1, hFL⟩ := h
  obtain ⟨τ, G, hG, hG0, hG1, hGL⟩ := h'
  have glue : ∀ u : ℝ, 1 / 3 ≤ u → u ≤ 2 / 3 →
      (F (Real.smoothTransition (3 * u))).reindex τ = G (Real.smoothTransition (3 * u - 2)) := by
    intro u h1 h2
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), hF1, hG0]
  refine ⟨σ * τ, fun u => if u < 1 / 2 then (F (Real.smoothTransition (3 * u))).reindex τ
      else G (Real.smoothTransition (3 * u - 2)), fun i => ?_, ?_, ?_, fun u => ?_⟩
  · have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition (3 * p.1), p.2) :=
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
    have hB : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition (3 * p.1 - 2), p.2) :=
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd
    have hF' := hF (τ i)
    have hG' := hG i
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hF' hG' ⊢
    refine ContDiff.contMDiff (contDiff_iff_contDiffAt.2 fun p => ?_)
    rcases lt_or_ge p.1 (1 / 2) with hp | hp
    · refine ((hF'.contDiff.comp hA).contDiffAt (x := p)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually_lt
        (continuousAt_const (y := (1 / 2 : ℝ))) hp] with q hq
      simp only [if_pos hq]
      rfl
    · refine ((hG'.contDiff.comp hB).contDiffAt (x := p)).congr_of_eventuallyEq ?_
      filter_upwards [(continuousAt_const (y := (1 / 3 : ℝ))).eventually_lt
        continuous_fst.continuousAt (show (1 / 3 : ℝ) < p.1 by linarith)] with q hq
      rcases lt_or_ge q.1 (1 / 2) with hq' | hq'
      · simp only [if_pos hq']
        rw [glue q.1 hq.le (by linarith)]
        rfl
      · simp only [if_neg hq'.not_gt]
        rfl
  · beta_reduce
    rw [if_pos (by norm_num), mul_zero, Real.smoothTransition.zero, hF0]
    ext i t
    rfl
  · beta_reduce
    rw [if_neg (by norm_num), show (3 : ℝ) * 1 - 2 = 1 by norm_num, Real.smoothTransition.one, hG1]
  · beta_reduce
    split_ifs with hu
    · exact fun i t => hFL _ (τ i) t
    · exact hGL _

/-- Legendrian isotopic links have the same Thurston–Bennequin numbers. -/
theorem IsThurstonBennequinNumber.of_legendrianIsotopic {z : ℤ}
    (hz : L.IsThurstonBennequinNumber z) (h : L.LegendrianIsotopic L') :
    L'.IsThurstonBennequinNumber z := by
  obtain ⟨-, M, hM, hg, hn⟩ := hz
  obtain ⟨σ, F, hF, h0, h1, hL⟩ := h
  exact ⟨h1 ▸ hL 1, M, (LegendrianIsotopic.symm ⟨σ, F, hF, h0, h1, hL⟩).trans hM, hg, hn⟩

/-- Links with different Thurston–Bennequin numbers are not Legendrian isotopic. -/
theorem not_legendrianIsotopic_of_number_ne {z z' : ℤ} (hz : L.IsThurstonBennequinNumber z)
    (hz' : L'.IsThurstonBennequinNumber z') (hne : z ≠ z') : ¬ L.LegendrianIsotopic L' :=
  fun h => hne ((hz.of_legendrianIsotopic h).unique hz')

end Knot.Link
