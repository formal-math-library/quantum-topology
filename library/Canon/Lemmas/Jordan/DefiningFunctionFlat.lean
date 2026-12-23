/-
A defining function of a smooth Jordan curve that is constant on a compact part of the inside.
-/
import Canon.Lemmas.Jordan.DefiningFunction
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A defining function that is constant on a compact part of the inside

The defining function of a smooth Jordan curve given by `PlaneCurve.exists_definingFunction` is
negative on the inside of the curve.  Composed with a smooth function of the line that is the
identity near zero and constant below a negative level, it stays a defining function and becomes
constant on a prescribed compact part of the inside.  A surface of the form
`f(y, z) + M β(x) = 0` over the inside is then flat over that part.

## Main statements

* `PlaneCurve.exists_definingFunction_const`: a defining function of a smooth Jordan curve that
  is a negative constant on a given compact subset of the inside.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace PlaneCurve

/-- **A defining function that is constant on a compact part of the inside.**  A Jordan curve
which is a smooth regular curve near each of its points has a smooth defining function on a
neighbourhood `W` of its closed inside which takes one negative value `-c` on all of a given
compact subset `Q` of the inside: it vanishes in `W` exactly on the curve, is negative inside
the curve, non-negative at the other points of `W`, and its differential does not vanish on the
curve. -/
theorem exists_definingFunction_const {γ : Circle → ℂ} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (hsm : ∀ p ∈ range γ, IsCurveAt (range γ) p) {Q : Set ℂ}
    (hQ : IsCompact Q) (hQin : Q ⊆ Jordan.inside (range γ)) :
    ∃ (W : Set ℂ) (f : ℂ → ℝ) (c : ℝ), IsOpen W ∧ Jordan.inside (range γ) ∪ range γ ⊆ W ∧
      ContDiff ℝ ∞ f ∧ (∀ z ∈ W, f z = 0 ↔ z ∈ range γ) ∧
      (∀ z ∈ Jordan.inside (range γ), f z < 0) ∧
      (∀ z ∈ W, z ∉ Jordan.inside (range γ) → 0 ≤ f z) ∧
      (∀ z ∈ range γ, fderiv ℝ f z ≠ 0) ∧ 0 < c ∧ ∀ z ∈ Q, f z = -c := by
  obtain ⟨W, f, hWo, hWsub, hfs, hf0, hfneg, hfpos, hfreg⟩ :=
    exists_definingFunction hγ hinj hsm
  -- a negative level above the values on `Q`
  obtain ⟨m, hm, hmQ⟩ : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ Q, f z ≤ -m := by
    rcases Q.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun z hz => absurd hz (notMem_empty z)⟩
    · obtain ⟨z₀, hz₀, hmax⟩ := hQ.exists_isMaxOn hne hfs.continuous.continuousOn
      exact ⟨-f z₀, neg_pos.2 (hfneg z₀ (hQin hz₀)), fun z hz => by
        rw [neg_neg]
        exact hmax hz⟩
  -- the function of the line: the identity above `-m / 2`, the constant `-m` below `-m`
  set ρ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s / m + 2) with hρ
  set χ : ℝ → ℝ := fun s => ρ s * s - (1 - ρ s) * m with hχ
  have hρs : ContDiff ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const m).add contDiff_const)
  have hχs : ContDiff ℝ ∞ χ :=
    (hρs.mul contDiff_id).sub ((contDiff_const.sub hρs).mul contDiff_const)
  have hχlow : ∀ s, s ≤ -m → χ s = -m := by
    intro s hs
    have h1 : 2 * s / m + 2 ≤ 0 := by
      have : 2 * s / m ≤ -2 := by
        rw [div_le_iff₀ hm]
        linarith
      linarith
    simp only [hχ, hρ, Real.smoothTransition.zero_of_nonpos h1]
    ring
  have hχhigh : ∀ s, -m / 2 ≤ s → χ s = s := by
    intro s hs
    have h1 : 1 ≤ 2 * s / m + 2 := by
      have : -1 ≤ 2 * s / m := by
        rw [le_div_iff₀ hm]
        linarith
      linarith
    simp only [hχ, hρ, Real.smoothTransition.one_of_one_le h1]
    ring
  have hχneg : ∀ s, s < 0 → χ s < 0 := by
    intro s hs
    have h0 : 0 ≤ ρ s := Real.smoothTransition.nonneg _
    have h1 : ρ s ≤ 1 := Real.smoothTransition.le_one _
    simp only [hχ]
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith [mul_neg_of_pos_of_neg h hs, mul_nonneg (sub_nonneg.2 h1) hm.le]
  have hzero : ∀ z, χ (f z) = 0 ↔ f z = 0 := by
    intro z
    rcases lt_or_ge (f z) 0 with h | h
    · exact ⟨fun h' => absurd h' (hχneg _ h).ne, fun h' => absurd h' h.ne⟩
    · rw [hχhigh _ (by linarith)]
  refine ⟨W, fun z => χ (f z), m, hWo, hWsub, hχs.comp hfs, fun z hz => ?_, fun z hz => ?_,
    fun z hz hzi => ?_, fun z hz => ?_, hm, fun z hz => hχlow _ (hmQ z hz)⟩
  · show χ (f z) = 0 ↔ z ∈ range γ
    rw [hzero, hf0 z hz]
  · exact hχneg _ (hfneg z hz)
  · have h := hfpos z hz hzi
    show 0 ≤ χ (f z)
    rw [hχhigh _ (by linarith)]
    exact h
  · have hzW : z ∈ W := hWsub (Or.inr hz)
    have hfz : f z = 0 := (hf0 z hzW).2 hz
    have hev : (fun w => χ (f w)) =ᶠ[𝓝 z] f := by
      have hopen : IsOpen {w : ℂ | -m / 2 < f w} := isOpen_lt continuous_const hfs.continuous
      filter_upwards [hopen.mem_nhds (by show -m / 2 < f z; rw [hfz]; linarith)] with w hw
      exact hχhigh _ (le_of_lt hw)
    rw [hev.fderiv_eq]
    exact hfreg z hz

end PlaneCurve
