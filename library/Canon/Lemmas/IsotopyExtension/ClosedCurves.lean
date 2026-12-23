/-
Isotopy extension for a smooth family of closed curves in a normed space, by a smooth ambient
isotopy that respects the parametrisations.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Mathlib.Algebra.Ring.Periodic

/-!
# Isotopy extension for closed curves

`Canon.Lemmas.IsotopyExtension.Ambient` moves curves by a smooth ambient isotopy under separation
hypotheses that allow arcs with fixed ends.  Here these hypotheses are checked for closed curves:
a jointly smooth family of finitely many curves, all periodic with one period, immersed and
injective modulo the period at every time between `a` and `b`, is carried from its position at
time `a` to its position at time `b` by a smooth ambient isotopy of the whole space.

## Main results

* `IsotopyExtension.exists_nhds_forall_eq_add_period`: near a point of a system of closed curves
  only nearby parameters of the same curve occur, modulo the period.
* `IsotopyExtension.exists_isAmbientIsotopyRel_of_closedCurves`: the extension theorem.
-/

open Set Function
open scoped ContDiff Topology

namespace IsotopyExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Finite ι]

omit [NormedSpace ℝ E] in
/-- Near the point `γ i t₁` of a system of closed curves that is injective modulo the period `P`,
only parameters congruent to parameters of `i` less than `ε` away from `t₁` occur. -/
theorem exists_nhds_forall_eq_add_period {P : ℝ} (hP : 0 < P) {γ : ι → ℝ → E}
    (hc : ∀ i, Continuous (γ i)) (hper : ∀ i, Periodic (γ i) P)
    (hinj : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * P)
    (i : ι) (t₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (γ i t₁), ∀ j t', γ j t' ∈ U →
      j = i ∧ ∃ k : ℤ, |t' - k * P - t₁| < ε := by
  -- in each curve, the parameters of one period that are not near `t₁` modulo the period
  let S : ι → Set ℝ := fun j =>
    {t | t ∈ Icc (0 : ℝ) P ∧ ¬(j = i ∧ ∃ k : ℤ, |t - k * P - t₁| < ε)}
  have hS : ∀ j, IsCompact (S j) := fun j => by
    refine isCompact_Icc.of_isClosed_subset ?_ fun t ht => ht.1
    have hopen : IsOpen {t : ℝ | j = i ∧ ∃ k : ℤ, |t - k * P - t₁| < ε} := by
      by_cases hji : j = i
      · simp only [hji, true_and, ofPred_exists]
        exact isOpen_iUnion fun k => isOpen_lt (by fun_prop) continuous_const
      · simp [hji]
    exact isClosed_Icc.inter hopen.isClosed_compl
  have hclosed : IsClosed (⋃ j, γ j '' S j) :=
    isClosed_iUnion_of_finite fun j => ((hS j).image (hc j)).isClosed
  have hnot : γ i t₁ ∉ ⋃ j, γ j '' S j := by
    simp only [mem_iUnion, mem_image, not_exists, not_and]
    intro j t ht heq
    obtain ⟨rfl, k, hk⟩ := hinj j i t t₁ heq
    exact ht.2 ⟨rfl, k, by rw [sub_sub, add_comm, ← sub_sub, hk, sub_self, abs_zero]; exact hε⟩
  refine ⟨(⋃ j, γ j '' S j)ᶜ, hclosed.isOpen_compl.mem_nhds hnot, fun j t' ht' => ?_⟩
  let m : ℤ := ⌊t' / P⌋
  have hm : t' - m * P ∈ Icc (0 : ℝ) P := by
    have h1 := (le_div_iff₀ hP).1 (Int.floor_le (t' / P))
    have h2 := (div_lt_iff₀ hP).1 (Int.lt_floor_add_one (t' / P))
    exact ⟨by linarith, by linarith⟩
  by_contra hcon
  refine ht' (mem_iUnion.2 ⟨j, t' - m * P, ⟨hm, ?_⟩, (hper j).sub_int_mul_eq m⟩)
  rintro ⟨hji, k, hk⟩
  refine hcon ⟨hji, m + k, ?_⟩
  push_cast
  convert hk using 2
  ring

variable [FiniteDimensional ℝ E]

/-- **Isotopy extension for closed curves.** Let `H i u t` be jointly smooth in the time `u` and
the parameter `t`.  If, at every time between `a` and `b`, the curves `H i u` have period `P`,
are immersed and are injective modulo the period, then a smooth ambient isotopy of the space
carries `H i a t` to `H i b t` for all `i` and `t`. -/
theorem exists_isAmbientIsotopyRel_of_closedCurves {P : ℝ} (hP : 0 < P) {H : ι → ℝ → ℝ → E}
    (hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i))) {a b : ℝ}
    (hper : ∀ u ∈ uIcc a b, ∀ i, Periodic (H i u) P)
    (hderiv : ∀ u ∈ uIcc a b, ∀ i t, deriv (H i u) t ≠ 0)
    (hinj : ∀ u ∈ uIcc a b, ∀ i j s t, H i u s = H j u t → i = j ∧ ∃ k : ℤ, s - t = k * P) :
    ∃ ψ : ℝ → E → E, IsAmbientIsotopyRel ∅ ψ ∧ ∀ i t, ψ 1 (H i a t) = H i b t := by
  let τ : ℝ → ℝ := fun s => a + Real.smoothTransition s * (b - a)
  have hτ : ContDiff ℝ ∞ τ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hτmem : ∀ s, τ s ∈ uIcc a b := fun s => by
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab]
      exact ⟨by simp only [τ]; nlinarith, by simp only [τ]; nlinarith⟩
    · rw [uIcc_of_ge hab]
      exact ⟨by simp only [τ]; nlinarith, by simp only [τ]; nlinarith⟩
  have hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => H i (τ p.1) p.2 := fun i =>
    (hH i).comp ((hτ.comp contDiff_fst).prodMk contDiff_snd)
  have hcurve : ∀ u i, Continuous (H i u) := fun u i =>
    (hH i).continuous.comp (Continuous.prodMk_right u)
  obtain ⟨ψ, hψ, h1⟩ := exists_isAmbientIsotopyRel_of_family (B := (∅ : Set E)) isClosed_empty
    (fun _ : ι => univ) (fun i s t => H i (τ s) t) hc
    (fun s => isCompact_iUnion fun i => by
      rw [image_univ]
      exact (hper _ (hτmem s) i).compact_of_continuous hP.ne' (hcurve _ i))
    (fun s i t₁ _ ε hε => by
      obtain ⟨U, hU, h⟩ := exists_nhds_forall_eq_add_period hP (hcurve (τ s)) (hper _ (hτmem s))
        (hinj _ (hτmem s)) i t₁ hε
      refine ⟨U, hU, fun j t' _ ht' => ?_⟩
      obtain ⟨rfl, k, hk⟩ := h j t' ht'
      exact ⟨t' - k * P, hk, fun s' => ((hper _ (hτmem s') j).sub_int_mul_eq k).symm⟩)
    (fun s i t _ => Or.inl ⟨hderiv _ (hτmem s) i t, by simp⟩)
  refine ⟨ψ, hψ, fun i t => ?_⟩
  have h := h1 i t (mem_univ t)
  simpa [τ, Real.smoothTransition.zero, Real.smoothTransition.one] using h

end IsotopyExtension
