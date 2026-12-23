/-
Pointwise bounds for the solutions of framed equations on the strip.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GluingFraming
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Framing

/-!
# Pointwise bounds for framed equations

A framing of an operator on the strip that a Fredholm operator of Banach spaces realises has a
bounded inverse.  So the solutions of the extended equation whose right-hand side lives on a fixed
compact set are bounded there by the largest value of that right-hand side.

## Main results

* `FloerAnalysis.Orientation.Realisation.exists_bound_of_isFraming`: the inverse is bounded.
* `HeegaardFloer.SphereSplicing.exists_bound_solution`: the solutions are bounded on compact sets.
-/

open Set MeasureTheory SingularInstanton
open scoped ENNReal

noncomputable section

/-- A framing of a map that a Fredholm operator realises has a bounded inverse. -/
theorem FloerAnalysis.Orientation.Realisation.exists_bound_of_isFraming {U T W E : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} (R : Realisation U0 T0 Q0 W E)
    {D : U → T} {L : W →L[ℝ] E} (hR : R.Realises D L) (hL : L.IsFredholm) {b : Border U T}
    (hb : b.IsFraming D U0 T0 Q0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : U0) (x : Fin b.m → ℝ) (f : T0) (y : Fin b.n → ℝ),
      Border.extend D b.ψ b.Q b.M ((u : U), x) = ((f : T), y) →
        ‖(R.emb u, x)‖ ≤ C * ‖(R.tgt f, y)‖ := by
  obtain ⟨ℓ, hℓ⟩ := R.exists_borderForms hb.2.1
  have hB := (R.isFraming_iff hR hL b hb.1 hb.2.1 ℓ hℓ).1 hb
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_bijective (P := Unit) isCompact_univ
    (B := fun _ => bordered L (fun j => R.tgt ⟨b.ψ j, hb.1 j⟩) ℓ b.M) continuousOn_const
    fun _ _ => hB
  refine ⟨C, hC0, fun u x f y h => ?_⟩
  obtain ⟨h1, h2⟩ := R.bordered_emb hR b hb.1 hℓ u x
  refine (hC () (mem_univ _) (R.emb u, x)).trans_eq ?_
  rw [h2, show (⟨_, h1⟩ : T0) = f from Subtype.ext (congrArg Prod.fst h),
    show (Border.extend D b.ψ b.Q b.M ((u : U), x)).2 = y from congrArg Prod.snd h]

namespace HeegaardFloer.SphereSplicing

open FloerAnalysis.Orientation

variable {d : ℕ} {K : Set (ℝ × ℝ)}

/-- A right-hand side that vanishes off a compact set is bounded by its largest value. -/
theorem exists_norm_tgt_le (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : targetSubmodule d, (∀ q ∉ K, (f : ℝ × ℝ → Fin d → ℂ) q = 0) →
      ∀ A : ℝ, (∀ q, ‖(f : ℝ × ℝ → Fin d → ℂ) q‖ ≤ A) → ‖(realisation d).tgt f‖ ≤ C * A := by
  have hfin : stripVolume K ≠ ⊤ := hK.measure_lt_top.ne
  refine ⟨(stripVolume K ^ (1 / (4 : ℝ≥0∞).toReal)).toReal, ENNReal.toReal_nonneg,
    fun f hf A hA => ?_⟩
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA (0, 0))
  rw [← dist_zero_left]
  refine dist_tgt_le 0 f (by positivity) ?_
  calc eLpNorm (fun y => (0 : StripE d) y - (f : ℝ × ℝ → Fin d → ℂ) y) 4 stripVolume
      ≤ eLpNorm (K.indicator fun _ => A) 4 stripVolume := by
        refine eLpNorm_mono_ae ?_
        filter_upwards [Lp.coeFn_zero (Fin d → ℂ) 4 stripVolume] with q hq
        rw [hq, Pi.zero_apply, zero_sub, norm_neg]
        by_cases h : q ∈ K
        · rw [indicator_of_mem h]
          exact (hA q).trans (le_abs_self A)
        · rw [hf q h, norm_zero]
          exact norm_nonneg _
    _ ≤ ‖A‖ₑ * stripVolume K ^ (1 / (4 : ℝ≥0∞).toReal) := eLpNorm_indicator_const_le _ _
    _ = _ := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin), mul_comm, Real.enorm_of_nonneg hA0]

/-- **The inverse of a framed operator on the strip is bounded in the supremum norm** on the
right-hand sides that vanish off a compact set. -/
theorem exists_bound_solution {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    {L : StripW d →L[ℝ] StripE d} (hL : (realisation d).Realises D L) (hL' : L.IsFredholm)
    {b : StripBorder d}
    (hb : b.IsFraming D (stripSections d) (stripTargets d) (stripForms d)) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ f ∈ stripTargets d, (∀ q ∉ K, f q = 0) → ∀ A, (∀ q, ‖f q‖ ≤ A) →
      ∀ u ∈ stripSections d, ∀ p, Border.extend D b.ψ b.Q b.M (u, p) = (f, 0) →
        ∀ q ∈ K, ‖u q‖ ≤ C * A := by
  obtain ⟨C₁, hC₁, h₁⟩ := (realisation d).exists_bound_of_isFraming hL hL' hb
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_tgt_le (d := d) hK
  obtain ⟨C₃, h₃⟩ : ∃ C, ∀ q ∈ K ∩ strip, ‖evaluation d q‖ ≤ C :=
    (hK.inter_right (isClosed_Icc.prod isClosed_univ)).exists_bound_of_continuousOn
      (E := StripW d →L[ℝ] (Fin d → ℂ)) ((continuousOn_evaluation d).mono inter_subset_right)
  refine ⟨|C₃| * (C₁ * C₂), fun f hf hfK A hfA u hu p h q hq => ?_⟩
  have hA : 0 ≤ A := (norm_nonneg _).trans (hfA (0, 0))
  by_cases hqs : q ∈ strip
  · rw [show u q = evaluation d q ((realisation d).emb ⟨u, hu⟩) from
      (evaluation_emb d hqs ⟨u, hu⟩).symm, mul_assoc, mul_assoc]
    refine ((evaluation d q).le_of_opNorm_le ((h₃ q ⟨hq, hqs⟩).trans (le_abs_self _)) _).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    refine ((norm_fst_le _).trans (h₁ ⟨u, hu⟩ p ⟨f, hf⟩ 0 h)).trans
      (mul_le_mul_of_nonneg_left ?_ hC₁)
    exact max_le (h₂ ⟨f, hf⟩ hfK A hfA) (norm_zero.trans_le (by positivity))
  · rw [hu.1.1 q hqs, norm_zero]
    positivity

end HeegaardFloer.SphereSplicing
