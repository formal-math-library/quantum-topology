/-
The slices of sections over a cylinder which is cut in a neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineSplit

/-!
# Slices of the pieces of a cylinder

A cylinder is cut in a neck.  The slices of the first piece of a section are the slices of the
section, multiplied with a cut-off.  A section over the second piece which is glued in has the
slices at other times, multiplied with a non-negative function.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_sliceEquiv_fst_cut`
* `FurtherProofs.InstantonKnot.MetricBundle.exists_sliceEquiv_glueF`
-/

open scoped ContDiff
open Filter MeasureTheory Set
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (F : MetricBundle Ψ.frame V) {F' : MetricBundle Ψ.frame.cylinder V'}
  (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)) (a : ℝ)

open MetricFrame.End (laterPieces)

/-- **The slices of the first piece** are those of the section, up to a cut-off. -/
theorem MetricBundle.exists_sliceEquiv_fst_cut (L : V' →L[ℝ] V) :
    ∃ θ : Ioi (0 : ℝ) → ℝ → ℝ, (∀ i, Continuous (θ i)) ∧ (∀ i t, θ i t ∈ Icc 0 1) ∧
      (∀ R, ∀ᶠ i in atTop, ∀ t ∈ Icc (-R) R, θ i t = 1) ∧
      ∀ i K, F.sliceEquiv (L.compLpL 2 _ (F'.jetValue ((laterPieces W hF' a i).cut K).1))
        =ᵐ[volume] fun t => θ i t • F.sliceEquiv (L.compLpL 2 _ (F'.jetValue K)) t := by
  have hθ (i : Ioi (0 : ℝ)) : Continuous fun t => neckLeft ((Ψ.sign * t + 2 * a) / i - 1) :=
    contDiff_neckLeft.continuous.comp (by fun_prop)
  refine ⟨fun i t => neckLeft ((Ψ.sign * t + 2 * a) / i - 1), hθ, fun i t => ?_, fun R => ?_,
    fun i K => ?_⟩
  · exact ⟨neckLeft_nonneg _, (le_abs_self _).trans (Real.abs_cos_le_one _)⟩
  · filter_upwards [(map_val_Ioi_atTop (0 : ℝ)).le (eventually_ge_atTop (2 * (R + 2 * |a|)))] with
      i hi t ht
    refine neckLeft_eq_one (sub_le_iff_le_add.2 ((div_le_iff₀ i.2).2 ?_))
    have h1 : |Ψ.sign * t| = |t| := by
      rcases mul_self_eq_one_iff.1 Ψ.sign_mul_self with h | h <;> simp [h]
    linarith [abs_le.2 ht, show 2 * (R + 2 * |a|) ≤ i from hi, le_abs_self (Ψ.sign * t),
      le_abs_self a]
  · have h1 := (Ψ.laterNeck a i.2).isSharedCutoff.jetValue_cutJets (F'.isIdentification_ofSet _) K
    have h2 := (Ψ.laterNeck a i.2).isSharedCutoff.cutLp_compLpL L (F'.jetValue K)
    have h3 := MetricBundle.coeFn_sliceEquiv_cutLp (F := F) (Ψ.laterNeck a i.2).isSharedCutoff
      (c := 0) (F.cylinder.isIdentification_ofSet _) (fun p _ => ?_)
      (hθ i) (fun _ => Real.abs_cos_le_one _) (fun _ => rfl) (L.compLpL 2 _ (F'.jetValue K))
    · rw [h2, ← h1] at h3
      simp only [add_zero] at h3
      exact h3
    · rw [add_zero]
      rfl

/-- **The slices of a section over the second piece** which is glued in are moved in time. -/
theorem MetricBundle.exists_sliceEquiv_glueF (L : W →L[ℝ] V) :
    ∃ θ : Ioi (0 : ℝ) → ℝ → ℝ, (∀ i t, 0 ≤ θ i t) ∧
      ∀ i f, F.sliceEquiv (L.compLpL 2 _ ((laterPieces W hF' a i).glueF (0, f)))
        =ᵐ[volume] fun t => θ i t • F.sliceEquiv (L.compLpL 2 _ f)
          (t + -(Ψ.sign * (2 * i - 2 * a))) := by
  refine ⟨fun i t => neckLeft (-(Ψ.sign * t + 2 * a - i) / i), fun i t => neckLeft_nonneg _,
    fun i f => ?_⟩
  have h1 : (laterPieces W hF' a i).glueF (0, f) =
      (Ψ.laterNeck a i.2).swap.isSharedCutoff.symm.cutLp W f :=
    (congrArg (· + (Ψ.laterNeck a i.2).swap.isSharedCutoff.symm.cutLp W f)
      (map_zero ((Ψ.laterNeck a i.2).isSharedCutoff.symm.cutLp W))).trans (zero_add _)
  have hθ : Continuous fun t => neckLeft (-(Ψ.sign * t + 2 * a - i) / i) :=
    contDiff_neckLeft.continuous.comp (by fun_prop)
  rw [h1, ← MetricFrame.IsSharedCutoff.cutLp_compLpL]
  refine MetricBundle.coeFn_sliceEquiv_cutLp (F := F)
    (Ψ.laterNeck a i.2).swap.isSharedCutoff.symm
    ((F.isIdentification_translate _).restrOpen (isOpen_lt (by fun_prop) continuous_const)).symm
    ?_ hθ (fun _ => Real.abs_cos_le_one _) ?_ (L.compLpL 2 _ f)
  · exact fun p _ => rfl
  · exact fun p => rfl

end FurtherProofs.InstantonKnot
