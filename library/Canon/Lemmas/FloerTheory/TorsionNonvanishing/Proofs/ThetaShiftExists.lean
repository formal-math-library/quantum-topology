/-
The shifts by a small sine which take one index out of a winding exist.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FlatTranslates
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaTriple
import Canon.Lemmas.FloerAnalysis.HAT.Generators

/-!
# Shifts exist

The crossings of a small translate with the lower circles are finitely many, so some phase and
its translates by half turns avoid their angles, and with this phase all small amplitudes give
shifts which are again flat.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.exists_phase`: the phase.
* `FloerTheory.TorsionNonvanishing.WindFrame.eventually_isThetaShift`: the shifts.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing.WindFrame

open FloerAnalysis

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k} {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ}

/-- **A phase that avoids all crossings.** -/
theorem IsSmallTranslate.exists_phase (hh : F.IsSmallTranslate n h) (A : Finset (Fin k)) :
    ∃ ψ : ℝ, ∀ q, ∀ m : ℤ,
      F.windBand A n q (ψ + m * π, h q (ψ + m * π)) ∉ circleSet F.lower := by
  have := F.isOfType.t2Space
  have hfin := finite_curves_inter F.isCurveFamily_lower (hh.isCurveFamily A)
    (hh.crosses_lower_family A)
  have hbad : ∀ q, {s : ℝ | F.windBand A n q (s, h q s) ∈ circleSet F.lower}.Countable := by
    intro q
    refine ((hfin.countable.preimage ((hh.isCurveFamily A).injective q)).biUnion
      fun u _ => countable_range fun m : ℤ => Complex.arg u + m * (2 * π)).mono fun s hs => ?_
    rw [mem_ofPred_eq, ← F.family_exp A n (hh.periodic q)] at hs
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s)).symm
    exact mem_iUnion₂.2 ⟨_, ⟨hs, mem_iUnion.2 ⟨q, _, rfl⟩⟩, m, hm.symm⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, ψ ∉ ⋃ (q : Fin d) (m : ℤ),
      (fun s : ℝ => s - m * π) '' {s : ℝ | F.windBand A n q (s, h q s) ∈ circleSet F.lower} := by
    by_contra! hall
    exact Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 zero_lt_one)
      ((countable_iUnion fun q => countable_iUnion fun m => (hbad q).image _).mono
        fun x (_ : x ∈ Ioo (0 : ℝ) 1) => hall x)
  exact ⟨ψ, fun q m hm => hψ (mem_iUnion₂.2 ⟨q, m, ψ + m * π, hm, by simp⟩)⟩

omit [RiemannSurface X] in
/-- **The shifts exist**, and are flat with any larger bound. -/
theorem eventually_isThetaShift {δ δ' : ℝ} (hwind : ∀ g, IsFlatTranslate δ g → F.IsWinding n g)
    (hlt : δ' < δ) (hf : IsFlatTranslate δ' h) {j : Fin k} (hj : j ∈ A) {ψ : ℝ}
    (hψ : ∀ q, ∀ m : ℤ,
      F.windBand A n q (ψ + m * π, h q (ψ + m * π)) ∉ circleSet F.lower) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), F.IsThetaShift A j n h η ψ ∧
      IsFlatTranslate δ (F.shiftHeights j h η ψ) := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hlt)] with η hη
  have hmul : ∀ x : ℝ, |x| ≤ 1 → |η * x| ≤ δ - δ' := fun x hx => by
    rw [abs_mul, abs_of_pos hη.1]
    exact (mul_le_of_le_one_right hη.1.le hx).trans hη.2.le
  have hflat : IsFlatTranslate δ (F.shiftHeights j h η ψ) := fun q => by
    obtain ⟨hsm, hper, hle⟩ := hf q
    rcases eq_or_ne q (F.idx j) with rfl | hq
    · rw [F.shiftHeights_idx]
      have h0 : 0 ≤ δ := ((abs_nonneg _).trans (hle 0).1).trans hlt.le
      exact ⟨contDiff_const, fun _ => rfl, fun r => by simp [h0]⟩
    · have e : F.shiftHeights j h η ψ q = fun s => h q s + η * Real.sin (s - ψ) :=
        funext (F.shiftHeights_of_ne hq h η ψ)
      rw [e]
      refine ⟨hsm.add (contDiff_const.mul (Real.contDiff_sin.comp
          (contDiff_id.sub contDiff_const))),
        fun s => by simp only [hper s, add_sub_right_comm, Real.sin_add_two_pi], fun r => ⟨?_, ?_⟩⟩
      · linarith [abs_add_le (h q r) (η * Real.sin (r - ψ)), (hle r).1,
          hmul _ (Real.abs_sin_le_one (r - ψ))]
      · have hd : HasDerivAt (fun s => h q s + η * Real.sin (s - ψ))
            (deriv (h q) r + η * (Real.cos (r - ψ) * 1)) r :=
          ((hsm.differentiable (by simp)) r).hasDerivAt.add
            ((((hasDerivAt_id r).sub_const ψ).sin).const_mul η)
        rw [hd.deriv, mul_one]
        linarith [abs_add_le (deriv (h q) r) (η * Real.cos (r - ψ)), (hle r).2,
          hmul _ (Real.abs_cos_le_one (r - ψ))]
  have hf' : IsFlatTranslate δ h := hf.mono hlt.le
  exact ⟨⟨hj, (hwind h hf').isSmallTranslate, (hwind _ hflat).isSmallTranslate, hη.1.ne',
    fun q _ => hψ q⟩, hflat⟩

end FloerTheory.TorsionNonvanishing.WindFrame

end
