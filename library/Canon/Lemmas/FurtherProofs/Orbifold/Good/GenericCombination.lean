/-
Combinations of finitely many perturbations with regular instantons over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Good.CombinationBound
import Canon.Lemmas.FurtherProofs.Orbifold.Good.GenericSeries

/-!
# Generic combinations of terms

Let the critical connections of a perturbation of the Chern-Simons function be non-degenerate, and
let finitely many terms vanish near them.  Then small multiples of these terms, added to the
perturbation, make all instantons regular at which the linearised equation is onto together with the
terms.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.IsRegular.exists_isRegularWith_empty`: the multiples.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Manifold Module

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [IsNearlyDouble I N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  [ConnectedSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F} {ι : Type*}
  [Fintype ι] {R : ι → SliceTerm F}

/-- **Generic coefficients.**  There are arbitrarily small multiples of the terms `R j` which make
all instantons regular at which the linearised equation is onto together with these terms. -/
theorem IsRegular.exists_isRegularWith_empty (hS : S.IsRegular) (hS' : S.IsSmoothTerm)
    (hR : ∀ j, S.IsDirection (R j)) {V : Set (ι → ℝ)} (hV : V ∈ 𝓝 0) :
    ∃ c ∈ V, ∀ A, (S + combination R c).IsInstanton A →
      (S + combination R c).IsRegularWith (range R) A →
        (S + combination R c).IsRegularWith ∅ A := by
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨g, hg⟩ := exists_injective_nat ι
  let R' : ℕ → SliceTerm F := Function.extend g R 0
  have hRg (j : ι) : R' (g j) = R j := hg.extend_apply R 0 j
  have hR0 {i : ℕ} (hi : i ∉ range g) : R' i = 0 := Function.extend_apply' _ _ _ hi
  have hR' (i : ℕ) : S.IsDirection (R' i) := by
    by_cases hi : i ∈ range g
    · obtain ⟨j, rfl⟩ := hi
      exact hRg j ▸ hR j
    · rw [hR0 hi]
      exact ⟨isSmoothTerm_ofField .zero, ⟨1, one_pos, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩
  have hc (c : ℕ → ℝ) : IsSeries R' c (combination R fun j => c (g j)) := by
    have h1 {V : Type} [AddCommMonoid V] [TopologicalSpace V] {f : ℕ → V}
        (hf : ∀ i, i ∉ range g → f i = 0) : HasSum f (∑ j, f (g j)) :=
      (hg.hasSum_iff hf).1 (hasSum_fintype _)
    refine ⟨fun {A} hA => ?_, fun {A} x hA => ?_, fun {A a} x hA ha => ?_⟩
    · rw [combination_function]
      simpa only [hRg] using h1 (f := fun i => c i * (R' i).function A) fun i hi =>
        mul_eq_zero_of_right _ (by rw [hR0 hi]; rfl)
    · rw [combination_toFun, Finset.sum_apply]
      simpa only [hRg, Pi.smul_apply] using h1 (f := fun i => c i • (R' i).toFun A x)
        fun i hi => smul_eq_zero_of_right _ (by rw [hR0 hi]; rfl)
    · rw [combination_deriv _ _ hA ha, Finset.sum_apply]
      simpa only [hRg, Pi.smul_apply] using h1 (f := fun i => c i • (R' i).deriv A a x)
        fun i hi => smul_eq_zero_of_right _ (by rw [hR0 hi]; rfl)
  obtain ⟨B, hB⟩ := hS.exists_isSeries_isRegularWith_empty hS' hR'
  -- small weights
  obtain ⟨ε, hε, s, hs, hsδ⟩ := NNReal.exists_pos_sum_of_countable
    (ε := min 1 δ.toNNReal) (lt_min one_pos (Real.toNNReal_pos.2 hδ)).ne' ℕ
  have hw (i : ℕ) : ε i / (1 + B i) ≤ s := (div_le_self zero_le le_self_add).trans
    ((hs.summable.le_tsum i fun _ _ => zero_le).trans_eq hs.tsum_eq)
  have hn {r : ℝ} {c : ℕ → ℝ} (hc : ∀ i, |c i| ≤ (ε i / (1 + B i) : ℝ≥0)) (hr : s < r) :
      ‖fun j => c (g j)‖ < r :=
    (pi_norm_lt_iff (s.2.trans_lt hr)).2 fun j =>
      ((hc _).trans (NNReal.coe_le_coe.2 (hw _))).trans_lt hr
  have hs1 : (s : ℝ) < 1 := NNReal.coe_lt_coe.2 (hsδ.trans_le (min_le_left _ _))
  have hsδ' : (s : ℝ) < δ := by
    rw [← Real.coe_toNNReal δ hδ.le]
    exact NNReal.coe_lt_coe.2 (hsδ.trans_le (min_le_right _ _))
  have hwB : Summable fun i => ε i / (1 + B i) * B i := NNReal.summable_of_le (fun i => by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).2 (mul_le_mul_right le_add_self _)) hs.summable
  obtain ⟨c, W, hcw, -, hW, -, -, h⟩ := hB _ (fun i => div_pos (hε i) (by positivity)) hwB
    fun c _ => ⟨_, isSmoothTerm_combination _ fun j => (hR j).isSmoothTerm, hc c⟩
  have hf (A) (hA : F.IsConnection A) :
      (S + W).toFun A = (S + combination R fun j => c (g j)).toFun A :=
    congrArg (S.toFun A + ·) (funext fun x =>
      (hW.hasSum_toFun x hA).unique ((hc c).hasSum_toFun x hA))
  refine ⟨_, hδV (mem_ball_zero_iff.2 (hn hcw hsδ')), fun A hA hr => ?_⟩
  rw [← isRegularWith_congr hf hA.isConnection] at hr ⊢
  exact h A (hA.congr_term hf) (hr.mono (range_subset_iff.2 fun j => ⟨g j, hRg j⟩))

end FurtherProofs.Orbifold.SliceTerm
