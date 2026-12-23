/-
Banach spaces of perturbations of the equation of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.PerturbationSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.PerturbationSpace.Core

/-!
# Spaces of perturbations

Countably many perturbations which depend on the connection on one compact set are directions in a
separable Banach space of perturbations.  Small elements of the space are perturbations with small
bounds.

## Main definitions

* `FurtherProofs.InstantonKnot.PerturbationSpace F X`: perturbations which depend linearly on an
  element of `X`.
* `FurtherProofs.InstantonKnot.PerturbationSpace.perturbation D w`: the perturbation `w`.

## Main results

* `FurtherProofs.InstantonKnot.PerturbationSpace.exists_small`: small elements.
* `FurtherProofs.InstantonKnot.exists_perturbationSpace`: countably many directions.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The space of summable sequences has a countable basis. -/
instance : SecondCountableTopology (lp (fun _ : ℕ => ℝ) 1) := by
  have h1 : TopologicalSpace.IsSeparable
      (range fun i : ℕ => lp.single (E := fun _ : ℕ => ℝ) 1 i (1 : ℝ)) :=
    (countable_range _).isSeparable
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) 1) := by
    refine TopologicalSpace.isSeparable_univ_iff.1 ((h1.span (R := ℝ)).closure.mono fun w _ => ?_)
    refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.one_ne_top w) (.of_forall fun s =>
      Submodule.sum_mem _ fun i _ => ?_)
    have h2 : lp.single (E := fun _ : ℕ => ℝ) 1 i (w i) =
        w i • lp.single (E := fun _ : ℕ => ℝ) 1 i (1 : ℝ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact UniformSpace.secondCountable_of_separable _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **A space of perturbations.**  The element `w` of the space `X` stands for the sum of the
perturbations `term i` with the coefficients `coordinate i w`. -/
structure PerturbationSpace (F : QuaternionBundle T) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] where
  /-- The perturbations. -/
  term : ℕ → Perturbation F
  /-- The set on which they depend. -/
  domain : Set M
  isSummable : Perturbation.IsSummable term domain
  /-- The coefficients. -/
  coordinate : ℕ → X →L[ℝ] ℝ
  norm_coordinate_le (i : ℕ) : ‖coordinate i‖ ≤ 1

namespace PerturbationSpace

variable (D : PerturbationSpace F X) {w v : X} {t : ℝ≥0} {A a : M → FormSpace}

private theorem nnnorm_coordinate_apply_le (i : ℕ) (h : ‖w‖₊ ≤ t) : ‖D.coordinate i w‖₊ ≤ t :=
  (show ‖D.coordinate i w‖ ≤ ‖w‖ by
    simpa using (D.coordinate i).le_of_opNorm_le (D.norm_coordinate_le i) w).trans h

private theorem isSummable_scaled (ht : 0 < t) (h : ‖w‖₊ ≤ min t (t ^ 3)) :
    Perturbation.IsSummable (fun i => (D.term i).rescale (D.coordinate i w) ht
      (D.nnnorm_coordinate_apply_le i (h.trans (min_le_left _ _)))
      (D.nnnorm_coordinate_apply_le i (h.trans (min_le_right _ _)))) D.domain :=
  D.isSummable.rescale ht _ _

variable [BoundarylessManifold I M]

/-- The perturbation `w` with averages which are multiplied by `t`. -/
def scaled (w : X) (ht : 0 < t) (h : ‖w‖₊ ≤ min t (t ^ 3)) : Perturbation F :=
  .series (D.isSummable_scaled ht h)

omit [NormedSpace ℝ X] in
private theorem nnnorm_le_min (w : X) : ‖w‖₊ ≤ min (1 + ‖w‖₊) ((1 + ‖w‖₊) ^ 3) :=
  le_min le_add_self (le_add_self.trans (le_self_pow₀ le_self_add three_ne_zero))

/-- **The perturbation** `w`. -/
def perturbation (w : X) : Perturbation F :=
  D.scaled (t := 1 + ‖w‖₊) w (by positivity) (nnnorm_le_min w)

variable (w) in
theorem perturbation_toFun (A : M → FormSpace) (x : M) :
    (D.perturbation w).toFun A x = ∑' i, D.coordinate i w • (D.term i).toFun A x := rfl

/-- The elements are series of perturbations. -/
theorem exists_eq_series (w : X) : ∃ (R : ℕ → Perturbation F)
    (hR : Perturbation.IsSummable R D.domain), D.perturbation w = .series hR ∧
      ∀ i A, (R i).toFun A = D.coordinate i w • (D.term i).toFun A :=
  ⟨_, D.isSummable_scaled _ (nnnorm_le_min w), rfl, fun _ _ => rfl⟩

theorem hasCompactDomain_perturbation : (D.perturbation w).HasCompactDomain :=
  ⟨D.domain, D.isSummable.isCompact, fun _ _ h => funext fun x => tsum_congr fun i =>
    congrArg (_ * ·) (congrFun (D.isSummable.majorant_congr i h) x)⟩

theorem hasSum_toFun (hA : F.IsConnection A) (w : X) (x : M) :
    HasSum (fun i => D.coordinate i w • (D.term i).toFun A x) ((D.perturbation w).toFun A x) :=
  Perturbation.hasSum_toFun (D.isSummable_scaled _ (nnnorm_le_min w)) hA x

theorem perturbation_add_toFun (hA : F.IsConnection A) (w v : X) :
    (D.perturbation (w + v)).toFun A = (D.perturbation w).toFun A + (D.perturbation v).toFun A :=
  funext fun x => (D.hasSum_toFun hA _ x).unique <| by
    simp only [map_add, add_smul]
    exact (D.hasSum_toFun hA w x).add (D.hasSum_toFun hA v x)

theorem perturbation_smul_toFun (hA : F.IsConnection A) (c : ℝ) (w : X) :
    (D.perturbation (c • w)).toFun A = c • (D.perturbation w).toFun A :=
  funext fun x => (D.hasSum_toFun hA _ x).unique <| by
    simp only [map_smul, smul_eq_mul, mul_smul]
    exact (D.hasSum_toFun hA w x).const_smul c

/-- **Small elements** stand for perturbations with small averages and bounds. -/
theorem exists_small {ε : ℝ≥0} (hε : 0 < ε) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ w : X, ‖w‖₊ ≤ δ →
    ∃ R : Perturbation F, R.toFun = (D.perturbation w).toFun ∧ R.deriv = (D.perturbation w).deriv ∧
      R.support = D.domain ∧ R.majorant.bound ≤ ε ∧ R.bound ≤ ε ∧ ∀ f h, EqOn f h D.domain →
        R.majorant.toFun f = R.majorant.toFun h := by
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + ∑' i, (D.term i).majorant.bound + ∑' i, (D.term i).bound :=
    ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ by positivity
  obtain ⟨t, ht⟩ : ∃ t, t = ε / s := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ div_pos hε hs0
  refine ⟨min t (t ^ 3), lt_min ht0 (pow_pos ht0 3), fun w hw => ⟨D.scaled w ht0 hw, rfl, rfl, rfl,
    ?_, ?_, fun f h hfh => funext fun x => tsum_congr fun i =>
      congrArg (_ * ·) (congrFun (D.isSummable.majorant_congr i hfh) x)⟩⟩
  · refine (NNReal.tsum_mul_left t _).trans_le ?_
    rw [ht, div_mul_eq_mul_div, div_le_iff₀ hs0]
    exact mul_le_mul' le_rfl (hs ▸ le_add_self.trans le_self_add)
  · refine (NNReal.tsum_mul_left t _).trans_le ?_
    rw [ht, div_mul_eq_mul_div, div_le_iff₀ hs0]
    exact mul_le_mul' le_rfl (hs ▸ le_add_self)

end PerturbationSpace

/-- **Countably many perturbations as directions in a Banach space**, whose factors may be so small
that their products with given numbers are summable. -/
theorem exists_perturbationSpace [BoundarylessManifold I M] {L : Set M} (hL : IsCompact L)
    {Q : ℕ → Perturbation F} (hs : ∀ i, (Q i).support ⊆ L)
    (hQ : ∀ i f h, EqOn f h L → (Q i).majorant.toFun f = (Q i).majorant.toFun h) (B : ℕ → ℝ≥0) :
    ∃ D : PerturbationSpace F (lp (fun _ : ℕ => ℝ) 1), D.domain = L ∧
      (∀ i w, D.coordinate i w = w i) ∧
      (∃ s : ℕ → ℝ≥0, (Summable fun i => s i * B i) ∧ ∀ i, ∃ t ht h1 h3,
        D.term i = (Q i).rescale (s i) (t := t) ht h1 h3) ∧
          ∀ i, ∃ w, (D.perturbation w).toFun = (Q i).toFun := by
  obtain ⟨s, t, ht, h1, h3, hs0, hsB, hQ'⟩ := Perturbation.exists_isSummable Q hL hs hQ B
  refine ⟨⟨_, L, hQ', fun i => lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i, fun i => ?_⟩, rfl,
    fun _ _ => rfl, ⟨s, hsB, fun i => ⟨t i, ht i, h1 i, h3 i, rfl⟩⟩, fun i => ?_⟩
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w =>
      (lp.norm_apply_le_norm one_ne_zero w i).trans_eq (one_mul _).symm
  · refine ⟨lp.single 1 i (s i : ℝ)⁻¹, funext₂ fun A x => ?_⟩
    rw [PerturbationSpace.perturbation_toFun, tsum_eq_single i fun j hj => ?_]
    · show lp.single (E := fun _ : ℕ => ℝ) 1 i (s i : ℝ)⁻¹ i • (s i : ℝ) • (Q i).toFun A x = _
      rw [lp.single_apply_self, smul_smul, inv_mul_cancel₀ (NNReal.coe_ne_zero.2 (hs0 i).ne'),
        one_smul]
    · show lp.single (E := fun _ : ℕ => ℝ) 1 i (s i : ℝ)⁻¹ j • _ = _
      rw [lp.single_apply_ne _ _ _ hj, zero_smul]

end FurtherProofs.InstantonKnot
