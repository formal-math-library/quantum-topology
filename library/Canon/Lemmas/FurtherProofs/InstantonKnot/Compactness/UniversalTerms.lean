/-
The terms of problems with variable perturbations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.UniversalLimit

/-!
# The terms of problems with variable perturbations

The terms of a family with variable perturbations are local, and they are bounded for the parameters
near each one.  A family alone is such a problem too: there are no variable perturbations.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.toFun_eq_of_eqOn`: perturbations of connections which
  agree on a set.
* `FurtherProofs.InstantonKnot.Family.exists_universal_term_eq`: the terms are local.
* `FurtherProofs.InstantonKnot.Family.exists_norm_universal_term_le`: the terms are bounded.
* `FurtherProofs.InstantonKnot.Family.universal_equation_empty`: families without variable
  perturbations.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A B : M → FormSpace}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Perturbations of connections which agree on the set on which the averages depend. -/
theorem Perturbation.toFun_eq_of_eqOn {P : Perturbation F} {x : M} {L : Set M}
    (h : ∀ f g : M → ℝ≥0∞, EqOn f g L → P.majorant.toFun f x = P.majorant.toFun g x)
    (hA : F.IsConnection A) (hB : F.IsConnection B) (hAB : EqOn A B L) :
    P.toFun A x = P.toFun B x := by
  have h0 : P.majorant.toFun (fun y => ‖(B - A) y‖ₑ) x = 0 := by
    rw [h _ (fun _ => 0) fun y hy => by rw [Pi.sub_apply, hAB hy, sub_self, enorm_zero]]
    simpa using congrFun (P.majorant.smul 0 (f := fun _ => 0) measurable_const) x
  have h1 := P.enorm_sub_le x hA (hB.sub hA)
  have h2 := P.enorm_deriv_le x hA (hB.sub hA)
  rw [h0, nonpos_iff_eq_zero, enorm_eq_zero] at h2
  rw [h0, zero_pow two_ne_zero, nonpos_iff_eq_zero, enorm_eq_zero, add_sub_cancel, h2, sub_zero,
    sub_eq_zero] at h1
  exact h1.symm

/-- The space of perturbations all of which are zero. -/
instance : Zero (PerturbationSpace F X) where
  zero :=
    have h0 (x : M) : x ∉ tsupport (0 : M → FormSpace) := by simp
    { term := 0
      domain := ∅
      isSummable :=
        { isCompact := isCompact_empty
          support_subset := fun _ => subset_rfl
          majorant_congr := fun _ _ _ _ => rfl
          summable_majorant := summable_zero
          summable_bound := summable_zero
          exists_isOrderBound := fun m => ⟨0, summable_zero, fun _ =>
            ⟨fun {_ x _} _ _ _ => (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m
              (h0 x)).trans_le zero_le, fun {_ _ x _ _} _ _ _ _ _ =>
                (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (h0 x)).trans_le zero_le⟩⟩ }
      coordinate := 0
      norm_coordinate_le := fun _ => by simp }

namespace Family

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [I.Boundaryless] (P : Family F Λ)
  (D : PerturbationSpace F X)

/-- **The problem of a family** is one without variable perturbations. -/
theorem universal_equation_empty (b : Empty → Λ → ℝ) (c : Λ → (M → FormSpace) → Φ)
    (l : Λ × (Empty → X)) (A : M → FormSpace) :
    (P.universal D b c).equation (l, A) = (P.problem c).equation (l.1, A) := by
  funext x
  simp [Problem.equation]

variable {ι : Type} [Fintype ι] {b : ι → Λ → ℝ} (c : Λ → (M → FormSpace) → Φ)

/-- **The terms are local**, with sets which do not depend on the parameters. -/
theorem exists_universal_term_eq (b : ι → Λ → ℝ) {K : Set M} (hK : IsCompact K) :
    ∃ L, IsCompact L ∧ ∀ (l : Λ × (ι → X)) (A B : M → FormSpace), F.IsConnection A →
      F.IsConnection B → EqOn A B L → ∀ x ∈ K,
        (P.universal D b c).term l A x = (P.universal D b c).term l B x := by
  obtain ⟨L, hL, h⟩ := P.fixedTerm.exists_isCompact hK
  choose L' hL' h' using fun m => (P.localTerm m).exists_isCompact hK
  refine ⟨L ∪ (⋃ m, L' m) ∪ D.domain, (hL.union (isCompact_iUnion hL')).union
    D.isSummable.isCompact, fun l A B hA hB hAB x hx => ?_⟩
  have h1 : P.fixedTerm.toFun A x = P.fixedTerm.toFun B x :=
    Perturbation.toFun_eq_of_eqOn (fun f g hfg => h f g hfg hx) hA hB
      (hAB.mono (subset_union_left.trans subset_union_left))
  have h2 (m : P.Index) : (P.localTerm m).toFun A x = (P.localTerm m).toFun B x :=
    Perturbation.toFun_eq_of_eqOn (fun f g hfg => h' m f g hfg hx) hA hB
      (hAB.mono ((subset_iUnion L' m).trans (subset_union_right.trans subset_union_left)))
  have h3 (w : X) : (D.perturbation w).toFun A x = (D.perturbation w).toFun B x := by
    rw [D.perturbation_toFun, D.perturbation_toFun]
    refine tsum_congr fun i => congrArg _ (Perturbation.toFun_eq_of_eqOn (fun f g hfg =>
      congrFun (D.isSummable.majorant_congr i hfg) x) hA hB (hAB.mono subset_union_right))
  simp only [universal_term, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, term, h1, h2, h3]

/-- **The terms are bounded** for the parameters near each one. -/
theorem exists_norm_universal_term_le (hb : ∀ i, Continuous (b i)) (l₀ : Λ × (ι → X)) :
    ∃ C : ℝ≥0, ∀ᶠ l in 𝓝 l₀, ∀ A : M → FormSpace, F.IsConnection A → ∀ x,
      ‖(P.universal D b c).term l A x‖ ≤ C := by
  have h0 {Q : Perturbation F} {A : M → FormSpace} (hA : F.IsConnection A) (x : M) :
      ‖Q.toFun A x‖ ≤ Q.bound := by
    have h1 := Q.enorm_le x hA
    rwa [enorm_eq_nnnorm, ENNReal.coe_le_coe] at h1
  have h1 (m : P.Index) : ∀ᶠ l : Λ × (ι → X) in 𝓝 l₀,
      |P.coefficient m l.1| ≤ |P.coefficient m l₀.1| + 1 :=
    (((P.contDiff_coefficient m).continuous.comp continuous_fst).abs.tendsto l₀).eventually_le_const
      (lt_add_one _)
  have h2 (i : ι) : ∀ᶠ l : Λ × (ι → X) in 𝓝 l₀, |b i l.1| ≤ |b i l₀.1| + 1 :=
    (((hb i).comp continuous_fst).abs.tendsto l₀).eventually_le_const (lt_add_one _)
  have h3 (i : ι) : ∀ᶠ l : Λ × (ι → X) in 𝓝 l₀, ∀ A : M → FormSpace, F.IsConnection A → ∀ x,
      ‖(D.perturbation (l.2 i)).toFun A x - (D.perturbation (l₀.2 i)).toFun A x‖ ≤ 1 :=
    (((continuous_apply i).comp continuous_snd).tendsto l₀).eventually
      (D.eventually_norm_toFun_sub_le (l₀.2 i) one_pos)
  set C : ℝ := P.fixedTerm.bound + ∑ m, (|P.coefficient m l₀.1| + 1) * (P.localTerm m).bound +
    ∑ i, (|b i l₀.1| + 1) * ((D.perturbation (l₀.2 i)).bound + 1)
  have hC : 0 ≤ C := by positivity
  refine ⟨C.toNNReal, ?_⟩
  filter_upwards [eventually_all.2 h1, eventually_all.2 h2, eventually_all.2 h3]
    with l h1 h2 h3 A hA x
  rw [Real.coe_toNNReal _ hC]
  simp only [universal_term, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, term]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (h0 hA x) ?_)) ?_)
  · refine norm_sum_le_of_le _ fun m _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (h1 m) (h0 hA x) (norm_nonneg _) (by positivity)
  · refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul (h2 i) ?_ (norm_nonneg _) (by positivity)
    have h4 := norm_le_insert' ((D.perturbation (l.2 i)).toFun A x)
      ((D.perturbation (l₀.2 i)).toFun A x)
    linarith [h3 i A hA x, h0 (Q := D.perturbation (l₀.2 i)) hA x]

end Family

end FurtherProofs.InstantonKnot
