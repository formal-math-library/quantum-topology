/-
The gradients of functions of holonomies as functions of paths, for tempered families of loops.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Field
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.Derivs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.Tempered

/-!
# Gradients as functions of paths

For a tempered family of systems of loops the gradients of the functions of the holonomies, as
functions of the paths along the loops, have derivatives with bounds in the growth class.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.IsTempered.hasUniformDerivs_fieldMap`: the gradient as a
  function of paths.
* `FurtherProofs.InstantonKnot.LoopSystem.IsTempered.exists_norm_mul_carried_sub_le`: quaternions
  that intertwine up to errors.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Metric

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Bilinear operations of functions whose derivatives on the unit balls have bounds in a growth
class. -/
theorem exists_bilinear_ball_le {Λ : Type*} {D : Subalgebra ℝ≥0 (Λ → ℝ≥0)} {X : Λ → Type*}
    [∀ α, NormedAddCommGroup (X α)] [∀ α, NormedSpace ℝ (X α)] {Y Z W : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (B : Y →L[ℝ] Z →L[ℝ] W) {g : ∀ α, X α → Y}
    {g' : ∀ α, X α → Z} (hg : ∀ α, ContDiff ℝ ∞ (g α)) (hg' : ∀ α, ContDiff ℝ ∞ (g' α))
    (h : ∀ m, ∃ C ∈ D, ∀ α x, ‖x‖ ≤ 1 → ‖iteratedFDeriv ℝ m (g α) x‖₊ ≤ C α)
    (h' : ∀ m, ∃ C ∈ D, ∀ α x, ‖x‖ ≤ 1 → ‖iteratedFDeriv ℝ m (g' α) x‖₊ ≤ C α) (m : ℕ) :
    ∃ C ∈ D, ∀ α x, ‖x‖ ≤ 1 →
      ‖iteratedFDeriv ℝ m (fun x => B (g α x) (g' α x)) x‖₊ ≤ C α := by
  choose C hC h using h
  choose C' hC' h' using h'
  refine ⟨‖B‖₊ • ∑ i ∈ Finset.range (m + 1), m.choose i • (C i * C' (m - i)), D.smul_mem
    (sum_mem fun i _ => nsmul_mem (mul_mem (hC i) (hC' _)) _) _, fun α x hx => ?_⟩
  have h1 := B.norm_iteratedFDeriv_le_of_bilinear (hg α) (hg' α) x (n := m) (mod_cast le_top)
  rw [← NNReal.coe_le_coe]
  refine h1.trans ?_
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (norm_nonneg B)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h i α x hx) (h' (m - i) α x hx) (norm_nonneg _)
    (C i α).2) (Nat.cast_nonneg _)

namespace LoopSystem.IsTempered

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {Λ : Type*} {ι : Λ → Type} [∀ α, Fintype (ι α)]
  [∀ α, DecidableEq (ι α)] {D : Subalgebra ℝ≥0 (Λ → ℝ≥0)} {S : ∀ α, LoopSystem F (ι α)}
  {f : ∀ α, (ι α → ℍ[ℝ]) → ℝ} (h : IsTempered D S f) (k : ∀ α, ι α)
include h

omit [∀ α, DecidableEq (ι α)] in
/-- The same systems for further indices. -/
theorem sigma (κ : Λ → Type*) : IsTempered (growthSigma D κ) (fun i => S i.1) fun i => f i.1 where
  contDiff i := h.contDiff i.1
  apply_conj i := h.apply_conj i.1
  card_mem := ⟨_, h.card_mem, fun _ => le_rfl⟩
  exists_function_le m := let ⟨C, hC, hm⟩ := h.exists_function_le m
    ⟨fun i => C i.1, ⟨C, hC, fun _ => le_rfl⟩, fun i => hm i.1⟩
  norm_monodromy_le i := h.norm_monodromy_le i.1
  exists_monodromy_le m := let ⟨C, hC, hm⟩ := h.exists_monodromy_le m
    ⟨fun i => C i.1, ⟨C, hC, fun _ => le_rfl⟩, fun i => hm i.1⟩
  exists_form_le m := let ⟨C, hC, hm⟩ := h.exists_form_le m
    ⟨fun i => C i.1, ⟨C, hC, fun _ => le_rfl⟩, fun i => hm i.1⟩
  exists_map_le := let ⟨C, hC, hm⟩ := h.exists_map_le
    ⟨fun i => C i.1, ⟨C, hC, fun _ => le_rfl⟩, fun i => hm i.1⟩
  exists_mfderiv_le := let ⟨C, hC, hm⟩ := h.exists_mfderiv_le
    ⟨fun i => C i.1, ⟨C, hC, fun _ => le_rfl⟩, fun i => hm i.1⟩
  exists_core_le := let ⟨C, hC, hm⟩ := h.exists_core_le
    ⟨fun i => C i.1, ⟨C, hC, fun _ => le_rfl⟩, fun i => hm i.1⟩

/-! ### The gradient as a function of paths -/

/-- The derivatives of the weights on the unit balls. -/
theorem exists_holonomyWeight_le (m : ℕ) : ∃ C ∈ D, ∀ (α : Λ) (x : ι α → ℍ[ℝ]), ‖x‖ ≤ 1 →
    ‖iteratedFDeriv ℝ m (holonomyWeight (f α) (k α)) x‖₊ ≤ C α := by
  have h1 (m : ℕ) : ∃ C ∈ D, ∀ (α : Λ) (x : ι α → ℍ[ℝ]), ‖x‖ ≤ 1 →
      ‖iteratedFDeriv ℝ m (slotGradient (f α) (k α)) x‖₊ ≤ C α := by
    obtain ⟨C, hC, hm⟩ := h.exists_function_le (m + 1)
    refine ⟨C, hC, fun α x hx => (hm α x hx).trans' ?_⟩
    have h1 := ((ContinuousLinearMap.compL ℝ ℍ[ℝ] (ι α → ℍ[ℝ]) ℝ).flip
      (.single ℝ (fun _ => ℍ[ℝ]) (k α))).norm_iteratedFDeriv_comp_left
        ((h.contDiff α).fderiv_right (m := ∞) (by simp)).contDiffAt (x := x) (n := m)
          (mod_cast le_top)
    refine ((InnerProductSpace.toDual ℝ ℍ[ℝ]).symm.norm_iteratedFDeriv_comp_left _ x m).trans_le
      (h1.trans ?_)
    rw [norm_iteratedFDeriv_fderiv]
    exact mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun L => (L.opNorm_comp_le _).trans ((mul_le_of_le_one_right (norm_nonneg L)
        (ContinuousLinearMap.norm_single_le_one ℝ _ _)).trans_eq (one_mul _).symm))
  have h2 (m : ℕ) : ∃ C ∈ D, ∀ (α : Λ) (x : ι α → ℍ[ℝ]), ‖x‖ ≤ 1 →
      ‖iteratedFDeriv ℝ m (fun x : ι α → ℍ[ℝ] => x (k α)) x‖₊ ≤ C α := by
    have h3 : ContDiff ℝ ∞ (id : ℍ[ℝ] → ℍ[ℝ]) := contDiff_id
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℍ[ℝ]) 1).exists_bound_of_continuousOn
      (h3.continuous_iteratedFDeriv (m := m) (mod_cast le_top)).continuousOn
    refine ⟨_, const_mem_growth C.toNNReal, fun α x hx => ?_⟩
    let p : (ι α → ℍ[ℝ]) →L[ℝ] ℍ[ℝ] := .proj (k α)
    have hp : ‖p‖ ≤ 1 := p.opNorm_le_bound zero_le_one fun z =>
      (norm_le_pi_norm z (k α)).trans_eq (one_mul _).symm
    refine (congrArg norm (p.iteratedFDeriv_comp_right h3 x (i := m) (mod_cast le_top))).trans_le
      ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_)
    rw [Finset.prod_const]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg p) hp)).trans
      ((hC _ (mem_closedBall_zero_iff.2 ((norm_le_pi_norm x (k α)).trans hx))).trans
        (Real.le_coe_toNNReal C))
  have h3 (α : Λ) : ContDiff ℝ ∞ fun x : ι α → ℍ[ℝ] => x (k α) := contDiff_apply ℝ ℍ[ℝ] (k α)
  obtain ⟨B, hB⟩ : ∃ B : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ], ∀ a b, B a b = -(star a * b).im :=
    ⟨.compL ℝ ℍ[ℝ] ℍ[ℝ] ℍ[ℝ] (-PropertyP.imaginaryPart) ∘L
      .mul ℝ ℍ[ℝ] ∘L PropertyP.conjugation, fun _ _ => rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ], ∀ a b, B a b = star a * b :=
    ⟨.mul ℝ ℍ[ℝ] ∘L PropertyP.conjugation, fun _ _ => rfl⟩
  have h4 := exists_bilinear_ball_le B h3
    (fun α => contDiff_slotGradient (f α) (h.contDiff α) (k α)) h2 h1
  have h5 := fun h4 => exists_bilinear_ball_le B' h3
    (fun α => contDiff_startWeight (f α) (h.contDiff α) (k α)) h2 h4
  have h6 := fun h5 => exists_bilinear_ball_le (.mul ℝ ℍ[ℝ])
    (fun α => (B'.contDiff.comp (h3 α)).clm_apply (contDiff_startWeight (f α) (h.contDiff α) (k α)))
    h3 h5 h2 m
  simp only [Function.comp_apply, hB, hB'] at h4 h5 h6
  exact h6 (h5 h4)

/-- **The derivatives of the gradient** as a function of the paths along the loops. -/
theorem hasUniformDerivs_fieldMap (n : ℕ) :
    HasUniformDerivs D n fun α => (S α).fieldMap (f α) (k α) := by
  have hB : ∃ C ∈ D, ∀ α : Λ, ‖ContinuousLinearMap.mul ℝ ℍ[ℝ]‖₊ ≤ C α :=
    ⟨1, one_mem D, fun _ => ContinuousLinearMap.opNorm_mul_le ℝ ℍ[ℝ]⟩
  have h1 : HasUniformDerivs D n fun α (z : LoopPaths (ι α)) => z.2.1.turn :=
    (PathSpace.hasBoundedDerivs_turn n).uniform.comp_clm
      (L := fun α => .fst ℝ PathSpace (ι α → PathSpace) ∘L .snd ℝ Plane _)
      ⟨1, one_mem D, fun α => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z =>
        ((norm_fst_le _).trans (norm_snd_le z)).trans_eq (one_mul _).symm⟩
  have h2 : HasUniformDerivs (growthSigma D ι) n fun i => (S i.1).monodromy i.2 :=
    .of_forall (fun i => ((S i.1).contDiff_monodromy i.2).of_le (mod_cast le_top)) fun m =>
      let ⟨C, hC, hm⟩ := h.exists_monodromy_le m
      ⟨fun i => C i.1, ⟨C, hC, fun _ => le_rfl⟩, fun i => hm i.1 i.2⟩
  have h3 : HasUniformDerivs D n fun α => (S α).holonomyMap := by
    refine .pi (X := fun α => LoopPaths (ι α)) (Y := fun _ => ℍ[ℝ]) (g := fun i z =>
      (S i.1).monodromy i.2 z.1 * (z.2.2 i.2).turn) ?_
    have h4 := h2.comp_clm (L := fun i => .fst ℝ Plane (PathSpace × (ι i.1 → PathSpace)))
      ⟨1, one_mem _, fun i => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z =>
        (norm_fst_le z).trans_eq (one_mul _).symm⟩
    have h5 : HasUniformDerivs (growthSigma D ι) n fun i (z : LoopPaths (ι i.1)) =>
      (z.2.2 i.2).turn := (PathSpace.hasBoundedDerivs_turn n).uniform.comp_clm
        (L := fun i : Σ α, ι α => (ContinuousLinearMap.proj i.2 : (ι i.1 → PathSpace) →L[ℝ] _) ∘L
          .snd ℝ PathSpace (ι i.1 → PathSpace) ∘L .snd ℝ Plane (PathSpace × (ι i.1 → PathSpace)))
      ⟨1, one_mem _, fun i => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z =>
        ((norm_le_pi_norm _ i.2).trans ((norm_snd_le _).trans (norm_snd_le z))).trans_eq
          (one_mul _).symm⟩
    exact .bilinear (B := fun _ => .mul ℝ ℍ[ℝ])
      ⟨1, one_mem _, fun _ => ContinuousLinearMap.opNorm_mul_le ℝ ℍ[ℝ]⟩ h4 h5
  have h4 (α : Λ) (z : LoopPaths (ι α)) : ‖(S α).holonomyMap z‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (norm_mul_le _ _).trans ?_
    rw [PathSpace.norm_turn, mul_one]
    exact h.norm_monodromy_le α j _
  exact .bilinear (B := fun _ => .mul ℝ ℍ[ℝ]) hB (.bilinear (B := fun _ => .mul ℝ ℍ[ℝ]) hB h1
    (.comp_contDiff (fun α => contDiff_holonomyWeight (f α) (h.contDiff α) (k α))
      (h.exists_holonomyWeight_le k) h4 h3)) (.clm (L := fun _ => PropertyP.conjugation)
        ⟨_, const_mem_growth ‖PropertyP.conjugation‖₊, fun _ => le_rfl⟩ h1)

/-- Quaternions which intertwine unit quaternions up to errors intertwine the carried weights up to
the errors. -/
theorem exists_norm_mul_carried_sub_le : ∃ C ∈ D, ∀ (α : Λ) (φ φ' z z' : ℍ[ℝ]) (x x' : ι α → ℍ[ℝ]),
    ‖z‖ = 1 → ‖z'‖ = 1 → (∀ j, ‖x j‖ = 1) → (∀ j, ‖x' j‖ = 1) →
      ‖φ' * (z * holonomyWeight (f α) (k α) x * star z) -
          z' * holonomyWeight (f α) (k α) x' * star z' * φ'‖ ≤
        C α * (‖φ' * z - z' * φ‖ + ∑ j, ‖φ * x j - x' j * φ‖) := by
  obtain ⟨C, hC, h1⟩ := h.exists_holonomyWeight_le k 1
  obtain ⟨C', hC', h0⟩ := h.exists_holonomyWeight_le k 0
  refine ⟨2 * C' + C, add_mem (mul_mem (ofNat_mem D 2) hC') hC, fun α φ φ' _ _ _ _ hz hz' hx hx' =>
    norm_mul_carried_sub_le (h.contDiff α) (h.apply_conj α) (fun y hy => ?_) (fun y hy => ?_) φ φ'
      hz hz' hx hx'⟩
  · rw [← norm_iteratedFDeriv_one]
    exact h1 α y hy
  · exact norm_iteratedFDeriv_zero.symm.trans_le (h0 α y hy)

end LoopSystem.IsTempered

end FurtherProofs.InstantonKnot
