/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.GenericMap.Cerf
import Canon.Lemmas.Geometry.Manifold.QuarticJet

/-!
# The refined strata depend on the derivatives only

Two jets at sources with the same model, into targets modelled on `ℝ³`, lie in the same refined
Thom–Boardman strata when their derivatives in the preferred charts agree. This moves a
computation made for maps into `ℝ³` to maps into another target with the same coordinates, such
as `ℝ² × [0, 1]`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.JetSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ (Fin 3 → ℝ) H₁}
  {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ (Fin 3 → ℝ) H₂} {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H₂ N₂]

/-- Two jets have the same derivatives: the same differential and the same derivatives of each
order in the preferred charts. -/
structure HaveSameDerivatives {k : ℕ} (σ : JetSpace I I₁ M N₁ k) (τ : JetSpace I I₂ M N₂ k) :
    Prop where
  differential_eq : ∀ hk : 1 ≤ k, differential hk σ = differential hk τ
  iteratedDerivative_eq : ∀ n (hn : n ≤ k), 1 ≤ n →
    iteratedDerivative n hn σ = iteratedDerivative n hn τ

theorem HaveSameDerivatives.truncate {k l : ℕ} {σ : JetSpace I I₁ M N₁ k}
    {τ : JetSpace I I₂ M N₂ k} (h : HaveSameDerivatives σ τ) (hl : l ≤ k) :
    HaveSameDerivatives (JetSpace.truncate hl σ) (JetSpace.truncate hl τ) where
  differential_eq hk := by
    rw [differential_truncate, differential_truncate]
    exact h.differential_eq _
  iteratedDerivative_eq n hn h1 := by
    rw [iteratedDerivative_truncate, iteratedDerivative_truncate]
    exact h.iteratedDerivative_eq n _ h1

variable [FiniteDimensional ℝ E]

/-- Bilinear maps into a cokernel given by the same formula over equal subspaces have the same
corank. -/
theorem mem_corankLocus_congr {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {A A' B B' : Submodule ℝ E} {R R' : Submodule ℝ V} (hA : A = A') (hB : B = B') (hR : R = R')
    (f : A →ₗ[ℝ] B →ₗ[ℝ] V ⧸ R) (f' : A' →ₗ[ℝ] B' →ₗ[ℝ] V ⧸ R') (g : E → E → V)
    (hf : ∀ u v, f u v = Submodule.Quotient.mk (g u v))
    (hf' : ∀ u v, f' u v = Submodule.Quotient.mk (g u v)) (a : ℕ) :
    f ∈ LinearMap.corankLocus ℝ A (B →ₗ[ℝ] V ⧸ R) a ↔
      f' ∈ LinearMap.corankLocus ℝ A' (B' →ₗ[ℝ] V ⧸ R') a := by
  subst hA hB hR
  obtain rfl : f = f' :=
    LinearMap.ext fun u => LinearMap.ext fun v => (hf u v).trans (hf' u v).symm
  exact Iff.rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Spans of the images of one set under equal formulas in equal cokernels have the same
dimension. -/
theorem finrank_span_image_congr {V : Type*} [AddCommGroup V] [Module ℝ V] {R R' : Submodule ℝ V}
    (hR : R = R') {S S' : Set E} (hS : S = S') (f : E → V ⧸ R) (f' : E → V ⧸ R') (g : E → V)
    (hf : ∀ v, f v = Submodule.Quotient.mk (g v))
    (hf' : ∀ v, f' v = Submodule.Quotient.mk (g v)) :
    Module.finrank ℝ (Submodule.span ℝ (f '' S)) =
      Module.finrank ℝ (Submodule.span ℝ (f' '' S')) := by
  subst hR hS
  obtain rfl : f = f' := funext fun v => (hf v).trans (hf' v).symm
  rfl

theorem HaveSameDerivatives.mem_thomBoardmanStratum_iff {σ : JetSpace I I₁ M N₁ 1}
    {τ : JetSpace I I₂ M N₂ 1} (h : HaveSameDerivatives σ τ) (r : ℕ) :
    σ ∈ thomBoardmanStratum r ↔ τ ∈ thomBoardmanStratum r := by
  simp only [thomBoardmanStratum, mem_ofPred_eq, h.differential_eq le_rfl]

theorem HaveSameDerivatives.mem_flagStratum_iff {σ : JetSpace I I₁ M N₁ 1}
    {τ : JetSpace I I₂ M N₂ 1} (h : HaveSameDerivatives σ τ) (r s t : ℕ) :
    σ ∈ flagStratum r s t ↔ τ ∈ flagStratum r s t := by
  simp only [flagStratum, thomBoardmanStratum, mem_inter_iff, mem_ofPred_eq,
    h.differential_eq le_rfl]

omit [FiniteDimensional ℝ E] in
theorem HaveSameDerivatives.kernel_eq {k : ℕ} {σ : JetSpace I I₁ M N₁ k}
    {τ : JetSpace I I₂ M N₂ k} (h : HaveSameDerivatives σ τ) (hk : 1 ≤ k) :
    kernel hk σ = kernel hk τ := by
  simp only [kernel, h.differential_eq hk]

theorem HaveSameDerivatives.mem_boardmanStratum_iff {σ : JetSpace I I₁ M N₁ 2}
    {τ : JetSpace I I₂ M N₂ 2} (h : HaveSameDerivatives σ τ) (r s : ℕ) :
    σ ∈ boardmanStratum r s ↔ τ ∈ boardmanStratum r s :=
  and_congr ((h.truncate one_le_two).mem_thomBoardmanStratum_iff r)
    (mem_corankLocus_congr (h.kernel_eq _) (h.kernel_eq _)
      (by rw [h.differential_eq one_le_two]) _ _
      (fun u v => iteratedDerivative 2 le_rfl σ ![u, v]) (fun _ _ => rfl)
      (fun u v => by rw [h.iteratedDerivative_eq 2 le_rfl one_le_two]; rfl) s)

theorem HaveSameDerivatives.mem_foldFlagStratum_iff {σ : JetSpace I I₁ M N₁ 2}
    {τ : JetSpace I I₂ M N₂ 2} (h : HaveSameDerivatives σ τ) (a b : ℕ) :
    σ ∈ foldFlagStratum a b ↔ τ ∈ foldFlagStratum a b :=
  and_congr ((h.truncate one_le_two).mem_flagStratum_iff 0 0 1) <| and_congr
    (mem_corankLocus_congr (by rw [h.differential_eq one_le_two]) (h.kernel_eq _)
      (by rw [h.differential_eq one_le_two]) _ _
      (fun u v => iteratedDerivative 2 le_rfl σ ![u, v]) (fun _ _ => rfl)
      (fun u v => by rw [h.iteratedDerivative_eq 2 le_rfl one_le_two]; rfl) a)
    (mem_corankLocus_congr (h.kernel_eq _) (h.kernel_eq _)
      (by rw [h.differential_eq one_le_two]) _ _
      (fun u v => iteratedDerivative 2 le_rfl σ ![u, v]) (fun _ _ => rfl)
      (fun u v => by rw [h.iteratedDerivative_eq 2 le_rfl one_le_two]; rfl) b)

theorem HaveSameDerivatives.mem_morseFlagStratum_iff {σ : JetSpace I I₁ M N₁ 2}
    {τ : JetSpace I I₂ M N₂ 2} (h : HaveSameDerivatives σ τ) (a b c : ℕ) :
    σ ∈ morseFlagStratum a b c ↔ τ ∈ morseFlagStratum a b c :=
  and_congr ((h.truncate one_le_two).mem_flagStratum_iff 0 1 1) <| and_congr
    (mem_corankLocus_congr (by rw [h.differential_eq one_le_two])
      (by rw [h.differential_eq one_le_two]) (by rw [h.differential_eq one_le_two]) _ _
      (fun u v => iteratedDerivative 2 le_rfl σ ![u, v]) (fun _ _ => rfl)
      (fun u v => by rw [h.iteratedDerivative_eq 2 le_rfl one_le_two]; rfl) a) <| and_congr
    (mem_corankLocus_congr (by rw [h.differential_eq one_le_two]) (h.kernel_eq _)
      (by rw [h.differential_eq one_le_two]) _ _
      (fun u v => iteratedDerivative 2 le_rfl σ ![u, v]) (fun _ _ => rfl)
      (fun u v => by rw [h.iteratedDerivative_eq 2 le_rfl one_le_two]; rfl) b)
    (mem_corankLocus_congr (h.kernel_eq _) (h.kernel_eq _)
      (by rw [h.differential_eq one_le_two]) _ _
      (fun u v => iteratedDerivative 2 le_rfl σ ![u, v]) (fun _ _ => rfl)
      (fun u v => by rw [h.iteratedDerivative_eq 2 le_rfl one_le_two]; rfl) c)

omit [FiniteDimensional ℝ E] in
/-- The kernel of the intrinsic second derivative depends on the derivatives only. -/
theorem HaveSameDerivatives.map_ker_intrinsicSecondDerivative_eq {k : ℕ}
    {σ : JetSpace I I₁ M N₁ k} {τ : JetSpace I I₂ M N₂ k} (h : HaveSameDerivatives σ τ)
    (hk : 2 ≤ k) :
    (((LinearMap.ker (intrinsicSecondDerivative hk σ)).map
        (kernel (one_le_two.trans hk) σ).subtype) : Set E) =
      ((LinearMap.ker (intrinsicSecondDerivative hk τ)).map
        (kernel (one_le_two.trans hk) τ).subtype : Set E) := by
  ext v
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_map_ker_intrinsicSecondDerivative,
    mem_map_ker_intrinsicSecondDerivative, h.differential_eq, h.iteratedDerivative_eq 2 hk one_le_two]

theorem HaveSameDerivatives.mem_boardmanStratumThree_iff {σ : JetSpace I I₁ M N₁ 3}
    {τ : JetSpace I I₂ M N₂ 3} (h : HaveSameDerivatives σ τ) (r : ℕ) :
    σ ∈ boardmanStratumThree r ↔ τ ∈ boardmanStratumThree r :=
  and_congr ((h.truncate (by norm_num)).mem_boardmanStratum_iff 1 1) <| Iff.of_eq <|
    congrArg (fun n => n + r = 1) <| finrank_span_image_congr
      (by rw [h.differential_eq (by decide)]) (h.map_ker_intrinsicSecondDerivative_eq _) _ _
      (fun v => iteratedDerivative 3 le_rfl σ ![v, v, v] - (3 : ℝ) • iteratedDerivative 2
        (by decide) σ ![v, Classical.epsilon fun w => differential (by decide) σ w =
          iteratedDerivative 2 (by decide) σ ![v, v]]) (fun _ => rfl)
      (fun v => by
        rw [h.iteratedDerivative_eq 3 le_rfl (by norm_num),
          h.iteratedDerivative_eq 2 (by decide) one_le_two, h.differential_eq (by decide)]
        rfl)

theorem HaveSameDerivatives.mem_morseRelationStratum_iff {σ : JetSpace I I₁ M N₁ 3}
    {τ : JetSpace I I₂ M N₂ 3} (h : HaveSameDerivatives σ τ) (r : ℕ) :
    σ ∈ morseRelationStratum r ↔ τ ∈ morseRelationStratum r := by
  refine and_congr ((h.truncate (by norm_num)).mem_morseFlagStratum_iff 1 0 0) (Iff.of_eq <|
    congrArg (fun n => n + r = 1) <| finrank_span_image_congr
      (by rw [h.differential_eq (by decide)]) ?_ _ _
      (fun v => iteratedDerivative 3 le_rfl σ ![v, v, v] - (3 : ℝ) • iteratedDerivative 2
        (by decide) σ ![v, Classical.epsilon fun w => differential (by decide) σ w =
          iteratedDerivative 2 (by decide) σ ![v, v]]) (fun _ => rfl)
      (fun v => by
        rw [h.iteratedDerivative_eq 3 le_rfl (by norm_num),
          h.iteratedDerivative_eq 2 (by decide) one_le_two, h.differential_eq (by decide)]
        rfl))
  ext v
  simp only [SetLike.mem_coe, Submodule.mem_map, LinearMap.mem_ker, LinearMap.ext_iff,
    LinearMap.zero_apply, Subtype.exists, Submodule.subtype_apply, exists_and_right,
    exists_eq_right, secondDerivativeOn, LinearMap.mk₂_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, iteratedDerivative_truncate, differential_truncate,
    Subtype.forall, ContinuousLinearMap.coe_coe,
    h.differential_eq (by decide : 1 ≤ 3), h.iteratedDerivative_eq 2 (by decide) one_le_two]

theorem HaveSameDerivatives.mem_boardmanStratumFour_iff {σ : JetSpace I I₁ M N₁ 4}
    {τ : JetSpace I I₂ M N₂ 4} (h : HaveSameDerivatives σ τ) (r : ℕ) :
    σ ∈ boardmanStratumFour r ↔ τ ∈ boardmanStratumFour r := by
  refine and_congr ((h.truncate (by norm_num)).mem_boardmanStratumThree_iff 1) (Iff.of_eq <|
    congrArg (fun n => n + r = 1) <| finrank_span_image_congr
      (by rw [h.differential_eq (by norm_num)]) ?_ _ _
      (fun v =>
        let D (n : ℕ) (hn : n ≤ 4) := iteratedDerivative n hn σ
        let w := Classical.epsilon fun w =>
          differential (by norm_num) σ w = D 2 (by norm_num) ![v, v]
        let b := Classical.epsilon fun b => differential (by norm_num) σ b =
          -(D 3 (by norm_num) ![v, v, v] - (3 : ℝ) • D 2 (by norm_num) ![v, w])
        D 4 le_rfl ![v, v, v, v] - (6 : ℝ) • D 3 (by norm_num) ![v, v, w] +
          (3 : ℝ) • D 2 (by norm_num) ![w, w] + (4 : ℝ) • D 2 (by norm_num) ![v, b])
      (fun _ => rfl) (fun v => by
        simp only [h.iteratedDerivative_eq 4 le_rfl (by norm_num),
          h.iteratedDerivative_eq 3 (by norm_num) (by norm_num),
          h.iteratedDerivative_eq 2 (by norm_num) one_le_two, h.differential_eq (by norm_num)]
        rfl))
  refine congrArg₂ (· ∩ ·) (h.map_ker_intrinsicSecondDerivative_eq _) ?_
  ext v
  simp only [mem_ofPred_eq, intrinsicThirdDerivative, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, differential_truncate, iteratedDerivative_truncate,
    h.differential_eq (by norm_num : 1 ≤ 4), h.iteratedDerivative_eq 3 (by norm_num) (by norm_num),
    h.iteratedDerivative_eq 2 (by norm_num) one_le_two]

end Manifold.JetSpace
