/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Isometric intertwiners of unitary representations

Families of vectors with equal inner products are moved to each other by an isometry, an
injective intertwiner of unitary representations gives an isometric one, and isometric
intertwiners in both directions give a bijective one.

## Main results

* `KTheory.exists_linearIsometry_of_inner_eq`: isometries from families of vectors.
* `KTheory.exists_linearIsometry_of_injective`: isometric intertwiners from injective ones.
* `KTheory.exists_linearIsometryEquiv_of_linearIsometry`: the theorem of Cantor and Bernstein.
-/

noncomputable section

open scoped ComplexConjugate

namespace KTheory

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] in
/-- **Families with equal inner products are moved to each other by an isometry.** -/
theorem exists_linearIsometry_of_inner_eq {κ : Type*} (a : κ → E) (b : κ → F)
    (ha : (Submodule.span ℂ (Set.range a)).topologicalClosure = ⊤)
    (h : ∀ i j, inner ℂ (a i) (a j) = inner ℂ (b i) (b j)) :
    ∃ J : E →ₗᵢ[ℂ] F, ∀ i, J (a i) = b i := by
  classical
  let e := Finsupp.linearCombination ℂ a
  let f := Finsupp.linearCombination ℂ b
  have hd : DenseRange e := by
    show Dense (Set.range e)
    rw [← LinearMap.coe_range, Finsupp.range_linearCombination]
    exact (Submodule.dense_iff_topologicalClosure_eq_top.2 ha)
  have hn : ∀ x, ‖f x‖ = ‖e x‖ := fun x => by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ]
    congr 2
    simp only [e, f, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, h]
  have hle : ∀ x, ‖f x‖ ≤ 1 * ‖e x‖ := fun x => by rw [one_mul, hn]
  refine ⟨⟨(f.extendOfNorm e).toLinearMap, fun x => ?_⟩, fun i => ?_⟩
  · refine hd.induction_on x (isClosed_eq (f.extendOfNorm e).continuous.norm continuous_norm)
      fun y => ?_
    show ‖f.extendOfNorm e (e y)‖ = _
    rw [LinearMap.extendOfNorm_eq hd ⟨1, hle⟩, hn]
  · show f.extendOfNorm e (a i) = b i
    have hi := LinearMap.extendOfNorm_eq hd ⟨1, hle⟩ (Finsupp.single i (1 : ℂ))
    simpa [e, f, Finsupp.linearCombination_single] using hi

omit [CompleteSpace F] in
/-- An isometry whose range contains a family with dense span is bijective. -/
theorem LinearIsometry.surjective_of_dense {κ : Type*} (J : E →ₗᵢ[ℂ] F) (b : κ → F)
    (hb : (Submodule.span ℂ (Set.range b)).topologicalClosure = ⊤)
    (h : ∀ i, b i ∈ Set.range J) : Function.Surjective J := fun y => by
  have hle : Submodule.span ℂ (Set.range b) ≤ LinearMap.range J.toLinearMap :=
    Submodule.span_le.2 (Set.range_subset_iff.2 h)
  have hc : IsClosed (LinearMap.range J.toLinearMap : Set F) :=
    J.isometry.isClosedEmbedding.isClosed_range
  have hy := Submodule.topologicalClosure_minimal _ hle hc (hb ▸ Submodule.mem_top (x := y))
  exact hy

variable {G : Type*} {A : G → E →L[ℂ] E} {B : G → F →L[ℂ] F}

/-- **An injective intertwiner gives an isometric one.** -/
theorem exists_linearIsometry_of_injective (S : E →L[ℂ] F) (hS : Function.Injective S)
    (h : ∀ g x, S (A g x) = B g (S x))
    (h' : ∀ g y, ContinuousLinearMap.adjoint S (B g y) = A g (ContinuousLinearMap.adjoint S y)) :
    ∃ J : E →ₗᵢ[ℂ] F, ∀ g x, J (A g x) = B g (J x) := by
  let Q : E →L[ℂ] E := ContinuousLinearMap.adjoint S ∘L S
  have hQ : 0 ≤ Q :=
    (ContinuousLinearMap.nonneg_iff_isPositive Q).2
      (ContinuousLinearMap.isPositive_adjoint_comp_self S)
  let P : E →L[ℂ] E := CFC.sqrt Q
  have hPP : P * P = Q := CFC.sqrt_mul_sqrt_self Q hQ
  have hP : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y) := fun x y =>
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Q)).isSymmetric x y
  have hin : ∀ x y, inner ℂ (P x) (P y) = inner ℂ (S x) (S y) := fun x y => by
    rw [hP, ← mul_apply_eq_comp, hPP, ← ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hker : ∀ x, P x = 0 → x = 0 := fun x hx => hS <| by
    have h0 := hin x x
    rw [hx, inner_zero_left, eq_comm, inner_self_eq_zero] at h0
    rw [h0, map_zero]
  have hd : (Submodule.span ℂ (Set.range P)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro x hx
    refine hker x (inner_self_eq_zero (𝕜 := ℂ).1 ?_)
    rw [hP]
    exact Submodule.inner_left_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self (P x))) hx
  obtain ⟨J, hJ⟩ := exists_linearIsometry_of_inner_eq P S hd hin
  have hcomm : ∀ g, Commute (A g) P := fun g =>
    ((Commute.cfcₙ_nnreal (show Commute Q (A g) from
      ContinuousLinearMap.ext fun x => (congrArg _ (h g x)).trans (h' g (S x)))) NNReal.sqrt).symm
  refine ⟨J, fun g x => ?_⟩
  have hcl : IsClosed {x | J (A g x) = B g (J x)} :=
    isClosed_eq (J.continuous.comp (A g).continuous) ((B g).continuous.comp J.continuous)
  have hdense : DenseRange P := by
    have hr : Submodule.span ℂ (Set.range P) = LinearMap.range (P : E →ₗ[ℂ] E) :=
      Submodule.span_eq_of_le _ (Set.range_subset_iff.2 fun y => ⟨y, rfl⟩)
        (by rintro _ ⟨y, rfl⟩; exact Submodule.subset_span ⟨y, rfl⟩)
    rw [hr] at hd
    exact Submodule.dense_iff_topologicalClosure_eq_top.2 hd
  refine hdense.induction_on x hcl fun y => ?_
  rw [← mul_apply_eq_comp, (hcomm g).eq, mul_apply_eq_comp, hJ, hJ, h]

/-- **Isometric intertwiners in both directions give a bijective one.** -/
theorem exists_linearIsometryEquiv_of_linearIsometry (J₁ : E →ₗᵢ[ℂ] F) (J₂ : F →ₗᵢ[ℂ] E)
    (hA : ∀ g, ∃ g', ∀ x y, inner ℂ (A g x) y = inner ℂ x (A g' y))
    (h₁ : ∀ g x, J₁ (A g x) = B g (J₁ x)) (h₂ : ∀ g y, J₂ (B g y) = A g (J₂ y)) :
    ∃ Φ : E ≃ₗᵢ[ℂ] F, ∀ g x, Φ (A g x) = B g (Φ x) := by
  let V : E →ₗᵢ[ℂ] E := J₂.comp J₁
  have hV : ∀ g x, V (A g x) = A g (V x) := fun g x => by
    show J₂ (J₁ _) = A g (J₂ (J₁ x))
    rw [h₁, h₂]
  let M : Submodule ℂ E := LinearMap.range J₂.toLinearMap
  have hMc : IsClosed (M : Set E) := J₂.isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace M := hMc.completeSpace_coe
  have hMA : ∀ g, ∀ x ∈ M, A g x ∈ M := by
    rintro g _ ⟨y, rfl⟩
    exact ⟨B g y, h₂ g y⟩
  have horth : ∀ (K : Submodule ℂ E), (∀ g, ∀ x ∈ K, A g x ∈ K) → ∀ g, ∀ x ∈ Kᗮ, A g x ∈ Kᗮ := by
    intro K hK g x hx
    rw [Submodule.mem_orthogonal']
    intro u hu
    obtain ⟨g', hg'⟩ := hA g
    rw [hg']
    exact Submodule.inner_left_of_mem_orthogonal (hK g' u hu) hx
  let s : Set E := ⋃ n : ℕ, V^[n] '' (Mᗮ : Set E)
  let D : Submodule ℂ E := (Submodule.span ℂ s).topologicalClosure
  have : CompleteSpace D := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hsD : s ⊆ D := fun x hx => Submodule.le_topologicalClosure _ (Submodule.subset_span hx)
  have hD : ∀ f : E →L[ℂ] E, (∀ x ∈ s, f x ∈ D) → ∀ x ∈ D, f x ∈ D := fun f hf x hx =>
    (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 hf)
      ((Submodule.isClosed_topologicalClosure _).preimage f.continuous) :
      D ≤ D.comap (f : E →ₗ[ℂ] E)) hx
  have hMD : Mᗮ ≤ D := fun x hx => hsD (Set.mem_iUnion.2 ⟨0, x, hx, rfl⟩)
  have hVD : ∀ x ∈ D, V x ∈ D := hD V.toContinuousLinearMap fun x hx => by
    obtain ⟨n, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
    exact hsD (Set.mem_iUnion.2 ⟨n + 1, y, hy, Function.iterate_succ_apply' V n y⟩)
  have hAD : ∀ g, ∀ x ∈ D, A g x ∈ D := fun g => hD (A g) fun x hx => by
    obtain ⟨n, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
    refine hsD (Set.mem_iUnion.2 ⟨n, A g y, horth M hMA g y hy, ?_⟩)
    clear hx
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hV]
  have hDM : Dᗮ ≤ M := (Submodule.orthogonal_le hMD).trans_eq M.orthogonal_orthogonal
  let W : E → E := fun x => V (D.starProjection x) + (x - D.starProjection x)
  have hWM : ∀ x, W x ∈ M := fun x =>
    M.add_mem ⟨J₁ (D.starProjection x), rfl⟩ (hDM (Submodule.sub_starProjection_mem_orthogonal x))
  have hnorm : ∀ x, ‖W x‖ = ‖x‖ := fun x => by
    have hp := D.starProjection_apply_mem x
    have hq := Submodule.sub_starProjection_mem_orthogonal (K := D) x
    have e₁ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (V (D.starProjection x))
      (x - D.starProjection x) (Submodule.inner_right_of_mem_orthogonal (hVD _ hp) hq)
    have e₂ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (D.starProjection x)
      (x - D.starProjection x) (Submodule.inner_right_of_mem_orthogonal hp hq)
    rw [LinearIsometry.norm_map] at e₁
    rw [add_sub_cancel] at e₂
    exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  have hPA : ∀ g x, D.starProjection (A g x) = A g (D.starProjection x) := fun g x =>
    Submodule.eq_starProjection_of_mem_orthogonal (hAD g _ (D.starProjection_apply_mem x))
      (by rw [← map_sub]; exact horth D (hAD) g _ (Submodule.sub_starProjection_mem_orthogonal x))
  choose T hT using hWM
  have hlin : IsLinearMap ℂ T := by
    constructor <;> intros <;> refine J₂.injective ?_ <;> simp only [map_add, map_smul]
    · simp only [show ∀ z, J₂ (T z) = W z from hT, W, map_add]
      abel
    · simp only [show ∀ z, J₂ (T z) = W z from hT, W, map_smul, smul_add, smul_sub]
  let Φ : E →ₗᵢ[ℂ] F := ⟨hlin.mk' T, fun x => by
    show ‖T x‖ = _
    rw [← J₂.norm_map, show J₂ (T x) = W x from hT x, hnorm]⟩
  have hsurj : Function.Surjective Φ := by
    intro y
    let d := D.starProjection (J₂ y)
    have hd' : J₂ y - d ∈ Dᗮ := Submodule.sub_starProjection_mem_orthogonal _
    have hdM : d ∈ M := by
      have := M.sub_mem (⟨y, rfl⟩ : J₂ y ∈ M) (hDM hd')
      rwa [sub_sub_cancel] at this
    -- what is in `D` and in `M` comes from `D`
    have hVc : IsClosed (D.map V.toLinearMap : Set E) := by
      rw [Submodule.map_coe]
      exact V.isometry.isClosedEmbedding.isClosedMap _ (Submodule.isClosed_topologicalClosure _)
    have : CompleteSpace (D.map V.toLinearMap) := hVc.completeSpace_coe
    set R := D.map V.toLinearMap
    have hRD : R ≤ D := by rintro _ ⟨x, hx, rfl⟩; exact hVD x hx
    have hRM : R ≤ M := by rintro _ ⟨x, -, rfl⟩; exact ⟨J₁ x, rfl⟩
    obtain ⟨c, hcD, hc⟩ : ∃ c ∈ D, V c = d := by
      have he : d - R.starProjection d = 0 := by
        refine inner_self_eq_zero (𝕜 := ℂ).1 ?_
        set e := d - R.starProjection d with he
        have heD : e ∈ D :=
          D.sub_mem (D.starProjection_apply_mem _) (hRD (R.starProjection_apply_mem d))
        have heM : e ∈ M := M.sub_mem hdM (hRM (R.starProjection_apply_mem d))
        have hle : D ≤ LinearMap.ker (innerSL ℂ e : E →ₗ[ℂ] ℂ) := by
          refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 fun x hx => ?_)
            (innerSL ℂ e).isClosed_ker
          obtain ⟨n, z, hz, rfl⟩ := Set.mem_iUnion.1 hx
          show inner ℂ e (V^[n] z) = 0
          cases n with
          | zero => exact Submodule.inner_right_of_mem_orthogonal heM hz
          | succ n =>
            rw [Function.iterate_succ_apply']
            exact Submodule.inner_left_of_mem_orthogonal
              (⟨_, hsD (Set.mem_iUnion.2 ⟨n, z, hz, rfl⟩), rfl⟩ : V (V^[n] z) ∈ R)
              (Submodule.sub_starProjection_mem_orthogonal d)
        exact hle heD
      obtain ⟨c, hc, hcv⟩ := R.starProjection_apply_mem d
      exact ⟨c, hc, hcv.trans (sub_eq_zero.1 he).symm⟩
    refine ⟨c + (J₂ y - d), J₂.injective ?_⟩
    show J₂ (T _) = J₂ y
    rw [show J₂ (T (c + (J₂ y - d))) = W _ from hT _]
    have hP : D.starProjection (c + (J₂ y - d)) = c :=
      Submodule.eq_starProjection_of_mem_orthogonal hcD (by rwa [add_sub_cancel_left])
    simp only [W, hP, add_sub_cancel_left, hc, add_sub_cancel]
  refine ⟨LinearIsometryEquiv.ofSurjective Φ hsurj, fun g x => J₂.injective ?_⟩
  show J₂ (T (A g x)) = J₂ (B g (T x))
  rw [h₂, show ∀ z, J₂ (T z) = W z from hT, show ∀ z, J₂ (T z) = W z from hT]
  simp only [W, hPA, map_add, map_sub, hV]

end KTheory
