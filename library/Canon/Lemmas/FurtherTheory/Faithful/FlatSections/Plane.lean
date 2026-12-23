/-
Parallel transport for a connection in a family of function spaces over the plane.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Equation
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Generators

/-!
# Parallel transport over the plane

Let `W z` be finite dimensional spaces of functions on a set `X`, with smooth frames, for `z` in
the plane, and let `∂₁ - A₁` and `∂₂ - A₂` be the covariant derivatives of a connection in this
family.  A smooth family of vectors over the axis `r = 0` is carried by parallel transport in the
first direction to a smooth family over the strip `0 ≤ r ≤ 1`.  If the curvature is scalar and the
family over the axis is covariantly constant up to scalars, then so is that over `r = 1`.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {X : Type*}

/-- The covariant derivative `∂ᵥ - A` of a family of functions over the plane. -/
def planeDeriv (A : ℝ × ℝ → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (v : ℝ × ℝ) (S : ℝ × ℝ → X → ℂ) :
    ℝ × ℝ → X → ℂ :=
  fun z x => fderiv ℝ (fun z => S z x) z v - A z (S z) x

/-- The derivative along the first axis. -/
theorem hasDerivAt_slice₁ {G : ℝ × ℝ → ℂ} (hG : Differentiable ℝ G) (r τ : ℝ) :
    HasDerivAt (fun r => G (r, τ)) (fderiv ℝ G (r, τ) (1, 0)) r :=
  (hG (r, τ)).hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r τ))

/-- The derivative along the second axis. -/
theorem hasDerivAt_slice₂ {G : ℝ × ℝ → ℂ} (hG : Differentiable ℝ G) (r τ : ℝ) :
    HasDerivAt (fun τ => G (r, τ)) (fderiv ℝ G (r, τ) (0, 1)) τ :=
  (hG (r, τ)).hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_const τ r).prodMk (hasDerivAt_id τ))

/-- `W` is a family of finite dimensional function spaces over the plane with smooth frames, `Sm`
being its smooth families, and `∂₁ - A₁`, `∂₂ - A₂` are covariant derivatives in it. -/
structure IsPlaneConnection (Sm : (ℝ × ℝ → X → ℂ) → Prop) (W : ℝ × ℝ → Submodule ℂ (X → ℂ))
    (A₁ A₂ : ℝ × ℝ → (X → ℂ) →ₗ[ℂ] (X → ℂ)) : Prop where
  contDiff : ∀ S, Sm S → ∀ x, ContDiff ℝ ∞ fun z => S z x
  sum_smul : ∀ (ι : Type) [Fintype ι] (w : ι → ℝ × ℝ → ℂ) (f : ι → ℝ × ℝ → X → ℂ),
    (∀ i, ContDiff ℝ ∞ (w i)) → (∀ i, Sm (f i)) → (∀ i z, f i z ∈ W z) →
      Sm fun z => ∑ i, w i z • f i z
  frames : ∀ z₀, ∃ (N : ℕ) (e : Fin N → ℝ × ℝ → X → ℂ), (∀ i, Sm (e i)) ∧ (∀ i z, e i z ∈ W z) ∧
    ∀ᶠ z in 𝓝 z₀, LinearIndependent ℂ (fun i => e i z) ∧
      W z ≤ Submodule.span ℂ (range fun i => e i z)
  contDiff₁ : ∀ S, Sm S → (∀ z, S z ∈ W z) → ∀ x, ContDiff ℝ ∞ fun z => A₁ z (S z) x
  contDiff₂ : ∀ S, Sm S → (∀ z, S z ∈ W z) → ∀ x, ContDiff ℝ ∞ fun z => A₂ z (S z) x
  mem₁ : ∀ S, Sm S → (∀ z, S z ∈ W z) → ∀ z, planeDeriv A₁ (1, 0) S z ∈ W z
  mem₂ : ∀ S, Sm S → (∀ z, S z ∈ W z) → ∀ z, planeDeriv A₂ (0, 1) S z ∈ W z

/-- `R` is parallel in the first direction over the segment `0 ≤ r ≤ 1` at height `τ`. -/
def IsParallelAt (W : ℝ × ℝ → Submodule ℂ (X → ℂ)) (A₁ : ℝ × ℝ → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (τ : ℝ)
    (R : ℝ → X → ℂ) : Prop :=
  ∀ r ∈ Icc (0 : ℝ) 1, R r ∈ W (r, τ) ∧
    ∀ x, HasDerivAt (fun r => R r x) (A₁ (r, τ) (R r) x) r

namespace IsPlaneConnection

variable {Sm : (ℝ × ℝ → X → ℂ) → Prop} {W : ℝ × ℝ → Submodule ℂ (X → ℂ)}
  {A₁ A₂ : ℝ × ℝ → (X → ℂ) →ₗ[ℂ] (X → ℂ)} (H : IsPlaneConnection Sm W A₁ A₂)

include H

/-- The values of a parallel family at suitable points satisfy a linear system of equations, and
determine it. -/
theorem exists_linear_system (τ : ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (B : ι → ι → ℝ → ℂ),
      (∀ i j, Continuous (B i j)) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ W (r, τ), ∀ l, A₁ (r, τ) s (x l) = ∑ j, B l j r * s (x j)) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ W (r, τ), (∀ l, s (x l) = 0) → s = 0 := by
  obtain ⟨ι, _, f, x, m, hf, hfW, hm, hK⟩ := exists_generators H.contDiff H.frames
    (isCompact_Icc.prod isCompact_singleton : IsCompact (Icc (0 : ℝ) 1 ×ˢ {τ}))
  refine ⟨ι, inferInstance, x, fun l j r => ∑ i, m i j (r, τ) * A₁ (r, τ) (f i (r, τ)) (x l),
    fun l j => continuous_finsetSum _ fun i _ => ((hm i j).continuous.comp (by fun_prop)).mul
      ((H.contDiff₁ _ (hf i) (hfW i) (x l)).continuous.comp (by fun_prop)),
    fun r hr s hs l => ?_, fun r hr s hs h0 => ?_⟩
  · conv_lhs => rw [hK (r, τ) ⟨hr, rfl⟩ s hs]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  · rw [hK (r, τ) ⟨hr, rfl⟩ s hs]
    simp [h0]

/-- A parallel family that vanishes at the start vanishes. -/
theorem eq_zero_of_isParallelAt {τ : ℝ} {R : ℝ → X → ℂ} (hR : IsParallelAt W A₁ τ R)
    (h0 : R 0 = 0) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : R r = 0 := by
  obtain ⟨ι, _, x, B, hB, hA, hx⟩ := H.exists_linear_system τ
  exact hx r hr _ (hR r hr).1 fun l => eq_zero_of_linear_system (fun i j => (hB i j).continuousOn)
    (w := fun l r => R r (x l)) (fun l r hr => ((hR r hr).2 (x l)).congr_deriv
      (hA r hr _ (hR r hr).1 l)) (fun l => by rw [h0]; rfl) l hr

/-- A parallel family that vanishes at the end vanishes. -/
theorem eq_zero_of_isParallelAt_one {τ : ℝ} {R : ℝ → X → ℂ} (hR : IsParallelAt W A₁ τ R)
    (h1 : R 1 = 0) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : R r = 0 := by
  obtain ⟨ι, _, x, B, hB, hA, hx⟩ := H.exists_linear_system τ
  exact hx r hr _ (hR r hr).1 fun l => eq_zero_of_linear_system_one
    (fun i j => (hB i j).continuousOn) (w := fun l r => R r (x l))
    (fun l r hr => ((hR r hr).2 (x l)).congr_deriv (hA r hr _ (hR r hr).1 l))
    (fun l => by rw [h1]; rfl) l hr

/-- Two parallel families with one value at the start agree. -/
theorem eq_of_isParallelAt {τ : ℝ} {R R' : ℝ → X → ℂ} (hR : IsParallelAt W A₁ τ R)
    (hR' : IsParallelAt W A₁ τ R') (h0 : R 0 = R' 0) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    R r = R' r :=
  sub_eq_zero.1 (H.eq_zero_of_isParallelAt (R := R - R')
    (fun r hr => ⟨sub_mem (hR r hr).1 (hR' r hr).1,
      fun x => (((hR r hr).2 x).sub ((hR' r hr).2 x)).congr_deriv (by simp)⟩)
    (sub_eq_zero.2 h0) hr)

/-- A family that is parallel up to multiples of itself stays on the line of the parallel family
with the same start. -/
theorem exists_smul_of_isParallelAt {τ : ℝ} {R T : ℝ → X → ℂ} (hR : IsParallelAt W A₁ τ R)
    (hT : ∀ r ∈ Icc (0 : ℝ) 1, T r ∈ W (r, τ) ∧ T r ≠ 0 ∧ ∃ a : ℂ, ∀ x,
      HasDerivAt (fun r => T r x) (A₁ (r, τ) (T r) x + a * T r x) r) (h0 : T 0 = R 0) :
    ∃ b : ℂ, T 1 = b • R 1 := by
  obtain ⟨ι, _, x, B, hB, hA, hx⟩ := H.exists_linear_system τ
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  choose! a ha using fun r hr => (hT r hr).2.2
  obtain ⟨b, hb⟩ := exists_smul_eq_of_linear_system hB (v := fun l r => T r (x l))
    (w := fun l r => R r (x l)) (a := a)
    (fun l r hr => (ha r hr (x l)).congr_deriv (by rw [hA r hr _ (hT r hr).1 l]))
    (fun l r hr => ((hR r hr).2 (x l)).congr_deriv (hA r hr _ (hR r hr).1 l))
    (fun r hr => by
      by_contra h
      push Not at h
      exact (hT r hr).2.1 (hx r hr _ (hT r hr).1 h))
    fun l => by rw [h0]
  exact ⟨b, sub_eq_zero.1 (hx 1 h1 _ (sub_mem (hT 1 h1).1 (Submodule.smul_mem _ _ (hR 1 h1).1))
    fun l => sub_eq_zero.2 (hb l))⟩

/-- A smooth family killed by the first covariant derivative is parallel. -/
theorem isParallelAt {S : ℝ × ℝ → X → ℂ} (hS : Sm S) (hSW : ∀ z, S z ∈ W z) {τ : ℝ}
    (h : ∀ r ∈ Icc (-1 : ℝ) 2, planeDeriv A₁ (1, 0) S (r, τ) = 0) :
    IsParallelAt W A₁ τ fun r => S (r, τ) := fun r hr =>
  ⟨hSW _, fun x =>
    (hasDerivAt_slice₁ ((H.contDiff _ hS x).differentiable (by simp)) r τ).congr_deriv
    (sub_eq_zero.1 (congrFun (h r ⟨by linarith [hr.1], by linarith [hr.2]⟩) x))⟩

/-- **Parallel transport with a parameter.**  A smooth family of vectors over the axis `r = 0`
extends, near a point of the axis, to a smooth family that is parallel in the first direction. -/
theorem exists_parallel {s : ℝ → X → ℂ} (hs : ∀ x, ContDiff ℝ ∞ fun τ => s τ x)
    (hsW : ∀ τ, s τ ∈ W (0, τ)) (τ₀ : ℝ) :
    ∃ S, Sm S ∧ (∀ z, S z ∈ W z) ∧ ∀ τ ∈ Icc (τ₀ - 1) (τ₀ + 1), S (0, τ) = s τ ∧
      ∀ r ∈ Icc (-1 : ℝ) 2, planeDeriv A₁ (1, 0) S (r, τ) = 0 := by
  obtain ⟨ι, _, f, x, m, hf, hfW, hm, hK⟩ := exists_generators H.contDiff H.frames
    ((isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-1 : ℝ) 2 ×ˢ Icc (τ₀ - 1) (τ₀ + 1))))
  let b : ι → ι → ℝ × ℝ → ℂ := fun i j z => ∑ l, m i l z * planeDeriv A₁ (1, 0) (f j) z (x l)
  have hD : ∀ j l, ContDiff ℝ ∞ fun z => planeDeriv A₁ (1, 0) (f j) z (x l) := fun j l =>
    (((H.contDiff _ (hf j) (x l)).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub
      (H.contDiff₁ _ (hf j) (hfW j) (x l))
  have hb : ∀ i j, ContDiff ℝ ∞ (b i j) := fun i j =>
    ContDiff.sum fun l _ => (hm i l).mul (hD j l)
  obtain ⟨w, hw, hw0, hwd⟩ := exists_contDiff_solution
    (B := fun i j p => -b i j (p.2, p.1)) (fun i j => ((hb i j).comp (by fun_prop)).neg)
    (w₀ := fun i τ => ∑ l, m i l (0, τ) * s τ (x l))
    (fun i => ContDiff.sum fun l _ => ((hm i l).comp (by fun_prop)).mul (hs (x l)))
  refine ⟨fun z => ∑ i, w i (z.2, z.1) • f i z,
    H.sum_smul ι _ f (fun i => (hw i).comp (by fun_prop)) hf hfW,
    fun z => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hfW i z),
    fun τ hτ => ⟨?_, fun r hr => ?_⟩⟩
  · simp only [hw0]
    exact (hK (0, τ) ⟨by norm_num, hτ⟩ _ (hsW _)).symm
  · have hrt : (r, τ) ∈ Icc (-1 : ℝ) 2 ×ˢ Icc (τ₀ - 1) (τ₀ + 1) := ⟨hr, hτ⟩
    have hSm := H.sum_smul ι (fun i z => w i (z.2, z.1)) f (fun i => (hw i).comp (by fun_prop))
      hf hfW
    have hDf : ∀ j, planeDeriv A₁ (1, 0) (f j) (r, τ) = ∑ i, b i j (r, τ) • f i (r, τ) := fun j =>
      hK _ hrt _ (H.mem₁ _ (hf j) (hfW j) _)
    funext y
    have h1 := hasDerivAt_slice₁ ((H.contDiff _ hSm y).differentiable (by simp)) r τ
    have h2 : HasDerivAt (fun r => ∑ i, w i (τ, r) * f i (r, τ) y)
        (∑ i, ((∑ j, -b i j (r, τ) * w j (τ, r)) * f i (r, τ) y +
          w i (τ, r) * fderiv ℝ (fun z => f i z y) (r, τ) (1, 0))) r :=
      HasDerivAt.fun_sum fun i _ => (hwd i τ r).mul
        (hasDerivAt_slice₁ ((H.contDiff _ (hf i) y).differentiable (by simp)) r τ)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun r => by simp))
    have h4 : ∀ j, fderiv ℝ (fun z => f j z y) (r, τ) (1, 0) =
        ∑ i, b i j (r, τ) * f i (r, τ) y + A₁ (r, τ) (f j (r, τ)) y := fun j => by
      have := congrFun (hDf j) y
      simp only [planeDeriv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [← this]
      ring
    show fderiv ℝ _ _ _ - _ = _
    rw [h3]
    simp only [h4, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i j => w i (τ, r) * (b j i (r, τ) * f j (r, τ) y)),
      ← add_assoc, ← Finset.sum_add_distrib, add_sub_cancel_right]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => by ring

/-- **Flat transport.**  If the curvature is scalar, a family that is parallel in the first
direction and covariantly constant up to a scalar in the second one over `r = 0` is so over
`r = 1`. -/
theorem exists_smul_of_flat {S : ℝ × ℝ → X → ℂ} (hS : Sm S) (hSW : ∀ z, S z ∈ W z) {τ₀ : ℝ}
    (hpar : ∀ τ ∈ Icc (τ₀ - 1) (τ₀ + 1), ∀ r ∈ Icc (-1 : ℝ) 2,
      planeDeriv A₁ (1, 0) S (r, τ) = 0)
    (hflat : ∀ z, ∃ a : ℂ, ∀ x, planeDeriv A₁ (1, 0) (planeDeriv A₂ (0, 1) S) z x -
      planeDeriv A₂ (0, 1) (planeDeriv A₁ (1, 0) S) z x = a * S z x)
    (h0 : ∃ a : ℂ, planeDeriv A₂ (0, 1) S (0, τ₀) = a • S (0, τ₀)) (h1 : S (1, τ₀) ≠ 0) :
    ∃ a : ℂ, planeDeriv A₂ (0, 1) S (1, τ₀) = a • S (1, τ₀) := by
  classical
  obtain ⟨ι, _, x, B, hB, hA, hx⟩ := H.exists_linear_system τ₀
  have hIcc : ∀ r ∈ Icc (0 : ℝ) 1, r ∈ Icc (-1 : ℝ) 2 := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hτ₀ : τ₀ ∈ Icc (τ₀ - 1) (τ₀ + 1) := ⟨by linarith, by linarith⟩
  have hD₁ : ∀ y, Differentiable ℝ fun z => planeDeriv A₁ (1, 0) S z y := fun y =>
    ((((H.contDiff _ hS y).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub
      (H.contDiff₁ _ hS hSW y)).differentiable (by simp)
  have hD₂ : ∀ y, Differentiable ℝ fun z => planeDeriv A₂ (0, 1) S z y := fun y =>
    ((((H.contDiff _ hS y).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub
      (H.contDiff₂ _ hS hSW y)).differentiable (by simp)
  have hSd : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y,
      HasDerivAt (fun r => S (r, τ₀) y) (A₁ (r, τ₀) (S (r, τ₀)) y) r := fun r hr y => by
    refine (hasDerivAt_slice₁ ((H.contDiff _ hS y).differentiable (by simp)) r τ₀).congr_deriv ?_
    exact sub_eq_zero.1 (congrFun (hpar τ₀ hτ₀ r (hIcc r hr)) y)
  have hTd : ∀ r ∈ Icc (0 : ℝ) 1, ∃ a : ℂ, ∀ y,
      HasDerivAt (fun r => planeDeriv A₂ (0, 1) S (r, τ₀) y)
        (A₁ (r, τ₀) (planeDeriv A₂ (0, 1) S (r, τ₀)) y + a * S (r, τ₀) y) r := fun r hr => by
    obtain ⟨a, ha⟩ := hflat (r, τ₀)
    refine ⟨a, fun y => (hasDerivAt_slice₁ (hD₂ y) r τ₀).congr_deriv ?_⟩
    have e1 : fderiv ℝ (fun z => planeDeriv A₁ (1, 0) S z y) (r, τ₀) (0, 1) = 0 := by
      refine (hasDerivAt_slice₂ (hD₁ y) r τ₀).unique
        ((hasDerivAt_const τ₀ (0 : ℂ)).congr_of_eventuallyEq ?_)
      filter_upwards [Icc_mem_nhds (show τ₀ - 1 < τ₀ by linarith) (show τ₀ < τ₀ + 1 by linarith)]
        with τ hτ
      rw [hpar τ hτ r (hIcc r hr)]
      rfl
    have e2 := ha y
    rw [show planeDeriv A₂ (0, 1) (planeDeriv A₁ (1, 0) S) (r, τ₀) y = 0 by
      rw [planeDeriv, e1, hpar τ₀ hτ₀ r (hIcc r hr), map_zero]; simp, sub_zero] at e2
    rw [← e2]
    exact (add_sub_cancel _ _).symm
  set T : ℝ → X → ℂ := fun r => planeDeriv A₂ (0, 1) S (r, τ₀) with hT
  have hTW : ∀ r, T r ∈ W (r, τ₀) := fun r => H.mem₂ _ hS hSW _
  have hF : ∀ p : ι × ι, T 1 (x p.1) * S (1, τ₀) (x p.2) - T 1 (x p.2) * S (1, τ₀) (x p.1) = 0 :=
    fun p => by
    refine eq_zero_of_linear_system (ι := ι × ι) (B := fun p q r =>
        (if q.2 = p.2 then B p.1 q.1 r else 0) + if q.1 = p.1 then B p.2 q.2 r else 0)
      (fun p q => ?_) (w := fun p r => T r (x p.1) * S (r, τ₀) (x p.2) -
        T r (x p.2) * S (r, τ₀) (x p.1)) (fun p r hr => ?_) (fun p => ?_) p ⟨zero_le_one, le_rfl⟩
    · refine (Continuous.add ?_ ?_).continuousOn <;> split_ifs
      exacts [hB _ _, continuous_const, hB _ _, continuous_const]
    · obtain ⟨a, ha⟩ := hTd r hr
      refine (((ha _).mul (hSd r hr _)).sub ((ha _).mul (hSd r hr _))).congr_deriv ?_
      have hAT := hA r hr (T r) (hTW r)
      simp only [hT] at hAT
      simp only [hAT, hA r hr _ (hSW _), Fintype.sum_prod_type, add_mul, ite_mul,
        zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [Finset.sum_comm (f := fun i j => if i = p.1 then _ else (0 : ℂ))]
      simp only [hT, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_sub, Finset.sum_sub_distrib,
        Finset.sum_mul, Finset.mul_sum]
      have c : ∀ f g : ι → ℂ, (∀ j, f j = g j) → ∑ j, f j = ∑ j, g j := fun f g h =>
        Finset.sum_congr rfl fun j _ => h j
      rw [c _ (fun j => B p.1 j r * (planeDeriv A₂ (0, 1) S (r, τ₀) (x j) * S (r, τ₀) (x p.2)))
          fun j => by ring,
        c (fun j => planeDeriv A₂ (0, 1) S (r, τ₀) (x p.1) * _)
          (fun j => B p.2 j r * (planeDeriv A₂ (0, 1) S (r, τ₀) (x p.1) * S (r, τ₀) (x j)))
          fun j => by ring,
        c (fun j => B p.2 j r * planeDeriv A₂ (0, 1) S (r, τ₀) (x j) * _)
          (fun j => B p.2 j r * (planeDeriv A₂ (0, 1) S (r, τ₀) (x j) * S (r, τ₀) (x p.1)))
          fun j => by ring,
        c (fun j => planeDeriv A₂ (0, 1) S (r, τ₀) (x p.2) * _)
          (fun j => B p.1 j r * (planeDeriv A₂ (0, 1) S (r, τ₀) (x p.2) * S (r, τ₀) (x j)))
          fun j => by ring]
      ring
    · obtain ⟨a, ha⟩ := h0
      simp only [hT, ha, Pi.smul_apply, smul_eq_mul]
      ring
  obtain ⟨l₀, hl₀⟩ : ∃ l, S (1, τ₀) (x l) ≠ 0 := by
    by_contra h
    push Not at h
    exact h1 (hx 1 ⟨zero_le_one, le_rfl⟩ _ (hSW _) h)
  refine ⟨T 1 (x l₀) / S (1, τ₀) (x l₀), sub_eq_zero.1 (hx 1 ⟨zero_le_one, le_rfl⟩ _
    (sub_mem (hTW 1) (Submodule.smul_mem _ _ (hSW _))) fun l => ?_)⟩
  have := hF (l, l₀)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, sub_eq_zero, eq_div_iff hl₀]
  exact sub_eq_zero.1 this

end IsPlaneConnection

end FurtherTheory.Faithful
