import Canon.Geometry.Manifold.CurveParam
import Canon.Lemmas.Geometry.Manifold.SmoothArc.Arc

/-!
# Local parametrisations and their directions: first properties

A smooth embedded arc on an open set of parameters has a nonzero velocity at each of them.
Running a curve backwards reverses its velocity; a local parametrisation run backwards is a local
parametrisation of the same subset, two curves run in the same direction exactly when both run
backwards do, and a curve with nonzero velocity never runs in the direction of its own reverse.
Running in the same direction is reflexive, symmetric and transitive.
-/

open Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Manifold

/-- A continuous linear map on the real line which vanishes at `1` is zero. -/
theorem eq_zero_of_apply_one_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ →L[ℝ] F) (h : L 1 = 0) : L = 0 :=
  ContinuousLinearMap.ext_ring (by simpa using h)

/-- A smooth embedded arc on an open set of parameters is differentiable at each of them. -/
theorem IsSmoothArcOn.mdifferentiableAt {γ : ℝ → M} {J : Set ℝ} (h : IsSmoothArcOn I γ J)
    (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J) : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
  ((h.1 t ht).contMDiffAt (hJ.mem_nhds ht)).mdifferentiableAt (by simp)

/-- A smooth embedded arc on an open set of parameters has a nonzero velocity at each of them. -/
theorem IsSmoothArcOn.velocity_ne_zero {γ : ℝ → M} {J : Set ℝ} (h : IsSmoothArcOn I γ J)
    (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J) : velocity I γ t ≠ 0 := by
  intro h0
  have hne := h.2.1 t ht
  rw [mfderivWithin_of_isOpen hJ ht] at hne
  exact hne (eq_zero_of_apply_one_eq_zero (F := E) _ h0)

/-- The velocity of a curve run backwards is the opposite of the velocity of the curve. -/
theorem velocity_comp_neg {γ : ℝ → M} {t : ℝ} (h : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (-t)) :
    velocity I (fun u => γ (-u)) t = -velocity I γ (-t) := by
  have hneg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => -u) t :=
    mdifferentiableAt_iff_differentiableAt.2 differentiableAt_id.neg
  have hcomp : mfderiv 𝓘(ℝ, ℝ) I (fun u => γ (-u)) t =
      (mfderiv 𝓘(ℝ, ℝ) I γ (-t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => -u) t) :=
    mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I) (x := t) (g := γ)
      (f := fun u : ℝ => -u) h hneg
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => -u) t = -(ContinuousLinearMap.id ℝ ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact (hasFDerivAt_id t).neg.fderiv
  have h1 : velocity I (fun u => γ (-u)) t =
      (mfderiv 𝓘(ℝ, ℝ) I γ (-t)) ((-(ContinuousLinearMap.id ℝ ℝ)) (1 : ℝ)) := by
    rw [velocity, hcomp, hd]
    rfl
  rw [h1]
  have h2 : (-(ContinuousLinearMap.id ℝ ℝ)) (1 : ℝ) = -(1 : ℝ) := rfl
  rw [h2]
  exact map_neg (mfderiv 𝓘(ℝ, ℝ) I γ (-t)) (1 : ℝ)

/-- A smooth embedded arc on the open interval from `-1` to `1`, run backwards, is a smooth
embedded arc on that interval. -/
theorem IsSmoothArcOn.comp_neg {γ : ℝ → M} (h : IsSmoothArcOn I γ (Ioo (-1) 1)) :
    IsSmoothArcOn I (fun t => γ (-t)) (Ioo (-1) 1) := by
  have h1 := h.comp_affine (a := -1) (b := 0) (by norm_num) (uniqueDiffOn_Ioo (-1 : ℝ) 1)
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h2 : (fun t : ℝ => γ (-1 * t + 0)) = fun t => γ (-t) := by
    funext t
    congr 1
    ring
  rw [h2] at h1
  exact h1

/-- A curve and the curve run backwards have the same image on the open interval from `-1`
to `1`. -/
theorem image_comp_neg_Ioo {N : Type*} (γ : ℝ → N) :
    (fun t => γ (-t)) '' Ioo (-1) 1 = γ '' Ioo (-1) 1 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩

/-- A local parametrisation run backwards is a local parametrisation of the same subset. -/
theorem IsLocalParam.comp_neg {C : Set M} {γ : ℝ → M} (h : IsLocalParam I C γ) :
    IsLocalParam I C fun t => γ (-t) := by
  obtain ⟨harc, U, hU, hCU⟩ := h
  exact ⟨harc.comp_neg, U, hU, hCU.trans (image_comp_neg_Ioo γ).symm⟩

/-- A local parametrisation is differentiable at each parameter of the open interval from `-1`
to `1`. -/
theorem IsLocalParam.mdifferentiableAt {C : Set M} {γ : ℝ → M} (h : IsLocalParam I C γ) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
  h.1.mdifferentiableAt isOpen_Ioo ht

/-- A local parametrisation has a nonzero velocity at each parameter of the open interval from
`-1` to `1`. -/
theorem IsLocalParam.velocity_ne_zero {C : Set M} {γ : ℝ → M} (h : IsLocalParam I C γ) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) : velocity I γ t ≠ 0 :=
  h.1.velocity_ne_zero isOpen_Ioo ht

/-- The points of a local parametrisation of `C` on the open interval from `-1` to `1` lie
in `C`. -/
theorem IsLocalParam.mem {C : Set M} {γ : ℝ → M} (h : IsLocalParam I C γ) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) : γ t ∈ C := by
  obtain ⟨-, U, -, hCU⟩ := h
  have : γ t ∈ C ∩ U := by
    rw [hCU]
    exact ⟨t, ht, rfl⟩
  exact this.1

/-- Every curve runs in its own direction. -/
theorem IsCodirectedAt.refl (γ : ℝ → M) (s : ℝ) : IsCodirectedAt I γ γ s s :=
  ⟨1, one_pos, (one_smul ℝ _).symm⟩

/-- Running in the same direction is symmetric. -/
theorem IsCodirectedAt.symm {γ γ' : ℝ → M} {s t : ℝ} (h : IsCodirectedAt I γ γ' s t) :
    IsCodirectedAt I γ' γ t s := by
  obtain ⟨c, hc, e⟩ := h
  refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
  rw [e, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- Running in the same direction is transitive. -/
theorem IsCodirectedAt.trans {γ γ' γ'' : ℝ → M} {s t u : ℝ} (h : IsCodirectedAt I γ γ' s t)
    (h' : IsCodirectedAt I γ' γ'' t u) : IsCodirectedAt I γ γ'' s u := by
  obtain ⟨c, hc, e⟩ := h
  obtain ⟨c', hc', e'⟩ := h'
  exact ⟨c * c', mul_pos hc hc', by rw [e, e', smul_smul]⟩

/-- Two curves which run in the same direction still do so when both are run backwards. -/
theorem IsCodirectedAt.comp_neg {γ γ' : ℝ → M} {s t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (-s)) (hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) I γ' (-t))
    (h : IsCodirectedAt I γ γ' (-s) (-t)) :
    IsCodirectedAt I (fun u => γ (-u)) (fun u => γ' (-u)) s t := by
  obtain ⟨c, hc, e⟩ := h
  refine ⟨c, hc, ?_⟩
  rw [velocity_comp_neg hγ, velocity_comp_neg hγ', e, smul_neg]

/-- A curve with nonzero velocity does not run in the direction of the same curve run
backwards. -/
theorem not_isCodirectedAt_comp_neg {γ : ℝ → M} {s : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s) (hv : velocity I γ s ≠ 0) :
    ¬ IsCodirectedAt I γ (fun u => γ (-u)) s (-s) := by
  rintro ⟨c, hc, e⟩
  have hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (- -s) := by rwa [neg_neg]
  rw [velocity_comp_neg hγ', neg_neg, smul_neg] at e
  have h2 : (1 + c) • velocity I γ s = 0 := by
    rw [add_smul, one_smul]
    nth_rewrite 1 [e]
    exact neg_add_cancel _
  rcases smul_eq_zero.1 h2 with h3 | h3
  · linarith
  · exact hv h3

end Manifold
