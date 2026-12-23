/-
Systems of closed curves on a surface with transverse double points.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Diagrams of closed curves

A diagram on a surface `F` is a finite system of closed immersed curves in the interior, written
on the line with period `1`, any two branches of which that meet do so transversely, no three
branches meeting in one point.  Such a system is the projection of the links of `F × ℝ` which are
obtained by giving heights to the curves.  This file proves that a diagram on a compact time
interval has only finitely many double points.

## Main definitions and results

* `Goldman.pathVelocity J γ t`: the velocity of a curve, in the chart at its point.
* `Goldman.SameParam i t j t'`: two parameters of one point of the system.
* `Goldman.IsDiagram J γ`: the diagrams.
* `Goldman.IsDiagram.eventually_injective`: a curve is injective near each parameter.
* `Goldman.IsDiagram.eventually_meeting`: a double point is isolated.
* `Goldman.IsDiagram.finite_meetings`: there are finitely many double points.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Goldman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

variable (J) in
/-- The velocity of the curve `γ` at the parameter `t`, in the preferred chart at `γ t`. -/
def pathVelocity (γ : ℝ → F) (t : ℝ) : E :=
  mfderiv 𝓘(ℝ, ℝ) J γ t (1 : ℝ)

/-- The parameters `t` of the `i`-th and `t'` of the `j`-th curve are the same parameter of a
system of curves of period `1`. -/
def SameParam {n : ℕ} (i : Fin n) (t : ℝ) (j : Fin n) (t' : ℝ) : Prop :=
  i = j ∧ ∃ k : ℤ, t' = t + k

/-- Every parameter is the same as itself. -/
theorem SameParam.refl {n : ℕ} (i : Fin n) (t : ℝ) : SameParam i t i t :=
  ⟨rfl, 0, by simp⟩

/-- Being the same parameter is symmetric. -/
theorem SameParam.symm {n : ℕ} {i j : Fin n} {t t' : ℝ} (h : SameParam i t j t') :
    SameParam j t' i t := by
  obtain ⟨rfl, k, rfl⟩ := h
  exact ⟨rfl, -k, by push_cast; ring⟩

/-- Being the same parameter is transitive. -/
theorem SameParam.trans {n : ℕ} {i j l : Fin n} {t t' t'' : ℝ} (h : SameParam i t j t')
    (h' : SameParam j t' l t'') : SameParam i t l t'' := by
  obtain ⟨rfl, k, rfl⟩ := h
  obtain ⟨rfl, k', rfl⟩ := h'
  exact ⟨rfl, k + k', by push_cast; ring⟩

variable (J) in
/-- The curves `γ i : ℝ → F` form a diagram: they are smooth immersed closed curves of period `1`
in the interior of `F`; two branches through one point have independent velocities; and no three
branches pass through one point. -/
structure IsDiagram {n : ℕ} (γ : Fin n → ℝ → F) : Prop where
  /-- The curves are smooth. -/
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ) J ∞ (γ i)
  /-- The curves have period one. -/
  periodic : ∀ i, Function.Periodic (γ i) 1
  /-- The curves are immersed. -/
  velocity_ne_zero : ∀ i t, pathVelocity J (γ i) t ≠ 0
  /-- The curves avoid the boundary. -/
  isInteriorPoint : ∀ i t, J.IsInteriorPoint (γ i t)
  /-- Two branches through one point are transverse. -/
  transverse : ∀ i t j t', γ i t = γ j t' → ¬ SameParam i t j t' →
    LinearIndependent ℝ ![pathVelocity J (γ i) t, pathVelocity J (γ j) t']
  /-- At most two branches pass through one point. -/
  eq_or_eq : ∀ i t j t' l t'', γ i t = γ j t' → γ i t = γ l t'' → ¬ SameParam i t j t' →
    SameParam i t l t'' ∨ SameParam j t' l t''

namespace IsDiagram

variable {n : ℕ} {γ : Fin n → ℝ → F}

/-- The curves of a diagram have every integer as a period. -/
theorem apply_add_intCast (h : IsDiagram J γ) (i : Fin n) (t : ℝ) (k : ℤ) :
    γ i (t + k) = γ i t := by
  simpa using (h.periodic i).int_mul k t

/-- The same parameter gives the same point. -/
theorem apply_eq_of_sameParam (h : IsDiagram J γ) {i j : Fin n} {t t' : ℝ}
    (hs : SameParam i t j t') : γ j t' = γ i t := by
  obtain ⟨rfl, k, rfl⟩ := hs
  exact h.apply_add_intCast i t k

/-- A smooth curve read in a chart has its velocity as strict derivative at the centre of the
chart, for a chart centred at a point equal to the point of the curve. -/
theorem hasStrictDerivAt_extChartAt [IsManifold J ∞ F] (h : IsDiagram J γ) (i : Fin n) (t : ℝ)
    {p : F} (hp : γ i t = p) :
    HasStrictDerivAt (extChartAt J p ∘ γ i) (pathVelocity J (γ i) t) t := by
  subst hp
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ) J (γ i) t :=
    (h.contMDiff i).mdifferentiableAt (by simp)
  have hc : ContDiffAt ℝ ∞ (extChartAt J (γ i t) ∘ γ i) t :=
    contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt (I := J)).comp t ((h.contMDiff i).contMDiffAt))
  have h1 := hm.hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, Function.comp_id, id_eq, modelWithCornersSelf_coe, Set.range_id] at h1
  exact (hc.hasStrictFDerivAt' (h1.hasFDerivAt Filter.univ_mem) (by simp)).hasStrictDerivAt

/-- A curve of a diagram is injective near each parameter. -/
theorem eventually_injective [IsManifold J ∞ F] [FiniteDimensional ℝ E] (h : IsDiagram J γ)
    (i : Fin n) (t : ℝ) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (t, t), γ i q.1 = γ i q.2 → q.1 = q.2 := by
  have hd := (h.hasStrictDerivAt_extChartAt i t rfl).hasStrictFDerivAt
  set L : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ (pathVelocity J (γ i) t) with hL
  have hker : (L : ℝ →ₗ[ℝ] E).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b hab
    have h1 : a • pathVelocity J (γ i) t = b • pathVelocity J (γ i) t := by simpa [hL] using hab
    by_contra hne
    have h2 : (a - b) • pathVelocity J (γ i) t = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact hne (sub_eq_zero.1 h3)
    · exact h.velocity_ne_zero i t h3
  obtain ⟨K, hK, hanti⟩ := (L : ℝ →ₗ[ℝ] E).exists_antilipschitzWith hker
  obtain ⟨s, hs, happ⟩ := hd.approximates_deriv_on_nhds (c := K⁻¹ / 2)
    (Or.inr (by simp [hK]))
  have hsn : s ×ˢ s ∈ 𝓝 (t, t) := prod_mem_nhds hs hs
  filter_upwards [hsn] with q hq heq
  by_contra hne
  have h1 := happ q.1 hq.1 q.2 hq.2
  simp only [Function.comp_apply, heq, sub_self, zero_sub, norm_neg] at h1
  have h2 : ‖q.1 - q.2‖ ≤ K * ‖L (q.1 - q.2)‖ := by
    have := hanti.le_mul_dist (q.1 - q.2) 0
    simpa [dist_eq_norm] using this
  have h3 : 0 < ‖q.1 - q.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h4 : ‖L (q.1 - q.2)‖ ≤ (K : ℝ)⁻¹ / 2 * ‖q.1 - q.2‖ := by exact_mod_cast h1
  have h5 : (K : ℝ) * ((K : ℝ)⁻¹ / 2 * ‖q.1 - q.2‖) = ‖q.1 - q.2‖ / 2 := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left h4 hK'.le]

/-- A double point of a diagram is isolated among the pairs of parameters with one point. -/
theorem eventually_meeting [IsManifold J ∞ F] [FiniteDimensional ℝ E] (h : IsDiagram J γ)
    {i j : Fin n} {t t' : ℝ} (heq : γ i t = γ j t') (hne : ¬ SameParam i t j t') :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (t, t'), γ i q.1 = γ j q.2 → q = (t, t') := by
  set p := γ i t with hp
  set v := pathVelocity J (γ i) t with hv
  set w := pathVelocity J (γ j) t' with hw
  set L : ℝ × ℝ →L[ℝ] E := (ContinuousLinearMap.toSpanSingleton ℝ v).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ) - (ContinuousLinearMap.toSpanSingleton ℝ w).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hd : HasStrictFDerivAt
      (fun q : ℝ × ℝ => extChartAt J p (γ i q.1) - extChartAt J p (γ j q.2)) L (t, t') := by
    have h1 := (h.hasStrictDerivAt_extChartAt i t hp.symm).hasStrictFDerivAt.comp (t, t')
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt
    have h2 := (h.hasStrictDerivAt_extChartAt j t' heq.symm).hasStrictFDerivAt.comp (t, t')
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt
    exact h1.sub h2
  have hker : (L : ℝ × ℝ →ₗ[ℝ] E).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro q hq
    have h1 : q.1 • v - q.2 • w = 0 := by simpa [hL] using hq
    have h2 := (LinearIndependent.pair_iff.1 (h.transverse i t j t' heq hne)) q.1 (-q.2)
      (by rw [neg_smul, ← sub_eq_add_neg]; exact h1)
    exact Prod.ext h2.1 (neg_eq_zero.1 h2.2)
  obtain ⟨K, hK, hanti⟩ := (L : ℝ × ℝ →ₗ[ℝ] E).exists_antilipschitzWith hker
  obtain ⟨s, hs, happ⟩ := hd.approximates_deriv_on_nhds (c := K⁻¹ / 2) (Or.inr (by simp [hK]))
  filter_upwards [hs] with q hq hqeq
  by_contra hneq
  have h1 := happ q hq (t, t') (mem_of_mem_nhds hs)
  have hzero : extChartAt J p (γ i t) - extChartAt J p (γ j t') = 0 := by
    rw [← hp, ← heq, sub_self]
  simp only [hqeq, sub_self, hzero, zero_sub, norm_neg] at h1
  have h2 : ‖q - (t, t')‖ ≤ K * ‖L (q - (t, t'))‖ := by
    have := hanti.le_mul_dist (q - (t, t')) 0
    simpa [dist_eq_norm] using this
  have h3 : 0 < ‖q - (t, t')‖ := norm_pos_iff.2 (sub_ne_zero.2 hneq)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h4 : ‖L (q - (t, t'))‖ ≤ (K : ℝ)⁻¹ / 2 * ‖q - (t, t')‖ := by exact_mod_cast h1
  have h5 : (K : ℝ) * ((K : ℝ)⁻¹ / 2 * ‖q - (t, t')‖) = ‖q - (t, t')‖ / 2 := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left h4 hK'.le]

/-- The double points of a diagram with parameters in a bounded interval are finitely many. -/
theorem finite_meetings [IsManifold J ∞ F] [FiniteDimensional ℝ E] [T2Space F]
    (h : IsDiagram J γ) (i j : Fin n) (a b : ℝ) :
    {q : ℝ × ℝ | q ∈ Icc a b ×ˢ Icc a b ∧ γ i q.1 = γ j q.2 ∧
      ¬ SameParam i q.1 j q.2}.Finite := by
  set S := {q : ℝ × ℝ | q ∈ Icc a b ×ˢ Icc a b ∧ γ i q.1 = γ j q.2 ∧
    ¬ SameParam i q.1 j q.2} with hS
  by_contra hinf
  obtain ⟨q₀, hq₀, hacc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact (s := S) hinf (isCompact_Icc.prod isCompact_Icc)
      fun q hq => hq.1
  have hclosed : IsClosed {q : ℝ × ℝ | γ i q.1 = γ j q.2} :=
    isClosed_eq ((h.contMDiff i).continuous.comp continuous_fst)
      ((h.contMDiff j).continuous.comp continuous_snd)
  have hfreq : ∃ᶠ q in 𝓝[≠] q₀, q ∈ S := accPt_iff_frequently_nhdsNE.1 hacc
  have hmem : γ i q₀.1 = γ j q₀.2 :=
    hclosed.mem_of_frequently_of_tendsto
      ((hfreq.filter_mono nhdsWithin_le_nhds).mono fun q hq => hq.2.1) tendsto_id
  by_cases hs : SameParam i q₀.1 j q₀.2
  · obtain ⟨rfl, k, hk⟩ := hs
    have hc : Continuous fun q : ℝ × ℝ => (q.1, q.2 - (k : ℝ)) := by fun_prop
    have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 q₀, γ i q.1 = γ i (q.2 - (k : ℝ)) → q.1 = q.2 - (k : ℝ) := by
      have hlim : Tendsto (fun q : ℝ × ℝ => (q.1, q.2 - (k : ℝ))) (𝓝 q₀)
          (𝓝 (q₀.1, q₀.1)) := by
        have h1 := hc.tendsto q₀
        rwa [show q₀.2 - (k : ℝ) = q₀.1 by rw [hk]; ring] at h1
      exact hlim.eventually (h.eventually_injective i q₀.1)
    obtain ⟨q, hq, hqe⟩ := (hfreq.and_eventually (hev.filter_mono nhdsWithin_le_nhds)).exists
    refine hq.2.2 ⟨rfl, k, ?_⟩
    have h1 : γ i (q.2 - k) = γ i q.2 := by
      have := h.apply_add_intCast i (q.2 - k) k
      rw [sub_add_cancel] at this
      exact this.symm
    linarith [hqe (hq.2.1.trans h1.symm)]
  · obtain ⟨q, hq, hqe, hqne⟩ := (hfreq.and_eventually
      (((h.eventually_meeting hmem hs).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin)).exists
    exact hqne (hqe hq.2.1)

end IsDiagram

end Goldman
