/-
Solutions of linear equations off a thin set extend over it.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Equation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Removal of thin sets

A function on an open set less a closed subset whose derivative is an affine function of its value
with smooth coefficients extends over that subset, if almost all segments miss it: along the
segments from one point the equation has a solution that is smooth on the whole open set.

## Main results

* `FurtherProofs.InstantonKnot.IsThinIn.exists_extension`: the extension.
-/

open Set Filter Topology Metric
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

section Segment

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The solutions of a linear equation along the segments from one point depend smoothly on the end
of the segment. -/
theorem exists_contDiff_segment [Nontrivial V] {A : E → E →L[ℝ] V →L[ℝ] V} (hA : ContDiff ℝ ∞ A)
    (y : E) (v : V) : ∃ g : E → V, ContDiff ℝ ∞ g ∧ ∀ (z : E) (u : ℝ → V), u 0 = v →
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (A (y + t • (z - y)) (z - y) (u t)) t) → g z = u 1 := by
  have hβ : ContDiff ℝ ∞ fun p : E × ℝ => A (y + p.2 • (p.1 - y)) (p.1 - y) :=
    (hA.comp (by fun_prop)).clm_apply (by fun_prop)
  obtain ⟨G, hG, hG0, hGd⟩ := FurtherTheory.Faithful.exists_contDiff_fundamental hβ
  refine ⟨fun z => G (z, 1) v, (hG.comp (by fun_prop)).clm_apply contDiff_const,
    fun z u h0 hu => ?_⟩
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => G (z, t) v - u t)
      (A (y + t • (z - y)) (z - y) (G (z, t) v - u t)) t := fun t ht => by
    have h := ((hGd z t).clm_apply (hasDerivAt_const t v)).sub (hu t ht)
    rw [map_zero, add_zero] at h
    rw [map_sub]
    exact h
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (f := fun t : ℝ => A (y + t • (z - y)) (z - y))
    (hβ.continuous.comp (by fun_prop : Continuous fun t : ℝ => (z, t))).continuousOn
  have h := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := 0) (b := 1) (K := C)
    (f := fun t => G (z, t) v - u t)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [hG0, h0])
    (fun t ht => ((A (y + t • (z - y)) (z - y)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC t (Ico_subset_Icc_self ht)) (norm_nonneg _))) 1
    (right_mem_Icc.2 zero_le_one)
  exact sub_eq_zero.1 h

end Segment

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Near each point of `D` almost all segments from any point are off `K`, their start aside. -/
def IsThinIn (K D : Set E) : Prop :=
  ∀ x ∈ D, ∃ N ∈ 𝓝 x, ∀ y, Dense {z | ∀ t ∈ Ioc (0 : ℝ) 1, y + t • (z - y) ∉ K ∩ N}

namespace IsThinIn

variable {K D : Set E} (hK : IsThinIn K D)
include hK

/-- The points off a thin set are dense. -/
theorem subset_closure (hD : IsOpen D) : D ⊆ closure (D \ K) := fun x hx => by
  obtain ⟨N, hN, h⟩ := hK x hx
  refine mem_closure_iff_nhds.2 fun W hW => ?_
  obtain ⟨z, hz, hzK⟩ := (h x).inter_nhds_nonempty (inter_mem (inter_mem hW hN) (hD.mem_nhds hx))
  have h1 := hz 1 ⟨zero_lt_one, le_rfl⟩
  rw [one_smul, add_sub_cancel] at h1
  exact ⟨z, hzK.1.1, hzK.2, fun h => h1 ⟨h, hzK.1.2⟩⟩

variable [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {f : E → V} {Λ : E → E →L[ℝ] V →L[ℝ] V} {b : E → E →L[ℝ] V}

/-- Near each point the function agrees with one that is smooth. -/
theorem exists_contDiff (hD : IsOpen D) (hDK : IsOpen (D \ K)) (hΛ : ContDiffOn ℝ ∞ Λ D)
    (hb : ContDiffOn ℝ ∞ b D) (hf : ∀ x ∈ D \ K, HasFDerivAt f (b x + (Λ x).flip (f x)) x)
    {x : E} (hx : x ∈ D) :
    ∃ U ⊆ D, IsOpen U ∧ x ∈ U ∧ ∃ g : E → V, ContDiff ℝ ∞ g ∧ EqOn g f (U \ K) := by
  obtain ⟨N, hN, hdense⟩ := hK x hx
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (hD.mem_nhds hx))
  let χ : ContDiffBump x := ⟨r / 3, r / 2, by positivity, by linarith⟩
  let Φ : (V →L[ℝ] V) →L[ℝ] (V × ℝ) →L[ℝ] V × ℝ :=
    (ContinuousLinearMap.compL ℝ (V × ℝ) V (V × ℝ) (.inl ℝ V ℝ)).comp
      ((ContinuousLinearMap.compL ℝ (V × ℝ) V V).flip (.fst ℝ V ℝ))
  let Ψ : V →L[ℝ] (V × ℝ) →L[ℝ] V × ℝ :=
    (ContinuousLinearMap.smulRightL ℝ (V × ℝ) (V × ℝ) (.snd ℝ V ℝ)).comp (.inl ℝ V ℝ)
  have hA : ContDiff ℝ ∞ fun z => χ z • (Φ.comp (Λ z) + Ψ.comp (b z)) := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ ball x r
    · have hzD := hD.mem_nhds (hrN hz).2
      exact χ.contDiffAt.smul ((contDiffAt_const.clm_comp (hΛ.contDiffAt hzD)).add
        (contDiffAt_const.clm_comp (hb.contDiffAt hzD)))
    · refine (contDiffAt_const (c := (0 : E →L[ℝ] (V × ℝ) →L[ℝ] (V × ℝ)))).congr_of_eventuallyEq ?_
      have hopen : IsOpen {q : E | r / 2 < dist q x} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      filter_upwards [hopen.mem_nhds (show r / 2 < dist z x by
        linarith [not_lt.1 (fun h => hz (mem_ball.2 h))])] with q hq
      rw [χ.zero_of_le_dist (le_of_lt hq), zero_smul]
  have hballD : ball x (r / 3) ⊆ D := fun z hz =>
    (hrN (ball_subset_ball (by linarith) hz)).2
  obtain ⟨y, hy, hyx⟩ := mem_closure_iff_nhds.1 (hK.subset_closure hD hx) _
    (ball_mem_nhds x (show 0 < r / 3 by positivity))
  obtain ⟨g, hg, hgu⟩ := exists_contDiff_segment hA y (f y, 1)
  refine ⟨ball x (r / 3), hballD, isOpen_ball, mem_ball_self (by positivity), fun z => (g z).1,
    contDiff_fst.comp hg, ?_⟩
  have hopen : IsOpen (ball x (r / 3) \ K) := by
    have : ball x (r / 3) \ K = ball x (r / 3) ∩ (D \ K) := by
      ext z; exact ⟨fun h => ⟨h.1, hballD h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [this]
    exact isOpen_ball.inter hDK
  refine EqOn.of_subset_closure (s := (ball x (r / 3) \ K) ∩
    {z | ∀ t ∈ Ioc (0 : ℝ) 1, y + t • (z - y) ∉ K ∩ N}) ?_
    (continuous_fst.comp hg.continuous).continuousOn
    (fun z hz => (hf z ⟨hballD hz.1, hz.2⟩).continuousAt.continuousWithinAt) inter_subset_left
    ((hdense y).open_subset_closure_inter hopen)
  rintro z ⟨hz, hzt⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (z - y) ∈ ball x (r / 3) \ K := fun t ht => by
    have hm : y + t • (z - y) ∈ ball x (r / 3) :=
      (convex_ball x (r / 3)).add_smul_sub_mem hy hz.1 ht
    refine ⟨hm, fun h => ?_⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · exact hyx.2 (by simpa using h)
    · exact hzt t ⟨h0, ht.2⟩ ⟨h, (hrN (ball_subset_ball (by linarith) hm)).1⟩
  have h := hgu z (fun t => (f (y + t • (z - y)), 1)) (by simp) fun t ht => ?_
  · show (g z).1 = f z
    rw [h]
    simp
  · obtain ⟨hm, hk⟩ := hseg t ht
    have hl : HasDerivAt (fun t : ℝ => y + t • (z - y)) (z - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (z - y)).const_add y
    have h1 := (hf _ ⟨hballD hm, hk⟩).comp_hasDerivAt t hl
    have h2 := h1.prodMk (hasDerivAt_const t (1 : ℝ))
    refine h2.congr_deriv ?_
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hm)]
    simp [Φ, Ψ, add_comm]

/-- **Solutions extend over a thin set.** -/
theorem exists_extension (hD : IsOpen D) (hDK : IsOpen (D \ K)) (hΛ : ContDiffOn ℝ ∞ Λ D)
    (hb : ContDiffOn ℝ ∞ b D) (hf : ∀ x ∈ D \ K, HasFDerivAt f (b x + (Λ x).flip (f x)) x) :
    ∃ g : E → V, ContDiffOn ℝ ∞ g D ∧ EqOn g f (D \ K) ∧
      ∀ x ∈ D, HasFDerivAt g (b x + (Λ x).flip (g x)) x := by
  have hcl := hK.subset_closure hD
  have hloc : ∀ x ∈ D, ∃ U ⊆ D, IsOpen U ∧ x ∈ U ∧ ∃ g : E → V, ContDiff ℝ ∞ g ∧
      EqOn (extendFrom (D \ K) f) g U := fun x hx => by
    obtain ⟨U, hUD, hU, hxU, g, hg, he⟩ := hK.exists_contDiff hD hDK hΛ hb hf hx
    refine ⟨U, hUD, hU, hxU, g, hg, fun z hz => extendFrom_eq (hcl (hUD hz)) ?_⟩
    refine (hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)] with q hq hqU
    exact he ⟨hqU, hq.2⟩
  have hs : ContDiffOn ℝ ∞ (extendFrom (D \ K) f) D := fun x hx => by
    obtain ⟨U, -, hU, hxU, g, hg, he⟩ := hloc x hx
    exact (hg.contDiffAt.congr_of_eventuallyEq
      (eventually_of_mem (hU.mem_nhds hxU) he)).contDiffWithinAt
  have heq : EqOn (extendFrom (D \ K) f) f (D \ K) := fun z hz =>
    extendFrom_eq (_root_.subset_closure hz)
      ((hf z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨_, hs, heq, fun x hx => ?_⟩
  have hd : EqOn (fderiv ℝ (extendFrom (D \ K) f))
      (fun x => b x + (Λ x).flip (extendFrom (D \ K) f x)) D := by
    refine EqOn.of_subset_closure (s := D \ K) (fun z hz => ?_)
      (hs.continuousOn_fderiv_of_isOpen hD (by simp)) ?_ sdiff_subset hcl
    · have h := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (eventually_of_mem (hDK.mem_nhds hz) heq)
      rw [h, (hf z hz).fderiv]
      simp only [heq hz]
    · exact hb.continuousOn.add (((ContinuousLinearMap.flipₗᵢ ℝ E V V).continuous.comp_continuousOn
        hΛ.continuousOn).clm_apply hs.continuousOn)
  have h := hd hx
  beta_reduce at h
  rw [← h]
  exact ((hs.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt

end IsThinIn

/-- **Curves in a space of dimension at least three are thin**: the segments from one point that
meet a curve end on a surface. -/
theorem isThinIn_of_curves [FiniteDimensional ℝ E] (hE : 2 < Module.finrank ℝ E) {K D : Set E}
    {n : ℕ} (h : ∀ x ∈ D, ∃ N ∈ 𝓝 x, ∃ (γ : Fin n → ℝ → E) (J : Fin n → Set ℝ),
      (∀ k, ∀ t ∈ J k, ContDiffAt ℝ 1 (γ k) t) ∧ K ∩ N ⊆ ⋃ k, γ k '' J k) : IsThinIn K D := by
  intro x hx
  obtain ⟨N, hN, γ, J, hγ, hKN⟩ := h x hx
  refine ⟨N, hN, fun y => ?_⟩
  let Φ : Fin n → ℝ × ℝ → E := fun k p => y + p.1 • (γ k p.2 - y)
  have hdim : dimH (⋃ k, Φ k '' (univ ×ˢ J k)) ≤ 2 := by
    rw [dimH_iUnion]
    refine iSup_le fun k => (dimH_image_le_of_locally_lipschitzOn fun p hp => ?_).trans
      ((dimH_mono (subset_univ _)).trans (by rw [Real.dimH_univ_eq_finrank]; simp))
    have hc : ContDiffAt ℝ 1 (Φ k) p := contDiffAt_const.add (contDiffAt_fst.smul
      (((hγ k p.2 hp.2).comp p contDiffAt_snd).sub contDiffAt_const))
    obtain ⟨C, t, ht, hl⟩ := hc.exists_lipschitzOnWith
    exact ⟨C, t, nhdsWithin_le_nhds ht, hl⟩
  have hd : Dense (⋃ k, Φ k '' (univ ×ˢ J k))ᶜ :=
    dense_compl_of_dimH_lt_finrank (hdim.trans_lt (by exact_mod_cast hE))
  refine hd.mono fun z hz => ?_
  intro t ht hk
  refine hz ?_
  obtain ⟨k, s, hs, he⟩ := mem_iUnion.1 (hKN hk)
  refine mem_iUnion.2 ⟨k, (t⁻¹, s), ⟨mem_univ _, hs⟩, ?_⟩
  show y + t⁻¹ • (γ k s - y) = z
  rw [he, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul, add_sub_cancel]

end FurtherProofs.InstantonKnot
