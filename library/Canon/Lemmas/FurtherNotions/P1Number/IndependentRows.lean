/-
Pairs of complex-valued forms on a three-manifold in general position.
-/
import Canon.Lemmas.Manifold.Pontryagin.DataExists
import Canon.Lemmas.FurtherNotions.P1Number.GeneralPosition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.UrysohnsLemma

/-!
# Independent pairs of complex one-forms

On a compact manifold of dimension three a pair of complex-valued one-forms that are linearly
independent over `ℂ` near a closed set extends from there to a pair that is independent everywhere.

## Main definitions

* `FurtherNotions.P1.IsIndepAt D x v`: the two functionals `v` are independent on the tangent space at
  `x`.

## Main results

* `FurtherNotions.P1.exists_isIndepAt_eq`: the extension.
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold

noncomputable section

namespace FurtherNotions.P1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The combination `v.1 + c v.2` of two functionals on the tangent space at a point, extended by
the projection. -/
def tangentSum (D : TangentData I M F) (p : M × ℂ) :
    (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ) →L[ℝ] F →L[ℝ] ℂ :=
  ((ContinuousLinearMap.compL ℝ F F ℂ).flip (D.projector p.1)).comp
    (ContinuousLinearMap.fst ℝ (F →L[ℝ] ℂ) (F →L[ℝ] ℂ) +
      p.2 • ContinuousLinearMap.snd ℝ (F →L[ℝ] ℂ) (F →L[ℝ] ℂ))

/-- The functionals `v.1` and `v.2` are linearly independent over `ℂ` on the tangent space at `x`:
no combination with one coefficient `1` and the other at most `1` is zero there. -/
def IsIndepAt (D : TangentData I M F) (x : M) (v : (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ)) : Prop :=
  (∀ p ∈ ({x} : Set M) ×ˢ Metric.closedBall (0 : ℂ) 1, tangentSum D p v ≠ 0) ∧
    ∀ p ∈ ({x} : Set M) ×ˢ Metric.closedBall (0 : ℂ) 1, tangentSum D p v.swap ≠ 0

variable {D : TangentData I M F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem tangentSum_apply (p : M × ℂ) (v : (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ)) (w : F) :
    tangentSum D p v w = v.1 (D.projector p.1 w) + p.2 * v.2 (D.projector p.1 w) :=
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem contMDiff_tangentSum :
    ContMDiff (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ) →L[ℝ] F →L[ℝ] ℂ) ∞
      (tangentSum D) := by
  have h1 : ContDiff ℝ ∞ fun P : F →L[ℝ] F => (ContinuousLinearMap.compL ℝ F F ℂ).flip P :=
    ContinuousLinearMap.contDiff _
  let s : (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ) →L[ℝ] F →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ _ _
  have h2 : ContDiff ℝ ∞ fun c : ℂ =>
      (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] (F →L[ℝ] ℂ) →L[ℝ] F →L[ℝ] ℂ) c :=
    ContinuousLinearMap.contDiff _
  have h3 : ContDiff ℝ ∞ fun c : ℂ => ContinuousLinearMap.fst ℝ (F →L[ℝ] ℂ) (F →L[ℝ] ℂ) + c • s :=
    contDiff_const.add (h2.clm_comp contDiff_const)
  exact (h1.contMDiff.comp (D.contMDiff_projector.comp contMDiff_fst)).clm_comp
    (h3.contMDiff.comp contMDiff_snd)

omit [FiniteDimensional ℝ E] in
/-- The combinations fill the functionals on the tangent space. -/
theorem finrank_range_tangentSum (hE : finrank ℝ E = 3) (p : M × ℂ) :
    6 ≤ finrank ℝ (LinearMap.range
      (tangentSum D p : (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ) →ₗ[ℝ] F →L[ℝ] ℂ)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  let r : (E →L[ℝ] ℂ) →ₗ[ℝ] (F →L[ℝ] ℂ) :=
    (ContinuousLinearMap.compL ℝ F E ℂ).flip (D.proj p.1)
  have hr : Function.Injective r := fun m m' h => ContinuousLinearMap.ext fun v => by
    simpa [r, D.proj_incl] using DFunLike.congr_fun h (D.incl p.1 v)
  have h6 : finrank ℝ (E →L[ℝ] ℂ) = 6 := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℂ)).finrank_eq,
      finrank_linearMap, hE, Complex.finrank_real_complex]
  rw [← h6, ← LinearMap.finrank_range_of_inj hr]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨m, rfl⟩
  refine ⟨(r m, 0), ContinuousLinearMap.ext fun v => ?_⟩
  simp [tangentSum_apply, r, TangentData.projector, D.proj_incl]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Independence is an open condition. -/
theorem eventually_isIndepAt {x : M} {v : (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ)} (h : IsIndepAt D x v) :
    ∀ᶠ p : M × ((F →L[ℝ] ℂ) × (F →L[ℝ] ℂ)) in 𝓝 (x, v), IsIndepAt D p.1 p.2 := by
  have hS : Continuous fun z : (M × ((F →L[ℝ] ℂ) × (F →L[ℝ] ℂ))) × ℂ => tangentSum D (z.1.1, z.2) :=
    (contMDiff_tangentSum (D := D)).continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hc := hS.clm_apply (continuous_snd.comp continuous_fst)
  have hc' := hS.clm_apply (continuous_swap.comp (continuous_snd.comp continuous_fst))
  have h1 := (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually (x₀ := (x, v))
    (P := fun q c => tangentSum D (q.1, c) q.2 ≠ 0) fun c hx =>
      hc.continuousAt.eventually_ne (h.1 (x, c) (mk_mem_prod (mem_singleton x) hx))
  have h2 := (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually (x₀ := (x, v))
    (P := fun q c => tangentSum D (q.1, c) q.2.swap ≠ 0) fun c hx =>
      hc'.continuousAt.eventually_ne (h.2 (x, c) (mk_mem_prod (mem_singleton x) hx))
  filter_upwards [h1, h2] with p h1 h2
  exact ⟨by rintro ⟨_, c⟩ ⟨rfl, hx⟩; exact h1 c hx, by rintro ⟨_, c⟩ ⟨rfl, hx⟩; exact h2 c hx⟩

/-- **General position**: generic constants make a pair independent everywhere. -/
theorem dense_isIndepAt_add [CompactSpace M] [T2Space M] (hE : finrank ℝ E = 3)
    {B : M → (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ)}
    (hB : ContMDiff I 𝓘(ℝ, (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ)) ∞ B) :
    Dense {L | ∀ x, IsIndepAt D x (B x + L)} := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hK : IsCompact ((univ : Set M) ×ˢ Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have key : ∀ {B : M → (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ)},
      ContMDiff I 𝓘(ℝ, (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ)) ∞ B →
      IsOpen {L | ∀ p ∈ (univ : Set M) ×ˢ Metric.closedBall (0 : ℂ) 1,
        tangentSum D p (B p.1) + tangentSum D p L ≠ 0} ∧
      Dense {L | ∀ p ∈ (univ : Set M) ×ˢ Metric.closedBall (0 : ℂ) 1,
        tangentSum D p (B p.1) + tangentSum D p L ≠ 0} := by
    intro B hB
    have hS := (contMDiff_tangentSum (D := D)).of_le (m := 1) (by simp)
    have hb : ContMDiff (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, F →L[ℝ] ℂ) 1
        fun p : M × ℂ => tangentSum D p (B p.1) :=
      hS.clm_apply ((hB.of_le (by simp)).comp contMDiff_fst)
    refine ⟨isOpen_forall_ne_zero hb hS hK, dense_forall_ne_zero hb hS hK fun p _ => ?_⟩
    rw [finrank_prod, hE, Complex.finrank_real_complex]
    exact finrank_range_tangentSum hE p
  have h1 := key hB
  have h2 := key ((contDiff_snd.prodMk contDiff_fst).contMDiff.comp hB)
  have h3 : Dense (Prod.swap ⁻¹' {L | ∀ p ∈ (univ : Set M) ×ˢ Metric.closedBall (0 : ℂ) 1,
      tangentSum D p (B p.1).swap + tangentSum D p L ≠ 0}) :=
    h2.2.preimage (Homeomorph.prodComm _ _).isOpenMap
  refine (h1.2.inter_of_isOpen_left h3 h1.1).mono fun L hL x => ?_
  constructor
  · rintro ⟨_, c⟩ ⟨rfl, hx⟩
    rw [map_add]
    exact hL.1 (_, c) ⟨mem_univ _, hx⟩
  · rintro ⟨_, c⟩ ⟨rfl, hx⟩
    rw [Prod.swap_add, map_add]
    exact hL.2 (_, c) ⟨mem_univ _, hx⟩

/-- **Extension of independent pairs** from a neighbourhood of a closed set. -/
theorem exists_isIndepAt_eq [CompactSpace M] [T2Space M] (hE : finrank ℝ E = 3)
    {A : M → (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ)} {U C : Set M} (hU : IsOpen U) (hC : IsClosed C)
    (hCU : C ⊆ U) (hA : ContinuousOn A U) (hi : ∀ x ∈ U, IsIndepAt D x (A x)) :
    ∃ B : M → (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ), Continuous B ∧ (∀ x, IsIndepAt D x (B x)) ∧
      ∀ᶠ x in 𝓝ˢ C, B x = A x := by
  obtain ⟨V, hV, hCV, hVU⟩ := normal_exists_closure_subset hC hU hCU
  obtain ⟨V', hV', hCV', hVV⟩ := normal_exists_closure_subset hC hV hCV
  have hcont : ∀ x ∈ U, ContinuousAt A x := fun x hx => hA.continuousAt (hU.mem_nhds hx)
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ x ∈ closure V, ∀ v, ‖v - A x‖ < ε → IsIndepAt D x v := by
    refine isClosed_closure.isCompact.induction_on
      (p := fun s => ∃ ε > 0, ∀ x ∈ s, ∀ v, ‖v - A x‖ < ε → IsIndepAt D x v) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, fun x hx => hx.elim⟩
    · exact fun s t hst ⟨ε, hε, h⟩ => ⟨ε, hε, fun x hx => h x (hst hx)⟩
    · rintro s t ⟨ε, hε, h⟩ ⟨δ, hδ, h'⟩
      exact ⟨min ε δ, lt_min hε hδ, fun x hx v hv => hx.elim
        (fun hx => h x hx v (hv.trans_le (min_le_left _ _)))
        fun hx => h' x hx v (hv.trans_le (min_le_right _ _))⟩
    · intro x hx
      have h := eventually_isIndepAt (hi x (hVU hx))
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at h
      obtain ⟨P, hP, Q, hQ, h⟩ := h
      obtain ⟨δ, hδ, hδQ⟩ := Metric.eventually_nhds_iff.1 hQ
      have hd : ∀ᶠ y in 𝓝 x, dist (A y) (A x) < δ / 2 :=
        (hcont x (hVU hx)).eventually (Metric.ball_mem_nhds _ (half_pos hδ))
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (hP.and hd), δ / 2, half_pos hδ, fun y hy v hv => ?_⟩
      refine h hy.1 (hδQ ?_)
      rw [← dist_eq_norm] at hv
      linarith [dist_triangle v (A y) (A x), hy.2]
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞)) I
    (t := fun x => {v : (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ) | x ∈ closure V → ‖v - A x‖ < ε / 2})
    (fun x v hv w hw a b ha hb hab hx => mem_ball_iff_norm.1 (convex_ball (A x) (ε / 2)
      (mem_ball_iff_norm.2 (hv hx)) (mem_ball_iff_norm.2 (hw hx)) ha hb hab)) fun x => by
    by_cases hx : x ∈ closure V
    · refine ⟨A x, ?_⟩
      filter_upwards [(hcont x (hVU hx)).eventually (Metric.ball_mem_nhds _ (half_pos hε))]
        with y hy _
      rw [← dist_eq_norm, dist_comm]
      exact hy
    · exact ⟨0, by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy h using (hy h).elim⟩
  obtain ⟨L, hL, hLε⟩ :=
    (dense_isIndepAt_add (D := D) hE G.contMDiff).exists_dist_lt 0 (half_pos hε)
  obtain ⟨ψ, hψ0, hψ1, hψ⟩ := exists_continuous_zero_one_of_isClosed (s := closure V') (t := Vᶜ)
    isClosed_closure hV.isClosed_compl (disjoint_compl_right_iff_subset.2 hVV)
  have hout : ∀ x ∈ Vᶜ, (1 - ψ x) • A x + ψ x • (G x + L) = G x + L := fun x hx => by
    rw [show ψ x = 1 from hψ1 hx]
    module
  refine ⟨fun x => (1 - ψ x) • A x + ψ x • (G x + L), ?_, fun x => ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    have hGc : ContinuousAt (fun x => G x + L) x :=
      (G.contMDiff.continuous.add continuous_const).continuousAt
    by_cases hx : x ∈ closure V
    · exact ((continuousAt_const.sub ψ.continuous.continuousAt).smul (hcont x (hVU hx))).add
        (ψ.continuous.continuousAt.smul hGc)
    · refine hGc.congr ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      exact (hout y fun h => hy (subset_closure h)).symm
  · by_cases hx : x ∈ closure V
    · refine hball x hx _ ?_
      have h : (1 - ψ x) • A x + ψ x • (G x + L) - A x = ψ x • (G x - A x + L) := by module
      rw [h, norm_smul, Real.norm_of_nonneg (hψ x).1]
      have h1 := hG x hx
      have h2 : ‖L‖ < ε / 2 := by simpa using hLε
      calc ψ x * ‖G x - A x + L‖ ≤ 1 * ‖G x - A x + L‖ := by gcongr; exact (hψ x).2
        _ ≤ ‖G x - A x‖ + ‖L‖ := by rw [one_mul]; exact norm_add_le _ _
        _ < ε := by linarith
    · exact (congrArg (IsIndepAt D x) (hout x fun h => hx (subset_closure h))).mpr (hL x)
  · filter_upwards [hV'.mem_nhdsSet.2 hCV'] with x hx
    rw [show ψ x = 0 from hψ0 (subset_closure hx)]
    module

end FurtherNotions.P1
