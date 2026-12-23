/-
Operators with limits at the ends over compact sets.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.AttachedTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexLimits

/-!
# Operators with limits at the ends over compact sets

Operators with limits at the ends of a manifold look like an operator `D` of first order off the
ends.  So they agree with `D` over each compact set, up to limits of operators of finite rank.

## Main result

* `FurtherProofs.InstantonKnot.IsEndSystem.isLocallyNear_of_mem_endClass`
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- What is not cut is not changed if the ends are taken away. -/
theorem core_comp_of_cut {ι κ : Type*} {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [Fintype κ] {E₀ F₀ : κ → Type*} [∀ k, NormedAddCommGroup (E₀ k)]
    [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)]
    (P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)) {a : ι} {s : G →L[ℝ] E}
    (h : ∀ k u, ((P k a).cut (s u)).2 = 0) : core P a ∘L s = s := by
  refine ContinuousLinearMap.ext fun u => ?_
  have h1 (k : κ) : (P k a).tail (s u) = 0 := by
    rw [Pieces.tail_apply, h]
    exact map_zero _
  simp [core, h1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {θ : M → ℝ}

/-- The cut of an end at a late place lives off a given compact set. -/
private theorem IsEndSystem.eventually_eq_zero {J : ModelWithCorners ℝ E' H'}
    {T : MetricFrame I M (n + 1)} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)
    (k : κ) (hc : HasCompactSupport θ) : ∀ᶠ a : Ioi (0 : ℝ) in atTop, ∀ x, θ x ≠ 0 →
      neckLeft ((h.neck k a.2).swap.time x / a) = 0 := by
  obtain ⟨S, hS⟩ := hc.isCompact.bddAbove_image
    (h.isNeckTime_lateTimeOn {k}).contMDiff.continuous.continuousOn
  filter_upwards [eventually_ge_atTop (⟨max (2 * S) 1, by simp⟩ : Ioi (0 : ℝ))] with a ha x hx
  have h1 : 2 * S ≤ a := (le_max_left _ _).trans ha
  refine neckLeft_eq_zero ((le_div_iff₀ a.2).2 ?_)
  show 1 / 2 * (a : ℝ) ≤ -(lateTimeOn τ Φ {k} x - a)
  linarith [hS (mem_image_of_mem _ (subset_tsupport θ hx))]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

section Cutoff

variable {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I M n}
  {T' : MetricFrame I' N n} {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}
  [FiniteDimensional ℝ W]

/-- A function which is cut off twice, at places which are disjoint. -/
private theorem lpSmul_cutLp_symm [BoundarylessManifold I M] [SigmaCompactSpace M]
    (h : T'.IsSharedCutoff T j δ χ χ') (hθ : IsBoundedCutoff T.frame θ)
    (h0 : ∀ x, θ x ≠ 0 → χ' x = 0) (f : Lp W 2 T'.volume) :
    lpSmul W hθ (h.symm.cutLp W f) = 0 := by
  refine Lp.ext ?_
  filter_upwards [h.symm.coeFn_cutLp f, coeFn_lpSmul hθ (h.symm.cutLp W f),
    Lp.coeFn_zero W 2 T.volume] with x h1 h2 h3
  rw [h2, h1, h3, Pi.zero_apply]
  rcases eq_or_ne (θ x) 0 with h4 | h4
  · rw [h4, zero_smul]
  · rw [h0 _ h4, zero_smul, smul_zero]

/-- The same in the other direction. -/
private theorem cutLp_lpSmul [BoundarylessManifold I' N] [SigmaCompactSpace N]
    (h : T'.IsSharedCutoff T j δ χ χ') (hθ : IsBoundedCutoff T.frame θ)
    (h0 : ∀ x, θ x ≠ 0 → χ' x = 0) (f : Lp W 2 T.volume) : h.cutLp W (lpSmul W hθ f) = 0 := by
  refine Lp.ext ?_
  filter_upwards [h.coeFn_cutLp (lpSmul W hθ f),
    h.toIsIdentification.ae_comp (coeFn_lpSmul hθ f), Lp.coeFn_zero W 2 T'.volume] with x h1 h2 h3
  rw [h1, h3, Pi.zero_apply]
  by_cases hx : x ∈ j.source
  · rw [h2 hx, ← h.apply_eq x hx]
    rcases eq_or_ne (θ (j x)) 0 with h4 | h4
    · rw [h4, zero_smul, smul_zero]
    · rw [h0 _ h4, zero_smul]
  · rw [h.eq_zero hx, zero_smul]

end Cutoff

namespace IsEndSystem

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {κ : Type*}
  {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {G : MetricBundle T V} {F' : ∀ k, MetricBundle (Φ k).frame.cylinder V}
  (hF' : ∀ k c, (F' k).IsIdentification (F' k) (translate (Φ k).Slice c))
  (hG : ∀ k, (F' k).IsIdentification G (Φ k).map)

private theorem cut_jetSmul (k : κ) (a : Ioi (0 : ℝ)) (hθ : IsBoundedCutoff T.frame θ)
    (h0 : ∀ x, θ x ≠ 0 → neckLeft ((h.neck k a.2).swap.time x / a) = 0) (u : G.jets) :
    ((h.pieces k W (hF' k) (hG k) a).cut (G.jetSmul hθ u)).2 = 0 := by
  have h1 := (h.neck k a.2).swap.isSharedCutoff.jetValue_cutJets
    (h.isIdentification_neck_right k a.2 (hF' k) (hG k)) (G.jetSmul hθ u)
  have h2 := cutLp_lpSmul (h.neck k a.2).swap.isSharedCutoff hθ h0 (G.jetValue u)
  rw [MetricBundle.jetValue_jetSmul, h2] at h1
  exact (F' k).injective_jetValue (h1.trans (map_zero _).symm)

variable [FiniteDimensional ℝ W]

private theorem lpSmul_glueF (k : κ) (a : Ioi (0 : ℝ)) (hθ : IsBoundedCutoff T.frame θ)
    (h0 : ∀ x, θ x ≠ 0 → neckLeft ((h.neck k a.2).swap.time x / a) = 0)
    (w : Lp W 2 (Φ k).frame.cylinder.volume) :
    lpSmul W hθ ((h.pieces k W (hF' k) (hG k) a).glueF (0, w)) = 0 := by
  have h2 := lpSmul_cutLp_symm (h.neck k a.2).swap.isSharedCutoff hθ h0 w
  have h3 : (h.pieces k W (hF' k) (hG k) a).glueF (0, w) =
      (h.neck k a.2).isSharedCutoff.symm.cutLp W 0 +
        (h.neck k a.2).swap.isSharedCutoff.symm.cutLp W w := rfl
  rw [h3, map_zero, zero_add, h2]

/-- **Operators with limits at the ends** agree over compact sets with the operator which they look
like off the ends. -/
theorem isLocallyNear_of_mem_endClass [Fintype κ]
    {γ : Fin (n + 1) → V →L[ℝ] W} {L : G.jets →L[ℝ] Lp W 2 T.volume}
    {K : ∀ k, (F' k).jets →L[ℝ] Lp W 2 (Φ k).frame.cylinder.volume}
    (hL : L ∈ endClass atTop (fun k => h.pieces k W (hF' k) (hG k)) (G.diracOperator γ 0) K) :
    G.IsLocallyNear (G.diracOperator γ 0) L where
  sub_comp_jetSmul {θ} hθ hc := by
    obtain ⟨a, ha, ha'⟩ := (hL.1.and (eventually_all.2 fun k => h.eventually_eq_zero k hc)).exists
    have h1 := core_comp_of_cut (fun k => h.pieces k W (hF' k) (hG k)) (a := a)
      (fun k => h.cut_jetSmul (W := W) hF' hG k a hθ (ha' k))
    have h2 := mem_approximable_comp ha (G.jetSmul hθ)
    exact (congrArg (fun C => (L - G.diracOperator γ 0) ∘L C ∈
      approximable G.jets (Lp W 2 T.volume)) h1).mp h2
  lpSmul_comp_sub {θ} hθ hc := by
    refine comp_sub_mem_of_mem_endClass (fun k => h.isExhausting_pieces k W (hF' k) (hG k)) hL
      (fun k => h.isSplitting_diracOperator_zero hF' hG k) fun k => ?_
    filter_upwards [h.eventually_eq_zero k hc] with a ha w
    exact h.lpSmul_glueF hF' hG k a hθ ha w

end IsEndSystem

end FurtherProofs.InstantonKnot
