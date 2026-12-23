/-
Operators over a cylinder have Green operators.
-/
import Canon.Lemmas.MeasureTheory.LpHilbertEquiv
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Basic

/-!
# The Green operator of a cylinder

Sections over a cylinder are paths of sections over the slice.  If an operator of first order over
the cylinder is invertible and does not depend on the time, its inverse is a Green operator on such
paths.  After it the operators with the same symbol differ from the identity by a bounded term.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.valuePaths`: the values of an operator over the
  cylinder as paths.
* `FurtherProofs.InstantonKnot.MetricBundle.lineGreen`: the inverse of an operator over the
  cylinder, on paths.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isGreen_lineGreen`: **the inverse is a Green
  operator.**
* `FurtherProofs.InstantonKnot.MetricBundle.greenOperator_lineGreen`: other operators with the
  same symbol.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Translate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ}

/-- Sections over a cylinder are moved and cut off by a function of the time. -/
theorem MetricFrame.isSharedCutoff_translate (T : MetricFrame I N n) {θ : ℝ → ℝ} {s : ℝ}
    (hθ : ContDiff ℝ ∞ θ) (h1 : ∀ t, |θ t| ≤ 1) (hs : ∀ t, |deriv θ t| ≤ s) (c : ℝ) :
    T.cylinder.IsSharedCutoff T.cylinder (translate N c) s (fun p => θ p.1)
      fun p => θ (p.1 + -c) where
  toIsIdentification := T.isIdentification_translate c
  contMDiff := hθ.contMDiff.comp contMDiff_fst
  contMDiff' := (hθ.comp (f := fun t : ℝ => t + -c) (by fun_prop)).contMDiff.comp contMDiff_fst
  tsupport_subset := subset_univ _
  tsupport_subset' := subset_univ _
  apply_eq p _ := congrArg θ (add_neg_cancel_right p.1 c)
  abs_le p := h1 _
  nonneg := (abs_nonneg _).trans (hs 0)
  sum_sq_frameDeriv_le p := by
    have h2 := (T.isNeckTime_cylinder (mul_one 1)).sum_sq_frameDeriv_comp_le one_pos
      (p := fun t => θ (t + -c)) (hθ.comp (by fun_prop)) (D := s) (fun t => ?_) p
    · simpa using h2
    · rw [deriv_comp_add_const]
      exact hs _

end Translate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

namespace MetricBundle

/-- The values of an operator over the cylinder as paths of sections over the slice. -/
def valuePaths (F : MetricBundle Ψ.frame V) (e : V ≃L[ℝ] W) :
    Lp W 2 Ψ.frame.cylinder.volume ≃L[ℝ] SquarePaths (Completion (SmoothSection F)) :=
  (e.symm.compLpL _ 2).trans F.sliceEquiv.toContinuousLinearEquiv

/-- The inverse of the operator over the cylinder with the constant slice term `β`, on paths of
sections over the slice. -/
def lineGreen (F : MetricBundle Ψ.frame V) (F' : MetricBundle Ψ.frame.cylinder V')
    (γ : Fin (n + 1) → V' →L[ℝ] W) (L : V' →L[ℝ] V) (e : V ≃L[ℝ] W)
    (β : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    SquarePaths (Completion (SmoothSection F)) →L[ℝ] SquarePaths (Completion (SmoothSection F)) :=
  F.sliceEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L L.compLpL 2 _ ∘L F'.jetValue ∘L
    (F.lineOperator F' γ L e (.const ℝ β)).inverse ∘L (F.valuePaths e).symm.toContinuousLinearMap

variable {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {e : V ≃L[ℝ] W}
  {β : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

/-- **Sections which are cut off** by a function of the time. -/
theorem sliceEquiv_compLpL_cutLp {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {j : OpenPartialHomeomorph (ℝ × Ψ.Slice) (ℝ × Ψ.Slice)} {δ c : ℝ} {χ χ' : ℝ × Ψ.Slice → ℝ}
    {θ : ℝ →ᵇ ℝ} (h : Ψ.frame.cylinder.IsSharedCutoff Ψ.frame.cylinder j δ χ χ')
    (hj : F.cylinder.IsIdentification F.cylinder j) (hjc : ∀ p ∈ j.source, j p = (p.1 + c, p.2))
    (hθ : ∀ t, |θ t| ≤ 1) (hχ : ∀ p, χ p = θ p.1) (A : U →L[ℝ] V)
    (f : Lp U 2 Ψ.frame.cylinder.volume) : F.sliceEquiv (A.compLpL 2 _ (h.cutLp U f)) =
      cutPath θ c (F.sliceEquiv (A.compLpL 2 _ f)) := by
  rw [← h.cutLp_compLpL]
  exact Lp.ext ((coeFn_sliceEquiv_cutLp h hj hjc θ.continuous hθ hχ _).trans
    (coeFn_cutPath θ c _).symm)

/-- Constant slice terms commute with cutting off, up to the slope of the cut-off. -/
private theorem intertwines_lineOperator
    (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)) {L' : V →L[ℝ] W}
    {θ : ℝ → ℝ} {s c : ℝ} (hθ : ContDiff ℝ ∞ θ) (h1 : ∀ t, |θ t| ≤ 1)
    (hs : ∀ t, |_root_.deriv θ t| ≤ s) :
    (Ψ.frame.isSharedCutoff_translate hθ h1 hs c).Intertwines (hF' c)
      (F.lineOperator F' γ L L' (.const ℝ β)) (F.lineOperator F' γ L L' (.const ℝ β))
        (‖symbolMap γ‖ * s + ‖L'‖ * 0 * ‖L‖) :=
  (MetricFrame.IsSharedCutoff.intertwines_symbol _ _ (symbolMap γ)).add
    ((Ψ.frame.isSharedCutoff_translate hθ h1 hs c).intertwines_sliceTerm
      (F.isIdentification_translate c) (fun _ _ => rfl)
        hθ.continuous h1 (fun _ => rfl) le_rfl L L' (hF' c)
          fun _ _ => (norm_eq_zero.2 (sub_self _)).le)

/-- The Green operator after the values of the operator. -/
theorem lineGreen_valuePaths (hβ : (F.lineOperator F' γ L e (.const ℝ β)).IsInvertible)
    (G : F'.jets) : F.lineGreen F' γ L e β
      (F.valuePaths e (F.lineOperator F' γ L e (.const ℝ β) G)) =
        F.sliceEquiv (L.compLpL 2 _ (F'.jetValue G)) := by
  have h1 := ContinuousLinearMap.IsInvertible.inverse_apply_eq hβ (x := G)
    (y := F.lineOperator F' γ L e (.const ℝ β) G)
  refine congrArg (fun G => F.sliceEquiv (L.compLpL 2 _ (F'.jetValue G))) ?_
  change (F.lineOperator F' γ L e (.const ℝ β)).inverse ((F.valuePaths e).symm
    (F.valuePaths e _)) = G
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact h1.2 rfl

/-- The Green operator and cutting off. -/
private theorem lineGreen_cutPath_sub (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c))
    (hβ : (F.lineOperator F' γ L e (.const ℝ β)).IsInvertible) {θ : ℝ →ᵇ ℝ} {s c : ℝ}
    (hθ : ContDiff ℝ ∞ θ) (h1 : ∀ t, |θ t| ≤ 1) (hs : ∀ t, |_root_.deriv θ t| ≤ s) (G : F'.jets) :
    F.lineGreen F' γ L e β (cutPath θ c
        (F.valuePaths e (F.lineOperator F' γ L e (.const ℝ β) G))) -
      cutPath θ c (F.lineGreen F' γ L e β
        (F.valuePaths e (F.lineOperator F' γ L e (.const ℝ β) G))) =
      F.lineGreen F' γ L e β (F.valuePaths e
        ((Ψ.frame.isSharedCutoff_translate hθ h1 hs c).cutLp W
            (F.lineOperator F' γ L e (.const ℝ β) G) -
          F.lineOperator F' γ L e (.const ℝ β)
            ((Ψ.frame.isSharedCutoff_translate hθ h1 hs c).cutJets (hF' c) G))) := by
  have h3 : F.valuePaths e ((Ψ.frame.isSharedCutoff_translate hθ h1 hs c).cutLp W _) =
    cutPath θ c (F.valuePaths e (F.lineOperator F' γ L e (.const ℝ β) G)) :=
      sliceEquiv_compLpL_cutLp _ (F.isIdentification_translate c) (fun _ _ => rfl) h1
        (fun _ => rfl) (e.symm : W →L[ℝ] V) _
  have h4 := sliceEquiv_compLpL_cutLp (Ψ.frame.isSharedCutoff_translate hθ h1 hs c) (c := c)
    (F.isIdentification_translate c) (fun _ _ => rfl) h1 (fun _ => rfl) L (F'.jetValue G)
  rw [← MetricFrame.IsSharedCutoff.jetValue_cutJets _ (hF' c), ← lineGreen_valuePaths hβ,
    ← lineGreen_valuePaths hβ] at h4
  rw [← h4, ← h3, ← map_sub, ← map_sub]

/-- The Green operator is compact on bounded intervals. -/
private theorem cutPath_comp_lineGreen_mem {θ : ℝ →ᵇ ℝ} (hθ : HasCompactSupport θ) :
    cutPath θ 0 ∘L F.lineGreen F' γ L e β ∈ approximable _ _ := by
  let B : Lp V' 2 Ψ.frame.cylinder.volume →L[ℝ] Lp V 2 Ψ.frame.cylinder.volume :=
    F.sliceEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L cutPath θ 0 ∘L
      F.sliceEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L L.compLpL 2 _
  have h1 : IsCompactOperator (B ∘L F'.jetValue) := by
    refine F'.isCompactOperator_comp_jetValue (τ := fun p => p.1 ^ 2)
      ((contDiff_id.pow 2).contMDiff.comp contMDiff_fst) (fun R => ?_) fun ε hε => ?_
    · refine ((isCompact_Icc (a := -√R) (b := √R)).prod isCompact_univ).of_isClosed_subset
        (isClosed_le (continuous_fst.pow 2) continuous_const) fun p hp => ⟨?_, mem_univ _⟩
      exact abs_le.1 (Real.abs_le_sqrt hp)
    · obtain ⟨r, hr⟩ := hθ.isCompact.isBounded.subset_ball 0
      refine ⟨r ^ 2, fun f hf => ?_⟩
      have h2 := F.sliceEquiv_ae_eq_zero (U := Metric.ball 0 r) (f := L.compLpL 2 _ f)
        Metric.isOpen_ball (by
          filter_upwards [L.coeFn_compLpL (p := 2) f, hf] with p hp hp' hpU
          rw [hp, hp' ?_, map_zero]
          have h3 := mem_ball_zero_iff.1 hpU
          exact sq_le_sq' (abs_lt.1 h3).1.le (abs_lt.1 h3).2.le)
      have h3 : B f = 0 := by
        refine (congrArg F.sliceEquiv.symm (Lp.ext ?_)).trans (map_zero F.sliceEquiv.symm)
        filter_upwards [coeFn_cutPath θ 0 (F.sliceEquiv (L.compLpL 2 _ f)), h2,
          Lp.coeFn_zero (Completion (SmoothSection F)) 2 volume] with t h4 h5 h6
        refine h4.trans (Eq.trans ?_ h6.symm)
        by_cases ht : θ t = 0
        · rw [ht, zero_smul]
          rfl
        · rw [add_zero, h5 (hr (subset_tsupport _ ht)), smul_zero]
          rfl
      rw [h3, norm_zero]
      positivity
  have h2 := comp_mem_approximable F.sliceEquiv.toContinuousLinearEquiv.toContinuousLinearMap
    (mem_approximable_comp (mem_approximable_of_isCompactOperator h1)
      ((F.lineOperator F' γ L e (.const ℝ β)).inverse ∘L
        (F.valuePaths e).symm.toContinuousLinearMap))
  convert h2 using 1
  exact ContinuousLinearMap.ext fun f => (F.sliceEquiv.apply_symm_apply _).symm

/-- **The inverse of an operator over the cylinder** is a Green operator. -/
theorem isGreen_lineGreen (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c))
    (hβ : (F.lineOperator F' γ L e (.const ℝ β)).IsInvertible) :
    IsGreen (F.lineGreen F' γ L e β) where
  exists_norm_sub_le := by
    obtain ⟨A, hA⟩ : ∃ A : SquarePaths (Completion (SmoothSection F)) →L[ℝ] F'.jets, ∀ f,
        F.valuePaths e (F.lineOperator F' γ L e (.const ℝ β) (A f)) = f := by
      refine ⟨(F.lineOperator F' γ L e (.const ℝ β)).inverse ∘L
        (F.valuePaths e).symm.toContinuousLinearMap, fun f => ?_⟩
      rw [← ContinuousLinearEquiv.eq_symm_apply]
      exact (hβ.inverse_apply_eq.1 rfl).symm
    refine ⟨‖F.lineGreen F' γ L e β‖ * (‖(F.valuePaths e).toContinuousLinearMap‖ *
      (‖symbolMap γ‖ * ‖A‖)), fun θ c s hθ h1 hs f => ?_⟩
    have h2 := (intertwines_lineOperator hF' (γ := γ) (L := L) (L' := e) (β := β) hθ h1 hs
      (c := c)).comm_cut (A f)
    have h3 := lineGreen_cutPath_sub hF' hβ hθ h1 hs (c := c) (A f)
    rw [mul_zero, zero_mul, add_zero] at h2
    rw [hA] at h3
    rw [h3]
    have h5 := (norm_sub_rev _ _).trans_le (h2.trans (mul_le_mul_of_nonneg_left
      (A.le_opNorm f) (mul_nonneg (norm_nonneg _) ((abs_nonneg _).trans (hs 0)))))
    have h6 := ((F.valuePaths e).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))
    refine ((F.lineGreen F' γ L e β).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left h6 (norm_nonneg _)).trans_eq ?_)
    ring
  mem_approximable := cutPath_comp_lineGreen_mem

/-- **Other operators with the same symbol** differ by a bounded term. -/
theorem greenOperator_lineGreen (hβ : (F.lineOperator F' γ L e (.const ℝ β)).IsInvertible)
    (b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) (G : F'.jets) :
    greenOperator (F.lineGreen F' γ L e β) (b - .const ℝ β)
      (F.valuePaths e (F.lineOperator F' γ L e (.const ℝ β) G)) =
        F.valuePaths e (F.lineOperator F' γ L e b G) := by
  have h1 := congrArg (F.valuePaths e) (lineOperator_sub_apply (L := L) (L' := (e : V →L[ℝ] W))
    (γ := γ) (.const ℝ β) b G)
  have h2 (f) : F.valuePaths e ((e : V →L[ℝ] W).compLpL 2 _ f) = F.sliceEquiv f :=
    congrArg F.sliceEquiv ((e.compLpL _ 2).symm_apply_apply f)
  have h3 (w) : F.sliceEquiv (F.sliceTerm (b - .const ℝ β) w) =
    FloerAnalysis.fibreMul volume 2 (b - .const ℝ β) (F.sliceEquiv w) :=
      F.sliceEquiv.apply_symm_apply _
  rw [map_sub, sub_eq_iff_eq_add', h2, h3, ← lineGreen_valuePaths hβ] at h1
  exact h1.symm

end MetricBundle

end FurtherProofs.InstantonKnot
