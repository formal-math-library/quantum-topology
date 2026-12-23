/-
Families of meromorphic automorphic functions with given poles.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.PoleForm
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Solution

/-!
# Meromorphic automorphic functions in families

A smooth family of test functions with poles is corrected so that the averages become meromorphic
automorphic functions.  The correction has further poles at given points if there are holomorphic
forms of the dual factor.

## Main results

* `FurtherTheory.Faithful.IsFactorFamily.exists_isMeromorphicData`
-/

open Complex Set Filter Topology MeasureTheory LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {E A σ κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℂ A] [Fintype σ] [Fintype κ] {R : Set E} {x₀ : E}
  {ι : E → Γ →* SL(2, ℝ)} {m : Γ → E → ℂ → ℂ} {j : Γ → E → ℂ → A} {V : E → ℂ → A} {p : σ → E → ℂ}
  {a : σ → E → A} {q : κ → ℂ} {b : κ → A}

/-- The derivative `∂̄` of a test function with poles, off the poles, is smooth. -/
theorem contDiff_poleFunctionBar {V : ℂ → A} {p : σ → ℂ} {a : σ → A} (hV : ContDiff ℝ ∞ V)
    (hp : ∀ i, p i ∈ upperHalfPlaneSet) : ContDiff ℝ ∞ (poleFunctionBar V p a) := by
  refine (contDiff_dzbar hV).add (ContDiff.sum fun i _ => ?_)
  have h1 : ContDiff ℝ ∞ fun y => cutPoleBar y (p i) := contDiff_iff_contDiffAt.2 fun y =>
    (contDiffAt_cutPoleBar (hp i)).comp y (f := fun y => (y, p i)) (by fun_prop)
  exact h1.smul contDiff_const

/-- The derivative of a cut-off pole is a test function. -/
theorem isTestFunction_cutPoleBar {q : ℂ} (hq : q ∈ upperHalfPlaneSet) (b : A) :
    IsTestFunction fun y => cutPoleBar y q • b := by
  obtain ⟨L, hL, hLU, hL'⟩ := exists_isCompact_diagCutoff hq
  have h0 : ∀ y ∉ L, cutPoleBar y q • b = 0 := fun y hy => by
    rw [(cutPole_eq_zero hq (by_contra fun hn => hy (hL'.self_of_nhds y hn))).2, zero_smul]
  have hs : tsupport (fun y => cutPoleBar y q • b) ⊆ L :=
    closure_minimal (fun y hy => by_contra fun hn => hy (h0 y hn)) hL.isClosed
  have h1 : ContDiff ℝ ∞ fun y => cutPoleBar y q := contDiff_iff_contDiffAt.2 fun y =>
    (contDiffAt_cutPoleBar hq).comp y (f := fun y => (y, q)) (by fun_prop)
  exact ⟨h1.smul contDiff_const, hL.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hLU⟩

/-- **Meromorphic automorphic functions in families.**  Let a holomorphic form of the dual factor at
`x₀` be zero as soon as it vanishes at the points `q k` in the directions `b k`.  Then a smooth
family of test functions with poles can be corrected, with additional poles at the `q k` in these
directions, so that the averages are meromorphic. -/
theorem IsFactorFamily.exists_isMeromorphicData [CompleteSpace A] [ProperSpace A]
    (h : IsFactorFamily R x₀ ι m j) (hq : ∀ k, q k ∈ upperHalfPlaneSet)
    (hdual : ∀ φ, IsDualForm (ι x₀) (fun γ => j γ x₀) φ → (∀ k, φ (q k) (b k) = 0) →
      ∀ z ∈ upperHalfPlaneSet, φ z = 0)
    (hV : IsPoleFamily x₀ V p a) (hVs : ∀ᶠ x in 𝓝[R] x₀, ContDiff ℝ ∞ (V x)) :
    ∃ (V' : E → ℂ → A) (c : κ → E → ℂ),
      IsPoleFamily x₀ V' (Sum.elim p fun k _ => q k) (Sum.elim a fun k x => c k x • b k) ∧
      (∀ᶠ x in 𝓝[R] x₀, IsMeromorphicData (ι x) (fun γ => j γ x) (V' x)
        (Sum.elim (fun i => p i x) q) (Sum.elim (fun i => a i x) fun k => c k x • b k)) ∧
      ((∀ z ∈ upperHalfPlaneSet, average (ι x₀) (barFactor (ι x₀) fun γ => j γ x₀)
        (poleFunctionBar (V x₀) (fun i => p i x₀) fun i => a i x₀) z = 0) →
          V' x₀ = V x₀ ∧ ∀ k, c k x₀ = 0) := by
  set ε : κ → ℂ → A := fun k y => cutPoleBar y (q k) • b k with hε
  have hεt : ∀ k, IsTestFunction (ε k) := fun k => isTestFunction_cutPoleBar (hq k) (b k)
  obtain ⟨W, c, L, hW⟩ := h.exists_solutionOperator hεt fun φ hφ h0 => hdual φ hφ fun k => by
    have h1 := integral_mul_cutPoleBar (hφ.differentiableOn (b k)) (hq k)
    rw [← neg_eq_zero, ← h1, ← h0 k]
    simp only [hε, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨M, hM, hMU, hMs⟩ := hV.exists_support
  obtain ⟨S, hS⟩ := h.exists_finset hW.isCompact hW.subset hM hMU
  let G : E → ℂ → A := fun x => poleFunctionBar (V x) (fun i => p i x) fun i => a i x
  let η : E → ℂ → A := twistedSum m (barFamily m j) S G
  have hη := hW.contDiffAt η fun z hz => h.contDiffAt_twistedSum (hW.subset hz)
    (fun γ => h.contDiffAt_barFamily γ (hW.subset hz)) hV.contDiffAt_bar S
  have hGM : ∀ᶠ x in 𝓝 x₀, Function.support (G x) ⊆ M := hMs.mono fun x hx y hy =>
    by_contra fun hn => hy (hx y hn).2.2
  have hηL : ∀ᶠ x in 𝓝[R] x₀, EqOn (η x)
      (average (ι x) (barFactor (ι x) fun γ => j γ x) (G x)) L := by
    filter_upwards [hS, hGM.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with x hx hG hxR z hz
    exact (h.twistedSum_eq hxR (hW.subset hz) (hx z hz) hG).2
  obtain ⟨L₀, hL₀, hLU₀, hV₀⟩ := hV.exists_isCompact
  refine ⟨fun x y => V x y - W x (η x) y, fun k x => -c x (η x) k, ⟨fun y => ?_, ?_, ?_, ?_, ?_⟩,
    ?_, fun h0 => ?_⟩
  · exact (hV.contDiffAt y).sub (hη.1 y)
  · refine ⟨L₀ ∪ L, hL₀.union hW.isCompact, union_subset hLU₀ hW.subset, fun x y hy => ?_⟩
    rw [hV₀ x y fun hm => hy (Or.inl hm), hW.eq_zero x _ y fun hm => hy (Or.inr hm), sub_zero]
  · exact Sum.rec (fun i => hV.contDiffAt_point i) fun k => contDiffAt_const
  · exact Sum.rec (fun i => hV.mem i) hq
  · exact Sum.rec (fun i => hV.contDiffAt_coeff i) fun k => (hη.2 k).neg.smul contDiffAt_const
  · obtain ⟨N, -, -, hN⟩ := h.exists_isCompact
    have hp : ∀ᶠ x in 𝓝 x₀, ∀ i, p i x ∈ upperHalfPlaneSet := eventually_all.2 fun i =>
      (hV.contDiffAt_point i).continuousAt.eventually
        (isOpen_upperHalfPlaneSet.eventually_mem (hV.mem i))
    filter_upwards [hW.eventually, hN, hp.filter_mono nhdsWithin_le_nhds, hVs,
      hGM.filter_mono nhdsWithin_le_nhds, hηL, self_mem_nhdsWithin]
      with x hxW hxN hxp hxV hxG hxη hxR
    set B := barFactor (ι x) fun γ => j γ x with hB
    have hηs : ContDiffOn ℝ ∞ (average (ι x) B (G x)) upperHalfPlaneSet :=
      contDiffOn_average hxN.1 hM hMU hxG (fun γ => (contDiffOn_barFactor (j := fun γ => j γ x)
        (h.differentiableOn x hxR γ)).2) (contDiff_poleFunctionBar hxV hxp)
    obtain ⟨h1, h2⟩ := hxW _ hηs
      ((h.isFactor x hxR).barFactor.isAutomorphic_average hxN.1 hM hMU hxG)
    obtain ⟨h3, h4⟩ := hW.congr x _ _ hxη
    rw [← h3, ← h4] at h2
    rw [← h3] at h1
    have hs : ∀ y ∉ L₀ ∪ L, V x y - W x (η x) y = 0 := fun y hy => by
      rw [hV₀ x y fun hm => hy (Or.inl hm), hW.eq_zero x _ y fun hm => hy (Or.inr hm), sub_zero]
    have hs' : tsupport (fun y => V x y - W x (η x) y) ⊆ L₀ ∪ L := closure_minimal
      (fun y hy => by_contra fun hn => hy (hs y hn)) (hL₀.union hW.isCompact).isClosed
    refine ⟨⟨hxV.sub h1, (hL₀.union hW.isCompact).of_isClosed_subset (isClosed_tsupport _) hs',
      hs'.trans (union_subset hLU₀ hW.subset)⟩, Sum.rec hxp hq, fun z hz => ?_⟩
    set F := poleFunctionBar (fun y => V x y - W x (η x) y) (Sum.elim (fun i => p i x) q)
      (Sum.elim (fun i => a i x) fun k => -c x (η x) k • b k) with hF
    set H : ℂ → A := fun y => dzbar (W x (η x)) y + ∑ k, c x (η x) k • ε k y with hH
    have e1 : G x = fun y => F y + H y := funext fun y => by
      have e2 : dzbar (fun y => V x y - W x (η x) y) y = dzbar (V x) y - dzbar (W x (η x)) y := by
        simp only [dzbar, fderiv_fun_sub (hxV.differentiable (by simp) y)
          (h1.differentiable (by simp) y), sub_apply, smul_sub, smul_add]
        abel
      simp only [G, hF, hH, hε, poleFunctionBar, e2, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, neg_smul, smul_neg, Finset.sum_neg_distrib, smul_comm (c x (η x) _)]
      abel
    set L₁ := M ∪ (L ∪ ⋃ k, tsupport (ε k)) with hL₁
    have hHs : Function.support H ⊆ L₁ := fun y hy => by_contra fun hn => hy (by
      have hy1 : y ∉ L := fun hm => hn (Or.inr (Or.inl hm))
      have hy2 : ∀ k, ε k y = 0 := fun k => image_eq_zero_of_notMem_tsupport fun hm =>
        hn (Or.inr (Or.inr (mem_iUnion.2 ⟨k, hm⟩)))
      have hWL : Function.support (W x (η x)) ⊆ L := fun w hw => by_contra fun hn =>
        hw (hW.eq_zero x _ w hn)
      have hy3 : y ∉ tsupport (W x (η x)) := fun hm =>
        hy1 (closure_minimal hWL hW.isCompact.isClosed hm)
      simp only [hH, hy2, smul_zero, Finset.sum_const_zero, (dz_of_notMem_tsupport hy3).2,
        add_zero])
    have hFs : Function.support F ⊆ L₁ := fun y hy => by_contra fun hn => hy (by
      have e2 := congrFun e1 y
      rw [Function.notMem_support.1 fun hm => hn (Or.inl (hxG hm)),
        Function.notMem_support.1 fun hm => hn (hHs hm), add_zero] at e2
      exact e2.symm)
    have e3 := average_add (j := B) hxN.1 (L := L₁) ?_ ?_ hFs hHs hz
    · rw [← e1, h2 z hz] at e3
      exact right_eq_add.1 e3
    · exact hM.union (hW.isCompact.union (isCompact_iUnion fun k => (hεt k).hasCompactSupport))
    · exact union_subset hMU (union_subset hW.subset
        (iUnion_subset fun k => (hεt k).tsupport_subset))
  · have h1 := hW.congr x₀ (η x₀) 0 fun z hz => by
      rw [hηL.self_of_nhdsWithin h.mem hz, h0 z (hW.subset hz), Pi.zero_apply]
    have h2 := hW.map_zero x₀
    exact ⟨funext fun y => by simp [h1.1, h2.1], fun k => by simp [h1.2, h2.2]⟩

end FurtherTheory.Faithful

end
