/-
Charts of spaces of solutions from slice maps.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SecondSliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Solutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Slice

/-!
# Charts from slice maps

The derivative of the slice map at a small variation is the linearised problem at the sum, except
for the terms which fix the gauge.  These do not matter if the linearised problem takes all values
of this kind.  So the slice maps are charts of a space of solutions which show the regular ones.

## Main results

* `FurtherProofs.InstantonKnot.Problem.IsSliceMap.ae_fderiv_apply_eq`: the derivative of the slice
  map.
* `FurtherProofs.InstantonKnot.Problem.hasCharts`: the charts.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.InstantonKnot.Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {P : Problem 𝒯 Λ Φ}
  {z : Λ × (M → V)} {S : Λ × 𝒯.bundle.jets → Lp D 2 T.volume × Φ} {V' : Type*}
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] {π : V →L[ℝ] V'}

/-- **The derivative of the slice map at a variation** is the linearised problem at the sum, up to
the terms which fix the gauge. -/
theorem IsSliceMap.ae_fderiv_apply_eq (h : P.IsSliceMap z S)
    (hπ : ∀ G A a p, π (𝒯.fixing G A a p) = 0) {x : Λ × 𝒯.bundle.jets}
    (hS : DifferentiableAt ℝ S x) {y : Λ × (M → V)} (hy : 𝒯.IsTranslate z x y)
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (hL : P.IsLinearization y L)
    (v : Λ × 𝒯.bundle.jets) :
    (∀ᵐ p ∂T.volume, π (𝒯.inclusion ((fderiv ℝ S x v).1 p)) = π (𝒯.inclusion ((L v).1 p))) ∧
      (fderiv ℝ S x v).2 = (L v).2 := by
  obtain ⟨w, hw, rfl⟩ := hy
  -- the value of the equation at the sums
  have hπ' (z y : Λ × (M → V)) (p : M) : π (P.sliceEquation z y p) = π (P.equation (z + y) p) := by
    rw [sliceEquation, map_add, hπ, add_zero]
  have key (l : Λ) (J : 𝒯.bundle.jets) (u : M → D) (hJ : 𝒯.bundle.IsJet J.1 u) :
      (∀ᵐ p ∂T.volume, π (𝒯.inclusion ((fderiv ℝ S x (l, J)).1 p)) =
        π (𝒯.inclusion ((L (l, J)).1 p))) ∧ (fderiv ℝ S x (l, J)).2 = (L (l, J)).2 := by
    have h1 : HasDerivAt (fun s : ℝ => S (x + s • (l, J))) (fderiv ℝ S x (l, J)) 0 :=
      hS.hasFDerivAt.hasLineDerivAt (l, J)
    have h1' : HasDerivAt (fun s : ℝ => (S (x + s • (l, J))).1) (fderiv ℝ S x (l, J)).1 0 :=
      (ContinuousLinearMap.fst ℝ (Lp D 2 T.volume) Φ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h1'' : HasDerivAt (fun s : ℝ => (S (x + s • (l, J))).2) (fderiv ℝ S x (l, J)).2 0 :=
      (ContinuousLinearMap.snd ℝ (Lp D 2 T.volume) Φ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h2 (s : ℝ) := h.apply_eq (x.1 + s • l) (J := x.2 + s • J) (hw.add (hJ.smul s))
    have h3 (s : ℝ) : z + (x.1 + s • l, fun p => 𝒯.inclusion (w p + s • u p)) =
        z + (x.1, fun p => 𝒯.inclusion (w p)) + s • (l, fun p => 𝒯.inclusion (u p)) :=
      Prod.ext (add_assoc _ _ _).symm <| funext fun p => by
        show z.2 p + 𝒯.inclusion (w p + s • u p) = z.2 p + 𝒯.inclusion (w p) + s • 𝒯.inclusion (u p)
        rw [map_add, map_smul, add_assoc]
    obtain ⟨h4, h5⟩ := hL l J u hJ
    refine ⟨ae_eq_of_hasDerivAt h1' (π ∘L 𝒯.inclusion.toContinuousLinearMap) (f := fun s p =>
      π (P.equation (z + (x.1, fun p => 𝒯.inclusion (w p)) + s • (l, fun p =>
        𝒯.inclusion (u p))) p)) (fun s => (h2 s).1.mono fun p hp => ?_)
          (h4.mono fun p hp => ?_), h1''.unique (h5.congr_of_eventuallyEq (.of_forall fun s => ?_))⟩
    · exact (congrArg π hp).trans ((hπ' _ _ p).trans (by rw [h3]))
    · exact (π.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp).congr_of_eventuallyEq
        (.of_forall fun s => (hπ' _ _ p).symm)
    · exact (h2 s).2.trans (by rw [h3])
  set A := (π ∘L 𝒯.inclusion.toContinuousLinearMap).compLpL 2 T.volume
  have hA (f g : Lp D 2 T.volume) :
      (∀ᵐ p ∂T.volume, π (𝒯.inclusion (f p)) = π (𝒯.inclusion (g p))) ↔ A f = A g := by
    have h1 := ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := T.volume)
      (π ∘L 𝒯.inclusion.toContinuousLinearMap)
    rw [Lp.ext_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · filter_upwards [h, h1 f, h1 g] with p h2 h3 h4
      exact h3.trans (h2.trans h4.symm)
    · filter_upwards [h, h1 f, h1 g] with p h2 h3 h4
      exact h3.symm.trans (h2.trans h4)
  simp only [hA] at key ⊢
  obtain ⟨l, J⟩ := v
  exact MetricBundle.jets_induction (P := fun J => A (fderiv ℝ S x (l, J)).1 = A (L (l, J)).1 ∧
    (fderiv ℝ S x (l, J)).2 = (L (l, J)).2) ((isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq (by fun_prop) (by fun_prop))) (fun J w _ hJ => key l J w hJ) J

/-- **Spaces of solutions have charts** of class `C^(k + 1)`, if the slice maps are of this class
and if near each solution the others are equivalent to small zeros of the slice map. -/
theorem hasCharts {X : Type*} [TopologicalSpace X] {f : X → Λ × (M → V)}
    (hf : Continuous fun s => (f s).1) {L : X → Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ}
    (hL : ∀ s, P.IsLinearization (f s) (L s)) (hF : ∀ s, (L s ∘L .inr ℝ Λ 𝒯.bundle.jets).IsFredholm)
    (hV : ∀ s s', (f s).1 = (f s').1 → 𝒯.IsGaugeEquivalent (f s).2 (f s').2 → ∀ W,
      IsOntoOver (L s) W → IsOntoOver (L s') W)
    (hπ : ∀ G A a p, π (𝒯.fixing G A a p) = 0)
    (hr : ∀ s (v : Lp D 2 T.volume), (∀ᵐ p ∂T.volume, π (𝒯.inclusion (v p)) = 0) →
      (v, 0) ∈ (L s ∘L .inr ℝ Λ 𝒯.bundle.jets).range) {k : ℕ}
    (h : ∀ s, ∃ Ψ, ContDiff ℝ (k + 1) Ψ ∧ P.IsSliceMap (f s) Ψ ∧
      P.IsLinearization (f s) (fderiv ℝ Ψ 0) ∧ ∀ N ∈ 𝓝 (0 : Λ × 𝒯.bundle.jets), ∀ᶠ s' in 𝓝 s,
        ∃ x ∈ N, Ψ x = 0 ∧ ∃ s'', (f s'').1 = (f s').1 ∧
          𝒯.IsGaugeEquivalent (f s'').2 (f s').2 ∧ 𝒯.IsTranslate (f s) x (f s'')) :
    HasCharts k (fun s => (f s).1) L := by
  refine ⟨hf, hF, fun s => ?_⟩
  obtain ⟨Ψ, hΨ, hΨs, hΨL, hnear⟩ := h s
  have hΨ0 : Ψ 0 = 0 := (isClosed_eq hΨ.continuous continuous_const).closure_subset
    (mem_closure_iff_nhds.2 fun N hN =>
      let ⟨x, hx, hx0, _⟩ := (hnear N hN).self_of_nhds
      ⟨x, hx, hx0⟩)
  have hd (y : Λ × 𝒯.bundle.jets) : fderiv ℝ (fun y => Ψ (y - ((f s).1, 0))) y =
      fderiv ℝ Ψ (y - ((f s).1, 0)) := fderiv_comp_sub _
  refine ⟨fun y => Ψ (y - ((f s).1, 0)), (hΨ.comp (contDiff_id.sub contDiff_const)).contDiffAt,
    by simpa using hΨ0, ?_, fun N hN => ?_⟩
  · rw [hd, sub_self]
    exact hΨL.eq (hL s)
  · filter_upwards [hnear _ (continuous_snd.continuousAt.preimage_mem_nhds hN)] with s'
      ⟨x, hx, hx0, s'', h1, h2, hx'⟩
    have h3 : (((f s').1, x.2) : Λ × 𝒯.bundle.jets) - ((f s).1, 0) = x := by
      obtain ⟨w, -, hw⟩ := hx'
      refine Prod.ext ?_ (sub_zero _)
      show (f s').1 - (f s).1 = x.1
      rw [← h1, hw]
      exact add_sub_cancel_left _ _
    refine ⟨x.2, hx, by rw [h3, hx0], fun W hW => hV s'' s' h1 h2 W ?_⟩
    rw [hd, h3] at hW
    refine hW.of_sub_mem_range (i := .id ℝ _) (j := .id ℝ _) denseRange_id (hF s'') fun p J => ?_
    have h4 := hΨs.ae_fderiv_apply_eq hπ (hΨ.differentiable (by simp) x) hx' (hL s'') (p, J)
    have h5 := hr s'' ((fderiv ℝ Ψ x (p, J)).1 - (L s'' (p, J)).1) ?_
    · convert h5 using 1
      exact Prod.ext rfl (sub_eq_zero.2 h4.2)
    · filter_upwards [h4.1, Lp.coeFn_sub (fderiv ℝ Ψ x (p, J)).1 (L s'' (p, J)).1] with q h6 h7
      rw [h7, Pi.sub_apply, map_sub, map_sub, h6, sub_self]

end FurtherProofs.InstantonKnot.Problem
