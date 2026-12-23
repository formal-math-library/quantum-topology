/-
Isomorphisms of spin-c structures carry the signs at monopoles along.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.AtSolutions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TransportOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Gauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Regular

/-!
# Signs at monopoles for isomorphic spin-c structures

The linearised monopole equations are oriented by signs of classes of operators with limits.  If an
isomorphism of spin-c structures carries these signs along up to a common sign, then it does so for
the orientations at all monopoles.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.isTurned_signs`: the orientations at
  all monopoles.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

section Gauge

variable {Γ X 𝓛 Z E F Y Γ' X' 𝓛' Z' E' F' Y' : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Y] [Group Γ'] [MulAction Γ' X'] [TopologicalSpace Z'] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace Y']
  {a : Γ →* E ≃L[ℝ] E} {b : Γ →* F ≃L[ℝ] F} {K : 𝓛 → Set X} {D : Z → E →L[ℝ] F}
  {𝒟 : 𝓛 → Z → Set (E →L[ℝ] F)} {σ : 𝓛 → Z → BorderFunction E F} {A : Y → E →L[ℝ] F} {u : Y → X}
  {f : Y → Z} {a' : Γ' →* E' ≃L[ℝ] E'} {b' : Γ' →* F' ≃L[ℝ] F'} {K' : 𝓛' → Set X'}
  {D' : Z' → E' →L[ℝ] F'} {𝒟' : 𝓛' → Z' → Set (E' →L[ℝ] F')} {σ' : 𝓛' → Z' → BorderFunction E' F'}
  {A' : Y' → E' →L[ℝ] F'} {u' : Y' → X'} {f' : Y' → Z'} {c : E ≃L[ℝ] E'} {d : F ≃L[ℝ] F'}

/-- Isomorphisms which respect gauge transformations carry signs at fields along. -/
private theorem gaugeSign_carried (h : AreGaugeSigns a b K D 𝒟 σ)
    (h' : AreGaugeSigns a' b' K' D' 𝒟' σ') (hA : BelongsTo a b K 𝒟 A u f)
    (hA' : BelongsTo a' b' K' 𝒟' A' u' f') {y : Y} {y' : Y'} (hy : ∀ J, A' y' (c J) = d (A y J))
    {ε : ℤ} (hε : ∀ g s, g • u y ∈ K s → ∃ g' s', (∀ J, c (a g J) = a' g' (c J)) ∧
      (∀ w, d (b g w) = b' g' (d w)) ∧ g' • u' y' ∈ K' s' ∧
        IsMultiple ε (𝒟 s (f y)) (σ s (f y)) ((σ' s' (f' y')).carried c.symm d.symm))
    {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : corner S = A y)
    (hi : S.IsInvertible) :
    gaugeSign a' b' K' σ' (u' y') (f' y') (carried c d S) =
      ε * gaugeSign a b K σ (u y) (f y) S := by
  obtain ⟨g, s, hg⟩ := hA.exists_smul_mem y
  obtain ⟨g', s', hc, hd, hg', h0⟩ := hε g s hg
  have h1 := hA.mem hg
  have h2 := hA'.mem hg'
  rw [← Orientation.corner_carried_eq hy hS, ← corner_carried] at h2
  rw [← hS, ← corner_carried] at h1
  rw [h'.gaugeSign_eq hg' h2 (isInvertible_carried hi), h.gaugeSign_eq hg h1 hi,
    ← h0 _ h1 (isInvertible_carried hi)]
  refine congrArg (fun S => σ' s' (f' y') S) (ContinuousLinearMap.ext fun v => ?_)
  have h3 : c.symm ((a' g').symm v.1) = (a g).symm (c.symm v.1) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, ContinuousLinearEquiv.symm_apply_eq, ← hc]
    simp
  exact Prod.ext ((hd _).symm.trans (congrArg (fun w => d (b g (S (w, v.2)).1)) h3))
    (congrArg (fun w => (S (w, v.2)).2) h3)

end Gauge

namespace Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [MeasurableSpace M'] [BorelSpace M'] [BoundarylessManifold I' M']
  [SigmaCompactSpace M'] [T2Space M'] {T' : MetricFrame I' M' 4} {S' : SpincBundle T'}
  {S : SpincBundle T} {F : S'.Transport S} {κ : Type*} [Finite κ] {N : κ → SliceDatum} {ε : κ → ℝ}
  {W' : S'.Ends N ε} {W : S.Ends N ε} {η : ∀ k, (N k).Slice → Circle} {r r' : κ → ℕ}
  {d d' : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ o₀' : ∀ k, (N k).Signs}
  {𝒟 : (∀ k, (N k).Monopole) → T.Metric → Set (S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume)}
  {σ : (∀ k, (N k).Monopole) → T.Metric → BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)}
  {𝒟' : (∀ k, (N k).Monopole) → T'.Metric → Set (S'.pairs.jets →L[ℝ] Lp PairSpace 2 T'.volume)}
  {σ' : (∀ k, (N k).Monopole) → T'.Metric →
    BorderFunction S'.pairs.jets (Lp PairSpace 2 T'.volume)}
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P' : S'.Family Λ}
  {P : S.Family Λ}

/-- **The orientations at all monopoles** correspond to each other up to a sign if the signs of the
classes of operators do. -/
theorem IsFlat.isTurned_signs (h : F.IsFlat W' W η) (hσ : W.AreClassSigns r d o₀ 𝒟 σ)
    (hσ' : W'.AreClassSigns r' d' o₀' 𝒟' σ') (hN : ∀ k, (N k).IsRegular) (hP : P.IsCylindrical W)
    (hP' : P'.IsCylindrical W') (h0 : F.Carries P' P) {s : ℤ}
    (hs : ∀ B l, IsMultiple s (𝒟 B (hP.metricAt l)) (σ B (hP.metricAt l))
      ((σ' (fun k => h.turn k • B k) 1).carried h0.transfer.jets.symm (h0.transfer.values l).symm))
    (x : ∀ k, (N k).CriticalClass) :
    h0.transfer.isomorphism.IsTurned (hσ.signs hN hP x) (hσ'.signs hN hP' x) s := by
  intro z z' hf hz p q L hL hi
  have h2 : z'.1 = (z.1.1, F.carry z.1.2) := hz
  refine gaugeSign_carried hσ.areGaugeSigns hσ'.areGaugeSigns
    (W.belongsTo hN hP.hasEnds hP.continuous_metricAt (hσ.mem hP) x)
    (W'.belongsTo hN hP'.hasEnds hP'.continuous_metricAt (hσ'.mem hP') x) (y := z) (y' := z')
    (fun J => ?_) (fun g B hg => ⟨F.pullTurn g, fun k => h.turn k • B k, apply_turnJets
      h0.transfer.isJet_iff g, apply_turnLp (h0.transfer.coeFn_values z.1.1) g, ?_, ?_⟩) hL hi
  · rw [h2]
    exact h0.fieldOperator_carry hf z.1.1 J
  · show MonopoleKnot.turn (F.pullTurn g) z'.1.2 ∈ W'.near _
    rw [h2, ← F.carry_turn]
    exact h.carry_mem_near (isField_turn g hf).1 hg
  · have h3 : hP'.metricAt z'.1.1 = 1 := by
      rw [MetricFrame.Metric.mk.injEq]
      exact h0.metric_eq_one _
    rw [h3]
    exact hs B z.1.1

end Transport

end FurtherProofs.MonopoleKnot.SpincBundle
