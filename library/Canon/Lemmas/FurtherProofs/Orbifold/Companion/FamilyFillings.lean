/-
Near solutions on a four-orbifold with ends whose energy concentrates at points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ParameterLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Equations
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.FilledPairs

/-!
# Fillings for families of equations

Near solutions on a four-orbifold with cylindrical ends, for parameters which converge, have energy
which concentrates at finitely many points.  There are two fillings for the equation of the limit
parameter: one near the points in a closed set `C`, where gauges extend, and one near the other
points.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsFilling.of_stretch`: fillings for another metric.
* `FurtherProofs.Orbifold.Family.IsAdapted.exists_isFilling`: the two fillings, and the sections
  which glue them.
-/

open scoped Manifold Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
  {ι : Type*} {l₀ : Λ} {Z : Λ → (M → FormSpace) → Φ} {S O D : Set M} {u : ι → M → ℍ[ℝ]} {b : ℝ≥0}

omit [T2Space M] in
/-- **Fillings for another metric.** -/
theorem QuaternionBundle.IsFilling.of_stretch {l : Filter ι} {A A' : ι → M → FormSpace}
    {G : T.Stretch} {K : Set M} (hK : IsCompact K) (hG : ∀ x ∉ K, G.toFun x = 1)
    {Ψ : (M → FormSpace) → M → FormSpace}
    (h : (F.stretch G).IsFilling Ψ l (fun n => G.components (A n)) S O u A') :
    F.IsFilling (fun A => Ψ (G.components A)) l A S O u fun n => G.inv.components (A' n) := by
  have hA (n : ι) : F.IsConnection (G.inv.components (A' n)) := by
    rw [← F.isConnection_components G, G.components_components_inv]
    exact h.isConnection n
  refine ⟨hA, fun {V} hV => (h.eventually hV).mono fun n hn x hx => ⟨(hn x hx).1, ?_⟩,
    fun {x} hx => ?_, fun {x} hx => ?_⟩
  · rw [← G.inv.componentMap_apply, (hn x hx).2, F.gaugeTransform_components G,
      G.inv.componentMap_apply, G.components_inv]
  · exact (isCalmAt_stretch_iff hA hK hG).1
      (by simpa only [G.components_components_inv] using h.isCalmAt hx)
  · obtain ⟨V, hV, hVp⟩ := h.exists_tendsto hx
    obtain ⟨v, -, -, hv⟩ := G.exists_volume_le hK hG
    refine ⟨V, hV, fun p hp => ?_⟩
    have h1 := ENNReal.Tendsto.const_mul (a := (v : ℝ≥0∞) ^ (1 / p).toReal) (hVp p hp)
      (.inr (by finiteness))
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    simp only [G.components_components_inv]
    exact (eLpNorm_mono_measure _ ((Measure.restrict_mono subset_rfl hv).trans_eq
      (Measure.restrict_smul _ _ _))).trans (eLpNorm_smul_measure_le _ _ _ _)

variable [SigmaCompactSpace M] {l : Ultrafilter ι} {z : ι → Λ × (M → FormSpace)} {t : ι → ℝ}
  {C : Set M}

/-- **Fillings for a family of equations**, near the points of `S` in `C` and near the others.
One section glues all pairs, whatever part `O₂` of the second set and whatever hole `K` in it are
taken. -/
theorem Family.IsAdapted.exists_isFilling (hP : P.IsAdapted W) (hPC : P.IsWithin C)
    (hWC : ∀ x, 0 < W.time x → x ∈ C) (ht : Tendsto t l atTop)
    (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀)) (hz : ∀ n, F.IsConnection (z n).2) (hS : S.Finite)
    (hSC : ∀ x ∈ S ∩ C, F.HasOuterExtension x)
    (hSC' : (F.stretch (P.metric l₀)).CanBeFilled l
      (fun n => (P.metric l₀).components (z n).2) (S \ C))
    (h0 : ∀ V ∈ 𝓝ˢ (S \ C), ∀ᶠ n in l, ∀ x ∉ V, x ∉ D → W.time x < t n →
      (P.problem Z).equation (z n) x = 0)
    (hD : T.IsSmallOn b D l fun n => (P.problem Z).equation (z n))
    (hF : ∀ x ∉ S, F.IsCalmAt l (fun n => (z n).2) x)
    (hFS : ∀ x ∈ S, ∀ δ : ℝ, 0 < δ → ∃ V ∈ 𝓝 x, ∀ V' ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ V', ENNReal.ofReal (F.energyDensity (z n).2 y) ∂T.volume ≤ ENNReal.ofReal δ)
    (hO : IsOpen O) (hSO : S \ C ⊆ O) (hOC : Disjoint O C) :
    ∃ (O' : Set M) (u₁ u₂ : ι → M → ℍ[ℝ]) (A₁ A₂ : ι → M → FormSpace),
      (IsOpen O' ∧ S \ C ⊆ O' ∧ O' ⊆ O) ∧
      F.IsFilling (fun A => (P.problem Z).equation (l₀, A)) l (fun n => (z n).2) (S ∩ C) (S \ C)ᶜ
        u₁ A₁ ∧
      F.IsFilling (fun A => (P.problem Z).equation (l₀, A)) l (fun n => (z n).2) (S \ C) O' u₂ A₂ ∧
      ∀ K O₂ : Set M, IsClosed K → K ∈ 𝓝ˢ (S \ C) → IsOpen O₂ → K ⊆ O₂ → closure O₂ ⊆ O' →
        ∃ (v : M → ℍ[ℝ]) (g₁ g₂ : ι → M → ℍ[ℝ]), (∀ x ∈ Kᶜ ∩ O₂, F.IsSmoothAt v x ∧ ‖v x‖ = 1) ∧
          ∀ᶠ n in l, (∀ x ∈ Kᶜ, F.IsSmoothAt (g₁ n) x ∧ ‖g₁ n x‖ = 1) ∧
            (∀ x ∈ O₂, F.IsSmoothAt (g₂ n) x ∧ ‖g₂ n x‖ = 1) ∧
            ∀ x ∈ Kᶜ ∩ O₂, F.gaugeTransform (g₂ n) (A₂ n) x =
              F.gaugeTransform v (F.gaugeTransform (g₁ n) (A₁ n)) x := by
  have : LocallyCompactSpace M := locallyCompactSpace_quotient I M
  have hτ := W.isEndSystem.contMDiff.continuous
  have hG1 (x : M) (hx : x ∉ P.core) : (P.metric l₀).toFun x = 1 := P.metric_eq_one l₀ hx
  obtain ⟨R, hR, hG, Q, -, -, hQ, -⟩ := hP.exists_perturbation l₀ isCompact_empty
  have hQP (A : M → FormSpace) : Q.equation ((P.metric l₀).components A) =
      (P.problem Z).equation (l₀, A) := funext fun x => P.equation_components hQ A x
  have hA (n : ι) := (F.isConnection_components (P.metric l₀)).2 (hz n)
  -- the equation near a point
  have hsmall {x : M} (hx : x ∉ S \ C) :
      ∃ V ∈ 𝓝 x, T.IsSmallOn b V l fun n => (P.problem Z).equation (z n) := by
    obtain ⟨U, hU, B, hB, hUB⟩ := Filter.disjoint_iff.1 (disjoint_nhds_nhdsSet.2 fun h =>
      hx ((hS.subset sdiff_subset).isClosed.closure_eq ▸ h))
    refine ⟨U ∩ {y | W.time y < W.time x + 1}, inter_mem hU
      ((isOpen_lt hτ continuous_const).mem_nhds (lt_add_one (W.time x))), hD.of_eventually ?_⟩
    filter_upwards [h0 B hB, ht.eventually_ge_atTop (W.time x + 1)] with n hn h1 y hy
    exact (em' (y ∈ D)).imp (fun h => hn y (disjoint_left.1 hUB hy.1) h (lt_of_lt_of_le hy.2 h1))
      fun h => ⟨h, rfl⟩
  -- the connections for the metric of the limit
  have hcalm {x : M} (hx : x ∉ S) := (isCalmAt_stretch_iff hz P.isCompact_core hG1).2 (hF x hx)
  have herr {x : M} (hx : x ∉ S) := Family.exists_tendsto_eLpNorm_equation hQ hl hz
    (hsmall fun h => hx h.1) (hcalm hx)
  have hΛ (x : M) (hx : x ∈ S ∩ C) (ν : ℝ) (hν : 0 < ν) :=
    Family.exists_norm_selfDualCurvature_le hQ hl hz ((hsmall fun h => h.2 hx.2).imp
      fun V hV => ⟨hV.1, hV.2.norm_le⟩) hν
  -- the fillings
  have hS₁ := hS.subset (inter_subset_left (t := C))
  have hS₂ := hS.subset (sdiff_subset (t := C))
  obtain ⟨u₁, B₁, h₁⟩ := Q.exists_isFilling ht hA hS₁ (fun x hx => ⟨(hSC x hx).1, (hSC x hx).2⟩)
    hS₂.isClosed.isOpen_compl (fun x hx hx' => hx'.2 hx.2) (fun x hx ε hε =>
      exists_lintegral_sdiff_stretch_le hz P.isCompact_core hG1 (hFS x hx.1) hε) hΛ
    (fun x hx => hcalm fun h => hx.1 ⟨h, fun hxC => hx.2 ⟨h, hxC⟩⟩)
    fun x hx => herr fun h => hx.1 ⟨h, fun hxC => hx.2 ⟨h, hxC⟩⟩
  obtain ⟨O', u₂, B₂, hO', hSO', hOO', h₂⟩ := hSC'.exists_isFilling Q hA hS₂ hO hSO
    (fun A x hx => hQ ▸ hPC.term_eq_zero (disjoint_left.1 hOC hx) l₀ _)
    (fun x hx => hcalm fun h => hx.2 ⟨h, disjoint_left.1 hOC hx.1⟩)
    fun x hx => herr fun h => hx.2 ⟨h, disjoint_left.1 hOC hx.1⟩
  have h₁' := h₁.of_stretch P.isCompact_core hG1
  have h₂' := h₂.of_stretch P.isCompact_core hG1
  rw [funext hQP] at h₁' h₂'
  refine ⟨O', u₁, u₂, _, _, ⟨hO', hSO', hOO'⟩, h₁', h₂', fun K O₂ hK hSK hO₂ hKO hO₂' => ?_⟩
  have hOC' {x : M} (hx : x ∈ closure O₂) : x ∉ C := disjoint_left.1 hOC (hOO' (hO₂' hx))
  obtain ⟨v, hv, g₁, g₂, hg⟩ := h₁.exists_section (W.stretch hR hG) h₂ hK hSK hO₂ hKO
    (mem_of_superset (isClosed_closure.isOpen_compl.mem_nhdsSet.2 fun x hx h => hOC' h hx.2)
      (compl_subset_compl.2 subset_closure)) (compl_subset_compl.2 (subset_of_mem_nhdsSet hSK))
    (subset_closure.trans hO₂') fun x hx =>
      sub_nonpos.2 ((le_of_not_gt fun h => hOC' (subset_closure hx) (hWC x h)).trans hR)
  refine ⟨v, g₁, g₂, hv, hg.mono fun n hn => ⟨hn.1, hn.2.1, fun x hx => ?_⟩⟩
  have h3 := hn.2.2 x hx
  rw [← (P.metric l₀).components_components_inv (B₁ n),
    ← (P.metric l₀).components_components_inv (B₂ n), F.gaugeTransform_components,
    F.gaugeTransform_components, F.gaugeTransform_components] at h3
  exact (P.metric l₀).injective_componentMap ℍ[ℝ] x
    (by rwa [MetricFrame.Stretch.componentMap_apply, MetricFrame.Stretch.componentMap_apply])

end FurtherProofs.Orbifold
