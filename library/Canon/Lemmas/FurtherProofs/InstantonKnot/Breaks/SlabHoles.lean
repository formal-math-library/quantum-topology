/-
Equations which are switched off in a short part of an end have no solutions of smaller dimension.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.HoleDimensions
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LaterNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckTimes
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SlowMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Mul

/-!
# Ends which become longer

Some of the ends of a four-manifold become longer: the metric is changed in a short part of them.
On the way the perturbation of the equation is switched off in this part.  If it is short enough,
there are no solutions of smaller dimensions than for the given equation.

## Main result

* `FurtherProofs.InstantonKnot.Family.IsOver.exists_forall_slab`: the theorem.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace lateTime lateTime_of_ge lateTime_pos_iff)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The speeds on a neck depend smoothly on its length. -/
private theorem Slab.contDiff_slowness {r : ℝ} (S : Slab r) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => (S.left q.1).slowness q.2 := by
  refine ContDiff.inv ?_ fun q => ((S.left q.1).deriv_pos _).ne'
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => fderiv ℝ (S.flow q.1) q.2 :=
    ContDiff.fderiv (f := fun q t => S.flow q.1 t) (S.contDiff_flow.comp
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd (by simp)
  exact h1.clm_apply contDiff_const

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {η κ : Type*} [Finite η] [Finite κ]
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)} {s : M → ℝ}

omit [J.Boundaryless] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] [Finite η] [Finite κ] in
/-- Where the time on some of the ends is positive it is the time on all ends, up to a constant. -/
private theorem IsEndTime.time_eq (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s) {x : M}
    (hx : 0 < s x) : W.time x = s x + 3 := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (by_contra fun h => by linarith [hs.eq_neg_one x h])
  have h1 := hs.eq_of_mem (f := Sum.inl) hk
  rw [h1, lateTime_pos_iff] at hx
  rw [h1, lateTime_of_ge hx.le]
  ring

variable [∀ k, ConnectedSpace (Sum.elim K N k).Slice] {Q : Perturbation F} {P : Family F Unit}
  {m : ℤ} {b : ℝ}

/-- **Ends which become longer.** -/
theorem Family.IsOver.exists_forall_slab (hP : P.IsOver W Q)
    (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s) (hQ : ∀ x ∈ Q.support, b ≤ W.time x)
    (hP1 : ∀ x, 0 < s x → (P.metric ()).toFun x = 1) (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hN : ∀ k, (Sum.elim K N k).IsMorse)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hm : P.HasDimensionsFrom W univ m) : ∃ δ > 0, ∀ {u v : ℝ} {ρ : ℝ → ℝ}, 0 < u → v + 3 < b →
      v - u ≤ δ → ContDiff ℝ ∞ ρ → (∀ t, ρ t ∈ Icc (0 : ℝ) 1) → (∀ t ∉ Icc u v, ρ t = 0) →
      ∀ {r : ℝ} (S : Slab r), (∀ t ∈ Icc S.lower S.upper, ρ =ᶠ[𝓝 t] 1) → ∃ δ' > 0,
        ∀ {c ℓ : ℝ → ℝ}, ContDiff ℝ ∞ c → ContDiff ℝ ∞ ℓ → (∀ t, c t ∈ Icc (0 : ℝ) 1) →
        (∀ t, ℓ t ∈ Icc (0 : ℝ) δ') → (∀ t, c =ᶠ[𝓝 t] 1 ∨ ℓ =ᶠ[𝓝 t] fun _ => ℓ t) →
        ∃ R : Family F ℝ, R.IsOver W Q ∧ (∀ t, R.metric t = hs.toIsNeckTime.slowed
          (S.left (ℓ t)).contDiff_slowness (S.left (ℓ t)).slowness_pos * P.metric ()) ∧
          (∀ t A x, R.term t A x = P.term () A x - c t • ρ (s x) • P.term () A x) ∧
          R.HasDimensionsFrom W {t | ℓ t = 0 ∨ c t = 1} (m + 1) := by
  have hsc : Continuous s := hs.contMDiff.continuous
  obtain ⟨δ, hδ, h⟩ := hP.exists_forall_hasDimensionsFrom hE hE' hN hW hm
    (W.isEndSystem.isCompact_le b)
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_volume_Icc_le
  refine ⟨δ / (C + 1), by positivity, fun {u v ρ} hu hv huv hρ hρ01 hρ0 r S hρS => ?_⟩
  -- the hole
  have h1 : tsupport (ρ ∘ s) ⊆ s ⁻¹' Icc u v :=
    closure_minimal (fun x hx => by_contra fun h => hx (hρ0 _ h)) (isClosed_Icc.preimage hsc)
  have h2 {x : M} (hx : x ∈ s ⁻¹' Icc u v) : W.time x = s x + 3 := hs.time_eq (hu.trans_le hx.1)
  have h3 : T.volume (tsupport (ρ ∘ s)) ≤ ENNReal.ofReal δ := by
    refine (measure_mono fun x hx => ?_).trans ((hC (u + 3) (v + 3)).trans ?_)
    · have h4 := h1 hx
      rw [mem_ofPred_eq, h2 h4]
      exact ⟨by linarith [h4.1], by linarith [h4.1], by linarith [h4.2]⟩
    · rw [add_sub_add_right_eq_sub, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 := (le_div_iff₀ (by positivity)).1 huv
      nlinarith
  have h4 : tsupport (ρ ∘ s) ⊆ {x | W.time x ≤ b} := fun x hx =>
    (h2 (h1 hx)).trans_le (by linarith [(h1 hx).2])
  have h5 : Disjoint (tsupport (ρ ∘ s)) Q.support := disjoint_left.2 fun x hx hxQ => by
    linarith [hQ x hxQ, h2 (h1 hx), (h1 hx).2]
  have hχ : ContMDiff I 𝓘(ℝ) ∞ (ρ ∘ s) := hρ.contMDiff.comp hs.contMDiff
  have hχc : HasCompactSupport (ρ ∘ s) :=
    (W.isEndSystem.isCompact_le b).of_isClosed_subset (isClosed_tsupport _) h4
  -- the part of the ends which becomes longer
  set D : Set M := s ⁻¹' Icc S.lower S.upper with hD
  have h6 {x : M} (hx : x ∈ D) : 0 < s x := by
    by_contra h7
    have h8 := (hρS _ hx).self_of_nhds
    rw [hρ0 _ fun h => h7 (hu.trans_le h.1)] at h8
    exact zero_ne_one h8
  have hDc : IsCompact D := hχc.isCompact.of_isClosed_subset (isClosed_Icc.preimage hsc)
    fun x hx => subset_tsupport _ (by simp [(hρS _ hx).self_of_nhds])
  have hχD (x : M) (hx : x ∈ D) : ρ ∘ s =ᶠ[𝓝 x] 1 := hsc.continuousAt.eventually (hρS _ hx)
  let G (l : ℝ) : T.Stretch := hs.toIsNeckTime.slowed (S.left l).contDiff_slowness
    (S.left l).slowness_pos * P.metric ()
  have hG : MetricFrame.IsSmoothFamily G := (hs.toIsNeckTime.isSmoothFamily_slowed
    S.contDiff_slowness _ _).mul (MetricFrame.isSmoothFamily_const _)
  have hG1 {l : ℝ} (hl : 0 ≤ l) (x : M) (hx : x ∉ D) : (G l).toFun x = (P.metric ()).toFun x := by
    rw [MetricFrame.Stretch.mul_toFun, MetricFrame.IsNeckTime.slowed_eq_one, one_mul]
    exact S.slowness_eq_one hl fun h => hx ⟨h.1.le, h.2.le⟩
  have hGp {l : ℝ} (hl : 0 ≤ l) (x : M) : ((G l).toFun x).PosDef := by
    by_cases hx : x ∈ D
    · rw [MetricFrame.Stretch.mul_toFun, hP1 x (h6 hx), mul_one]
      exact MetricFrame.IsNeckTime.posDef_slowed ..
    · exact hG1 hl x hx ▸ hP.posDef () x
  have hG0 : G 0 = P.metric () := MetricFrame.Stretch.ext <| funext fun x => by
    rw [MetricFrame.Stretch.mul_toFun, MetricFrame.IsNeckTime.slowed_eq_one, one_mul]
    rw [TimeChange.slowness, show (S.left 0).toFun = id from funext S.flow_zero, deriv_id, inv_one]
  obtain ⟨δ', hδ', h7⟩ := h (ρ ∘ s) hχ (fun x => hρ01 _) h4 h3 h5 (S := D) (G := fun l => G (l ^ 2))
    hDc hχD (hG.comp (contDiff_id.pow 2)) (fun l => hGp (sq_nonneg l)) (fun l => hG1 (sq_nonneg l))
      (by simpa using hG0)
  refine ⟨δ' ^ 2, by positivity, fun {c ℓ} hc hℓ hc01 hℓδ hcℓ => ?_⟩
  obtain ⟨R, hR, h8⟩ := hP.exists_hole (G := fun t => G (ℓ t)) hDc (hG.comp hℓ)
    (fun t => hGp (hℓδ t).1) (fun t => hG1 (hℓδ t).1) hχ hχc hχD h5 hc fun t =>
      (hcℓ t).imp_right fun h => h.mono fun t' ht' => congrArg G ht'
  refine ⟨R, hR, fun t => (h8 t).1, fun t => (h8 t).2, fun x d z hz hzU => ?_⟩
  refine h7 R z.1 (c z.1) (√(ℓ z.1)) hR (hc01 _) ?_ ?_ ?_ (fun A _ => (h8 _).2 A) z hz rfl
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.2 ⟨hδ'.le, (hℓδ _).2⟩
  · exact hzU.imp_left fun h => by rw [h, Real.sqrt_zero]
  · rw [(h8 _).1, Real.sq_sqrt (hℓδ _).1]

end FurtherProofs.InstantonKnot
