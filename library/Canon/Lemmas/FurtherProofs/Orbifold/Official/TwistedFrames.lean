/-
Smooth frames in the charts of a bifold at points with twisted fibres.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ChartMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ChartFrames

/-!
# Smooth frames at points with twisted fibres

At a point of a bifold with a stabiliser of order two, let the isotropy act on the fibre of a
bundle.  Then the stabiliser acts on the smooth frames of the chart.

## Main result

* `FurtherProofs.Orbifold.Official.IsChartFrame.ne_one_of_isTwistedAt`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)
open GaugeAnalysis.BifoldConnection (dense_setOf_isFree)
open FurtherProofs.InstantonKnot.Official (exists_contDiff_quaternionTurn isRotation_imTurn
  quaternionTurn quaternionTurn_imTurn quaternionTurn_mul_apply quaternionTurn_one)
open FurtherProofs.Orbifold.OrbifoldSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
  {T : MetricFrame 𝓘(ℝ, Coord n) (Bifold A) n} {F : QuaternionBundle T} {i : A.Index}
  {V : Coord n → End3} {x : Coord n} {s : Fin n → ℤˣ}

/-- A move which keeps the point over `x` and no regular point near it is the sign change `s`. -/
private theorem eventually_move_eq
    (hs' : ∀ s' ∈ signGroup (A.axes i), signAct s' x = x → s' = 1 ∨ s' = s)
    {m : Move 𝓘(ℝ, Coord n) (Bifold A)} (hm : chosen i x ∈ (move m).source)
    (hmx : move m (chosen i x) = chosen i x)
    (hne : ∀ᶠ y in 𝓝 (chosen i x), y ∈ regular → move m y ≠ y)
    {e : OpenPartialHomeomorph (Coord n) (Over A)} (hxe : x ∈ e.source) (hex : e x = chosen i x)
    (he : ∀ y ∈ e.source, y ∈ A.domain i ∧ (proj (e y) : Bifold A) = A.chart i y ∧
      (IsFree (A.axes i) y → e y ∈ regular)) :
    ∀ᶠ y in 𝓝 x, IsFree (A.axes i) y → move m (e y) = e (signAct s y) := by
  have h1 : Tendsto e (𝓝 x) (𝓝 (chosen i x)) := hex ▸ e.continuousAt hxe
  have h2 : Tendsto (move m) (𝓝 (chosen i x)) (𝓝 (chosen i x)) := by
    simpa only [ContinuousAt, hmx] using (move m).continuousAt hm
  have hxt : chosen i x ∈ e.target := hex ▸ e.map_source hxe
  have h3 : Tendsto (fun y => e.symm (move m (e y))) (𝓝 x) (𝓝 x) := by
    have h3 := e.symm.continuousAt hxt
    rw [ContinuousAt, ← hex, e.left_inv hxe, hex] at h3
    exact h3.comp (h2.comp h1)
  have h4 : ∀ᶠ y in 𝓝 x, ∀ s' : Fin n → ℤˣ,
      e.symm (move m (e y)) = signAct s' y → signAct s' x = x := eventually_all.2 fun s' => by
    by_cases hs : signAct s' x = x
    · exact .of_forall fun _ _ => hs
    · filter_upwards [(h3.prodMk_nhds ((contDiff_signAct s').continuous.tendsto x)).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds (Ne.symm hs))] with y hy h using absurd h hy
  filter_upwards [h4, h1.eventually hne, e.open_source.mem_nhds hxe,
    h1.eventually ((move m).open_source.mem_nhds hm),
    (h2.comp h1).eventually (e.open_target.mem_nhds hxt)] with y hy hy1 hy2 hy3 hy4 hf
  replace hy4 : move m (e y) ∈ e.target := hy4
  obtain ⟨h5, h6, h7⟩ := he y hy2
  obtain ⟨h8, h9, -⟩ := he _ (e.map_target hy4)
  rw [e.right_inv hy4, proj_move _ hy3, h6] at h9
  obtain ⟨s', hs1, hs2⟩ := (A.chart_eq_iff i y h5 _ h8).1 h9
  rw [← e.right_inv hy4, hs2]
  obtain rfl | rfl := hs' s' hs1 (hy s' hs2)
  · refine absurd ?_ (hy1 (h7 hf))
    rw [← e.right_inv hy4, hs2, FlatModel.signAct_one]
  · rfl

/-- **Stabilisers of order two** act on twisted fibres, in smooth frames. -/
theorem IsChartFrame.ne_one_of_isTwistedAt (h : IsChartFrame F i V) (hx : x ∈ A.domain i)
    (hs : s ∈ signGroup (A.axes i)) (hsx : signAct s x = x)
    (hs' : ∀ s' ∈ signGroup (A.axes i), signAct s' x = x → s' = 1 ∨ s' = s)
    (ht : F.IsTwistedAt (A.chart i x)) {U : Set (Coord n)} {k : Coord n → End3} (hU : IsOpen U)
    (hxU : x ∈ U) (hk : ContinuousOn k U)
    (he : ∀ y ∈ U, A.IsRegularPoint i y → k y * V y = V (signAct s y)) : k x ≠ 1 := by
  intro hk1
  obtain ⟨m, P, C, hP⟩ := QuaternionBundle.exists_isTwistedFrame ht
  obtain ⟨q, hq⟩ := hP.exists_ne
  obtain ⟨e, hie, hxe, hex, hl, hee⟩ := exists_chosenChart hx
  let l := T.cover.index (chosen i x)
  have hO : IsOpen (e.source ∩ e ⁻¹' T.cover.source l) :=
    e.isOpen_inter_preimage (T.cover.isOpen_source l)
  have hxO : x ∈ e.source ∩ e ⁻¹' T.cover.source l :=
    ⟨hxe, by rw [mem_preimage, hex]; exact T.cover.mem_source_index _⟩
  obtain ⟨c, hc, hcr, hcV⟩ := exists_smoothFactor (isRotation_gaugeAlong F l (chosen i x).index
    (toChosen i x)) h.isRotation (dense_setOf_isFree (A.axes i)) hO fun y hy =>
      h.isSmoothChange hl hy.1 (by rw [← hee y]; exact hy.2)
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
  -- the frames `V` and `P`
  let D (y : Coord n) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    ((P (e y)).symm.trans (F.cover.turn l (e y))).trans (quaternionTurn (c y))
  have hD (q : ℍ[ℝ]) : ContinuousAt (fun y => D y q) x := by
    have h1 : F.cover.IsSmoothAt (fun z => (P z).symm q) (e x) := by
      rw [hex]
      exact (hP.isSmoothAt_iff.self_of_nhds _).2 ((contMDiffAt_const (c := q)).congr_of_eventuallyEq
        (.of_forall fun z => (P z).apply_symm_apply q))
    have h2 : ContinuousAt (fun y => F.cover.turn l (e y) ((P (e y)).symm q)) x :=
      ContinuousAt.comp (f := e) (ContMDiffAt.continuousAt
        ((InstantonKnot.MetricBundle.isSmoothAt_iff hxO.2).1 h1)) (e.continuousAt hxe)
    refine ((hΛ.continuous.continuousAt.comp (hc.continuousOn.continuousAt
      (hO.mem_nhds hxO))).clm_apply h2).congr (.of_forall fun y => hΛ' _ (hcr y) _)
  have hDV {y : Coord n} (hy : y ∈ e.source ∩ e ⁻¹' T.cover.source l) (hf : IsFree (A.axes i) y)
      (p : ℍ[ℝ]) : quaternionTurn (V y) p = D y (P (e y) p) := by
    have h1 : (P (e y)).symm (P (e y) p) = p := (P (e y)).symm_apply_apply p
    have h2 := hcV y ⟨hy, hf⟩
    rw [gaugeAlong, ← hee y] at h2
    show _ = quaternionTurn (c y) (F.cover.turn l (e y) ((P (e y)).symm (P (e y) p)))
    rw [h1, ← h2, quaternionTurn_mul_apply (hcr y) (isRotation_imTurn (F.turn_mul l _)),
      quaternionTurn_imTurn (F.turn_mul l _)]
  have hreg {y : Coord n} (hy : y ∈ e.source) (hf : IsFree (A.axes i) y) : e y ∈ regular :=
    hie.mem_regular hy (hl.2.1 hy) hf
  have hs1 : Tendsto (signAct s) (𝓝 x) (𝓝 x) := by
    simpa only [hsx] using (contDiff_signAct s).continuous.tendsto x
  have hsf {y : Coord n} (hy : y ∈ A.domain i) (hf : IsFree (A.axes i) y) :
      IsFree (A.axes i) (signAct s y) := by_contra fun h1 => (A.chart_mem_iff i y hy).1
    (((A.chart_eq_iff i y hy _ (A.stable_domain i s hs hy)).2 ⟨s, hs, rfl⟩) ▸
      (A.chart_mem_iff i _ (A.stable_domain i s hs hy)).2 h1) hf
  have key : ∀ᶠ y in 𝓝[{y | IsFree (A.axes i) y}] x, D (signAct s y) (C q) = Λ (k y) (D y q) := by
    have h1 := eventually_move_eq hs' hP.lift_mem_source hP.move_lift hP.move_ne hxe hex
      fun y hy => ⟨hl.2.1 hy, hie.proj_apply hy, hreg hy⟩
    have h2 : ∀ᶠ z in 𝓝 (e x), z ∈ regular → ∀ q, P (move m z) q = C (P z q) := by
      rw [hex]
      exact hP.apply_move
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds
      ((e.continuousAt hxe).eventually h2), nhdsWithin_le_nhds (hO.mem_nhds hxO),
      nhdsWithin_le_nhds (hs1.eventually (hO.mem_nhds hxO)), nhdsWithin_le_nhds (hU.mem_nhds hxU)]
      with y hf h1 h2 h3 h4 h5
    have hd := hl.2.1 h3.1
    obtain ⟨p, rfl⟩ : ∃ p, P (e y) p = q := (P (e y)).surjective q
    have h6 := he y h5 ⟨hd, hf⟩
    have h7 : k y = V (signAct s y) * star (V y) := by
      rw [← h6, mul_assoc, mul_star_of_isRotation (h.isRotation y), mul_one]
    replace h7 : IsRotation (k y) :=
      h7 ▸ isRotation_mul (h.isRotation _) (isRotation_star (h.isRotation y))
    rw [hΛ' _ h7, ← hDV h3 hf, ← quaternionTurn_mul_apply h7 (h.isRotation y), h6,
      hDV h4 (hsf hd hf), ← h1 hf, h2 (hreg h3.1 hf)]
  have := neBot_isFree (A.axes i) x
  have h1 := tendsto_nhds_unique_of_eventuallyEq
    (((hD (C q)).tendsto.comp (hsx.symm ▸ hs1)).mono_left nhdsWithin_le_nhds)
    (((hΛ.continuous.continuousAt.comp (hk.continuousAt (hU.mem_nhds hxU))).clm_apply
      (hD q)).tendsto.mono_left nhdsWithin_le_nhds) key
  rw [Function.comp_apply, hk1, hΛ' _ FlatModel.isRotation_one, quaternionTurn_one] at h1
  exact hq ((D x).injective h1)

end FurtherProofs.Orbifold.Official
