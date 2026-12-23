/-
The charge of connections with trivial torus ends on a half of a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.ClassOfCharge
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Zeros
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.EvenCharge
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TrivialEnds
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Truncate

/-!
# The charge and the limit on the neck

On a half of a twisted space let a connection of finite energy tend to the trivial connection of the
covering on the torus ends and to a flat connection on the neck.  Then its charge is the value of
the Chern-Simons function at this limit, up to multiples of four.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_charge_eq_chernSimons_add`
-/

open scoped Manifold ContDiff ENNReal Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

open InstantonFloer.Closed (OrientedFrame chernSimons starCurvature chernSimons_gaugeTransform)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {β : Fin 3 → N → ℍ[ℝ]} [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [MulAction (Fin 2 → ℤˣ) N] {R : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  (L : TwistedHalf f.toFun R c) [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {A : Fin 4 → L.toPiece → ℍ[ℝ]}

/-- A connection which is flat on the neck and zero elsewhere. -/
theorem exists_charge_eq_chernSimons (ht : IsTwist f.toFun pairTwist)
    (hβ : IsConnection (𝓡 3) pairTwist β) (hβ0 : starCurvature f β = 0) :
    ∃ B, IsConnection (𝓡 4) pairTwist B ∧
      Integrable (energyDensity L.toPiece.isLocalFrameOn B) (frameVolume L.toPiece.frame) ∧
      (∀ x, L.neckTime x ≤ 2 → ∀ i, B i x = 0) ∧ (∀ x, 3 ≤ L.neckTime x → ∀ i,
        B i x = ∑ l : Fin 3, R (L.neck.symm x).2 l.succ i • β l (L.neck.symm x).2) ∧
      charge L.toPiece.isLocalFrameOn B = chernSimons f β := by
  have he := L.toPiece.isLocalFrameOn
  have ht' := L.toPiece.isTwist
  have hN := L.isProductEnd
  have hs := L.isNeckTimeFunction
  have hsc := L.continuous_neckTime
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨X, hX, hXβ⟩ := hN.isProductPart.exists_isConnection he ht' ht hsc isOpen_Ioi
    (isClosed_Ici (a := (1 : ℝ))) (Ici_subset_Ioi.2 one_pos) hβ
  have h0 : IsConnection (𝓡 4) pairTwist (0 : Fin 4 → L.toPiece → ℍ[ℝ]) := isConnection_zero _
  have hB := isConnection_truncate hs hX h0 2
  set B := truncate L.neckTime 2 X 0
  have hB1 : ∀ x, L.neckTime x ≤ 2 → ∀ i, B i x = 0 := fun x hx i => truncate_eq_left X 0 hx i
  have hB2 : ∀ x, 3 ≤ L.neckTime x → ∀ i,
      B i x = ∑ l : Fin 3, R (L.neck.symm x).2 l.succ i • β l (L.neck.symm x).2 := fun x hx i => by
    have hx0 : 0 < L.neckTime x := by linarith
    have h1 := L.neck.right_inv (hN.target_eq ▸ hx0 : x ∈ L.neck.target)
    have h2 := hN.isProductPart.apply_eq_of_isConstantAt (hXβ (L.neckTime x)
      (show 1 ≤ L.neckTime x by linarith)) (L.neck.symm x).2 i
    rw [← hN.fst_symm hx0, h1] at h2
    exact (truncate_eq_right X 0 (by linarith) i).trans h2
  have hc {r : ℝ} (hr : 0 < r) : IsCompact {x | r ≤ L.neckTime x ∧ L.neckTime x ≤ 3} := by
    refine (L.isCompact_le 3).of_isClosed_subset ((isClosed_le continuous_const hsc).inter
      (isClosed_le hsc continuous_const)) fun x ⟨h3, h4⟩ => ⟨?_, h4⟩
    rw [L.time_eq_of_neckTime x (hr.trans_le h3)]
    norm_num
  have hE : Integrable (energyDensity he B) (frameVolume L.toPiece.frame) := by
    have h1 : ∀ x, L.neckTime x < 2 → energyDensity he B x = 0 := fun x hx => by
      have h2 : ∀ i, B i =ᶠ[𝓝 x] (0 : Fin 4 → L.toPiece → ℍ[ℝ]) i := fun i => by
        filter_upwards [(isOpen_lt hsc continuous_const).mem_nhds hx] with y hy
          using hB1 y (le_of_lt hy) i
      simp [energyDensity, curvature_congr he h2, curvature_zero]
    have h2 : ∀ x, 3 < L.neckTime x → energyDensity he B x = 0 := fun x hx => by
      have h3 : ∀ i, B i =ᶠ[𝓝 x] X i := fun i => by
        filter_upwards [(isOpen_lt continuous_const hsc).mem_nhds hx] with y hy
          using truncate_eq_right X 0 (by linarith [show 3 < L.neckTime y from hy]) i
      obtain ⟨y, hy⟩ := hN.exists_eq (x := x) (by linarith)
      have h4 := curvature_productForm_of_isConstantAt f.isFrame (fun i => (hβ i).1) hXβ
        (show 1 < L.neckTime x by linarith) y
      have h5 : ∀ i : Fin 3, curvature f.isFrame β (i + 1) (i + 2) y = 0 := fun i =>
        congrFun (congrFun hβ0 i) y
      have h6 : energyDensity he B x = energyDensity he X x := by
        simp only [energyDensity, curvature_congr he h3]
      rw [h6, ← hy, ← hN.energyDensity_productForm f.isFrame he (p := (L.neckTime x, y))
        (show 0 < L.neckTime x by linarith) fun i => (hX i).1.mdifferentiable (by simp) _]
      simp [energyDensity, h4, h5]
    refine (hB.continuous_energyDensity.continuousOn.integrableOn_compact
      (hc two_pos)).integrable_of_forall_notMem_eq_zero fun x hx => ?_
    rcases lt_or_ge (L.neckTime x) 2 with h4 | h4
    · exact h1 x h4
    · exact h2 x (not_le.1 fun h5 => hx ⟨h4, h5⟩)
  refine ⟨B, hB, hE, hB1, hB2, ?_⟩
  -- the charge
  have hlim : HasExpLimit L.neckTime R L.neck B β := by
    have h2 : ContinuousOn (fun x => (L.neck.symm x).2) {x | 1 ≤ L.neckTime x} :=
      continuous_snd.comp_continuousOn (L.neck.continuousOn_symm.mono fun x hx =>
        hN.target_eq.superset (show 0 < L.neckTime x from one_pos.trans_le hx))
    obtain ⟨C, hC⟩ := (hc one_pos).exists_bound_of_continuousOn (f := fun x => fun i => B i x -
      ∑ l : Fin 3, R (L.neck.symm x).2 l.succ i • β l (L.neck.symm x).2)
      (continuousOn_pi.2 fun i => (hB i).1.continuous.continuousOn.sub (continuousOn_finsetSum _
        fun l _ => (((hN.contMDiff_turn _ _).continuous.smul (hβ l).1.continuous).comp_continuousOn
          h2).mono fun x hx => hx.1))
    refine ⟨1, one_pos, max C 0 * Real.exp 3, fun x hx i => ?_⟩
    rcases le_or_gt (L.neckTime x) 3 with h3 | h3
    · have h4 := (norm_le_pi_norm _ i).trans (hC x ⟨hx, h3⟩)
      rw [mul_assoc, ← Real.exp_add]
      exact (h4.trans (le_max_left _ _)).trans (le_mul_of_one_le_right (le_max_right _ _)
        (Real.one_le_exp (by linarith)))
    · rw [hB2 x h3.le i, sub_self, norm_zero]
      positivity
  have h2 := fun p (hp : p ∈ ({2, 4} : Set ℝ≥0∞)) => hlim.memLp hN f.isFrame he hsc
    (fun i => (hB i).1.continuous) (fun i => (hβ i).1.continuous) hp
  rw [chernSimons_eq_of_starCurvature_eq_zero (fun i => (hβ i).2.1) hβ0]
  rcases L.card.eq_zero_or_pos with h | h
  · exact hN.charge_eq f.isFrame he (L.isExhaustion_neckTime h) (fun i => (hB i).1)
      (fun i => (hB i).2.1) hE (fun i => (hβ i).1.continuous) (fun i => (hβ i).2.1)
      (h2 2 (by simp)) (h2 4 (by simp))
  · have : Nonempty (Fin L.card) := ⟨0, h⟩
    obtain ⟨j, hj, -⟩ := TorusSlices.exists_isProductEnd he L.isTorusTime
    obtain ⟨o₂, f₂, hf₂⟩ := exists_orientedFrame (TorusSlices.isLocalFrameOn_frame (Φ := L.ends))
    rw [← hf₂] at hj
    refine (L.isTimeUnion.symm.charge_eq hN hj f.isFrame f₂.isFrame he L.isExhaustion
      hsc L.contMDiff_time.continuous (fun i => (hB i).1) (fun i => (hB i).2.1) hE
      (fun i => (hβ i).1.continuous) (β₂ := 0) (fun i => continuous_const) (fun i => (hβ i).2.1)
      (fun i y => rfl) h2 fun p hp i => ?_).trans ?_
    · refine (memLp_congr_ae (ae_restrict_of_forall_mem (measurableSet_le measurable_const
        L.contMDiff_time.continuous.measurable) fun x hx => ?_)).2 MemLp.zero
      rw [hB1 x (by rw [L.neckTime_eq_of_time x (one_pos.trans_le hx)]; norm_num) i]
      simp
    · simp

/-- **The charge of a connection with trivial torus ends** is the value of the Chern-Simons function
at the flat limit on the neck, up to multiples of four. -/
theorem exists_charge_eq_chernSimons_add (ht : IsTwist f.toFun pairTwist)
    (hA : IsConnection (𝓡 4) pairTwist A)
    (hE : Integrable (energyDensity L.toPiece.isLocalFrameOn A) (frameVolume L.toPiece.frame))
    (hA0 : HasTrivialEnds L.toPiece.frame pairTwist L.time A)
    (hβ : IsConnection (𝓡 3) pairTwist β) (hβ0 : starCurvature f β = 0)
    (hlim : ∃ u ∈ gaugeGroup (𝓡 3) pairTwist, ∃ g ∈ gaugeGroup (𝓡 4) pairTwist,
      (∀ x, L.neckTime x ≤ 0 → g x = 1) ∧ HasExpLimit L.neckTime R L.neck
        (gaugeTransform L.toPiece.frame g A) (gaugeTransform f.toFun u β)) :
    ∃ m : ℤ, charge L.toPiece.isLocalFrameOn A = chernSimons f β + 4 * m := by
  have he := L.toPiece.isLocalFrameOn
  have ht' := L.toPiece.isTwist
  have hN := L.isProductEnd
  have hsc := L.continuous_neckTime
  have htc := L.contMDiff_time.continuous
  obtain ⟨u, hu, g, hg, -, hlim⟩ := hlim
  obtain ⟨w, r, hw, hw2, C, hwC⟩ := hA0
  have hβ' := hβ.gaugeTransform ht f.isFrame hu
  have hβ0' : starCurvature f (gaugeTransform f.toFun u β) = 0 := funext fun i => funext fun y => by
    refine (InstantonFloer.Closed.starCurvature_gaugeTransform f ⟨hu.1, hu.2.1⟩
      (fun l => ⟨(hβ l).1, (hβ l).2.1⟩) i y).trans ?_
    rw [hβ0, Pi.zero_apply, Pi.zero_apply, mul_zero, zero_mul]
  obtain ⟨B, hB, hEB, hB1, hB2, hBc⟩ := L.exists_charge_eq_chernSimons ht hβ' hβ0'
  obtain ⟨k, hk⟩ := exists_gaugeDegree_eq_card_mul ht hu
  have hc : chernSimons f (gaugeTransform f.toFun u β) = chernSimons f β + 4 * k := by
    refine (chernSimons_gaugeTransform f hβ.closed (mem_closed_gaugeGroup hu)).trans ?_
    rw [hk]
    simp
  -- one function which brings the connection to its limits
  set T := max r 1
  have hTr : r ≤ T := le_max_left _ _
  have hT1 : 1 ≤ T := le_max_right _ _
  classical
  set z : L.toPiece → ℍ[ℝ] := fun x => if 0 < L.neckTime x then g x else w x
  have hz1 : ∀ x, 0 < L.neckTime x → z =ᶠ[𝓝 x] g := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const hsc).mem_nhds hx] with y hy using if_pos hy
  have hz2 : ∀ x, 0 < L.time x → z =ᶠ[𝓝 x] w := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const htc).mem_nhds hx] with y hy
    refine if_neg ?_
    rw [L.neckTime_eq_of_time y hy]
    norm_num
  have hor : ∀ x, T < L.endTime x → (0 < L.neckTime x ∧ T < L.neckTime x) ∨
      (0 < L.time x ∧ T < L.time x) := fun x hx => by
    rcases L.isTimeUnion.pos_or_pos x (hT1.trans_lt hx) with h | h
    · exact .inr ⟨h, hx.trans_eq (L.isTimeUnion.left x h)⟩
    · exact .inl ⟨h, hx.trans_eq (L.isTimeUnion.right x h)⟩
  obtain ⟨v, hv, hvt, hvz⟩ := exists_isTwisted_eq_of_lt (R := T) (u := z) ht'
    L.isExhaustion.contMDiff L.endTime_smul fun x hx => by
      rcases hor x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨hg.1.contMDiffAt.congr_of_eventuallyEq (hz1 x h1), fun γ => ?_⟩
        rw [(hz1 x h1).eq_of_nhds, (hz1 (γ • x) (by rwa [L.isNeckTimeFunction.smul])).eq_of_nhds,
          hg.2.2]
      · refine ⟨(hw x (hTr.trans_lt h2)).1.congr_of_eventuallyEq (hz2 x h1), fun γ => ?_⟩
        rw [(hz2 x h1).eq_of_nhds, (hz2 (γ • x) (by rwa [L.time_smul])).eq_of_nhds]
        exact (hw x (hTr.trans_lt h2)).2.2 γ
  have hK := L.isExhaustion.isCompact_le (T + 2)
  have hvz' : ∀ x ∉ {x | L.endTime x ≤ T + 2}, v =ᶠ[𝓝 x] z := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const L.isExhaustion.contMDiff.continuous).mem_nhds
      (show T + 2 < L.endTime x from not_le.1 hx)] with y hy using hvz y hy
  have hv1 : ∀ x ∉ {x | L.endTime x ≤ T + 2}, ‖v x‖ = 1 := fun x hx => by
    rw [(hvz' x hx).eq_of_nhds]
    rcases hor x (by linarith [show T + 2 < L.endTime x from not_le.1 hx]) with ⟨h1, -⟩ | ⟨h1, h2⟩
    · rw [(hz1 x h1).eq_of_nhds, hg.2.1]
    · rw [(hz2 x h1).eq_of_nhds, (hw x (hTr.trans_lt h2)).2.1]
  have hgt : ∀ x ∉ {x | L.endTime x ≤ T + 2}, ∀ i,
      gaugeTransform L.toPiece.frame (fun y => ‖v y‖⁻¹ • v y) A i x =
        gaugeTransform L.toPiece.frame z A i x := fun x hx i => gaugeTransform_congr (by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx, (hvz' x hx).eventuallyEq_nhds]
      with y hy hyz
    rw [hv1 y hy, inv_one, one_smul, hyz.eq_of_nhds]) i
  have hU : {x | L.endTime x ≤ T + 2}ᶜ = {x | T + 2 < L.neckTime x} ∪ {x | T + 2 < L.time x} := by
    ext x
    refine ⟨fun hx => ?_, fun hx h => ?_⟩
    · have hx : T + 2 < L.endTime x := not_le.1 hx
      rcases hor x (by linarith) with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact .inl (hx.trans_eq (L.isTimeUnion.right x h1))
      · exact .inr (hx.trans_eq (L.isTimeUnion.left x h1))
    · have h : L.endTime x ≤ T + 2 := h
      rcases hx with hx | hx
      · have hx : T + 2 < L.neckTime x := hx
        linarith [L.isTimeUnion.right x (by linarith)]
      · have hx : T + 2 < L.time x := hx
        linarith [L.isTimeUnion.left x (by linarith)]
  have hm1 : MeasurableSet {x | T + 2 < L.neckTime x} :=
    (isOpen_lt continuous_const hsc).measurableSet
  have hm2 : MeasurableSet {x | T + 2 < L.time x} := (isOpen_lt continuous_const htc).measurableSet
  have hmem : ∀ p ∈ ({2, 4} : Set ℝ≥0∞), ∀ i, MemLp (fun x =>
      gaugeTransform L.toPiece.frame (fun y => ‖v y‖⁻¹ • v y) A i x - B i x) p
        ((frameVolume L.toPiece.frame).restrict {x | L.endTime x ≤ T + 2}ᶜ) := fun p hp i => by
    rw [hU, ← memLp_indicator_iff_restrict (hm1.union hm2), indicator_union_of_disjoint
      (disjoint_left.2 fun x h1 h2 => by
        have h3 := L.time_eq_of_neckTime x (by linarith [show T + 2 < L.neckTime x from h1])
        linarith [show T + 2 < L.time x from h2])]
    refine ((memLp_indicator_iff_restrict hm1).2 ?_).add ((memLp_indicator_iff_restrict hm2).2 ?_)
    · refine (memLp_congr_ae (ae_restrict_of_forall_mem hm1 fun x hx => ?_)).2
        ((hlim.memLp hN f.isFrame he hsc (fun i => (hA.gaugeTransform ht' he hg i).1.continuous)
          (fun i => (hβ' i).1.continuous) hp i).mono_measure (Measure.restrict_mono (fun x hx => ?_)
            le_rfl))
      · have hx' : T + 2 < L.neckTime x := hx
        rw [hgt x (hU.superset (.inl hx)), hB2 x (by linarith), gaugeTransform_congr
          (hz1 x (by linarith))]
      · have hx' : T + 2 < L.neckTime x := hx
        exact (show 1 ≤ L.neckTime x by linarith)
    · have h2 := hw2.mono_measure (Measure.restrict_mono (s := {x | T + 2 < L.time x})
        (fun x (hx : T + 2 < L.time x) => show r < L.time x by linarith) le_rfl)
      have h3 : MemLp (toForm (gaugeTransform L.toPiece.frame w A)) p
          ((frameVolume L.toPiece.frame).restrict {x | T + 2 < L.time x}) := by
        rcases hp with rfl | rfl
        · exact h2
        · exact memLp_four_of_norm_le h2 (ae_restrict_of_forall_mem hm2 fun x hx =>
            hwC x (by linarith [show T + 2 < L.time x from hx]))
      refine (memLp_congr_ae (ae_restrict_of_forall_mem hm2 fun x hx => ?_)).2
        (memLp_piLp_iff.1 h3 i)
      have hx' : T + 2 < L.time x := hx
      rw [hgt x (hU.superset (.inr hx)), hB1 x (by
        rw [L.neckTime_eq_of_time x (by linarith)]; norm_num), gaugeTransform_congr
          (hz2 x (by linarith)), sub_zero]
      rfl
  obtain ⟨m, hm⟩ := exists_charge_sub_charge_eq_card_mul he ht' L.isExhaustion
    (fun i => (hA i).1) (fun i => (hA i).2.1) (fun i => (hB i).1) (fun i => (hB i).2.1) hE hEB hv
    hvt hK (fun x hx h0 => by simpa [h0] using hv1 x hx) (hmem 2 (by simp)) (hmem 4 (by simp))
  refine ⟨k - m, ?_⟩
  rw [hBc, hc] at hm
  simp at hm
  push_cast
  linarith

end FurtherProofs.PropertyP.TwistedHalf
