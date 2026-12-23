/-
The bent pair with the field of the model on the middle of the room.
-/
import Canon.Bridge.Proofs.Sutured.Moves.BentField
import Canon.Lemmas.Sutured.Spinc.PunctureMove

/-!
# The bent field near the new crossing

In the room of a bend the height of the bent pair has the field of the model as a field along
which it increases.  Blended into the bent field inside the ball of radius `50` it gives a field
that is that of the model on the ball of radius `32`, equal to the field of the diagram outside the
larger ball, and with the same traces on level zero.  The segment of the axis between the two new
zeros is then a trajectory through the new crossing.

## Main results

* `FarFloer.Sutured.exists_bentField_reading`: the field with its reading.
* `FarFloer.Sutured.exists_axisTrajectory`: the trajectory.
-/

open Set Metric Filter Function Real Canon Canon.BirthModel Manifold
open scoped Manifold ContDiff Topology
open Sutured Sutured.Moves

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}
  {Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞} {a : ℝ}

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- The reading of the opposite field in the swapped chart. -/
theorem flatRead_neg_trans_swap {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {z : Space}
    (hz : birthSwap z ∈ Φ.target) (hr : flatRead Φ w (birthSwap z) = birthField (birthSwap z)) :
    flatRead (Φ.trans birthSwap.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph)
      (fun q => -w q) z = birthField z := by
  have hsymm : (Φ.trans birthSwap.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph).symm
      z = Φ.symm (birthSwap z) := by
    show Φ.symm (birthSwap.symm z) = _
    rw [show birthSwap.symm z = birthSwap z from
      birthSwap.injective (by rw [birthSwap.apply_symm_apply, birthSwap_birthSwap])]
  have hq : Φ.symm (birthSwap z) ∈ Φ.source := Φ.map_target' hz
  have hr' : mfderiv (𝓡∂ 3) (𝓡 3) Φ (Φ.symm (birthSwap z)) (w (Φ.symm (birthSwap z))) =
      birthField (birthSwap z) := hr
  show mfderiv (𝓡∂ 3) (𝓡 3) (birthSwap ∘ Φ) _ (-w _) = _
  rw [hsymm, mfderiv_comp (g := birthSwap) (Φ.symm (birthSwap z))
    (birthSwap.toContinuousLinearEquiv.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    (Φ.mdifferentiableAt (by simp) hq)]
  show mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) birthSwap _
    (mfderiv (𝓡∂ 3) (𝓡 3) Φ (Φ.symm (birthSwap z)) (-w (Φ.symm (birthSwap z)))) = _
  rw [(mfderiv (𝓡∂ 3) (𝓡 3) Φ (Φ.symm (birthSwap z))).map_neg, hr', birthField_birthSwap]
  erw [neg_neg]
  rw [mfderiv_eq_fderiv]
  show fderiv ℝ birthSwap.toContinuousLinearEquiv _ (birthSwap (birthField z)) = _
  rw [ContinuousLinearEquiv.fderiv]
  exact birthSwap_birthSwap _

/-- **The field with its reading.**  The bent height has a gradient-like field that is the model
field in the ball of radius `32` and that of the diagram outside the ball of radius `50`, and
whose traces on level zero are the old circles and the two ovals. -/
theorem exists_bentField_reading (h : IsBendReady D Φ a) :
    ∃ (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ),
      IsGradientLike γ w f (Fin.snoc D.lowerZero (Φ.symm (axisPoint 1)))
        (Fin.snoc D.upperZero (Φ.symm (axisPoint (-1)))) ∧
      (∀ z ∈ bendRoom, f (Φ.symm z) = a * height 1 (-1) 0 z) ∧
      (∀ q ∉ Φ.symm '' closedBall 0 46, f q = D.height q) ∧
      (∀ q ∉ Φ.symm '' closedBall 0 50, w q = D.field q) ∧
      (∀ z : Space, ‖z‖ < 32 → flatRead Φ w z = birthField z) ∧
      (∀ i, ascendingTrace w f (D.lowerZero i) = D.inclusion '' range (D.lower i)) ∧
      (∀ j, ascendingTrace (fun q => -w q) (fun q => -f q) (D.upperZero j) =
        D.inclusion '' range (D.upper j)) ∧
      ascendingTrace w f (Φ.symm (axisPoint 1)) = Φ.symm '' lowerOval ∧
      ascendingTrace (fun q => -w q) (fun q => -f q) (Φ.symm (axisPoint (-1))) =
        Φ.symm '' (birthSwap '' lowerOval) := by
  classical
  obtain ⟨v, f, hgl, hfroom, hfout, hvout, -⟩ := h.exists_bentField
  obtain ⟨ha, -, hroom, -, hld, hud⟩ := id h
  obtain ⟨hvs, hfs, hinj, hzero, hlz, huz, hnorm, hinc, hbv⟩ := id hgl
  have hball : closedBall (0 : Space) 50 ⊆ interior bendRoom := fun z hz =>
    mem_interior_bendRoom (mem_closedBall_zero_iff.1 hz)
  have hT50 : closedBall (0 : Space) 50 ⊆ Φ.target :=
    (hball.trans interior_subset).trans hroom
  have hball32 : closedBall (0 : Space) 32 ⊆ Φ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hT50
  have hroom32 : ∀ z : Space, ‖z‖ < 32 → z ∈ bendRoom := fun z hz =>
    interior_subset (mem_interior_bendRoom (by linarith))
  set R := Φ.symm '' bendRoom
  set K := Φ.symm '' closedBall (0 : Space) 50
  have hRc : IsClosed R := (isCompact_bendRoom.image_of_continuousOn
    (Φ.symm.contMDiffOn.continuousOn.mono hroom)).isClosed
  have hKc : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (Φ.symm.contMDiffOn.continuousOn.mono hT50)).isClosed
  have hK46K : Φ.symm '' closedBall (0 : Space) 46 ⊆ K :=
    image_mono (closedBall_subset_closedBall (by norm_num))
  have hKs : K ⊆ Φ.source := fun q ⟨z, hz, hzq⟩ => hzq ▸ Φ.map_target' (hT50 hz)
  have hKR : K ⊆ interior R := by
    rintro _ ⟨z, hz, rfl⟩
    refine interior_maximal (s := R) (t := Φ.source ∩ Φ ⁻¹' interior bendRoom)
      (fun x hx => ⟨Φ x, interior_subset hx.2, Φ.left_inv' hx.1⟩)
      (Φ.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_source isOpen_interior)
      ⟨Φ.map_target' (hT50 hz), ?_⟩
    rw [mem_preimage, show Φ (Φ.symm z) = z from Φ.right_inv' (hT50 hz)]
    exact hball hz
  have hbdK : ∀ q ∈ (𝓡∂ 3).boundary M, q ∉ K := fun q hq hqK =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1
      (isInteriorPoint_of_mem_flat_source (hKs hqK)) hq
  -- the blend with the field of the model
  let χ₀ : ContDiffBump (0 : Space) := ⟨32, 49, by norm_num, by norm_num⟩
  set χ : M → ℝ := fun q => if q ∈ Φ.source then χ₀ (Φ q) else 0
  have hχ0 : ∀ q ∉ K, χ q = 0 := fun q hq => by
    simp only [χ]
    split_ifs with hqs
    · by_contra hne
      have hmem : Φ q ∈ support χ₀ := hne
      rw [χ₀.support_eq] at hmem
      exact hq ⟨Φ q, closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hmem),
        Φ.left_inv' hqs⟩
    · rfl
  have hχK : tsupport χ ⊆ K :=
    closure_minimal (fun q hq => by_contra fun hn => hq (hχ0 q hn)) hKc
  set δ : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q => flatLift Φ q (birthField (Φ q)) - v q
  have hχs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ Φ.source :=
    (χ₀.contDiff.contMDiff.comp_contMDiffOn Φ.contMDiffOn).congr fun q hq => by
      simp only [χ, if_pos hq, comp_apply]
  have hws := hvs.add_section (hχs.smul_section_of_tsupport Φ.open_source (hχK.trans hKs)
    ((contMDiffOn_flatLift_comp Φ contDiff_birthField).sub_section hvs.contMDiffOn) :
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        fun q => (⟨q, (χ • δ) q⟩ : TangentBundle (𝓡∂ 3) M))
  set w : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q => v q + (χ • δ) q
  have hwv : ∀ q ∉ K, w q = v q := fun q hq => by simp [w, hχ0 q hq]
  have hwout : ∀ q ∉ K, w q = D.field q := fun q hq => (hwv q hq).trans (hvout q hq)
  have hreadw : ∀ z ∈ Φ.target, flatRead Φ w z =
      (1 - χ₀ z) • flatRead Φ v z + χ₀ z • birthField z := fun z hz => by
    have hq : Φ.symm z ∈ Φ.source := Φ.map_target' hz
    have e : Φ (Φ.symm z) = z := Φ.right_inv' hz
    have hlift := mfderiv_flatLift hq (birthField z)
    set L := mfderiv (𝓡∂ 3) (𝓡 3) Φ (Φ.symm z)
    show L (v (Φ.symm z) + χ (Φ.symm z) •
      (flatLift Φ (Φ.symm z) (birthField (Φ (Φ.symm z))) - v (Φ.symm z))) = _
    rw [L.map_add, L.map_smul, L.map_sub, e]
    erw [hlift]
    simp only [χ, if_pos hq, e]
    have key : ∀ (c : ℝ) (u x : Space), u + c • (x - u) = (1 - c) • u + c • x := fun c u x => by
      rw [sub_smul, one_smul, smul_sub]
      abel
    exact key _ _ _
  have hread : ∀ z : Space, ‖z‖ < 32 → flatRead Φ w z = birthField z := fun z hz => by
    have hmem : z ∈ closedBall (0 : Space) 32 := mem_closedBall_zero_iff.2 hz.le
    rw [hreadw z (hball32 hmem), χ₀.one_of_mem_closedBall hmem, sub_self, zero_smul, zero_add,
      one_smul]
  -- increase in the ball
  have hpos : ∀ z ∈ closedBall (0 : Space) 50, v (Φ.symm z) ≠ 0 →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (Φ.symm z) (w (Φ.symm z))) := by
    intro z hz hne
    have hzt := hT50 hz
    have hq : Φ.symm z ∈ Φ.source := Φ.map_target' hzt
    have e : Φ (Φ.symm z) = z := Φ.right_inv' hzt
    have hev : f =ᶠ[𝓝 (Φ.symm z)] (fun x => a * height 1 (-1) 0 x) ∘ Φ := by
      filter_upwards [Φ.open_source.mem_nhds hq, (Φ.contMDiffOn.continuousOn.continuousAt
        (Φ.open_source.mem_nhds hq)).preimage_mem_nhds
          (show interior bendRoom ∈ 𝓝 (Φ (Φ.symm z)) by
            rw [e]; exact isOpen_interior.mem_nhds (hball hz))] with x hx hxi
      rw [comp_apply, ← hfroom _ (interior_subset hxi)]
      exact congrArg f (Φ.left_inv' hx).symm
    have hd : DifferentiableAt ℝ (fun x => a * height 1 (-1) 0 x) (Φ (Φ.symm z)) :=
      ((contDiff_const.mul (contDiff_height 1 (-1) 0)).differentiable (by simp)) _
    have hold := mfderiv_apply_reading Φ (w := v) hq hd hev
    have hnew := mfderiv_apply_reading Φ (w := w) hq hd hev
    rw [e, fderiv_const_mul ((contDiff_height 1 (-1) 0).differentiable (by simp) z),
      smul_apply, smul_eq_mul] at hold hnew
    have hv0 : 0 < fderiv ℝ (height 1 (-1) 0) z (flatRead Φ v z) := by
      have hp := hgl.mfderiv_pos hne (hgl.abs_lt_one_of_interior
        (fun q h0 => hgl.abs_lt_one_of_zero h0) (isInteriorPoint_of_mem_flat_source hq)).ne
      rw [hold] at hp
      exact (mul_pos_iff_of_pos_left ha).1 hp
    rw [hnew, hreadw z hzt, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    refine mul_pos ha ?_
    have hax : ∀ u : ℝ, u = 1 ∨ u = -1 → z ≠ axisPoint u := fun u hu hz' => hne ((hzero _).2 ?_)
    · rcases eq_or_lt_of_le (χ₀.nonneg (x := z)) with h0 | h0
      · rw [← h0]; simpa using hv0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 χ₀.le_one) hv0.le) (mul_pos h0
          (fderiv_height_birthField_pos (hax 1 (.inl rfl)) (hax (-1) (.inr rfl))))
    · rw [Fin.range_snoc, Fin.range_snoc]
      rcases hu with rfl | rfl
      exacts [.inl (.inl (congrArg Φ.symm hz')), .inr (.inl (congrArg Φ.symm hz'))]
  -- the new zeros
  have hax32 : ∀ u : ℝ, u = 1 ∨ u = -1 → ‖axisPoint u‖ < 32 := fun u hu => by
    rw [norm_axisPoint]
    rcases hu with rfl | rfl <;> norm_num
  have hold : ∀ q, D.field q = 0 → q ∉ K := fun q hq hqK =>
    h.notMem_of_eq_zero hq (interior_subset (hKR hqK))
  have hwax : ∀ u : ℝ, u = 1 ∨ u = -1 → w (Φ.symm (axisPoint u)) = 0 := fun u hu => by
    by_contra hne
    refine flatRead_ne_zero (hball32 (mem_closedBall_zero_iff.2 (hax32 u hu).le)) hne ?_
    rw [hread _ (hax32 u hu), birthField_eq_zero_iff]
    rcases hu with rfl | rfl <;> simp
  have hD := D.isGradientLike
  have haK : ∀ i, D.lowerZero i ∉ K := fun i => hold _ ((hD.2.2.2.1 _).2 (.inl ⟨i, rfl⟩))
  have hbK : ∀ j, D.upperZero j ∉ K := fun j => hold _ ((hD.2.2.2.1 _).2 (.inr ⟨j, rfl⟩))
  have hwzero : ∀ q, w q = 0 ↔ v q = 0 := fun q => by
    by_cases hq : q ∈ K
    · refine ⟨fun h0 => ?_, fun h0 => ?_⟩
      · by_contra hne
        obtain ⟨z, hz, rfl⟩ := hq
        refine (hpos z hz hne).ne' ?_
        rw [h0]
        exact (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (Φ.symm z)).map_zero
      · rw [hzero, Fin.range_snoc, Fin.range_snoc] at h0
        rcases h0 with (rfl | ⟨i, rfl⟩) | (rfl | ⟨j, rfl⟩)
        exacts [hwax 1 (.inl rfl), absurd hq (haK i), hwax (-1) (.inr rfl), absurd hq (hbK j)]
    · rw [hwv q hq]
  have hglw : IsGradientLike γ w f (Fin.snoc D.lowerZero (Φ.symm (axisPoint 1)))
      (Fin.snoc D.upperZero (Φ.symm (axisPoint (-1)))) := by
    refine ⟨hws, hfs, hinj, fun q => (hwzero q).trans (hzero q), ?_, ?_, hnorm,
      fun q hq hwq => ?_, fun q => ?_⟩
    · refine Fin.lastCases ⟨?_, (hlz _).2⟩ fun i => ⟨?_, (hlz _).2⟩
      · rw [Fin.snoc_last]
        exact hasStandardZero_axisPoint Φ hball32 hread (.inl ⟨rfl, rfl⟩)
      · have hz := (hlz i.castSucc).1
        rw [Fin.snoc_castSucc] at hz ⊢
        exact hz.congr_on_open hKc.isOpen_compl (haK i) hwv
    · refine Fin.lastCases ⟨?_, (huz _).2⟩ fun j => ⟨?_, (huz _).2⟩
      · rw [Fin.snoc_last]
        exact hasStandardZero_axisPoint Φ hball32 hread (.inr ⟨rfl, rfl⟩)
      · have hz := (huz j.castSucc).1
        rw [Fin.snoc_castSucc] at hz ⊢
        exact hz.congr_on_open hKc.isOpen_compl (hbK j) hwv
    · by_cases hqK : q ∈ K
      · obtain ⟨z, hz, rfl⟩ := hqK
        exact hpos z hz fun h0 => hwq ((hwzero _).2 h0)
      · rw [hwv q hqK]
        exact hinc q hq fun h0 => hwq ((hwzero _).2 h0)
    · by_cases hb : q ∈ (𝓡∂ 3).boundary M
      · rw [hwv q (hbdK q hb)]; exact hbv q
      · rw [← mem_compl_iff, ModelWithCorners.compl_boundary] at hb
        exact SuturedManifold.isBoundaryVector_of_isInteriorPoint hb _
  -- the traces
  refine ⟨w, f, hglw, hfroom, hfout, hwout, hread, fun i => ?_, fun j => ?_, ?_, ?_⟩
  · rw [ascendingTrace_eq_of_avoid hD.2.1 hfs (fun c t hc => hD.mfderiv_nonneg_of_curve hc)
      (fun c t hc => hglw.mfderiv_nonneg_of_curve hc) hRc hKR
      (fun q hq => hfout q fun hK => hq (hK46K hK)) hwout
      (h.notMem_of_eq_zero ((hD.2.2.2.1 _).2 (.inl ⟨i, rfl⟩))) (hld i), D.range_lower,
      D.range_inclusion]
    exact Set.ext fun q => ⟨fun hq => ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩, fun hq => ⟨hq.1.1, hq.1.2, hq.2⟩⟩
  · rw [ascendingTrace_eq_of_avoid (f₁ := fun q => -D.height q) (w₁ := fun q => -D.field q)
      hD.2.1.neg hfs.neg (fun c t hc => hD.mfderiv_nonneg_of_curve_neg hc)
      (fun c t hc => hglw.mfderiv_nonneg_of_curve_neg hc) hRc hKR
      (fun q hq => congrArg Neg.neg (hfout q fun hK => hq (hK46K hK)))
      (fun q hq => congrArg Neg.neg (hwout q hq))
      (h.notMem_of_eq_zero ((hD.2.2.2.1 _).2 (.inr ⟨j, rfl⟩))) (fun c hc hct h0 => by
        simpa using hud j _ (isMIntegralCurveOn_reverse hc)
          (hct.comp (by simpa using tendsto_neg_atTop_atBot (G := ℝ))) (by simpa using h0)),
      D.range_upper, D.range_inclusion]
    exact Set.ext fun q => mem_ascendingTrace_neg.trans
      ⟨fun hq => ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩, fun hq => ⟨hq.1.1, hq.1.2, hq.2⟩⟩
  · exact ascendingTrace_model Φ hfs (fun c t hc => hglw.mfderiv_nonneg_of_curve hc) ha hball32
      hread fun z hz => hfroom z (hroom32 z hz)
  · set Φ' := Φ.trans birthSwap.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph
    have hsymm : ∀ z : Space, Φ'.symm z = Φ.symm (birthSwap z) := fun z => by
      show Φ.symm (birthSwap.symm z) = _
      rw [show birthSwap.symm z = birthSwap z from
        birthSwap.injective (by rw [birthSwap.apply_symm_apply, birthSwap_birthSwap])]
    have hn : ∀ z : Space, ‖z‖ < 32 → ‖birthSwap z‖ < 32 := fun z hz => by
      rwa [birthSwap.norm_map]
    have e1 := ascendingTrace_model Φ' (f := fun q => -f q) hfs.neg
      (fun c t hc => hglw.mfderiv_nonneg_of_curve_neg hc) ha
      (fun z hz => ⟨mem_univ _, hball32 (mem_closedBall_zero_iff.2
        ((birthSwap.symm.norm_map z).le.trans (mem_closedBall_zero_iff.1 hz)))⟩)
      (fun z hz => flatRead_neg_trans_swap (hroom (hroom32 _ (hn z hz))) (hread _ (hn z hz)))
      fun z hz => by
        rw [hsymm, hfroom _ (hroom32 _ (hn z hz)), height_birthSwap]; ring
    rw [hsymm, birthSwap_axisPoint] at e1
    rw [e1, image_image]
    exact image_congr fun z _ => hsymm z

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] in
/-- **The trajectory through the new crossing.**  Where the field reads as that of the model, the
segment of the axis between the two zeros is a trajectory through the centre inside every ball of
radius above one about it. -/
theorem exists_axisTrajectory {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hball : closedBall (0 : Space) 32 ⊆ Φ.target)
    (hread : ∀ z : Space, ‖z‖ < 32 → flatRead Φ w z = birthField z) :
    ∃ u : ℝ → M, IsMIntegralCurve u w ∧ u 0 = Φ.symm 0 ∧
      closure (range u) ⊆ Φ.symm '' closedBall 0 1 := by
  have hd : ∀ t, HasDerivAt (fun s : ℝ => -tanh (s / 2)) ((tanh (t / 2) ^ 2 - 1) / 2) t :=
    fun t => by
    have h := ((hasDerivAt_sinh (t / 2)).div (hasDerivAt_cosh (t / 2)) (cosh_pos _).ne').comp t
      ((hasDerivAt_id t).div_const 2)
    refine ((h.neg.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_)
    · show -tanh (s / 2) = -(sinh (s / 2) / cosh (s / 2))
      rw [tanh_eq_sinh_div_cosh]
    · rw [tanh_eq_sinh_div_cosh]
      field_simp [(cosh_pos (t / 2)).ne']
      ring
  set z : ℝ → Space := fun t => axisPoint (-tanh (t / 2))
  have hz : ∀ t, z t ∈ closedBall (0 : Space) 1 := fun t => by
    rw [mem_closedBall_zero_iff, norm_axisPoint, abs_neg]
    exact (abs_tanh_lt_one _).le
  have hz32 : ∀ t, z t ∈ closedBall (0 : Space) 32 := fun t =>
    closedBall_subset_closedBall (by norm_num) (hz t)
  refine ⟨fun t => Φ.symm (z t), fun t => ?_, ?_, ?_⟩
  · have hzd : HasDerivAt z (birthField (z t)) t := by
      refine (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt t
        (f := fun s i => z s i) (hasDerivAt_pi.2 fun i => ?_)
      fin_cases i
      · refine (hd t).congr_deriv ?_
        simp [z, axisPoint]
      · simpa [z, axisPoint] using hasDerivAt_const t (0 : ℝ)
      · simpa [z, axisPoint] using hasDerivAt_const t (0 : ℝ)
    have hzt := hball (hz32 t)
    have h2 := HasMFDerivAt.comp t (Φ.symm.mdifferentiableAt (by simp) hzt).hasMFDerivAt
      (hzd.hasFDerivAt.hasMFDerivAt)
    refine h2.congr_mfderiv ?_
    ext
    show mfderiv (𝓡 3) (𝓡∂ 3) Φ.symm (z t) ((1 : ℝ) • birthField (z t)) = (1 : ℝ) • w (Φ.symm (z t))
    rw [one_smul, one_smul, ← hread (z t) ((mem_closedBall_zero_iff.1 (hz t)).trans_lt
      (by norm_num))]
    have e := mfderiv_symm_comp_flat (Φ := Φ) (Φ.map_target' hzt) (w (Φ.symm (z t)))
    erw [show Φ (Φ.symm (z t)) = z t from Φ.right_inv' hzt] at e
    exact e
  · simp [z, axisPoint]
    congr 1
    ext i
    fin_cases i <;> simp
  · exact closure_minimal (range_subset_iff.2 fun t => mem_image_of_mem _ (hz t))
      ((isCompact_closedBall _ _).image_of_continuousOn (Φ.symm.contMDiffOn.continuousOn.mono
        ((closedBall_subset_closedBall (by norm_num)).trans hball))).isClosed

end FarFloer.Sutured

end
