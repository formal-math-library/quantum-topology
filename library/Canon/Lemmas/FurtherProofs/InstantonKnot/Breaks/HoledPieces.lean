/-
Holes in the perturbation of a four-manifold whose ends become longer.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.SlabHoles
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.LateFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HoledPaths

/-!
# Ends which may become longer

Some of the ends of a four-manifold become longer in a short part of them.  Before that, a hole is
made into the perturbation of the equation, and after that it is closed again.  On the way there are
no solutions of smaller dimensions.

## Main definitions

* `FurtherProofs.InstantonKnot.Family.HasHole`: a hole in the perturbation.
* `FurtherProofs.InstantonKnot.Family.IsStretchable`: the ends may become longer in a slab.

## Main result

* `FurtherProofs.InstantonKnot.Family.IsCylindrical.exists_forall_isStretchable`: this is so for
  all short slabs.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **A hole around a short slab**, and the functions by which it is opened and made longer. -/
private theorem Slab.exists_place {r : ℝ} (S : Slab r) {b δ : ℝ} (h0 : 0 < S.lower)
    (hb : S.upper < b) (hδ : S.upper - S.lower < δ) : ∃ (ρ : ℝ → ℝ) (u v : ℝ), 0 < u ∧
      u < S.lower ∧ S.upper < v ∧ v < b ∧ v - u < δ ∧ ContDiff ℝ ∞ ρ ∧
      (∀ t, ρ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ∉ Icc u v, ρ t = 0) ∧
        ∀ t ∈ Icc S.lower S.upper, ρ =ᶠ[𝓝 t] 1 := by
  obtain ⟨η, hη, h1⟩ :
      ∃ η > 0, η < S.lower ∧ η < b - S.upper ∧ 2 * η < δ - (S.upper - S.lower) := by
    refine ⟨min (S.lower / 2) (min ((b - S.upper) / 2) ((δ - (S.upper - S.lower)) / 4)), ?_, ?_, ?_,
      ?_⟩
    · exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
    · exact (min_le_left _ _).trans_lt (by linarith)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    · have := (min_le_right (S.lower / 2) _).trans
        (min_le_right ((b - S.upper) / 2) ((δ - (S.upper - S.lower)) / 4))
      linarith
  obtain ⟨ρ, h2, h3, h4⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ)
    (s := (Ioo (S.lower - η) (S.upper + η))ᶜ) (t := Icc (S.lower - η / 2) (S.upper + η / 2))
    isOpen_Ioo.isClosed_compl isClosed_Icc (disjoint_left.2 fun t ht ht' =>
      ht ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)
  refine ⟨ρ, S.lower - η, S.upper + η, by linarith, by linarith, by linarith, by linarith,
    by linarith, ρ.contMDiff.contDiff.of_le (by simp), h4, fun t ht =>
      h2 fun ht' => ht (Ioo_subset_Icc_self ht'), fun t ht => ?_⟩
  filter_upwards [Ioo_mem_nhds (show S.lower - η / 2 < t by linarith [ht.1])
    (show t < S.upper + η / 2 by linarith [ht.2])] with t' ht' using h3 (Ioo_subset_Icc_self ht')

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {s : M → ℝ} {r : ℝ}

/-- **A hole in the perturbation** of the datum `P`: while it is opened and the slab `S` of the ends
becomes longer, there are no solutions of dimension less than `m`. -/
def Family.HasHole {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (P : Family F Unit)
    (W : F.Ends N ε) (hs : T.IsNeckTime s) (S : Slab r) (ρ c ℓ : ℝ → ℝ) (m : ℤ) : Prop :=
  ∃ Q : Family F ℝ, Q.IsCylindrical W ∧
    (∀ t, Q.IsChangedAt t P () (hs.slowed (S.left (ℓ t)).contDiff_slowness
      (S.left (ℓ t)).slowness_pos).toFun fun x => 1 - c t * ρ (s x)) ∧
      Q.HasDimensionsFrom W (Icc 0 1) m

/-- **The slab `S` of the ends may become longer** by small lengths: on the way, which consists of
two paths with the same hole before the time `b`, there are no solutions of dimension less than
`m`. -/
def Family.IsStretchable {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (P : Family F Unit)
    (W : F.Ends N ε) (hs : T.IsNeckTime s) (S : Slab r) (b : ℝ) (m : ℤ) : Prop :=
  ∃ δ > 0, ∀ e > 0, e ≤ δ → ∃ ρ c ℓ, ℓ 1 = e ∧ S.IsHole b ρ c ℓ ∧ P.HasHole W hs S ρ c ℓ m ∧
    S.IsHole b (ρ ∘ S.flow (-e)) c (fun _ => 0) ∧
      P.HasHole W hs S (ρ ∘ S.flow (-e)) c (fun _ => 0) m

/-- The slab is before the time `b`. -/
theorem Family.IsStretchable.upper_le {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
    {P : Family F Unit} {W : F.Ends N ε} {hs : T.IsNeckTime s} {S : Slab r} {b : ℝ} {m : ℤ}
    (h : P.IsStretchable W hs S b m) : S.upper ≤ b := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨ρ, c, ℓ, -, h1, -⟩ := h δ hδ le_rfl
  exact h1.upper_le

variable [J.Boundaryless] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] {η κ : Type}
  [Finite η] [Finite κ] {K : η → SliceDatum J} {N : κ → SliceDatum J}
  [∀ k, ConnectedSpace (Sum.elim K N k).Slice] {ε : κ → ℝ}
  {W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)} {P : Family F Unit} {m : ℤ}

/-- **Short slabs of the ends may become longer.** -/
theorem Family.IsCylindrical.exists_forall_isStretchable (hP : P.IsCylindrical W)
    (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s)
    (hP1 : ∀ x, 0 < W.time x → (P.metric ()).toFun x = 1) (hE : finrank ℝ E = 4)
    (hE' : finrank ℝ E' = 3) (hN : ∀ k, (Sum.elim K N k).IsMorse)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hm : P.HasDimensionsFrom W univ m) {b : ℝ} (hb : 0 < b) : ∃ δ > 0, ∀ {r : ℝ} (S : Slab r),
      0 < S.lower → S.upper < b → S.upper - S.lower < δ →
        P.IsStretchable W hs.toIsNeckTime S b (m + 1) := by
  -- a datum over a late perturbation
  obtain ⟨Q, hQ, hQl, -, hQ'⟩ := W.exists_isLate (R := b + 4) (by linarith)
  obtain ⟨P', hP', h1⟩ := hP.exists_isOver_of_eventually (fun {x} hx => by
    filter_upwards [(isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous).mem_nhds
      (show 0 < W.time x by linarith)] with y hy l using hP1 y hy) hQ hQl hQ'
  have hm' : P'.HasDimensionsFrom W univ m := by
    have h2 := HasDimensionsFrom.of_coincidesAt hE hE' hN hW (l := ()) (l' := ()) (P' := P')
      (fun x d z hz _ => hm z hz trivial) hP hP'.toIsCylindrical (h1 ())
    rw [add_sub_cancel_right] at h2
    exact fun x d z hz _ => h2 z hz rfl
  have hP1' (x) (hx : 0 < s x) : (P'.metric ()).toFun x = 1 := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (by_contra fun h => by linarith [hs.eq_neg_one x h])
    exact (h1 ()).1 ▸ hP1 x (W.isEndSystem.iUnion_target.subset (mem_iUnion.2 ⟨.inl k, hk⟩))
  obtain ⟨δ, hδ, h2⟩ := hP'.exists_forall_slab hs hQ hP1' hE hE' hN hW hm'
  refine ⟨δ / 2, half_pos hδ, fun {r} S h0 hSb hSδ => ?_⟩
  obtain ⟨ρ, u, v, hu, hu', hv, hvb, huv, hρ, hρ01, hρ0, hρ1⟩ := S.exists_place h0 hSb hSδ
  obtain ⟨δ', hδ', h3⟩ := h2 hu (by linarith) (by linarith) hρ hρ01 hρ0 S hρ1
  refine ⟨min δ' (min (b - v) (δ / 2)), lt_min hδ' (lt_min (by linarith) (by linarith)),
    fun e he heδ => ?_⟩
  have he1 : e ≤ δ' := heδ.trans (min_le_left _ _)
  have he2 : e ≤ b - v := (heδ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have he3 : e ≤ δ / 2 := (heδ.trans (min_le_right _ _)).trans (min_le_right _ _)
  -- the hole is opened before the length changes
  let c (t : ℝ) : ℝ := Real.smoothTransition (3 * t)
  let ℓ (t : ℝ) : ℝ := e * Real.smoothTransition (3 * t - 2)
  have hc : ContDiff ℝ ∞ c := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hℓ : ContDiff ℝ ∞ ℓ := contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hc1 {t : ℝ} (ht : 1 / 3 ≤ t) : c t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hℓ0 {t : ℝ} (ht : t ≤ 2 / 3) : ℓ t = 0 := by
    rw [show ℓ t = e * _ from rfl, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  have hc01 (t : ℝ) : c t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hcℓ (t : ℝ) : c =ᶠ[𝓝 t] 1 ∨ ℓ =ᶠ[𝓝 t] fun _ => ℓ t := by
    rcases lt_or_ge (1 / 3) t with ht | ht
    · exact .inl (by filter_upwards [Ioi_mem_nhds ht] with t' ht' using hc1 (le_of_lt ht'))
    · refine .inr ?_
      filter_upwards [Iio_mem_nhds (show t < 2 / 3 by linarith)] with t' ht'
      rw [hℓ0 (le_of_lt ht'), hℓ0 (by linarith)]
  have hcℓ' (t : ℝ) : ℓ t = 0 ∨ c t = 1 := by
    rcases le_total (1 / 3) t with ht | ht
    · exact .inr (hc1 ht)
    · exact .inl (hℓ0 (by linarith))
  have hc0 : c 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  -- the place of the hole after the change
  have h4 (t : ℝ) (ht : t ∉ Icc u (v + e)) : ρ (S.flow (-e) t) = 0 := hρ0 _ fun h => ht <| by
    have h5 := (S.left e).strictMono.monotone h.1
    have h6 := (S.left e).strictMono.monotone h.2
    simp only [Slab.left_toFun, S.flow_flow_neg] at h5 h6
    rw [S.flow_of_le hu'.le] at h5
    rw [S.flow_of_ge he.le hv.le] at h6
    exact ⟨h5, h6⟩
  have h5 : ContDiff ℝ ∞ (S.flow (-e)) := (S.left (-e)).contDiff_toFun
  have h6 (t : ℝ) (ht : t ∈ Icc S.lower S.upper) : ρ ∘ S.flow (-e) =ᶠ[𝓝 t] 1 := by
    refine h5.continuous.continuousAt.eventually (hρ1 _ ?_)
    have h7 := (S.left (-e)).strictMono.monotone ht.1
    have h8 := (S.left (-e)).strictMono.monotone (ht.2.trans (le_add_of_nonneg_right he.le))
    simp only [Slab.left_toFun] at h7 h8
    rw [S.flow_of_le le_rfl] at h7
    rw [← S.flow_of_ge he.le le_rfl, S.flow_neg_flow] at h8
    exact ⟨h7, h8⟩
  obtain ⟨δ'', hδ'', h7⟩ := h2 (ρ := ρ ∘ S.flow (-e)) hu (v := v + e) (by linarith) (by linarith)
    (hρ.comp h5) (fun t => hρ01 _) h4 S h6
  obtain ⟨R, hR, h8, h9, h10⟩ := h3 hc hℓ hc01 (fun t => ⟨mul_nonneg he.le
    (Real.smoothTransition.nonneg _), (mul_le_of_le_one_right he.le
      (Real.smoothTransition.le_one _)).trans he1⟩) hcℓ
  obtain ⟨R', hR', h8', h9', h10'⟩ := h7 hc (contDiff_const (c := 0)) hc01
    (fun t => ⟨le_rfl, hδ''.le⟩) fun t => .inr (.of_forall fun _ => rfl)
  refine ⟨ρ, c, ℓ, ?_, ⟨hρ, hρ01, ⟨u, hu, fun t ht => hρ0 t fun h => ht ⟨h.1, by linarith [h.2]⟩⟩,
    fun ht => hρ1 _ ht, hc, hc01, hc0, hℓ, fun t => mul_nonneg he.le
      (Real.smoothTransition.nonneg _), hℓ0 (by norm_num), hcℓ⟩,
    ⟨R, hR.toIsCylindrical, fun t => ⟨fun y => ?_, fun {A} y hA => ?_⟩,
      fun x d z hz _ => h10 z hz (hcℓ' _)⟩,
    ⟨hρ.comp h5, fun t => hρ01 _, ⟨u, hu, fun t ht => h4 t fun h => ht ⟨h.1, by linarith [h.2]⟩⟩,
      fun ht => h6 _ ht, hc, hc01, hc0, contDiff_const, fun t => le_rfl, rfl,
        fun t => .inr (.of_forall fun _ => rfl)⟩,
    ⟨R', hR'.toIsCylindrical, fun t => ⟨fun y => ?_, fun {A} y hA => ?_⟩,
      fun x d z hz _ => h10' z hz (.inl rfl)⟩⟩
  · show e * _ = e
    rw [Real.smoothTransition.one_of_one_le (by norm_num), mul_one]
  · rw [h8, (h1 ()).1, MetricFrame.Stretch.mul_toFun]
  · rw [h9, (h1 ()).2 A hA, sub_smul, one_smul, mul_smul]
  · rw [h8', (h1 ()).1, MetricFrame.Stretch.mul_toFun]
  · rw [h9', (h1 ()).2 A hA, sub_smul, one_smul, mul_smul]

end FurtherProofs.InstantonKnot
