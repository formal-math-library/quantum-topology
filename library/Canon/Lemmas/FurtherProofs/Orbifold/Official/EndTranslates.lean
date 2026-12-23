/-
Sections over a bifold moved along an end.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SelfDualPairs

/-!
# Sections moved along an end

On a cylindrical end the sections may be moved in the direction of time, and so may the one-forms
and the self-dual two-forms.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_read_translate`: one-forms.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_readValue_translate`: sections and
  two-forms.
-/

open scoped Manifold Quaternion Topology
open Set InstantonWeb
open FarTopology.Excision (selfDual)
open FurtherProofs.InstantonKnot (consForm translate)

noncomputable section

namespace FurtherProofs.Orbifold

private theorem mul_add_mul {ε : ℝ} (hε : ε * ε = 1) (t s : ℝ) : ε * (t + ε * s) = ε * t + s := by
  rw [mul_add, ← mul_assoc, hε, one_mul]

section Moved

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)
  (e : κ) {s : ℝ}

/-- The end moved by the time `s`. -/
private def moved (s : ℝ) : OpenPartialHomeomorph M M :=
  (W.endAt e).map.symm.trans ((translate (N e).Slice (ε e * s)).trans (W.endAt e).map)

omit [I.Boundaryless] in
private theorem isIdentification_moved (s : ℝ) :
    F.toMetricBundle.IsIdentification F.toMetricBundle (moved W e s) :=
  (W.endAt e).isIdentification.symm.trans
    (((N e).bundle.toMetricBundle.isIdentification_translate _).trans (W.endAt e).isIdentification)

omit [I.Boundaryless] in
private theorem mem_source_moved (hs : 0 ≤ s) {p : ℝ × (N e).Slice} (hp : 0 < ε e * p.1) :
    (W.endAt e).map p ∈ (moved W e s).source ∧
      moved W e s ((W.endAt e).map p) = (W.endAt e).map (p.1 + ε e * s, p.2) ∧
        W.time ((W.endAt e).map (p.1 + ε e * s, p.2)) = ε e * p.1 + s := by
  have h1 := ((W.endAt e).mem_source_map p).2 hp
  have h2 := mul_add_mul (W.sign_mul_self e) p.1 s
  have h3 : (p.1 + ε e * s, p.2) ∈ (W.endAt e).map.source :=
    ((W.endAt e).mem_source_map _).2 ((add_pos_of_pos_of_nonneg hp hs).trans_eq h2.symm)
  refine ⟨⟨(W.endAt e).map.map_source h1, mem_univ _, ?_⟩, ?_, ?_⟩
  · show translate (N e).Slice (ε e * s) ((W.endAt e).map.symm ((W.endAt e).map p)) ∈
      (W.endAt e).map.source
    rw [(W.endAt e).map.left_inv h1]
    exact h3
  · show (W.endAt e).map (translate (N e).Slice (ε e * s)
      ((W.endAt e).map.symm ((W.endAt e).map p))) = _
    rw [(W.endAt e).map.left_inv h1]
    rfl
  · exact (W.isEndSystem.apply_map e _ h3).trans h2

/-- **Sections may be moved** along an end. -/
private theorem exists_moved (hs : 0 ≤ s) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : MetricBundle T V}
    (hG : G.IsIdentification G (moved W e s)) {w : M → V} (hw : G.IsSmooth w) :
    ∃ w', G.IsSmooth w' ∧ (∀ x, ∃ (c : ℝ) (y : M), w' x = c • w y) ∧
      ∀ p : ℝ × (N e).Slice, 1 < ε e * p.1 →
        w' ((W.endAt e).map p) = w ((W.endAt e).map (p.1 + ε e * s, p.2)) ∧
        ∀ k, G.orderSize k w' ((W.endAt e).map p) =
          G.orderSize k w ((W.endAt e).map (p.1 + ε e * s, p.2)) := by
  let θ (x : M) : ℝ := Real.smoothTransition (2 * (W.time x - s) - 1)
  have hu : G.IsSmooth fun x => θ x • w x := MetricBundle.IsSmooth.smul
    (Real.smoothTransition.contDiff.contMDiff.comp ((contMDiff_const.mul
      (W.isEndSystem.contMDiff.sub contMDiff_const)).sub contMDiff_const)) hw
  set j := moved W e s
  have hj {x : M} (hx : x ∈ (W.endAt e).map.target) : x ∈ j.source := by
    obtain ⟨p, hp, rfl⟩ := (W.endAt e).map.image_source_eq_target.symm ▸ hx
    exact (mem_source_moved W e hs (((W.endAt e).mem_source_map p).1 hp)).1
  refine ⟨j.source.indicator fun x => θ (j x) • w (j x), MetricBundle.isSmooth_iff.2 fun x => ?_,
    fun x => ?_, fun p hp => ?_⟩
  · by_cases hx : x ∈ j.source
    · refine ((hG.isSmoothAt_comp_iff hx).2 (hu.isSmoothAt _)).congr_of_eventuallyEq ?_
      filter_upwards [j.open_source.mem_nhds hx] with y hy using indicator_of_mem hy _
    refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
    rcases lt_or_ge (W.time x) (1 / 2) with h | h
    · filter_upwards [(isOpen_Iio.preimage W.isEndSystem.contMDiff.continuous).mem_nhds h]
        with y (hy : W.time y < 1 / 2)
      by_cases hy' : y ∈ j.source
      · obtain ⟨p, hp, rfl⟩ := (W.endAt e).map.image_source_eq_target.symm ▸ hy'.1
        have h1 := mem_source_moved W e hs (((W.endAt e).mem_source_map p).1 hp)
        have h2 : W.time ((W.endAt e).map p) = ε e * p.1 := W.isEndSystem.apply_map e p hp
        have h3 : θ (j ((W.endAt e).map p)) = 0 := Real.smoothTransition.zero_of_nonpos (by
          rw [h1.2.1, h1.2.2]
          linarith)
        rw [indicator_of_mem hy', h3, zero_smul, Pi.zero_apply]
      · exact indicator_of_notMem hy' _
    · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (one_half_pos.trans_le h)
      have hk : k ≠ e := fun hk => by
        subst hk
        exact hx (hj ((W.endAt k).map.map_source hp))
      filter_upwards [(W.endAt k).map.open_target.mem_nhds ((W.endAt k).map.map_source hp)]
        with y hy
      exact indicator_of_notMem (fun h => disjoint_left.1 (W.isEndSystem.disjoint hk) hy h.1) _
  · by_cases hx : x ∈ j.source
    · exact ⟨_, _, indicator_of_mem hx _⟩
    · exact ⟨0, x, (indicator_of_notMem hx _).trans (zero_smul ℝ _).symm⟩
  · have hp' : 0 < ε e * p.1 := one_pos.trans hp
    have h1 := mem_source_moved W e hs hp'
    have h2 {q : ℝ × (N e).Slice} (hq : 1 < ε e * q.1) : j.source.indicator
        (fun x => θ (j x) • w (j x)) ((W.endAt e).map q) = w (j ((W.endAt e).map q)) := by
      have h2 := mem_source_moved W e hs (one_pos.trans hq)
      have h3 : θ (j ((W.endAt e).map q)) = 1 := Real.smoothTransition.one_of_one_le (by
        rw [h2.2.1, h2.2.2]
        linarith)
      rw [indicator_of_mem h2.1, h3, one_smul]
    refine ⟨(h2 hp).trans (congrArg w h1.2.1), fun k => ?_⟩
    rw [← h1.2.1, ← hG.orderSize_comp k h1.1 (hw.isSmoothAt _)]
    refine MetricBundle.orderSize_congr_of_eventuallyEq k ?_
    have h3 := ((W.endAt e).mem_source_map p).2 hp'
    filter_upwards [(W.endAt e).map.open_target.mem_nhds ((W.endAt e).map.map_source h3),
      (isOpen_Ioi.preimage W.isEndSystem.contMDiff.continuous).mem_nhds
        (hp.trans_eq (W.isEndSystem.apply_map e p h3).symm)] with y hy (hy' : 1 < W.time y)
    obtain ⟨q, hq, rfl⟩ := (W.endAt e).map.image_source_eq_target.symm ▸ hy
    exact h2 (hy'.trans_eq (W.isEndSystem.apply_map e q hq))

end Moved

namespace Official

/-- Sections and one-forms with the same values. -/
private theorem pair_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {K : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas 3 I M K}
    {P : BifoldBundle A} (g : BifoldMetric A) (hA : ∀ i, Convex ℝ (A.domain i))
    {γ γ' : FrameZeroForm A} {b b' : FrameOneForm A} (hγ : P.IsZeroForm γ) (hγ' : P.IsZeroForm γ')
    (hb : P.IsOneForm b) (hb' : P.IsOneForm b')
    (h : ∀ y, consForm 3 ℍ[ℝ] (WithLp.toLp 2 (toSection γ y, toForm g hA b y)) =
      consForm 3 ℍ[ℝ] (WithLp.toLp 2 (toSection γ' y, toForm g hA b' y))) : γ = γ' ∧ b = b' := by
  have h1 (y : Bifold A) := (consForm 3 ℍ[ℝ]).injective (h y)
  have h2 : toSection γ = toSection γ' := funext fun y => congrArg (fun v => v.fst) (h1 y)
  have h3 : toForm g hA b = toForm g hA b' := funext fun y => congrArg (fun v => v.snd) (h1 y)
  exact ⟨by rw [← ofSection_toSection hγ, h2, ofSection_toSection hγ'],
    by rw [← ofForm_toForm g hA hb, h3, ofForm_toForm g hA hb']⟩

/-- Self-dual two-forms with the same values on the direction of time, for a product metric. -/
private theorem selfDual_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {K : Set M} {A : BifoldAtlas 4 I M K} {g : BifoldMetric A}
    {β γ : FrameTwoForm A} {i : A.Index} {z w : Coord 4} {G : Matrix (Fin 3) (Fin 3) ℝ}
    (hz : g.gram i z = productGram G) (hw : g.gram i w = productGram G)
    (hβ : ∀ μ ν, β i z ν μ = -β i z μ ν) (hγ : ∀ μ ν, γ i w ν μ = -γ i w μ ν)
    (hβ' : ∀ μ ν, selfDual g β i z μ ν = β i z μ ν)
    (hγ' : ∀ μ ν, selfDual g γ i w μ ν = γ i w μ ν)
    (h : ∀ μ : Fin 3, β i z 0 μ.succ = γ i w 0 μ.succ) : β i z = γ i w := by
  have h0 {v : End3} (hv : v = -v) : v = 0 := ((smul_eq_zero (R := ℝ) (M := End3)).1
    ((two_smul ℝ v).trans (eq_neg_iff_add_eq_zero.1 hv))).resolve_left two_ne_zero
  have h1 (ν : Fin 4) : β i z 0 ν = γ i w 0 ν :=
    Fin.cases ((h0 (hβ 0 0)).trans (h0 (hγ 0 0)).symm) h ν
  have h2 (ν : Fin 4) : β i z ν 0 = γ i w ν 0 := by rw [hβ, hγ, h1]
  refine funext₂ (Fin.cases h1 fun μ => Fin.cases (h2 _) fun ν => ?_)
  have h3 (a b c d : Fin 4) : (productGram G μ.succ a * productGram G ν.succ b *
      (Matrix.of fun j k => if ![a, b, c, d] j = k then (1 : ℝ) else 0).det) • β i z c d =
        (productGram G μ.succ a * productGram G ν.succ b *
          (Matrix.of fun j k => if ![a, b, c, d] j = k then (1 : ℝ) else 0).det) • γ i w c d := by
    by_cases hc : c = 0
    · rw [hc, h1]
    by_cases hd : d = 0
    · rw [hd, h2]
    have h4 : productGram G μ.succ a * productGram G ν.succ b *
        (Matrix.of fun j k => if ![a, b, c, d] j = k then (1 : ℝ) else 0).det = 0 := by
      have h4 (μ : Fin 3) : productGram G μ.succ 0 = 0 := rfl
      by_cases ha : a = 0
      · rw [ha, h4, zero_mul, zero_mul]
      by_cases hb : b = 0
      · rw [hb, h4, mul_zero, zero_mul]
      refine mul_eq_zero_of_right _ (Matrix.det_eq_zero_of_column_eq_zero 0 fun j => if_neg ?_)
      fin_cases j <;> assumption
    rw [h4]
    exact (zero_smul ℝ (β i z c d)).trans (zero_smul ℝ (γ i w c d)).symm
  have h4 := hβ' μ.succ ν.succ
  have h5 := hγ' μ.succ ν.succ
  simp only [selfDual, hz, hw, h3] at h4 h5
  linear_combination (norm := module) (2 : ℝ) • h5 - (2 : ℝ) • h4

namespace BifoldEnds.Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type*} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} (m : D.Model ho hA S δ) (hδ : 0 ≤ δ)

include hδ in
omit [LindelofSpace W] [T2Space W] in
private theorem lt_sign_mul_time {e : κ} {t : ℝ} (ht : 0 < ε e * t) :
    ρ e < ε e * D.time δ e t := by
  rw [D.sign_mul_time]
  linarith

include hδ

/-- **One-forms may be moved** along an end. -/
theorem exists_read_translate (e : κ) {s : ℝ} (hs : 0 ≤ s) {b : FrameOneForm A}
    (hb : P.IsOneForm b) : ∃ b', P.IsOneForm b' ∧
    (∀ i, ∀ x ∈ (N e).atlas.domain i, ∀ t, ε e * t ∈ Ioo 1 4 →
      b' (D.index e i) (timeCons (D.time δ e t) x) =
        b (D.index e i) (timeCons (D.time δ e (t + ε e * s)) x)) ∧
    ∀ (k : ℕ) (p : ℝ × (N e).Slice), ε e * p.1 ∈ Ioo 1 4 →
      m.bundle.forms.orderSize k (m.read b') ((m.ends.endAt e).map p) =
        m.bundle.forms.orderSize k (m.read b) ((m.ends.endAt e).map (p.1 + ε e * s, p.2)) := by
  have h1 := m.isConnection_read hb
  obtain ⟨w, hw, hwb, h2⟩ := exists_moved m.ends e hs (isIdentification_moved m.ends e s).forms h1.1
  obtain ⟨b', hb', rfl⟩ := m.exists_read_eq (a := w) ⟨hw, fun x i => by
    obtain ⟨c, y, h3⟩ := hwb x
    rw [h3, PiLp.smul_apply, Quaternion.re_smul, h1.2, smul_zero]⟩
  refine ⟨b', hb', fun i x hx t ht => ?_, fun k p hp => (h2 p hp.1).2 k⟩
  have ht0 := one_pos.trans ht.1
  have ht' := (add_pos_of_pos_of_nonneg ht0 hs).trans_eq (mul_add_mul (D.sign_mul_self e) t s).symm
  have h3 {b : FrameOneForm A} (hb : P.IsOneForm b) {t : ℝ} (ht : 0 < ε e * t) :=
    (D.isPiece e).isOneForm_slicePart (D.isPullBack e) (lt_sign_mul_time (D := D) hδ ht) hb
  have h4 := pair_eq (N e).metric (N e).convex_domain (h3 hb' ht0).1 (h3 hb ht').1 (h3 hb' ht0).2
    (h3 hb ht').2 fun y => ((m.formMap_toForm e (t, y) hb' ht0).symm.trans (h2 (t, y) ht.1).1).trans
      (m.formMap_toForm e (t + ε e * s, y) hb ht')
  exact funext (Fin.cases (congrFun₂ h4.1 i x) fun μ => congrFun (congrFun₂ h4.2 i x) μ)

omit hδ in
/-- Sections and two-forms have imaginary values. -/
private theorem re_readValue (v : FrameZeroForm A × FrameTwoForm A) (x : Bifold A) (k : Fin 4) :
    (m.readValue v x k).re = 0 := by
  have h1 (q : ℍ[ℝ]) : ((m.turn x).symm q).re = q.re :=
    (InstantonKnot.re_apply_of_map_mul (m.isBundleMap.map_mul x) _).symm.trans
      (congrArg _ ((m.turn x).apply_symm_apply q))
  have h2 (l : Fin 4) : (toValue g hA (-v.1, v.2) x l).re = 0 := by
    refine Fin.cases rfl (fun a => ?_) l
    show (toTwoForm g hA v.2 0 a.succ x + toTwoForm g hA v.2 (a + 1).succ (a + 2).succ x).re = 0
    rw [toTwoForm_eq, toTwoForm_eq, Quaternion.re_add]
    exact add_zero 0
  refine (congrArg QuaternionAlgebra.re (InstantonKnot.formMap_apply_eq _ (m.turn x).symm
    (toValue g hA (-v.1, v.2) x) k)).trans ((h1 _).trans
      (InstantonKnot.QuaternionBundle.re_sum_eq_zero fun l => ?_))
  exact (congrArg (_ * ·) (h2 l)).trans (mul_zero _)

/-- **Sections and two-forms may be moved** along an end. -/
theorem exists_readValue_translate (e : κ) {s : ℝ} (hs : 0 ≤ s) (v : SelfDualPair g P) :
    ∃ v' : SelfDualPair g P,
    (∀ i, ∀ x ∈ (N e).atlas.domain i, ∀ t, ε e * t ∈ Ioo 1 4 →
      v'.1.1 (D.index e i) (timeCons (D.time δ e t) x) =
        v.1.1 (D.index e i) (timeCons (D.time δ e (t + ε e * s)) x) ∧
      v'.1.2 (D.index e i) (timeCons (D.time δ e t) x) =
        v.1.2 (D.index e i) (timeCons (D.time δ e (t + ε e * s)) x)) ∧
    ∀ (k : ℕ) (p : ℝ × (N e).Slice), ε e * p.1 ∈ Ioo 1 4 →
      m.bundle.values.orderSize k (m.readValue v') ((m.ends.endAt e).map p) =
        m.bundle.values.orderSize k (m.readValue v)
          ((m.ends.endAt e).map (p.1 + ε e * s, p.2)) := by
  obtain ⟨w, hw, hwv, h2⟩ := exists_moved m.ends e hs (isIdentification_moved m.ends e s).values
    (m.isSmooth_readValue v)
  obtain ⟨v', rfl⟩ := m.exists_readValue_eq hw fun x i => by
    obtain ⟨c, y, h3⟩ := hwv x
    rw [h3, PiLp.smul_apply, Quaternion.re_smul, m.re_readValue, smul_zero]
  refine ⟨v', fun i x hx t ht => ?_, fun k p hp => (h2 p hp.1).2 k⟩
  have ht0 := one_pos.trans ht.1
  have ht' := (add_pos_of_pos_of_nonneg ht0 hs).trans_eq (mul_add_mul (D.sign_mul_self e) t s).symm
  have hT {t : ℝ} := lt_sign_mul_time (D := D) hδ (e := e) (t := t)
  have h3 (v : SelfDualPair g P) {t : ℝ} (ht : 0 < ε e * t) :
      (N e).bundle.IsZeroForm (fun i x => (-v.1.1) (D.index e i) (timeCons (D.time δ e t) x)) ∧
        (N e).bundle.IsOneForm ((2 : ℝ) • timeContraction (D.index e) v.1.2 (D.time δ e t)) :=
    ⟨(D.isPiece e).isZeroForm_slice (D.isPullBack e) (hT ht) (isZeroForm_neg v.2.1),
      GaugeAnalysis.isOneForm_smul 2
        ((D.isPiece e).isOneForm_timeContraction (D.isPullBack e) v.2.2.1 (hT ht))⟩
  have h4 (v : SelfDualPair g P) {t : ℝ} (ht : 0 < ε e * t) (y : (N e).Slice) :=
    m.formMap_toValue (v := (-v.1.1, v.1.2)) e (t, y) (isZeroForm_neg v.2.1) v.2.2.1 v.2.2.2 ht
  have h5 := pair_eq (N e).metric (N e).convex_domain (h3 v' ht0).1 (h3 v ht').1 (h3 v' ht0).2
    (h3 v ht').2 fun y => ((h4 v' ht0 y).symm.trans (h2 (t, y) ht.1).1).trans (h4 v ht' y)
  have h6 {t : ℝ} (ht : 0 < ε e * t) := (D.isPiece e).timeCons_mem (hT ht) hx
  exact ⟨neg_injective (congrFun₂ h5.1 i x), selfDual_eq
    ((D.isPiece e).gram_timeCons i (hT ht0) hx) ((D.isPiece e).gram_timeCons i (hT ht') hx)
      (v'.2.2.1.2.2.2.1 _ _) (v.2.2.1.2.2.2.1 _ _) (v'.2.2.2 _ _ (h6 ht0)) (v.2.2.2 _ _ (h6 ht'))
        fun μ => smul_right_injective End3 (two_ne_zero' ℝ) (congrFun (congrFun₂ h5.2 i x) μ)⟩

end BifoldEnds.Model

end Official

end FurtherProofs.Orbifold
