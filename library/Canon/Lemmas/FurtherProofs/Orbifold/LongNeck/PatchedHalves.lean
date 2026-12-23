/-
Connections which are near to given ones on both halves of a long neck, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.BoundedEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.QuietEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LocalEquivalence
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GaugeLimits
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Join
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Jumps
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.MatchedGlue
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OtherMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Ends

/-!
# Patching the halves of a long neck over orbifolds

On manifolds with longer and longer necks let connections be given which are close to `a` on the
left half and to `b` on the right half, each up to a gauge transformation of this half.  Let the
limits of `a` and `b` on the necks be equivalent.  In the middle of each neck the two gauge
transformations agree up to a sign, because the limits have a gap.  So the given connections are
close to those which are glued from a pair equivalent to `a` and `b`; there is one such pair for
each choice of the signs.

## Main results

* `FurtherProofs.Orbifold.LongNeck.exists_signs`: the signs in the middle of the necks.
* `FurtherProofs.Orbifold.LongNeck.exists_isClose_glue`.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory
open FurtherProofs.InstantonKnot (norm_tailForm_le toForm translate)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L]
  [I₁.Boundaryless] [MeasurableSpace L] [BorelSpace L] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] [I₂.Boundaryless] [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {a : L → FormSpace} {b : R → FormSpace}
  {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {ι : Type*} {l : Filter ι}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [I.Boundaryless] [∀ i, OrbifoldSpace I (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}

omit [MeasurableSpace E₁] [BorelSpace E₁] in
/-- Transforms of connections carried along an identification. -/
private theorem gaugeTransform_comp {M : Type*} [TopologicalSpace M]
    [OrbifoldSpace I M] {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L]
    {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I₁ L n} {F : QuaternionBundle T}
    {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph L M}
    (h : F'.toMetricBundle.IsIdentification F.toMetricBundle j) {u : M → ℍ[ℝ]} {x : L}
    (hx : x ∈ j.source) (hu : F.IsSmoothAt u (j x)) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F'.gaugeTransform (u ∘ j) (A ∘ j) x = F.gaugeTransform u A (j x) :=
  PiLp.ext fun i => congrArg (fun d => (u (j x))⁻¹ * A (j x) i * u (j x) + (u (j x))⁻¹ * d)
    (h.deriv_comp hx hu.isDiffAt i)

omit [I₁.Boundaryless] [J.Boundaryless] in
/-- A connection is near to its limit far out on an end. -/
private theorem exists_norm_map_sub_le {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W : F'.Ends N ε} {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : W.IsAsymptotic a B) {η : ℝ} (hη : 0 < η) :
    ∃ c, ∀ k t y, c < ε k * t → ‖a ((W.endAt k).map (t, y)) - liftForm (B k y)‖ ≤ η := by
  obtain ⟨A₀, c, h0, h1⟩ := h
  obtain ⟨c', hc'⟩ := h1.exists_norm_le hη
  refine ⟨max (max c c') 0, fun k t y ht => ?_⟩
  obtain ⟨⟨h2, h3⟩, h4⟩ : (c < ε k * t ∧ c' < ε k * t) ∧ 0 < ε k * t := by
    simpa only [max_lt_iff] using ht
  rw [← h0 k t y h2]
  exact hc' _ (h3.le.trans_eq
    (W.isEndSystem.apply_map k (t, y) (((W.endAt k).mem_source_map (t, y)).2 h4)).symm)

omit [I.Boundaryless] in
/-- **The signs in the middle of the necks.**  There the gauge transformations of both halves agree
up to a sign. -/
theorem LongNeck.exists_signs [T2Space L] [T2Space R] [Finite η] [∀ k, ConnectedSpace (K k).Slice]
    (hr : Tendsto r l atTop) (hX : ∀ i, (X i).JoinsEnds (F i) W' W'')
    {B : ∀ k, (Sum.elim K N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {B' : ∀ k, (Sum.elim K N' k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : W'.IsAsymptotic a B) (hB' : W''.IsAsymptotic b B') (hb : F''.IsConnection b)
    {d : ∀ k, (K k).Slice → ℍ[ℝ]} (hd : ∀ k, d k ∈ (K k).bundle.gaugeGroup)
    (hBB' : ∀ k, (K k).bundle.gaugeTransform (d k) (B (.inl k)) = B' (.inl k))
    (hC : ∀ k, ∃ C, (K k).bundle.HasGap (B' (.inl k)) C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ᶠ i in l, ∀ (A : M i → FormSpace) (u : L → ℍ[ℝ]) (v : R → ℍ[ℝ]),
      (∀ x, s x < r i + 1 → F'.IsSmoothAt u x ∧ ‖u x‖ = 1 ∧
        ‖F'.gaugeTransform u (A ∘ (X i).left) x - a x‖ ≤ ε) →
      (∀ x, s' x < r i + 1 → F''.IsSmoothAt v x ∧ ‖v x‖ = 1 ∧
        ‖F''.gaugeTransform v (A ∘ (X i).right) x - b x‖ ≤ ε) →
      ∃ ς : η → ℤˣ, ∀ k (t : ℝ) y, |t - (r i + 3)| < 1 →
        ‖u ((W'.endAt (.inl k)).map (t, y)) * d k y -
          ς k • v ((W''.endAt (.inl k)).map (t - (2 * r i + 6), y))‖ ≤ δ := by
  choose C hC using hC
  have hcon (k : η) : (K k).bundle.IsConnection (B' (.inl k)) := hB'.isConnection hb (.inl k)
  choose D hD0 hD using fun k => (hC k).exists_norm_sub_le_or_slice (hcon k)
  obtain ⟨D', hD'⟩ := (finite_range D).bddAbove
  set m := min δ (1 / 2)
  have hm : 0 < m := by positivity
  set ε : ℝ≥0 := (m / (2 * (|D'| + 1))).toNNReal
  have hε : 0 < ε := Real.toNNReal_pos.2 (by positivity)
  have hDε (k : η) : D k * (2 * ε) ≤ m := by
    have h1 : (ε : ℝ) = m / (2 * (|D'| + 1)) := Real.coe_toNNReal _ (by positivity)
    have h2 : D k ≤ |D'| + 1 := (hD' ⟨k, rfl⟩).trans ((le_abs_self _).trans (by linarith))
    rw [h1, show 2 * (m / (2 * (|D'| + 1))) = m / (|D'| + 1) by field_simp, ← mul_div_assoc,
      div_le_iff₀ (by positivity), mul_comm m]
    gcongr
  obtain ⟨c, hc⟩ := exists_norm_map_sub_le hB (NNReal.coe_pos.2 hε)
  obtain ⟨c', hc'⟩ := exists_norm_map_sub_le hB' (NNReal.coe_pos.2 hε)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hr.eventually_gt_atTop (max 1 (max c c'))] with i hi A u v hu hv
  obtain ⟨hr1, hrc, hrc'⟩ : 1 < r i ∧ c < r i ∧ c' < r i := by simpa only [max_lt_iff] using hi
  have key (k : η) : ∃ ς : ℤˣ, ∀ (t : ℝ) y, |t - (r i + 3)| < 1 →
      ‖u ((W'.endAt (.inl k)).map (t, y)) * d k y -
        ς • v ((W''.endAt (.inl k)).map (t - (2 * r i + 6), y))‖ ≤ δ := by
    set e : OpenPartialHomeomorph (ℝ × (K k).Slice) L := (W'.endAt (.inl k)).map
    set e' : OpenPartialHomeomorph (ℝ × (K k).Slice) R :=
      (translate (K k).Slice (-(2 * r i + 6))).trans (W''.endAt (.inl k)).map
    have he : (K k).bundle.toMetricBundle.cylinder.IsIdentification F'.toMetricBundle e :=
      (W'.endAt (.inl k)).isIdentification
    have he' : (K k).bundle.toMetricBundle.cylinder.IsIdentification F''.toMetricBundle e' :=
      ((K k).bundle.isIdentification_translate _).trans (W''.endAt (.inl k)).isIdentification
    -- the middle of the neck on both halves
    have hp {p : ℝ × (K k).Slice} (hp : |p.1 - (r i + 3)| < 1) :
        (p ∈ e.source ∧ s (e p) < r i + 1 ∧ c < p.1) ∧
          (p ∈ e'.source ∧ s' (e' p) < r i + 1 ∧ c' < -(p.1 + -(2 * r i + 6))) ∧
            (X i).left (e p) = (X i).right (e' p) := by
      obtain ⟨h1, h2⟩ := abs_lt.1 hp
      have h3 : 0 < 1 * p.1 := by linarith
      have h4 : 0 < -1 * (p.1 + -(2 * r i + 6)) := by linarith
      refine ⟨⟨((W'.endAt (.inl k)).mem_source_map p).2 h3, ?_, by linarith⟩,
        ⟨⟨mem_univ _, ((W''.endAt (.inl k)).mem_source_map _).2 h4⟩, ?_, by linarith⟩, ?_⟩
      · refine ((hX i).isEndTime_left.apply_map k p
          (((W'.endAt (.inl k)).mem_source_map p).2 h3)).trans_lt ?_
        change PropertyP.lateTime (1 * p.1 - 1) < _
        rw [PropertyP.lateTime_of_ge (by linarith)]
        linarith
      · refine ((hX i).isEndTime_right.apply_map k (p.1 + -(2 * r i + 6), p.2)
          (((W''.endAt (.inl k)).mem_source_map _).2 h4)).trans_lt ?_
        change PropertyP.lateTime (-1 * (p.1 + -(2 * r i + 6)) - 1) < _
        rw [PropertyP.lateTime_of_ge (by linarith)]
        linarith
      · exact (hX i).apply_neck k p.1 p.2 ⟨by linarith, by linarith⟩
    set A₁ : ℝ × (K k).Slice → FormSpace := A ∘ (X i).left ∘ e
    set u₁ : ℝ × (K k).Slice → ℍ[ℝ] := (u ∘ e) * fun p => d k p.2
    have hdk := QuaternionBundle.static_mem_gaugeGroup (hd k)
    have hu₁ (p : ℝ × (K k).Slice) (h : |p.1 - (r i + 3)| < 1) :
        ((K k).bundle.cylinder.IsSmoothAt u₁ p ∧ ‖u₁ p‖ = 1) ∧
          ‖(K k).bundle.cylinder.gaugeTransform u₁ A₁ p - liftForm (B' (.inl k) p.2)‖ ≤ 2 * ε := by
      obtain ⟨⟨h1, h2, h3⟩, -, -⟩ := hp h
      obtain ⟨h4, h5, h6⟩ := hu _ h2
      have h7 : (K k).bundle.cylinder.IsSmoothAt (u ∘ e) p := (he.isSmoothAt_comp_iff h1).2 h4
      refine ⟨⟨QuaternionBundle.isSmoothAt_mul h7 (hdk.1.isSmoothAt p), ?_⟩, ?_⟩
      · change ‖u (e p) * d k p.2‖ = 1
        rw [norm_mul, h5, one_mul]
        exact (hd k).2 p.2
      · rw [QuaternionBundle.gaugeTransform_mul_apply h7.isDiffAt (hdk.1.isDiffAt p)
          (norm_ne_zero_iff.1 (by rw [Function.comp_apply, h5]; exact one_ne_zero)), ← hBB' k]
        refine (QuaternionBundle.norm_gaugeTransform_static_sub (hd k) _ (B (.inl k)) p.1
          p.2).trans_le ?_
        rw [two_mul]
        refine (norm_sub_le_norm_sub_add_norm_sub _ (a (e p)) _).trans (add_le_add ?_
          (hc (.inl k) p.1 p.2 (h3.trans_eq (one_mul _).symm)))
        rw [← gaugeTransform_comp (F' := (K k).bundle.cylinder) he h1 h4] at h6
        exact h6
    have hv₁ (p : ℝ × (K k).Slice) (h : |p.1 - (r i + 3)| < 1) :
        ((K k).bundle.cylinder.IsSmoothAt (v ∘ e') p ∧ ‖(v ∘ e') p‖ = 1) ∧
          ‖(K k).bundle.cylinder.gaugeTransform (v ∘ e') A₁ p - liftForm (B' (.inl k) p.2)‖ ≤
            2 * ε := by
      obtain ⟨-, ⟨h1, h2, h3⟩, h0⟩ := hp h
      obtain ⟨h4, h5, h6⟩ := hv _ h2
      refine ⟨⟨(he'.isSmoothAt_comp_iff h1).2 h4, h5⟩, ?_⟩
      have h7 : A₁ p = ((A ∘ (X i).right) ∘ e') p := congrArg A h0
      rw [QuaternionBundle.gaugeTransform_apply_congr (v ∘ e') h7, gaugeTransform_comp
        (F' := (K k).bundle.cylinder) he' h1 h4,
        two_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (b (e' p)) _).trans (add_le_add h6
        (hc' (.inl k) (p.1 + -(2 * r i + 6)) p.2 (h3.trans_eq (neg_one_mul _).symm)))
    have hS : IsPreconnected {p : ℝ × (K k).Slice | |p.1 - (r i + 3)| < 1} := by
      have h1 : {p : ℝ × (K k).Slice | |p.1 - (r i + 3)| < 1} =
          Metric.ball (r i + 3) 1 ×ˢ univ := by
        ext p
        simp [Real.dist_eq]
      exact h1 ▸ (convex_ball _ _).isPreconnected.prod isPreconnected_univ
    rcases QuaternionBundle.forall_norm_sub_le_or (F := (K k).bundle.cylinder) (u := u₁)
      (v := v ∘ e') hS (fun p h => (hu₁ p h).1) (fun p h => (hv₁ p h).1.1)
      (δ := D k * (2 * ε)) (((hDε k).trans (min_le_right _ _)).trans_lt one_half_lt_one)
      (fun p h => hD k A₁ u₁ (v ∘ e') p.1 (2 * ε) (fun w hw y => by
        obtain ⟨⟨h1, h2⟩, h3⟩ : ((K k).bundle.cylinder.IsSmoothAt w (p.1, y) ∧ ‖w (p.1, y)‖ = 1) ∧
            ‖(K k).bundle.cylinder.gaugeTransform w A₁ (p.1, y) - liftForm (B' (.inl k) y)‖ ≤
              2 * ε := by
          rcases hw with rfl | rfl
          exacts [hu₁ (p.1, y) h, hv₁ (p.1, y) h]
        exact ⟨h1, h2, (norm_tailForm_le ((K k).bundle.cylinder.gaugeTransform w A₁ (p.1, y) -
          liftForm (B' (.inl k) y))).trans h3⟩) p.2) with h | h
    · refine ⟨1, fun t y ht => ?_⟩
      rw [one_smul, sub_eq_add_neg t]
      exact (h (t, y) ht).trans ((hDε k).trans (min_le_left _ _))
    · refine ⟨-1, fun t y ht => ?_⟩
      rw [Units.neg_smul, one_smul, sub_neg_eq_add, sub_eq_add_neg t]
      exact (h (t, y) ht).trans ((hDε k).trans (min_le_left _ _))
  choose ς hς using key
  exact ⟨ς, hς⟩

variable [MeasurableSpace E] [BorelSpace E] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [∀ i, SigmaCompactSpace (M i)] [T2Space L]

omit [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R] [I₂.Boundaryless]
  [∀ (i : ι), SigmaCompactSpace (M i)] in
/-- **The connections on one half** of the manifolds with necks. -/
private theorem eventually_isClose_half {C : ℝ≥0} (hC : F'.imaginaryForms.IsEmbedded C)
    {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} (hr : Tendsto r l atTop)
    (hX : ∀ i, F'.toMetricBundle.IsIdentification (F i).toMetricBundle (X i).left)
    {G : ∀ i, M i → FormSpace} {a₁ : L → FormSpace} (ha₁ : F'.IsConnection a₁)
    {δ : ι → F'.imaginaryForms.jets} (hδ : Tendsto δ l (𝓝 0))
    (hG : ∀ ε > 0, ∀ᶠ i in l, (X i).IsNear (G i) a₁ (δ i) ε) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ (A : M i → FormSpace) (u : L → ℍ[ℝ]), (F i).IsConnection A →
      (∀ x, s x < r i + 1 → F'.IsSmoothAt u x ∧ ‖u x‖ = 1 ∧
        ‖F'.gaugeTransform u (A ∘ (X i).left) x - a₁ x‖ ≤ ε) →
      (∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (fun x => F'.gaugeTransform u (A ∘ (X i).left) x - a₁ x)
        p (T'.volume.restrict {x | s x < r i + 1}) ≤ ε) →
      (T i).IsClose univ
        ({y | (X i).time y < 1}.indicator ((F i).gaugeTransform (u ∘ (X i).left.symm) A))
        ({y | (X i).time y < 1}.indicator (G i)) (2 * ε) := by
  have h1 : ∀ᶠ i in l, ∀ p ∈ ({2, 4} : Set ℝ≥0∞),
      eLpNorm (F'.imaginaryForms.jetValue (δ i)) p T'.volume ≤ ε := by
    have h2 := ((F'.imaginaryForms.jetValue.continuous.tendsto 0).comp hδ).enorm
    rw [map_zero, enorm_zero] at h2
    have h3 : Tendsto (fun i => (C : ℝ≥0∞) * ‖δ i‖ₑ) l (𝓝 0) := by
      have h4 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞))
        (ENNReal.tendsto_ofReal (tendsto_zero_iff_norm_tendsto_zero.1 hδ)) (.inr ENNReal.coe_ne_top)
      simpa only [ENNReal.ofReal_zero, mul_zero, ofReal_norm] using h4
    have h0 : (0 : ℝ≥0∞) < ε := by exact_mod_cast hε
    filter_upwards [h2.eventually_le_const h0, h3.eventually_le_const h0] with i h4 h5 p hp
    rcases hp with rfl | rfl
    · exact (Lp.enorm_def _).symm.trans_le h4
    · exact (hC (δ i)).trans h5
  filter_upwards [hG 1 one_pos, h1, hr.eventually_gt_atTop 2]
    with i hGi hi hri A u hA hu hu'
  obtain ⟨d, hd, -, hd1, hdG⟩ := hGi
  obtain ⟨A', hA', hAA'⟩ := LongNeck.exists_isConnection_left (X := X i) (hX i) hA
    (b := r i + 1) (by linarith)
  set S : Set L := {x | s x < r i + 1}
  set U : Set (M i) := {y | (X i).time y < 1}
  have hS : IsOpen S := isOpen_lt (X i).isNeckTime_left.contMDiff.continuous continuous_const
  have hA'u {x : L} (hx : x ∈ S) : F'.gaugeTransform u A' x =
      F'.gaugeTransform u (A ∘ (X i).left) x :=
    QuaternionBundle.gaugeTransform_apply_congr u (hAA' x (le_of_lt hx)).eq_of_nhds
  set g : L → ℝ := S.indicator fun x => ‖F'.gaugeTransform u A' x - a₁ x‖
  have hg : AEStronglyMeasurable g T'.volume :=
    QuaternionBundle.aestronglyMeasurable_indicator_norm_sub hA' ha₁ hS
      fun x hx => ⟨(hu x hx).1, (hu x hx).2.1⟩
  have hg0 (x : L) : 0 ≤ g x := indicator_nonneg (fun _ _ => norm_nonneg _) x
  have hgε (x : L) : g x ≤ ε := by
    refine indicator_le' (fun x hx => ?_) (fun _ _ => ε.coe_nonneg) x
    rw [hA'u hx]
    exact (hu x hx).2.2
  set f : L → ℝ := fun x => g x + ‖d x‖
  have hdm : AEStronglyMeasurable (fun x => ‖d x‖) T'.volume :=
    hd.isSmooth.continuous_norm.aestronglyMeasurable
  have h2 (y : M i) : ‖U.indicator ((F i).gaugeTransform (u ∘ (X i).left.symm) A) y -
      U.indicator (G i) y‖ ≤ (X i).left.symm.source.indicator (f ∘ (X i).left.symm) y := by
    by_cases hy : y ∈ U
    · have hy' : (X i).time y < 1 := hy
      obtain ⟨h3, h5⟩ := (X i).apply_left_symm (y := y) (by linarith)
      have h4 : (X i).left ((X i).left.symm y) = y := (X i).left.right_inv h3
      have h6 : s ((X i).left.symm y) < r i + 1 := by linarith
      have h7 : (F i).gaugeTransform (u ∘ (X i).left.symm) A y =
          F'.gaugeTransform u A' ((X i).left.symm y) := by
        rw [hA'u h6, ← gaugeTransform_comp (hX i).symm h3 (hu _ h6).1]
        exact QuaternionBundle.gaugeTransform_apply_congr _ (congrArg A h4.symm)
      have h8 := hdG ((X i).left.symm y) (by linarith)
      rw [h4] at h8
      rw [indicator_of_mem hy, indicator_of_mem hy, indicator_of_mem (by exact h3), h7, h8,
        ← sub_sub]
      refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) (toForm.norm_map _).le)
      exact (indicator_of_mem (s := S) h6 fun x => ‖F'.gaugeTransform u A' x - a₁ x‖).symm
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, sub_zero, norm_zero]
      exact indicator_nonneg (fun _ _ => add_nonneg (hg0 _) (norm_nonneg _)) _
  refine ⟨⟨ε + 1, fun y => (h2 y).trans (indicator_le' (fun _ _ => add_le_add (hgε _) (hd1 _))
    (fun _ _ => by positivity) y)⟩, fun p hp => ?_, fun x hx => absurd (mem_univ x) hx⟩
  have hp1 : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  refine (eLpNorm_mono_real h2).trans (((hX i).toIsIdentification.symm.eLpNorm_indicator_comp
    (hg.add hdm)).trans_le ((eLpNorm_indicator_le _).trans
      ((eLpNorm_add_le hg hdm hp1).trans ?_)))
  rw [two_mul]
  refine add_le_add ?_ ?_
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.measurableSet, eLpNorm_norm]
    refine (eLpNorm_congr_ae ((ae_restrict_mem hS.measurableSet).mono fun x hx => ?_)).trans_le
      (hu' p hp)
    exact congrArg (· - a₁ x) (hA'u hx)
  · rw [eLpNorm_norm]
    exact (eLpNorm_congr_ae hd.fst_ae_eq.symm).trans_le (hi p hp)

variable [SigmaCompactSpace L]

omit [SigmaCompactSpace L] [T2Space L] [I₁.Boundaryless] in
/-- The product of a gauge transformation of a part of a half with one of the half. -/
theorem QuaternionBundle.isNear_gaugeTransform_mul {g u : L → ℍ[ℝ]} {A : L → FormSpace} {S : Set L}
    {ε : ℝ≥0} (hS : MeasurableSet S) (hg : g ∈ F'.gaugeGroup)
    (hu : ∀ x ∈ S, F'.IsSmoothAt u x ∧ ‖u x‖ = 1 ∧ ‖F'.gaugeTransform u A x - a x‖ ≤ ε)
    (hu' : ∀ p ∈ ({2, 4} : Set ℝ≥0∞),
      eLpNorm (fun x => F'.gaugeTransform u A x - a x) p (T'.volume.restrict S) ≤ ε) :
    (∀ x ∈ S, F'.IsSmoothAt (u * g) x ∧ ‖(u * g) x‖ = 1 ∧
      ‖F'.gaugeTransform (u * g) A x - F'.gaugeTransform g a x‖ ≤ ε) ∧
    ∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (fun x => F'.gaugeTransform (u * g) A x -
      F'.gaugeTransform g a x) p (T'.volume.restrict S) ≤ ε := by
  have h1 (x : L) (hx : x ∈ S) : ‖F'.gaugeTransform (u * g) A x - F'.gaugeTransform g a x‖ =
      ‖F'.gaugeTransform u A x - a x‖ := by
    rw [QuaternionBundle.gaugeTransform_mul_apply (hu x hx).1.isDiffAt (hg.1.isDiffAt x)
      (norm_ne_zero_iff.1 (by rw [(hu x hx).2.1]; exact one_ne_zero)),
      QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (hg.2 x)]
  refine ⟨fun x hx => ⟨QuaternionBundle.isSmoothAt_mul (hu x hx).1 (hg.1.isSmoothAt x), ?_,
    (h1 x hx).trans_le (hu x hx).2.2⟩, fun p hp => ?_⟩
  · rw [Pi.mul_apply, norm_mul, (hu x hx).2.1, hg.2, one_mul]
  · exact (eLpNorm_congr_norm_ae ((ae_restrict_mem hS).mono h1)).trans_le (hu' p hp)

variable [Finite η] [Finite κ]

omit [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R] [T2Space L]
  [∀ i, SigmaCompactSpace (M i)] [I₂.Boundaryless] [SigmaCompactSpace L] in
/-- The volume of the middle of the necks. -/
private theorem exists_volume_le (hX : ∀ i, (X i).JoinsEnds (F i) W' W'') :
    ∃ V : ℝ≥0, ∀ i, 1 < r i → (T i).volume {y | |(X i).time y - 0| < 1} ≤ V := by
  obtain ⟨C, hC⟩ := W'.isEndSystem.exists_volume_Icc_le
  refine ⟨C * 2, fun i hi => ?_⟩
  set S : Set (M i) := {y | |(X i).time y - 0| < 1}
  have hS : MeasurableSet S := (isOpen_lt ((X i).isNeckTime.contMDiff.continuous.sub
    continuous_const).abs continuous_const).measurableSet
  have h1 : S ⊆ (X i).left.target := fun y hy => by
    rw [(X i).isNeckHalf_left.target_eq]
    have h2 : |(X i).time y - 0| < 1 := hy
    show (X i).time y < r i
    linarith [(abs_lt.1 h2).2]
  have h2 := (hX i).isIdentification_left.toIsIdentification
  rw [← inter_eq_left.2 h1, ← Measure.restrict_apply hS, ← h2.map_restrict,
    Measure.map_apply_of_aemeasurable h2.aemeasurable hS,
    Measure.restrict_apply' (X i).left.open_source.measurableSet]
  refine (measure_mono fun x hx => ?_).trans ((hC (r i + 2) (r i + 4)).trans_eq ?_)
  · have h3 : |(X i).time ((X i).left x) - 0| < 1 := hx.1
    have h4 : x ∈ (X i).left.source := hx.2
    rw [(X i).isNeckHalf_left.source_eq] at h4
    rw [(X i).isNeckHalf_left.apply_eq x h4, sub_zero, abs_lt] at h3
    obtain ⟨k, t, y, h5, rfl, h6, h7⟩ := (hX i).isEndTime_left.exists_map_eq
      (Φ := fun k => (W'.toEnd k).toEnd) W'.isEndSystem (by linarith [h3.1] : 0 < s x)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rw [add_sub_add_left_eq_sub]
    norm_num

variable [Finite κ'] [T2Space R] [∀ i, T2Space (M i)] [∀ k, ConnectedSpace (K k).Slice]

omit [SigmaCompactSpace L] [∀ (i : ι), SigmaCompactSpace (M i)] in
/-- **Patching**, with gauge transformations `g ς` and `h ς` of the halves which differ by the signs
`ς` on the necks. -/
private theorem eventually_exists_isClose (hr : Tendsto r l atTop)
    (hX : ∀ i, (X i).JoinsEnds (F i) W' W'') (ha : F'.IsConnection a) (hb : F''.IsConnection b)
    {B : ∀ k, (Sum.elim K N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {B' : ∀ k, (Sum.elim K N' k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : W'.IsAsymptotic a B) (hB' : W''.IsAsymptotic b B')
    {d : ∀ k, (K k).Slice → ℍ[ℝ]} (hd : ∀ k, d k ∈ (K k).bundle.gaugeGroup)
    (hBB' : ∀ k, (K k).bundle.gaugeTransform (d k) (B (.inl k)) = B' (.inl k))
    (hC : ∀ k, ∃ C, (K k).bundle.HasGap (B' (.inl k)) C)
    {g : (η → ℤˣ) → L → ℍ[ℝ]} {h : (η → ℤˣ) → R → ℍ[ℝ]} (hg : ∀ ς, g ς ∈ F'.gaugeGroup)
    (hh : ∀ ς, h ς ∈ F''.gaugeGroup) (hgh : ∀ ς, ∃ c, ∀ k (t t' : ℝ) y, c < t → c < -t' →
      g ς ((W'.endAt (.inl k)).map (t, y)) =
        ς k • (d k y * h ς ((W''.endAt (.inl k)).map (t', y))))
    (hgh' : ∀ ς, W'.AreMatched W'' (F'.gaugeTransform (g ς) a) (F''.gaugeTransform (h ς) b))
    {A : ∀ i, M i → FormSpace} (hA : ∀ i, (F i).IsConnection (A i))
    (hL : ∀ δ : ℝ≥0, 0 < δ →
      ∀ᶠ i in l, F'.IsQuiet {a} (A i ∘ (X i).left) {x | s x < r i + 1} δ)
    (hR : ∀ δ : ℝ≥0, 0 < δ →
      ∀ᶠ i in l, F''.IsQuiet {b} (A i ∘ (X i).right) {x | s' x < r i + 1} δ)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∃ ς, ∃ u ∈ (F i).gaugeGroup, (T i).IsClose univ ((F i).gaugeTransform u (A i))
      ((X i).glue (F'.gaugeTransform (g ς) a) (F''.gaugeTransform (h ς) b)) δ := by
  obtain ⟨C₁, hC₁⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨C₂, hC₂⟩ := W''.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨V, hV⟩ := exists_volume_le hX
  set δ' : ℝ≥0 := min (1 / 2) (δ / (16 * (1 + V)))
  have hδ' : 0 < δ' := by positivity
  obtain ⟨ε₀, hε₀, hs⟩ := LongNeck.exists_signs hr hX hB hB' hb hd hBB' hC (NNReal.coe_pos.2 hδ')
  set ε := min ε₀ (δ / 16)
  have hε : 0 < ε := by positivity
  choose c hc using hgh
  obtain ⟨c', hc'⟩ := (finite_range c).bddAbove
  choose hn hn' using fun ς => (hgh' ς).exists_isNear_glue hr hX
  choose δ₁ h1 h1' using hn
  choose δ₂ h2 h2' using hn'
  filter_upwards [hs, eventually_all.2 fun ς => eventually_isClose_half
      (F'.imaginaryForms.isEmbedded hC₁) hr (fun i => (hX i).isIdentification_left)
      (ha.gaugeTransform (hg ς)) (h1 ς) (h1' ς) hε,
    eventually_all.2 fun ς => eventually_isClose_half (X := fun i => (X i).swap)
      (F''.imaginaryForms.isEmbedded hC₂) hr (fun i => (hX i).isIdentification_right)
      (hb.gaugeTransform (hh ς)) (h2 ς) (h2' ς) hε, hL ε hε, hR ε hε,
    hr.eventually_gt_atTop (max 1 c')] with i hs hL' hR' hLi hRi hri
  obtain ⟨hr1, hrc⟩ := max_lt_iff.1 hri
  obtain ⟨_, rfl, u, hu, hu'⟩ := hLi
  obtain ⟨_, rfl, v, hv, hv'⟩ := hRi
  have hε₀ε : (ε : ℝ) ≤ ε₀ := NNReal.coe_le_coe.2 (min_le_left _ _)
  obtain ⟨ς, hς⟩ := hs (A i) u v
    (fun x hx => ⟨(hu x hx).1, (hu x hx).2.1, (hu x hx).2.2.trans hε₀ε⟩)
    fun x hx => ⟨(hv x hx).1, (hv x hx).2.1, (hv x hx).2.2.trans hε₀ε⟩
  obtain ⟨hu₁, hu₁'⟩ := QuaternionBundle.isNear_gaugeTransform_mul
    (isOpen_lt (X i).isNeckTime_left.contMDiff.continuous continuous_const).measurableSet (hg ς) hu
    hu'
  obtain ⟨hv₁, hv₁'⟩ := QuaternionBundle.isNear_gaugeTransform_mul
    (isOpen_lt (X i).isNeckTime_right.contMDiff.continuous continuous_const).measurableSet (hh ς) hv
    hv'
  have h3 {y : M i} (hy : (X i).time y < 1) := (X i).apply_left_symm (hy.trans hr1)
  have h4 {y : M i} (hy : -(X i).time y < 1) : y ∈ (X i).right.target ∧
      s' ((X i).right.symm y) = -(X i).time y + r i := (X i).swap.apply_left_symm (hy.trans hr1)
  have h5 (y : M i) (hy : |(X i).time y - 0| < 1) :
      ‖((u * g ς) ∘ (X i).left.symm) y - ((v * h ς) ∘ (X i).right.symm) y‖ ≤ δ' := by
    rw [sub_zero, abs_lt] at hy
    obtain ⟨h6, h7⟩ := h3 hy.2
    obtain ⟨k, t, z, ht, h8, h9, h10⟩ := (hX i).exists_map_eq (x := (X i).left.symm y)
      (by linarith) (by linarith)
    rw [(X i).left.right_inv h6] at h10
    have hcς : c ς ≤ c' := hc' (mem_range_self ς)
    have h11 := hc ς k t (t - (2 * r i + 6)) z (by linarith) (by linarith)
    have h12 := hς k t z (abs_lt.2 ⟨by linarith, by linarith⟩)
    rw [Function.comp_apply, Function.comp_apply, h10, ← h8, Pi.mul_apply, Pi.mul_apply, h11]
    generalize u ((W'.endAt (.inl k)).map (t, z)) = q at h12 ⊢
    generalize v ((W''.endAt (.inl k)).map (t - (2 * r i + 6), z)) = q' at h12 ⊢
    have h13 := (hh ς).2 ((W''.endAt (.inl k)).map (t - (2 * r i + 6), z))
    generalize h ς ((W''.endAt (.inl k)).map (t - (2 * r i + 6), z)) = p at h13 ⊢
    rcases Int.units_eq_one_or (ς k) with h14 | h14 <;> rw [h14] at h12 ⊢
    · rw [one_smul] at h12 ⊢
      rwa [← mul_assoc, ← sub_mul, norm_mul, h13, mul_one]
    · rw [Units.neg_smul, one_smul, sub_neg_eq_add] at h12
      rwa [Units.neg_smul, one_smul, mul_neg, ← neg_add', ← mul_assoc, ← add_mul, norm_neg,
        norm_mul, h13, mul_one]
  have h6 : {y | (X i).swap.time y < 1} = {y | 0 - 1 < (X i).time y} := by
    ext y
    show -(X i).time y < 1 ↔ 0 - 1 < (X i).time y
    rw [neg_lt, zero_sub]
  have h7 := hR' ς (A i) (v * h ς) (hA i) hv₁ hv₁'
  rw [h6] at h7
  obtain ⟨w, hw, hw'⟩ := QuaternionBundle.exists_isClose_of_halves (c := 0)
    (u := (u * g ς) ∘ (X i).left.symm) (v := (v * h ς) ∘ (X i).right.symm) (X i).isNeckTime (hA i)
    ((X i).isConnection_glue (hX i).isIdentification_left (hX i).isIdentification_right
      (ha.gaugeTransform (hg ς)) (hb.gaugeTransform (hh ς)))
    (fun y hy => by
      obtain ⟨h8, h9⟩ := h3 (y := y) (by linarith)
      have h10 := hu₁ ((X i).left.symm y) (by show s ((X i).left.symm y) < r i + 1; linarith)
      exact ⟨((hX i).isIdentification_left.symm.isSmoothAt_comp_iff h8).2 h10.1, h10.2.1⟩)
    (fun y hy => by
      obtain ⟨h8, h9⟩ := h4 (y := y) (by linarith)
      have h10 := hv₁ ((X i).right.symm y) (by show s' ((X i).right.symm y) < r i + 1; linarith)
      exact ⟨((hX i).isIdentification_right.symm.isSmoothAt_comp_iff h8).2 h10.1, h10.2.1⟩)
    (min_le_left _ _ : δ' ≤ 1 / 2) h5 (by simpa using hL' ς (A i) (u * g ς) (hA i) hu₁ hu₁') h7
    (hV i hr1)
  refine ⟨ς, w, hw, hw'.mono subset_rfl ?_⟩
  have h8 : δ' * (1 + V) ≤ δ / 16 := by
    refine (mul_le_mul_left (min_le_right _ _) _).trans_eq ?_
    field_simp
  have h9 : ε ≤ δ / 16 := min_le_right _ _
  norm_cast
  calc 4 * (2 * ε) + 8 * (δ' * (1 + V)) ≤ 4 * (2 * (δ / 16)) + 8 * (δ / 16) := by gcongr
    _ = δ := by ring

omit [SigmaCompactSpace L] [∀ (i : ι), SigmaCompactSpace (M i)] in
/-- **Connections which are near to given ones on both halves** of longer and longer necks are near
to connections glued from a pair which is equivalent to the given one on each half.  There is one
pair for each choice of signs on the necks. -/
theorem LongNeck.exists_isClose_glue (hr : Tendsto r l atTop)
    (hX : ∀ i, (X i).JoinsEnds (F i) W' W'') (hab : W'.CanBeJoined W'' a b)
    (ha : F'.IsConnection a) (hb : F''.IsConnection b)
    {B : ∀ k, (Sum.elim K N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {B' : ∀ k, (Sum.elim K N' k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : W'.IsAsymptotic a B) (hB' : W''.IsAsymptotic b B')
    (hBB' : ∀ k, (K k).bundle.IsGaugeEquivalent (B (.inl k)) (B' (.inl k)))
    (hC : ∀ k, ∃ C, (K k).bundle.HasGap (B' (.inl k)) C) :
    ∃ p : (η → ℤˣ) → (L → FormSpace) × (R → FormSpace),
      (∀ ς, F'.IsGaugeEquivalent a (p ς).1 ∧ F''.IsGaugeEquivalent b (p ς).2 ∧
        W'.AreMatched W'' (p ς).1 (p ς).2) ∧
      ∀ A : ∀ i, M i → FormSpace, (∀ i, (F i).IsConnection (A i)) →
        (∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l, F'.IsQuiet {a} (A i ∘ (X i).left) {x | s x < r i + 1} δ) →
        (∀ δ : ℝ≥0, 0 < δ →
          ∀ᶠ i in l, F''.IsQuiet {b} (A i ∘ (X i).right) {x | s' x < r i + 1} δ) →
        ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l, ∃ ς, ∃ u ∈ (F i).gaugeGroup,
          (T i).IsClose univ ((F i).gaugeTransform u (A i)) ((X i).glue (p ς).1 (p ς).2) δ := by
  choose d hd hBB' using hBB'
  have hsd (ς : η → ℤˣ) (k : η) : (fun y => ς k • d k y) ∈ (K k).bundle.gaugeGroup ∧
      (K k).bundle.gaugeTransform (fun y => ς k • d k y) (B (.inl k)) = B' (.inl k) := by
    rcases Int.units_eq_one_or (ς k) with h | h
    · simp only [h, one_smul]
      exact ⟨hd k, hBB' k⟩
    · simp only [h, Units.neg_smul, one_smul]
      exact ⟨QuaternionBundle.neg_mem_gaugeGroup (hd k), funext fun y =>
        (QuaternionBundle.gaugeTransform_neg ((hd k).1.isDiffAt y) _).trans (congrFun (hBB' k) y)⟩
  choose g hg h hh v v' c hv hv' hgv hhv hvv using fun ς =>
    hab a b B B' (.refl a) (.refl b) hB hB' _ (fun k => (hsd ς k).1) fun k => (hsd ς k).2
  have hgh (ς : η → ℤˣ) :
      W'.AreMatched W'' (F'.gaugeTransform (g ς) a) (F''.gaugeTransform (h ς) b) := by
    refine ⟨_, _, hB.gaugeTransform (hg ς) (hv ς) (hgv ς), hB'.gaugeTransform (hh ς) (hv' ς)
      (hhv ς), fun k => ?_⟩
    have h1 : v ς (.inl k) = fun y : (K k).Slice => ς k • d k y * v' ς (.inl k) y :=
      funext (hvv ς k)
    exact (congrArg (fun u => (K k).bundle.gaugeTransform u (B (.inl k))) h1).trans
      ((QuaternionBundle.gaugeTransform_mul (hsd ς k).1 (hv' ς (.inl k)) _).trans
        (congrArg _ (hsd ς k).2))
  refine ⟨fun ς => (F'.gaugeTransform (g ς) a, F''.gaugeTransform (h ς) b), fun ς =>
    ⟨⟨g ς, hg ς, rfl⟩, ⟨h ς, hh ς, rfl⟩, hgh ς⟩, fun A hA hL hR δ hδ => ?_⟩
  refine eventually_exists_isClose hr hX ha hb hB hB' hd hBB' hC hg hh (fun ς => ⟨c ς, ?_⟩) hgh hA
    hL hR hδ
  intro k t t' y ht ht'
  rw [hgv ς (.inl k) t y (ht.trans_eq (one_mul t).symm),
    hhv ς (.inl k) t' y (ht'.trans_eq (neg_one_mul t').symm), hvv ς k y, smul_mul_assoc]

end FurtherProofs.Orbifold
