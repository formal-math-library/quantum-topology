/-
Solutions which converge before later and later times have little energy far out.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.EndEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.NearConstant
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Asymptotic

/-!
# Convergent solutions are quiet

On a four-orbifold with cylindrical ends let solutions converge up to later and later times.  If
they have less and less energy near these times, then they have little energy far out on the ends,
up to these times.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_lintegral_between_le`: the energy on a
  piece of an end where a solution is near a connection of the slice.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_lintegral_le_of_isClose`: the energy of
  convergent solutions far out.
-/

open scoped Quaternion Topology ENNReal NNReal
open Set Filter MeasureTheory
open FurtherProofs.InstantonKnot (pathForm timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

section End

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  [I.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}
  {u : M → ℍ[ℝ]}

/-- Transforms of connections which solve the equation of an end at one point. -/
private theorem End.selfDualCurvature_gaugeTransform_add (e : F.End J) (hA : F.IsConnection A)
    (hu : u ∈ F.gaugeGroup) {t : ℝ} (ht : 0 < e.toEnd.sign * t) {y : e.toEnd.Slice} {i : Fin 3}
    (h : F.selfDualCurvature A i (e.toEnd.map (t, y)) + e.term.toFun (e.slice A t) y i = 0) :
    F.selfDualCurvature (F.gaugeTransform u A) i (e.toEnd.map (t, y)) +
      e.term.toFun (e.slice (F.gaugeTransform u A) t) y i = 0 := by
  rw [e.slice_gaugeTransform hu.1 A ht, selfDualCurvature_gaugeTransform (hA.1.isDiffAt _)
    (hu.1.isSmoothAt _) (ne_zero_of_mem_gaugeGroup hu _), e.term.toFun_gaugeTransform
      (e.isConnection_slice hA ht) (e.slice_mem_gaugeGroup hu ht), ← add_mul, ← mul_add, h,
    mul_zero, zero_mul]

end End

namespace Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)

/-- **The energy on a piece of an end** on which a solution is near a connection of the slice. -/
theorem exists_lintegral_between_le {k : κ} {B : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : (N k).bundle.IsConnection B) : ∃ K : ℝ, ∀ ⦃A : M → FormSpace⦄ ⦃a b δ C : ℝ⦄,
      F.IsConnection A → 1 ≤ a → a + 2 ≤ b → 0 < δ → δ ≤ 1 → 0 ≤ C →
      (∀ t y, a ≤ ε k * t → ε k * t ≤ b → ∀ i : Fin 3,
        F.selfDualCurvature A i ((W.endAt k).map (t, y)) +
          (N k).term.toFun ((W.toEnd k).slice A t) y i = 0) →
      (∀ t y, a ≤ ε k * t → ε k * t ≤ b → ‖A ((W.endAt k).map (t, y)) - liftForm (B y)‖ ≤ δ) →
      ∫⁻ x in {x | a < W.time x ∧ W.time x ≤ b} ∩ (W.endAt k).map.target,
        F.endDensity W.time A x ∂T.volume ≤ ENNReal.ofReal C →
      ∫⁻ x in {x | a + 1 < W.time x ∧ W.time x ≤ b - 1} ∩ (W.endAt k).map.target,
        F.endDensity W.time A x ∂T.volume ≤ ENNReal.ofReal (K * (1 + C) * δ) := by
  obtain ⟨K, hK⟩ := (N k).term.exists_integral_sliceEnergy_le hB
  refine ⟨K, fun A a b δ C hA ha hab hδ hδ1 hC hs hAB hE => ?_⟩
  obtain ⟨D, hD, hDA, hDs⟩ := W.exists_isConnection (k := k) hA
  have h1 {c d : ℝ} (hc : a ≤ c) (hcd : c ≤ d) := W.ofReal_abs_integral_sliceEnergy (k := k) hA hD
    (a := c) (b := d) (by linarith) hcd fun p hp => hDA p (by linarith)
  have h2 {c d : ℝ} (hc : a ≤ c) (hcd : c ≤ d) (hd : d ≤ b) :
      |∫ t in (ε k * c)..(ε k * d), (N k).bundle.sliceEnergy D t| ≤ C := by
    rw [← ENNReal.ofReal_le_ofReal_iff hC, h1 hc hcd]
    refine (lintegral_mono_set (inter_subset_inter_left _ fun x hx => ?_)).trans hE
    exact ⟨hc.trans_lt hx.1, hx.2.trans hd⟩
  have h3 {t : ℝ} (ht : a ≤ ε k * t) (ht' : ε k * t ≤ b) :
      (∀ y i, (N k).bundle.cylinder.selfDualCurvature D i (t, y) +
        (N k).term.toFun (timeSlice D t) y i = 0) ∧
      ∀ y, ‖D (t, y) - pathForm (fun _ => B) (t, y)‖ ≤ δ := by
    obtain ⟨h3, h4⟩ := hDs t (ha.trans ht)
    refine ⟨fun y i => ?_, fun y => ?_⟩
    · rw [h3, h4]
      exact hs t y ht ht' i
    · rw [(hDA (t, y) (ha.trans ht)).eq_of_nhds]
      exact hAB t y ht ht'
  rw [← h1 (by linarith) (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 := h2 le_rfl (le_add_of_nonneg_right zero_le_one) (by linarith)
  have h5 := h2 (c := b - 1) (d := b) (by linarith) (by linarith) le_rfl
  rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h
  · simp only [h, one_mul] at h3 h4 h5 ⊢
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith)
      fun t _ => (N k).bundle.sliceEnergy_nonneg D t)]
    exact hK hδ hδ1 hab ⟨hD, fun t ht => (h3 ht.1 ht.2).1⟩ (fun t ht => (h3 ht.1 ht.2).2)
      ((le_abs_self _).trans h4) ((le_abs_self _).trans h5)
  · simp only [h, neg_one_mul] at h3 h4 h5 ⊢
    rw [intervalIntegral.integral_symm, abs_neg] at h4 h5 ⊢
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith)
      fun t _ => (N k).bundle.sliceEnergy_nonneg D t)]
    have h6 := hK (A := D) (a := -b) (b := -a) (C := C) hδ hδ1 (by linarith)
      ⟨hD, fun t ht => (h3 (by linarith [ht.2]) (by linarith [ht.1])).1⟩
      (fun t ht => (h3 (by linarith [ht.2]) (by linarith [ht.1])).2)
    rw [show -b + 1 = -(b - 1) by ring, show -a - 1 = -(a + 1) by ring] at h6
    exact h6 ((le_abs_self _).trans h5) ((le_abs_self _).trans h4)

omit [J.Boundaryless] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] in
/-- The energy of a transform of a connection, near a point. -/
private theorem endDensity_gaugeTransform {τ : M → ℝ} {A A' : M → FormSpace}
    (hA : F.IsConnection A') {g : M → ℍ[ℝ]} (hg : g ∈ F.gaugeGroup) {x : M} (h : A' =ᶠ[𝓝 x] A) :
    F.endDensity τ (F.gaugeTransform g A') x = F.endDensity τ A x :=
  (F.isEnergyPart_endDensity τ).eq_of_curvature_eq (hg.2 x) fun i j => by
    rw [curvature_gaugeTransform (hA.1.isDiffAt x) (hg.1.isSmoothAt x)
      (ne_zero_of_mem_gaugeGroup hg x), curvature_congr h]

end Ends

end FurtherProofs.Orbifold.QuaternionBundle

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} (W : F.Ends N ε) {ι : Type*} {l : Filter ι}
  {A : ι → M → FormSpace} {B : M → FormSpace} {x : ∀ k, (N k).CriticalClass} {t : ι → ℝ} {R : ℝ}

/-- **Convergent solutions are quiet**: far out they have little energy up to the times before which
they converge, if this is so near these times. -/
theorem exists_lintegral_le_of_isClose (hN : ∀ k, (N k).term.IsRegular) (ht : Tendsto t l atTop)
    (hB : F.IsConnection B) (hx : B ∈ W.withLimits x)
    (hBs : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter B R)
    (h0 : ∀ᶠ n in l, ∀ k s y, R < ε k * s → ε k * s < t n → ∀ i : Fin 3,
      F.selfDualCurvature (A n) i ((W.endAt k).map (s, y)) +
        (N k).term.toFun ((W.toEnd k).slice (A n) s) y i = 0)
    (hE : ∃ C : ℝ≥0, ∀ᶠ n in l, ∫⁻ x in {x | R < W.time x ∧ W.time x ≤ t n},
      F.endDensity W.time (A n) x ∂T.volume ≤ C)
    (hq : Tendsto (fun n => ∫⁻ x in {x | |W.time x - t n| ≤ 2},
      F.endDensity W.time (A n) x ∂T.volume) l (𝓝 0))
    (hc : ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n in l, ∃ A', F.IsConnection A' ∧
      (∀ x, W.time x ≤ t n → A' x = A n x) ∧
        ∃ g ∈ F.gaugeGroup, T.IsClose ∅ (F.gaugeTransform g A') B δ) {e : ℝ} (he : 0 < e) :
    ∃ R, ∀ᶠ n in l, ∫⁻ x in {x | R < W.time x ∧ W.time x ≤ t n},
      F.endDensity W.time (A n) x ∂T.volume ≤ ENNReal.ofReal e := by
  cases nonempty_fintype κ
  have hτ : Continuous W.time := W.isEndSystem.contMDiff.continuous
  obtain ⟨g₀, hg₀, B₀, -, A₁, c, hA₁, -, hAs⟩ := W.exists_isAsymptotic hN hB hx hBs
  choose K hK using fun k => W.exists_lintegral_between_le (k := k) (B₀ k).2.1
  obtain ⟨C, hC⟩ := hE
  set K₀ := ∑ k, |K k| * (1 + C)
  have hK₀ : 0 ≤ K₀ := by positivity
  obtain ⟨δ, hδ, hδ1, hδe⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ 1 ∧ K₀ * (2 * δ) ≤ e / 2 := by
    refine ⟨min (1 / 2) (e / (4 * (K₀ + 1))), by positivity, ?_, ?_⟩
    · linarith [min_le_left (1 / 2) (e / (4 * (K₀ + 1)))]
    · have h1 := min_le_right (1 / 2) (e / (4 * (K₀ + 1)))
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 : 0 ≤ min (1 / 2) (e / (4 * (K₀ + 1))) := by positivity
      linarith
  obtain ⟨c', hc'⟩ := hAs hδ
  set a := max (max (R + 1) 1) (max (c + 1) c')
  have haR : R < a := (lt_add_one R).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have ha1 : 1 ≤ a := (le_max_right _ _).trans (le_max_left _ _)
  have hac : c < a := (lt_add_one c).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hac' : c' ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨a + 1, ?_⟩
  filter_upwards [h0, hC, hc (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ),
    hq.eventually_le_const (ENNReal.ofReal_pos.2 (half_pos he)), ht.eventually_ge_atTop (a + 3)]
    with n h0 hC ⟨A', hA', hAA', g, hg, hcl⟩ hq ht
  have hgg := mul_mem hg hg₀
  set A₂ := F.gaugeTransform (g * g₀) A'
  have hA₂ : F.IsConnection A₂ := hA'.gaugeTransform hgg
  have hmap (k : κ) {s : ℝ} (hs : 0 < ε k * s) (y : (N k).Slice) :
      W.time ((W.endAt k).map (s, y)) = ε k * s :=
    W.isEndSystem.apply_map k (s, y) (((W.endAt k).mem_source_map (s, y)).2 hs)
  have hloc {y : M} (hy : W.time y < t n) : A' =ᶠ[𝓝 y] A n :=
    (hτ.continuousAt.eventually_lt continuousAt_const hy).mono fun w hw => hAA' w (le_of_lt hw)
  have hdens {y : M} (hy : W.time y < t n) :
      F.endDensity W.time A₂ y = F.endDensity W.time (A n) y :=
    endDensity_gaugeTransform hA' hgg (hloc hy)
  -- the transform is near the limits
  have h1 (k : κ) (s : ℝ) (y : (N k).Slice) (hs : a ≤ ε k * s) :
      ‖A₂ ((W.endAt k).map (s, y)) - liftForm ((B₀ k).1 y)‖ ≤ 2 * δ := by
    have h2 := hmap k ((one_pos.trans_le ha1).trans_le hs) y
    have h3 := hc' ((W.endAt k).map (s, y)) (by rw [h2]; exact hac'.trans hs)
    rw [hA₁ k s y (hac.trans_le hs)] at h3
    have h4 :
        ‖F.gaugeTransform g A' ((W.endAt k).map (s, y)) - B ((W.endAt k).map (s, y))‖ ≤ δ := by
      have h5 := hcl.enorm_le ((W.endAt k).map (s, y)) (notMem_empty _)
      rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hδ.le] at h5
    rw [← norm_gaugeTransform_sub_gaugeTransform (F := F) (hg₀.2 _), ← gaugeTransform_mul hg hg₀]
      at h4
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add h4 h3).trans_eq (two_mul δ).symm)
  -- it solves the equations of the slices
  have h2 (k : κ) (s : ℝ) (y : (N k).Slice) (hs : a ≤ ε k * s) (hs' : ε k * s ≤ t n - 1)
      (i : Fin 3) : F.selfDualCurvature A₂ i ((W.endAt k).map (s, y)) +
        (N k).term.toFun ((W.toEnd k).slice A₂ s) y i = 0 := by
    have hs0 : 0 < ε k * s := (one_pos.trans_le ha1).trans_le hs
    have h3 (y : (N k).Slice) : W.time ((W.endAt k).map (s, y)) < t n := by
      rw [hmap k hs0 y]
      linarith
    have h4 : (W.toEnd k).slice A' s = (W.toEnd k).slice (A n) s := funext fun y =>
      congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ)
        (hAA' _ (h3 y).le)
    refine (W.toEnd k).selfDualCurvature_gaugeTransform_add hA' hgg hs0 ?_
    refine Eq.trans ?_ (h0 k s y (haR.trans_le hs) (by linarith) i)
    have h5 : F.selfDualCurvature A' i ((W.endAt k).map (s, y)) =
        F.selfDualCurvature (A n) i ((W.endAt k).map (s, y)) := by
      simp only [selfDualCurvature, curvature_congr (hloc (h3 y))]
    exact congrArg₂ (fun a b => a + (N k).term.toFun b y i) h5 h4
  have h3 (k : κ) : ∫⁻ x in {x | a + 1 < W.time x ∧ W.time x ≤ t n - 1 - 1} ∩
      (W.endAt k).map.target, F.endDensity W.time (A n) x ∂T.volume ≤
        ENNReal.ofReal (K k * (1 + C) * (2 * δ)) := by
    have h4 {b c : ℝ} (hc : c ≤ t n - 1) : ∫⁻ x in {x | b < W.time x ∧ W.time x ≤ c} ∩
        (W.endAt k).map.target, F.endDensity W.time A₂ x ∂T.volume =
          ∫⁻ x in {x | b < W.time x ∧ W.time x ≤ c} ∩ (W.endAt k).map.target,
            F.endDensity W.time (A n) x ∂T.volume :=
      setLIntegral_congr_fun ((hτ.measurable measurableSet_Ioc).inter
        (W.endAt k).map.open_target.measurableSet) fun x hx => hdens (by linarith [hx.1.2])
    rw [← h4 (by linarith)]
    refine hK k hA₂ ha1 (by linarith) (by positivity) hδ1 C.2 (h2 k)
      (fun s y hs _ => h1 k s y hs) ?_
    rw [h4 le_rfl, ENNReal.ofReal_coe_nnreal]
    refine (lintegral_mono_set fun x hx => ?_).trans hC
    exact ⟨haR.trans hx.1.1, by linarith [hx.1.2]⟩
  refine (lintegral_mono_set (t := (⋃ k, {x | a + 1 < W.time x ∧ W.time x ≤ t n - 1 - 1} ∩
    (W.endAt k).map.target) ∪ {x | |W.time x - t n| ≤ 2}) fun y hy => ?_).trans ?_
  · rcases le_or_gt (W.time y) (t n - 1 - 1) with h4 | h4
    · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (x := y) (by linarith [hy.1])
      exact .inl (mem_iUnion.2 ⟨k, ⟨hy.1, h4⟩, (W.endAt k).map.map_source hp⟩)
    · exact .inr (show |W.time y - t n| ≤ 2 from abs_le.2 ⟨by linarith, by linarith [hy.2]⟩)
  · refine (lintegral_union_le _ _ _).trans ((add_le_add ((lintegral_iUnion_le _ _).trans ?_)
      hq).trans_eq (by rw [← ENNReal.ofReal_add (half_pos he).le (half_pos he).le, add_halves]))
    rw [tsum_fintype]
    refine (Finset.sum_le_sum fun k _ => (h3 k).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self (K k)) (by positivity))
        (by positivity)))).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity, ← Finset.sum_mul]
    exact ENNReal.ofReal_le_ofReal hδe

end FurtherProofs.Orbifold.QuaternionBundle.Ends
