/-
Slices in the middle of a long neck which are near a critical point.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ProductNear
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Carry
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NearSlice

/-!
# Slices in the middle of a long neck

Solutions of bounded energy on longer and longer necks have little energy on a long part of each
long interval of times.  So they are near a critical point on a slice in each such interval.

## Main results

* `FurtherProofs.PropertyP.IsGrowingSolution.exists_isNearSlice`: the slice.
* `FurtherProofs.PropertyP.IsLongNeck.isNearSlice_carry`: the slice seen from the other half.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {P : Perturbation (I := I) e q} {s : M → ℝ} {S : SliceTerm hf q}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **Solutions on growing parts of a half** are near a critical point on slices in the middle of
any long part of the neck. -/
theorem IsGrowingSolution.exists_isNearSlice {κ : Type*} [Finite κ] {x : κ → Fin 3 → N → ℍ[ℝ]}
    (hS : S.IsQuietSystem x) (h : IsProductEnd G f e s R j) (ht : IsTwist e q) (ht' : IsTwist f q)
    (hs : Continuous s) (hP : P.IsEndTerm S s R j fun _ => 1) {ν : Type*} {l : Ultrafilter ν}
    {r a : ν → ℝ} {A : ν → Fin 4 → M → ℍ[ℝ]} (hA : IsGrowingSolution he P s l r A)
    (ha : ∀ᶠ n in l, 1 ≤ a n) (har : Tendsto (fun n => r n - a n) l atTop) :
    ∃ (b : ν → ℝ) (k : κ), (∀ᶠ n in l, a n < b n ∧ b n < r n) ∧
      ∀ ε > 0, ∀ᶠ n in l, IsNearSlice q hf (productForm R j (A n)) (x k) (b n) ε := by
  obtain ⟨ε₀, hε₀, δ, hδ, K, H⟩ := hS.exists_near_Icc
  obtain ⟨C, hC⟩ := hA.exists_energy_le
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_mul_gt (ENNReal.ofReal_pos.2 hε₀).ne'
    (ENNReal.coe_ne_top (r := C))
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have hm1 : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  set W : ν → ℝ := fun n => (r n - a n) / m
  have hWt : Tendsto W l atTop := har.atTop_div_const hm1
  have h2 : ∀ᶠ n in l, ∃ b : ℝ × κ, (a n < b.1 ∧ b.1 < r n) ∧
      IsNearSlice q hf (productForm R j (A n)) (x b.2) b.1
        (K * Real.exp (-δ * (1 / 2 * W n - 1 / 2))) := by
    filter_upwards [hC, hWt.eventually_ge_atTop 4, ha, hA.selfDualCurvature_add]
      with n hCn hWn han hn
    -- a quiet window
    have hμ : ∀ {S : Set M}, MeasurableSet S →
        (frameVolume e).withDensity (fun y => ENNReal.ofReal (energyDensity he (A n) y)) S =
          ∫⁻ x in S, ENNReal.ofReal (energyDensity he (A n) x) ∂frameVolume e := fun hS =>
      withDensity_apply _ hS
    obtain ⟨i, him, hi⟩ := exists_measure_window_le hs.measurable (by linarith : 0 ≤ W n)
      ((hμ (isOpen_lt hs continuous_const).measurableSet).trans_le hCn) hm
    replace hi := (hμ ((isOpen_lt continuous_const hs).inter
      (isOpen_lt hs continuous_const)).measurableSet).symm.trans_le hi
    have h3 : (i + 1) * W n ≤ r n - a n := by
      have h4 : ((i : ℝ) + 1) ≤ m := by exact_mod_cast him
      calc (i + 1) * W n ≤ m * W n := mul_le_mul_of_nonneg_right h4 (by linarith)
        _ = r n - a n := mul_div_cancel₀ _ hm1.ne'
    have h4 : 0 ≤ i * W n := by positivity
    set t := r n - (i + 1 / 2) * W n with hn'
    set v := 1 / 2 * W n - 1 / 2 with hv
    have hsub : Icc (t - v) (t + v) ⊆ Ioo (r n - (i + 1) * W n) (r n - i * W n) := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h5 : S.IsSlowSolution (Icc (t - v) (t + v)) (productForm R j (A n)) ε₀ := by
      have h6 := h.isSlowSolution he ht' ht hP (fun _ _ => rfl) hs.measurable (hA.isConnection n)
        (T := Icc (t - v) (t + v)) (fun u hu => mem_Ici.2 (by linarith [(hsub hu).1]))
        (ε := ε₀.toNNReal) (fun z hz i => hn z ((hsub hz).2.trans_le (by linarith)) i)
        ((lintegral_mono_set (s := s ⁻¹' Icc (t - v) (t + v)) fun z hz => hsub hz).trans hi)
      rwa [Real.coe_toNNReal _ hε₀.le] at h6
    obtain ⟨k, w, -, hw, hk⟩ := H _ _ _ (by linarith) h5
    have h6 := hk t ⟨by linarith, by linarith⟩
    rw [sub_sub_cancel, add_sub_cancel_left, min_self] at h6
    exact ⟨(t, k), ⟨by linarith, by linarith⟩, ⟨w t, hw t, h6.norm_sub_le⟩,
      h6.sqrt_energyDensity_le⟩
  obtain ⟨k₀⟩ : Nonempty κ := h2.exists.elim fun _ h => h.elim fun b _ => ⟨b.2⟩
  obtain ⟨b, hb⟩ := h2.choice
  obtain ⟨k, hk⟩ := (l.map fun n => (b n).2).eq_pure_of_finite
  have hk' : ∀ᶠ n in l, (b n).2 = k := by
    have h3 : {k} ∈ l.map fun n => (b n).2 := hk ▸ rfl
    exact h3
  have h4 : Tendsto (fun n => K * Real.exp (-δ * (1 / 2 * W n - 1 / 2))) l (𝓝 0) := by
    have h3 : Tendsto (fun n => -δ * (1 / 2 * W n - 1 / 2)) l atBot :=
      (tendsto_atTop_add_const_right _ _ (hWt.const_mul_atTop (by norm_num))).const_mul_atTop_of_neg
        (neg_lt_zero.2 hδ)
    simpa using (Real.tendsto_exp_atBot.comp h3).const_mul K
  refine ⟨fun n => (b n).1, k, hb.mono fun n hn => hn.1, fun ε hε => ?_⟩
  filter_upwards [hb, hk', h4.eventually (ge_mem_nhds hε)] with n ⟨_, hn⟩ hn' hε'
  rw [hn'] at hn
  exact ⟨hn.exists_gauge.imp fun w h => ⟨h.1, fun i y => (h.2 i y).trans hε'⟩,
    fun y => (hn.energyDensity_le y).trans hε'⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [BoundarylessManifold J N] [T2Space N] [CompactSpace N] [MeasurableSpace N]
  [BorelSpace N] in
/-- **Slices seen from the other side of the neck.** -/
theorem IsLongNeck.isNearSlice_carry {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
    [IsManifold I ∞ L] [MulAction G L] {R' : Type*} [TopologicalSpace R'] [ChartedSpace H R']
    [IsManifold I ∞ R'] [MulAction G R'] {e' : Fin 4 → (x : L) → TangentSpace I x}
    {e'' : Fin 4 → (x : R') → TangentSpace I x} (he' : IsLocalFrameOn I E ∞ e' univ)
    (he'' : IsLocalFrameOn I E ∞ e'' univ) (he : IsLocalFrameOn I E ∞ e univ)
    {i : OpenPartialHomeomorph L M} {k : OpenPartialHomeomorph R' M} {s : L → ℝ} {s' : R' → ℝ}
    {σ : M → ℝ} {T : ℝ} (h : IsLongNeck G e' e'' e i k s s' σ T)
    {j : OpenPartialHomeomorph (ℝ × N) L} {j' : OpenPartialHomeomorph (ℝ × N) R'}
    (h₁ : IsProductEnd G f e' s R j)
    (h₂ : IsProductEnd G (fun i y => -f i y) e'' s' (fun y => -R y) j')
    {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ}
    (hik : ∀ t y, 0 < t → t < 2 * T → i (j (t, y)) = k (j' (2 * T - t, y)))
    {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) {X : Fin 3 → N → ℍ[ℝ]} {t ε : ℝ} (ht : 1 < t)
    (htT : t < 2 * T - 1)
    (hX : IsNearSlice q hf (productForm R j fun l => carry i s T (A l)) X t ε) :
    IsNearSlice q hf' (productForm (fun y => -R y) j' fun l => carry k s' T (A l)) (-X)
      (2 * T - t) ε := by
  have ht0 : 0 < t := one_pos.trans ht
  have ht1 : 0 < 2 * T - t := by linarith
  have hs : ∀ y, s (j (t, y)) = t := fun y => h₁.height (t, y) ht0
  have hs' : ∀ y, s' (j' (2 * T - t, y)) = 2 * T - t := fun y => h₂.height (2 * T - t, y) ht1
  have hy : ∀ y, i (j (t, y)) = k (j' (2 * T - t, y)) := fun y => hik t y ht0 (by linarith)
  have h3 : ∀ m y, productForm (fun y => -R y) j' (fun l => carry k s' T (A l)) m (2 * T - t, y) =
      -productForm R j (fun l => carry i s T (A l)) m (t, y) := fun m y => by
    simp only [productForm, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib,
      carry_eq ((hs y).trans_le htT.le), carry_eq ((hs' y).trans_le (by linarith)), hy]
  obtain ⟨w, hw, hwX⟩ := hX.exists_gauge
  refine ⟨⟨w, hw, fun m y => (le_of_eq ?_).trans (hwX m y)⟩, fun y => ?_⟩
  · have h4 : frameDeriv (fun i y => -f i y) m w y = -frameDeriv f m w y := map_neg _ _
    rw [← norm_neg]
    refine congrArg _ ?_
    simp only [gaugeTransform, h3, h4, Pi.neg_apply]
    noncomm_ring
  · have h4 := hX.energyDensity_le y
    rw [h₁.energyDensity_productForm hf he' ht0 fun l => ((h.left.isConnection_carry h.time_left
      hA) l).1.mdifferentiable (by simp) _] at h4
    rw [h₂.energyDensity_productForm hf' he'' ht1 fun l => ((h.right.isConnection_carry h.time_right
      hA) l).1.mdifferentiable (by simp) _]
    simp only [energyDensity, h.left.curvature_carry (he := he) (he' := he')
      h.time_left.contMDiff.continuous hA ((hs y).trans_lt htT), hy] at h4
    simpa only [energyDensity, h.right.curvature_carry (he := he) (he' := he'')
      h.time_right.contMDiff.continuous hA ((hs' y).trans_lt (by linarith))] using h4

end FurtherProofs.PropertyP
