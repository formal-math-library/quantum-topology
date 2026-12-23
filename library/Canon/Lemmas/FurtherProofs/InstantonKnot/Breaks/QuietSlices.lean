/-
The slices of solutions with little energy on the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.EndEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Quiet

/-!
# The slices of solutions with little energy on the ends

A solution of the equation of an end has little energy between two times.  Then its slices between
these times are near critical connections of one class.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isNear_of_lintegral_le`: the slices
  between two times.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isNearAfter_of_lintegral_le`: the
  slices on infinite ends.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isNear_before`: the slices before
  given times.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} (W : F.Ends N ε)

/-- **Solutions with very little energy** between two times on an end are near one class there. -/
theorem exists_isNear_of_lintegral_le {k : κ} (hN : (N k).term.IsRegular) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (A : M → FormSpace) (a b : ℝ), F.IsConnection A → 0 < a → a + 2 ≤ b →
      (∀ t y, a < ε k * t → ε k * t < b → ∀ i : Fin 3,
        F.selfDualCurvature A i ((W.endAt k).map (t, y)) +
          (N k).term.toFun ((W.toEnd k).slice A t) y i = 0) →
      ∫⁻ x in {x | a < W.time x ∧ W.time x ≤ b}, F.endDensity W.time A x ∂T.volume ≤
        ENNReal.ofReal δ →
      ∃ s, ∀ t, a + 1 ≤ ε k * t → ε k * t ≤ b - 1 →
        (N k).IsNear η ((W.toEnd k).slice A t) s := by
  obtain ⟨δ, hδ, h⟩ := SliceDatum.exists_isNear_of_energy_le hN hη
  refine ⟨δ, hδ, fun A a b hA ha hab hs hE => ?_⟩
  obtain ⟨D, hD, hDA⟩ := exists_isConnection_cylinder (W.endAt k).isIdentification
    (O := {t | 0 < ε k * t}) (Set.ext fun p => ((W.endAt k).mem_source_map p).trans (by simp)) hA
    (isClosed_le continuous_const (continuous_const.mul continuous_id) (f := fun _ => a))
    fun t (ht : a ≤ ε k * t) => ha.trans_le ht
  have h1 {t : ℝ} (ht : a ≤ ε k * t) : timeSlice D t = (W.toEnd k).slice A t := funext fun y => by
    rw [timeSlice, (hDA (t, y) ht).eq_of_nhds]
    rfl
  have h2 (t : ℝ) (ht : a < ε k * t) (ht' : ε k * t < b) (y : (N k).Slice) (i : Fin 3) :
      (N k).bundle.cylinder.selfDualCurvature D i (t, y) +
        (N k).term.toFun (timeSlice D t) y i = 0 := by
    have h3 : (N k).bundle.cylinder.selfDualCurvature D i (t, y) =
        F.selfDualCurvature A i ((W.endAt k).map (t, y)) := by
      rw [← selfDualCurvature_comp (F' := (N k).bundle.cylinder) (W.endAt k).isIdentification
        (((W.endAt k).mem_source_map (t, y)).2 (ha.trans ht)) (hA.1.isDiffAt _)]
      simp only [selfDualCurvature, curvature_congr (hDA (t, y) ht.le)]
    rw [h1 ht.le, h3, hs t y ht ht']
  have h3 : |∫ t in (ε k * a)..(ε k * b), (N k).bundle.sliceEnergy D t| ≤ δ := by
    rw [← ENNReal.ofReal_le_ofReal_iff hδ.le, W.ofReal_abs_integral_sliceEnergy hA hD ha.le
      (by linarith) fun p hp => hDA p hp.le]
    exact (lintegral_mono_set inter_subset_left).trans hE
  rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hk | hk
  · simp only [hk, one_mul] at h1 h2 h3 ⊢
    obtain ⟨s, hs⟩ := h D a b ⟨hD, fun t ht => h2 t ht.1 ht.2⟩ (by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
      exact (le_abs_self _).trans h3) (by linarith)
    exact ⟨s, fun t ht ht' => h1 (by linarith) ▸ hs t ⟨ht, ht'⟩⟩
  · simp only [hk, neg_one_mul] at h1 h2 h3 ⊢
    obtain ⟨s, hs⟩ := h D (-b) (-a) ⟨hD, fun t ht => h2 t (by linarith [ht.2])
      (by linarith [ht.1])⟩ (by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_symm]
        exact (neg_le_abs _).trans h3) (by linarith)
    exact ⟨s, fun t ht ht' => h1 (by linarith) ▸ hs t ⟨by linarith, by linarith⟩⟩

/-- **Solutions with very little energy on an end** are near their limit there. -/
theorem exists_isNearAfter_of_lintegral_le {k : κ} (hN : (N k).term.IsRegular) {δ : ℝ}
    (hδ : 0 < δ) : ∃ η > 0, ∀ (A : M → FormSpace) (x : (N k).CriticalClass) (r : ℝ),
      F.IsConnection A → 0 < r → (W.toEnd k).IsSolutionAfter A r →
      ∫⁻ y in {y | r < W.time y}, F.endDensity W.time A y ∂T.volume ≤ ENNReal.ofReal η →
      (∀ δ > 0, ∃ R, W.IsNearAfter A k x δ R) → W.IsNearAfter A k x δ (r + 1) := by
  obtain ⟨δ₁, hδ₁, h1⟩ := SliceDatum.exists_forall_isNear_eq hN
  obtain ⟨η, hη, h2⟩ := W.exists_isNear_of_lintegral_le hN (η := min δ δ₁) (by positivity)
  refine ⟨η, hη, fun A x r hA hr hs hE hx t ht => ?_⟩
  obtain ⟨R, hR⟩ := hx δ₁ hδ₁
  set b := max R (ε k * t)
  have hb : ε k * t ≤ b := le_max_right _ _
  obtain ⟨s, hs⟩ := h2 A r (b + 1) hA hr (by linarith) (fun t y h _ i => hs t y h i)
    ((lintegral_mono_set fun y hy => hy.1).trans hE)
  have h3 : ε k * (ε k * b) = b := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have h4 : s = x := h1 _ _ _ ((hs (ε k * b) (by linarith) (by linarith)).mono (min_le_right _ _))
    (hR _ (h3.symm ▸ le_max_left _ _))
  exact h4 ▸ (hs t ht (by linarith)).mono (min_le_left _ _)

/-- **The slices before given times** are near the classes at these times, if there is little energy
before. -/
theorem exists_isNear_before [Finite κ] (hN : ∀ k, (N k).term.IsRegular) {ι : Type*} {l : Filter ι}
    {A : ι → M → FormSpace} {t : ι → ℝ} (ht : Tendsto t l atTop) (hA : ∀ n, F.IsConnection (A n))
    (hs : ∃ R, ∀ r, ∀ᶠ n in l, ∀ k s y, R < ε k * s → ε k * s < t n + r → ∀ i : Fin 3,
      F.selfDualCurvature (A n) i ((W.endAt k).map (s, y)) +
        (N k).term.toFun ((W.toEnd k).slice (A n) s) y i = 0)
    (hq : ∀ δ > 0, ∃ R, ∀ r, ∀ᶠ n in l, ∫⁻ x in {x | R < W.time x ∧ W.time x < t n + r},
      F.endDensity W.time (A n) x ∂T.volume ≤ ENNReal.ofReal δ) {u : ∀ k, (N k).CriticalClass}
    (hu : ∀ δ > 0, ∀ᶠ n in l, ∀ k s, ε k * s = t n →
      (N k).IsNear δ ((W.toEnd k).slice (A n) s) (u k)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R, ∀ᶠ n in l, ∀ k r, R ≤ ε k * r → ε k * r ≤ t n →
      (N k).IsNear δ ((W.toEnd k).slice (A n) r) (u k) := by
  obtain ⟨R₀, hs⟩ := hs
  have key (k : κ) : ∃ R, ∀ᶠ n in l, ∀ r, R ≤ ε k * r → ε k * r ≤ t n →
      (N k).IsNear δ ((W.toEnd k).slice (A n) r) (u k) := by
    obtain ⟨δ₁, hδ₁, h1⟩ := SliceDatum.exists_forall_isNear_eq (hN k)
    obtain ⟨δ₂, hδ₂, h2⟩ := W.exists_isNear_of_lintegral_le (hN k) (η := min δ δ₁) (by positivity)
    obtain ⟨R₁, hR₁⟩ := hq δ₂ hδ₂
    set a := max 1 (max R₀ R₁)
    have ha0 : R₀ ≤ a := (le_max_left _ _).trans (le_max_right _ _)
    have ha1 : R₁ ≤ a := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨a + 1, ?_⟩
    filter_upwards [hs 1, hR₁ 2, hu δ₁ hδ₁, ht.eventually_ge_atTop (a + 2)]
      with n hs hE hu hn r hr hr'
    have h3 : {x | a < W.time x ∧ W.time x ≤ t n + 1} ⊆
        {x | R₁ < W.time x ∧ W.time x < t n + 2} :=
      fun x hx => ⟨ha1.trans_lt hx.1, hx.2.trans_lt (by linarith)⟩
    obtain ⟨s, hs'⟩ := h2 (A n) a (t n + 1) (hA n) (zero_lt_one.trans_le (le_max_left _ _))
      (by linarith) (fun s y h1 h2 => hs k s y (ha0.trans_lt h1) h2)
        ((lintegral_mono_set h3).trans hE)
    have h4 : ε k * (ε k * t n) = t n := by rw [← mul_assoc, W.sign_mul_self, one_mul]
    have h5 : s = u k := h1 _ _ _ ((hs' (ε k * t n) (by linarith) (by linarith)).mono
      (min_le_right _ _)) (hu k _ h4)
    exact h5 ▸ (hs' r hr (by linarith)).mono (min_le_left _ _)
  choose R hR using key
  obtain ⟨R', hR'⟩ := (finite_range R).bddAbove
  exact ⟨R', (eventually_all.2 hR).mono fun n hn k r hr =>
    hn k r ((hR' (mem_range_self k)).trans hr)⟩

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
