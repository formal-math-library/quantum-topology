/-
Solutions with little energy on the ends of a four-manifold are close to constant connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CutFamily

/-!
# Solutions on the ends and constant connections

If a solution of the perturbed equation of anti-self-duality on a four-manifold with ends has little
energy from some time on, then it is close to a constant connection later.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_isQuiet_of_calm`: the constant connection.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {τ : M → ℝ}
  {Φ : κ → F.End J}

/-- Solutions with little energy on one end. -/
private theorem exists_norm_sub_le_of_isSolutionAfter (e : F.End J) [ConnectedSpace e.toEnd.Slice]
    (hS : e.term.IsRegular) (hτ : Continuous τ) (he : ∀ p : ℝ × e.toEnd.Slice,
      0 < e.toEnd.sign * p.1 → τ (e.toEnd.map p) = e.toEnd.sign * p.1) :
    ∃ ε > 0, ∃ δ > 0, ∃ C > 0, ∃ r : ℝ, ∀ (A : M → FormSpace) (a : ℝ), F.IsConnection A → 0 ≤ a →
      e.IsSolutionAfter A a →
      ∫⁻ x in {x | a < τ x}, F.endDensity τ A x ∂T.volume ≤ ENNReal.ofReal ε →
        ∃ x : e.term.CriticalClass, ∃ g ∈ e.bundle.cylinder.gaugeGroup, ∃ D,
          ∀ p : ℝ × e.toEnd.Slice, a + r ≤ e.toEnd.sign * p.1 → D p = A (e.toEnd.map p) ∧
            ‖e.bundle.cylinder.gaugeTransform g D p - liftForm (x.out.1 p.2)‖ ≤
              C * Real.exp (-δ * (e.toEnd.sign * p.1 - (a + 1))) := by
  obtain ⟨ε, hε, δ, hδ, C, hC, r, h⟩ := SliceTerm.exists_norm_sub_le_of_calmEnd hS
  refine ⟨ε, hε, δ, hδ, C, hC, 1 + |r|, fun A a hA ha hs hE => ?_⟩
  obtain ⟨D, hD, hDA⟩ := hs.exists_isSolutionOn hA (lt_add_one a) (by linarith)
  obtain ⟨x, g, hg, hgx⟩ := h D e.toEnd.sign (a + 1) e.toEnd.sign_mul_self
    (hD.mono fun t (ht : a + 1 < e.toEnd.sign * t) => ht.le) fun t ht => by
      have h1 := e.ofReal_integral_sliceEnergy_le hτ he hA hD.isConnection
        (by linarith : 0 < t) (by linarith : t ≤ t + 1) fun p hp => hDA p (ht.trans hp.1)
      refine (ENNReal.ofReal_le_ofReal_iff hε.le).1 (h1.trans ((lintegral_mono_set
        fun x hx => ?_).trans hE))
      exact (by linarith : a < t).trans_le hx.1
  refine ⟨x, g, hg, D, fun p hp => ⟨(hDA p (by linarith [abs_nonneg r])).eq_of_nhds, ?_⟩⟩
  have h1 := (hgx (e.toEnd.sign * p.1) (by linarith [le_abs_self r]) p.2).2
  rwa [← mul_assoc, e.toEnd.sign_mul_self, one_mul] at h1

/-- **Solutions with little energy far out** are close to constant connections after some time. -/
theorem IsEndSystem.exists_isQuiet_of_calm [∀ k, ConnectedSpace (Φ k).toEnd.Slice]
    (hΦ : IsEndSystem τ fun k => (Φ k).toEnd) (hS : ∀ k, (Φ k).term.IsRegular) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ δ : ℝ≥0, 0 < δ → ∃ r : ℝ, 0 ≤ r ∧
      ∀ (Q : (M → FormSpace) → M → FormSpace) (A : M → FormSpace) (a : ℝ), F.IsConnection A →
      (∀ k, (Φ k).IsSliceTermAfter Q a) → 0 ≤ a →
      (∀ y, a < τ y → selfDualForm (F.selfDualCurvature A) y + Q A y = 0) →
      ∫⁻ y in {y | a < τ y}, F.endDensity τ A y ∂T.volume ≤ ε →
        ∃ x, ∀ B, IsEndModel Φ x B → F.IsQuiet {B} A {y | a + r < τ y} δ := by
  have hτ := hΦ.contMDiff.continuous
  choose ε hε δ hδ C hC r h using fun k => exists_norm_sub_le_of_isSolutionAfter (Φ k) (hS k) hτ
    fun p hp => hΦ.apply_map k p (((Φ k).toEnd.mem_source_map p).2 hp)
  obtain ⟨⟨ε', hε'⟩, h1⟩ := Finite.exists_ge fun k => (⟨ε k, hε k⟩ : {x : ℝ // 0 < x})
  obtain ⟨⟨δ', hδ'⟩, h2⟩ := Finite.exists_ge fun k => (⟨δ k, hδ k⟩ : {x : ℝ // 0 < x})
  obtain ⟨⟨C', hC'⟩, h3⟩ := Finite.exists_le fun k => (⟨C k, hC k⟩ : {x : ℝ // 0 < x})
  obtain ⟨r', h4⟩ := Finite.exists_le r
  obtain ⟨K, hK1, hK⟩ := hΦ.exists_eLpNorm_le_exp (half_pos hδ')
  refine ⟨ε'.toNNReal, Real.toNNReal_pos.2 hε', fun η hη => ?_⟩
  obtain ⟨s, hsη, hs1⟩ : ∃ s : ℝ, C' * Real.exp (-(δ' / 2 * s)) * (2 * K) ≤ η ∧ max 0 r' ≤ s := by
    have h5 : Tendsto (fun s => C' * Real.exp (-(δ' / 2 * s)) * (2 * K)) atTop
        (𝓝 (C' * 0 * (2 * K))) :=
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop
        (half_pos hδ'))).const_mul _).mul_const _
    rw [mul_zero, zero_mul] at h5
    exact ((h5.eventually_le_const (NNReal.coe_pos.2 hη)).and (eventually_ge_atTop _)).exists
  obtain ⟨hs0, hsr⟩ := max_le_iff.1 hs1
  refine ⟨s + 1, by linarith, fun Q A a hA hQ ha hs hE => ?_⟩
  choose x g hg D hD using fun k => h k A a hA ha (fun t y ht i => by
    have hp := ((Φ k).toEnd.mem_source_map (t, y)).2 (ha.trans_lt ht)
    have h5 := hs ((Φ k).toEnd.map (t, y)) ((hΦ.apply_map k _ hp).symm ▸ ht)
    rw [hQ k A hA t y ht] at h5
    exact congrArg (fun v : FormSpace => v i.succ) h5)
    (hE.trans (ENNReal.ofReal_le_ofReal (h1 k)))
  obtain ⟨w, hw⟩ := hΦ.exists_endGauge hg
  set m : ℝ≥0 := ⟨C' * Real.exp (-(δ' / 2 * s)), by positivity⟩
  have hm : m * (2 * K) ≤ η := hsη
  refine ⟨x, fun B hB => ?_⟩
  have key (y : M) (hy : a + (s + 1) < τ y) : (F.IsSmoothAt w y ∧ ‖w y‖ = 1) ∧ 0 < τ y ∧
      ‖F.gaugeTransform w A y - B y‖ ≤ m * (Real.exp (-(δ' / 2) * |τ y - (a + 1)|) +
        Real.exp (-(δ' / 2) * |τ y - (a + 1)|)) := by
    have hy0 : 0 < τ y := by linarith
    obtain ⟨k, p, hp, rfl⟩ := hΦ.exists_map_eq hy0
    obtain ⟨h5, h6⟩ := hw k p hp
    refine ⟨h5, hy0, ?_⟩
    rw [hΦ.apply_map k p hp] at hy ⊢
    have h4k : r k ≤ r' := h4 k
    obtain ⟨h7, h8⟩ := hD k p (by linarith)
    rw [h6 A (D k) h7.symm, hB k p.1 p.2 (by linarith)]
    refine h8.trans ?_
    have h9 : δ' ≤ δ k := h2 k
    set t := (Φ k).toEnd.sign * p.1 - (a + 1)
    have ht : s ≤ t := by linarith
    have h10 : C k * Real.exp (-δ k * t) ≤ m * Real.exp (-(δ' / 2) * t) := by
      show _ ≤ C' * Real.exp (-(δ' / 2 * s)) * Real.exp (-(δ' / 2) * t)
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul (h3 k) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le hC'.le
    rw [abs_of_nonneg (hs0.trans ht), mul_add]
    exact h10.trans (le_add_of_nonneg_left (by positivity))
  refine ⟨B, rfl, w, fun y hy => ⟨(key y hy).1.1, (key y hy).1.2, (key y hy).2.2.trans ?_⟩,
    fun p hp => (hK _ (a + 1) (a + 1) m _ (isOpen_lt continuous_const hτ).measurableSet
      (fun y hy => (key y hy).2) p hp).trans ?_⟩
  · have h5 : Real.exp (-(δ' / 2) * |τ y - (a + 1)|) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (τ y - (a + 1))])
    have h6 : (m * (2 * K) : ℝ) ≤ η := hm
    have hK1' : (1 : ℝ) ≤ K := hK1
    nlinarith [m.2, mul_nonneg m.2 (sub_nonneg.2 hK1')]
  · rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact (mul_le_mul' le_rfl (le_mul_of_one_le_left zero_le one_le_two)).trans hm

end FurtherProofs.InstantonKnot
