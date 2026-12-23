/-
Solutions on a four-manifold with ends, replaced by constant ones on the ends at a calm time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.BoundedEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.OneEndCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Join
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TimeLaw

/-!
# Cutting on the ends

A connection on a four-manifold with ends solves the perturbed equation of anti-self-duality between
two times, and has little energy there.  Then it is replaced by a constant connection from some time
between them on.  The result solves the equation up to a small error, and it is close to a constant
connection from the first time on, if the distances of the times are large.

## Main definitions

* `FurtherProofs.InstantonKnot.IsEndModel Φ x B`: the connection `B` is constant on the ends.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_endGauge`: gauge transformations of the ends.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_endCut`: the replacement.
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
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A : M → FormSpace} {Q : (M → FormSpace) → M → FormSpace} {R r : ℝ}

namespace QuaternionBundle.End

variable {e : F.End J} {p : ℝ × e.toEnd.Slice} {D : ℝ × e.toEnd.Slice → FormSpace}
  {x : e.term.CriticalClass}

/-- The curvature at a point of an end is that on the cylinder. -/
theorem curvature_map (hA : F.IsConnection A) (h0 : 0 < e.toEnd.sign * p.1)
    (hD : D =ᶠ[𝓝 p] A ∘ e.toEnd.map) (i j : Fin 4) :
    F.curvature A i j (e.toEnd.map p) = e.bundle.cylinder.curvature D i j p := by
  rw [curvature_congr hD, curvature_comp (F' := e.bundle.cylinder) e.isIdentification
    ((e.toEnd.mem_source_map p).2 h0) (hA.1.isDiffAt _)]

omit [I.Boundaryless] in
/-- Bounds of the components of the curvature in the direction of the time. -/
private theorem norm_curvature_zero_le {y : M} {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ i : Fin 3, ‖F.curvature A 0 i.succ y‖ ≤ m) (i : Fin 4) : ‖F.curvature A 0 i y‖ ≤ m := by
  refine Fin.cases ?_ h i
  rwa [show F.curvature A 0 0 y = 0 by
    linear_combination (norm := module) (1 / 2 : ℝ) • F.curvature_swap A 0 0 y, norm_zero]

/-- **The left side of the equation** at a point of an end is that on the cylinder. -/
theorem IsSliceTermAfter.equation_eq (hQ : e.IsSliceTermAfter Q R) (hA : F.IsConnection A)
    (hR : R < e.toEnd.sign * p.1) (h0 : 0 < e.toEnd.sign * p.1)
    (hD : ∀ y, D =ᶠ[𝓝 (p.1, y)] A ∘ e.toEnd.map) :
    selfDualForm (F.selfDualCurvature A) (e.toEnd.map p) + Q A (e.toEnd.map p) =
      liftForm (WithLp.toLp 2 fun i => e.bundle.cylinder.selfDualCurvature D i p +
        e.term.toFun (timeSlice D p.1) p.2 i) := by
  have h1 : timeSlice D p.1 = e.slice A p.1 := funext fun y => by
    rw [timeSlice, (hD y).eq_of_nhds]
    rfl
  have h2 (i : Fin 3) : F.selfDualCurvature A i (e.toEnd.map p) =
      e.bundle.cylinder.selfDualCurvature D i p := by
    simp only [selfDualCurvature, curvature_map hA h0 (hD p.2)]
  rw [hQ A hA p.1 p.2 hR, h1]
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · exact add_zero _
  · exact congrArg (· + _) (h2 i)

/-- **Constant connections** solve the equation, and their curvature has no component in the
direction of the time. -/
theorem IsConstantAfter.equation_eq_zero (h : e.IsConstantAfter A x r)
    (hQ : e.IsSliceTermAfter Q R) (hA : F.IsConnection A) (hr : r < e.toEnd.sign * p.1)
    (hR : R < e.toEnd.sign * p.1) (h0 : 0 < e.toEnd.sign * p.1) :
    selfDualForm (F.selfDualCurvature A) (e.toEnd.map p) + Q A (e.toEnd.map p) = 0 ∧
      ∀ i, F.curvature A 0 i (e.toEnd.map p) = 0 := by
  obtain ⟨B, -, hB⟩ := h
  have hc := B.2.isSolutionOn
  have hD (y : e.toEnd.Slice) : (fun q : ℝ × e.toEnd.Slice => liftForm (B.1 q.2)) =ᶠ[𝓝 (p.1, y)]
      A ∘ e.toEnd.map := by
    have h1 : Continuous fun q : ℝ × e.toEnd.Slice => e.toEnd.sign * q.1 := by fun_prop
    filter_upwards [(isOpen_lt continuous_const h1).mem_nhds (x := (p.1, y)) hr] with q hq
    exact (hB q.1 q.2 hq).symm
  refine ⟨?_, fun i => ?_⟩
  · rw [hQ.equation_eq hA hR h0 hD]
    refine norm_eq_zero.1 ((norm_liftForm _).trans (norm_eq_zero.2 (PiLp.ext fun i => ?_)))
    exact hc.selfDualCurvature_add p.1 (mem_univ _) p.2 i
  · refine norm_le_zero_iff.1 (norm_curvature_zero_le le_rfl (fun i => norm_le_zero_iff.2 ?_) i)
    rw [curvature_map hA h0 (hD p.2)]
    exact (B.2.1.path.curvature_pathForm_zero p i).trans (by simp [pathVelocity])

end QuaternionBundle.End

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {κ : Type*}
  {Φ : κ → F.End J} {τ : M → ℝ}

/-- On the ends the connection `B` is constant, and it represents the classes `x`. -/
def IsEndModel (Φ : κ → F.End J) (x : ∀ k, (Φ k).term.CriticalClass) (B : M → FormSpace) : Prop :=
  ∀ k t y, 1 < (Φ k).toEnd.sign * t → B ((Φ k).toEnd.map (t, y)) = liftForm ((x k).out.1 y)

variable [Finite κ] [∀ k, ConnectedSpace (Φ k).toEnd.Slice]

/-- The cuts on the ends, with the same constants. -/
private theorem exists_forall_isCutAt (hΦ : IsEndSystem τ fun k => (Φ k).toEnd)
    (hS : ∀ k, (Φ k).term.IsRegular) : ∃ ε > 0, ∃ δ > 0, ∃ C > 0, ∃ r, 3 ≤ r ∧
      ∀ (k : κ) (A : M → FormSpace) (a b c : ℝ), F.IsConnection A →
      0 ≤ a → a + r ≤ c → c + r ≤ b → (∀ t y, (Φ k).toEnd.sign * t ∈ Ioo a b → ∀ i : Fin 3,
        F.selfDualCurvature A i ((Φ k).toEnd.map (t, y)) +
          (Φ k).term.toFun ((Φ k).slice A t) y i = 0) →
      ∫⁻ x in {x | τ x ∈ Ioo a b}, F.endDensity τ A x ∂T.volume ≤ ENNReal.ofReal ε →
      ∃ A' u X, (Φ k).IsCutAt A (a + 2) c
        (fun t => C * Real.exp (-δ * min (t - a) (b - t))) A' u X := by
  choose ε hε δ hδ C hC r hr h using fun k => (Φ k).exists_isCutAt (hS k) hΦ.contMDiff.continuous
    fun p hp => hΦ.apply_map k p (((Φ k).toEnd.mem_source_map p).2 hp)
  obtain ⟨⟨ε', hε'⟩, h1⟩ := Finite.exists_ge fun k => (⟨ε k, hε k⟩ : {x : ℝ // 0 < x})
  obtain ⟨⟨δ', hδ'⟩, h2⟩ := Finite.exists_ge fun k => (⟨δ k, hδ k⟩ : {x : ℝ // 0 < x})
  obtain ⟨⟨C', hC'⟩, h3⟩ := Finite.exists_le fun k => (⟨C k, hC k⟩ : {x : ℝ // 0 < x})
  obtain ⟨⟨r', hr'⟩, h4⟩ := Finite.exists_le fun k => (⟨r k, hr k⟩ : {x : ℝ // 3 ≤ x})
  refine ⟨ε', hε', δ', hδ', C', hC', r', hr', fun k A a b c hA ha hac hcb hs hE => ?_⟩
  have h4k : r k ≤ r' := h4 k
  obtain ⟨A', u, X, hX⟩ := h k A a b c hA ha (by linarith) (by linarith) hs
    (hE.trans (ENNReal.ofReal_le_ofReal (h1 k)))
  refine ⟨A', u, X, hX.mono (by linarith) fun t ht => ?_⟩
  refine mul_le_mul (h3 k) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hC'.le
  have h5 : 0 ≤ min (t - a) (b - t) := le_min (by linarith [ht.1]) (by linarith [ht.2])
  have h6 : δ' ≤ δ k := h2 k
  nlinarith

omit [I.Boundaryless] [∀ k, ConnectedSpace (Φ k).toEnd.Slice] in
/-- Norms of forms which decay exponentially with the distances from two times. -/
theorem IsEndSystem.exists_eLpNorm_le_exp (hΦ : IsEndSystem τ fun k => (Φ k).toEnd) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ (f : M → FormSpace) (a b : ℝ) (m : ℝ≥0) (U : Set M), MeasurableSet U →
      (∀ x ∈ U, 0 < τ x ∧ ‖f x‖ ≤ m * (Real.exp (-δ * |τ x - a|) + Real.exp (-δ * |τ x - b|))) →
        ∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm f p (T.volume.restrict U) ≤ m * K := by
  have hτ := hΦ.contMDiff.continuous
  obtain ⟨V, hV⟩ := hΦ.exists_map_restrict_le
  obtain ⟨C, hC⟩ := PropertyP.exists_eLpNorm_exp_le hτ.measurable hV hδ two_ne_zero
    ENNReal.ofNat_ne_top
  obtain ⟨D, hD⟩ := PropertyP.exists_eLpNorm_exp_le hτ.measurable hV hδ four_ne_zero
    ENNReal.ofNat_ne_top
  refine ⟨1 + 2 * (C + D), le_self_add, fun f a b m U hU hf p hp => ?_⟩
  have hc (s : ℝ) : Continuous fun x => Real.exp (-δ * |τ x - s|) := by fun_prop
  have h1 : eLpNorm (fun x => Real.exp (-δ * |τ x - a|) + Real.exp (-δ * |τ x - b|)) p
      (T.volume.restrict {x | 0 < τ x}) ≤ 1 + 2 * (C + D) := by
    have h2 (s : ℝ) : eLpNorm (fun x => Real.exp (-δ * |τ x - s|)) p
        (T.volume.restrict {x | 0 < τ x}) ≤ C + D := by
      rcases hp with rfl | rfl
      · exact (hC s).trans le_self_add
      · exact (hD s).trans le_add_self
    refine (eLpNorm_add_le (hc a).aestronglyMeasurable (hc b).aestronglyMeasurable ?_).trans
      ((add_le_add (h2 a) (h2 b)).trans ?_)
    · rcases hp with rfl | rfl <;> norm_num
    · rw [← two_mul]
      exact le_add_self
  refine (eLpNorm_mono_ae_real ((ae_restrict_mem hU).mono fun x hx => (hf x hx).2)).trans
    ((eLpNorm_mono_measure _ (Measure.restrict_mono (fun x hx => (hf x hx).1) le_rfl)).trans ?_)
  refine (eLpNorm_const_smul (m : ℝ) _ p _).trans_le ?_
  push_cast
  exact mul_le_mul' (by simp [enorm]) h1

omit [J.Boundaryless] [FiniteDimensional ℝ E] [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [Finite κ] [∀ k, ConnectedSpace (Φ k).toEnd.Slice] in
/-- Gauge transformations of the cylinders as one of all ends. -/
theorem IsEndSystem.exists_endGauge (hΦ : IsEndSystem τ fun k => (Φ k).toEnd)
    {u : ∀ k, ℝ × (Φ k).toEnd.Slice → ℍ[ℝ]} (hu : ∀ k, u k ∈ (Φ k).bundle.cylinder.gaugeGroup) :
    ∃ w : M → ℍ[ℝ], ∀ k, ∀ p ∈ (Φ k).toEnd.map.source,
      (F.IsSmoothAt w ((Φ k).toEnd.map p) ∧ ‖w ((Φ k).toEnd.map p)‖ = 1) ∧
        ∀ (A : M → FormSpace) (D : ℝ × (Φ k).toEnd.Slice → FormSpace), A ((Φ k).toEnd.map p) = D p →
          F.gaugeTransform w A ((Φ k).toEnd.map p) =
            (Φ k).bundle.cylinder.gaugeTransform (u k) D p := by
  obtain ⟨w, hw⟩ := hΦ.exists_map_eq_apply u
  refine ⟨w, fun k p hp => ?_⟩
  have hp' := (Φ k).toEnd.map.map_source hp
  have h1 : w =ᶠ[𝓝 ((Φ k).toEnd.map p)] u k ∘ (Φ k).toEnd.map.symm := by
    filter_upwards [(Φ k).toEnd.map.open_target.mem_nhds hp'] with y hy
    have h2 := hw k _ ((Φ k).toEnd.map.map_target hy)
    rwa [(Φ k).toEnd.map.right_inv hy] at h2
  have h2 := isSmoothAt_comp_symm (F' := (Φ k).bundle.cylinder) (Φ k).isIdentification (hu k) hp'
  refine ⟨⟨h2.1.congr_of_eventuallyEq h1, (congrArg _ h1.eq_of_nhds).trans h2.2⟩,
    fun A D hAD => ?_⟩
  rw [gaugeTransform_congr h1, gaugeTransform_comp (F' := (Φ k).bundle.cylinder)
    (Φ k).isIdentification (hu k) hp', (Φ k).toEnd.map.left_inv hp]
  exact PiLp.ext fun i => by rw [gaugeTransform_apply, gaugeTransform_apply, ← hAD]; rfl

/-- **Cutting on the ends.**  A connection solves the equation between the times `a` and `c + r η`
and has little energy there.  Then it is replaced by a constant one from the time `c` on.  The
result solves the equation up to `η`, and for `δ ≥ η` it is within `δ` of a constant connection from
the time `a + r δ` on. -/
theorem IsEndSystem.exists_endCut (hΦ : IsEndSystem τ fun k => (Φ k).toEnd)
    (hS : ∀ k, (Φ k).term.IsRegular) : ∃ ε : ℝ≥0, 0 < ε ∧ ∃ r : ℝ≥0 → ℝ, (∀ δ, 3 ≤ r δ) ∧
      ∀ η : ℝ≥0, 0 < η → ∀ (Q : (M → FormSpace) → M → FormSpace) (A : M → FormSpace) (a c : ℝ),
      F.IsConnection A → (∀ k, (Φ k).IsSliceTermAfter Q a) → 0 ≤ a → a + r η ≤ c →
      (∀ y, a < τ y → τ y < c + r η → selfDualForm (F.selfDualCurvature A) y + Q A y = 0) →
      ∫⁻ y in {y | a < τ y ∧ τ y < c + r η}, F.endDensity τ A y ∂T.volume ≤ ε →
      ∃ A' x, F.IsConnection A' ∧ (∀ y, τ y ≤ c → A' y = A y) ∧
        (∀ k, (Φ k).IsConstantAfter A' (x k) (c + 1)) ∧
        (∀ y, c ≤ τ y → ‖selfDualForm (F.selfDualCurvature A') y + Q A' y‖ ≤ η ∧
          ∀ i, ‖F.curvature A' 0 i y‖ ≤ η) ∧
        ∀ δ B, η ≤ δ → IsEndModel Φ x B → F.IsQuiet {B} A' {y | a + r δ < τ y} δ := by
  obtain ⟨ε, hε, κ', hκ, C, hC, r₀, hr₀, h⟩ := exists_forall_isCutAt hΦ hS
  obtain ⟨K, hK1, hK⟩ := hΦ.exists_eLpNorm_le_exp (half_pos hκ)
  have hK1' : (1 : ℝ) ≤ K := hK1
  have hτ := hΦ.contMDiff.continuous
  set r : ℝ≥0 → ℝ := fun δ => r₀ + 1 + 4 * C * K / κ' / δ
  have hr (δ : ℝ≥0) : r₀ + 1 ≤ r δ := le_add_of_nonneg_right (by positivity)
  have hrη {η δ : ℝ≥0} (hη : 0 < η) (hδ : η ≤ δ) : r δ ≤ r η :=
    add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hη hδ)
  -- the bound is small
  have hsmall {δ : ℝ≥0} (hδ : 0 < δ) : 2 * C * K * Real.exp (-(κ' / 2) * (r δ - 1)) ≤ δ := by
    have hδ' : (0 : ℝ) < δ := hδ
    have h1 : 2 * C * K / δ ≤ κ' / 2 * (r δ - 1) := by
      have h2 : κ' / 2 * (r δ - 1) = κ' / 2 * r₀ + 2 * C * K / δ := by
        show κ' / 2 * (r₀ + 1 + 4 * C * K / κ' / δ - 1) = _
        field_simp
        ring
      rw [h2]
      exact le_add_of_nonneg_left (by positivity)
    rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), ← div_le_iff₀' hδ']
    linarith [Real.add_one_le_exp (κ' / 2 * (r δ - 1))]
  have hexp {a b t : ℝ} {δ : ℝ≥0} (h1 : r δ - 1 ≤ t - a) (h2 : r δ - 1 ≤ b - t) :
      C * Real.exp (-κ' * min (t - a) (b - t)) ≤
        C * Real.exp (-(κ' / 2) * (r δ - 1)) * Real.exp (-(κ' / 2) * min (t - a) (b - t)) := by
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
    have h3 := le_min h1 h2
    nlinarith
  refine ⟨ε.toNNReal, Real.toNNReal_pos.2 hε, r, fun δ => by linarith [hr δ],
    fun η hη Q A a c hA hQ ha hac hs hE => ?_⟩
  have hrη' := hr η
  choose D u X hX using fun k => h k A a (c + r η) c hA ha (by linarith) (by linarith)
    (fun t y ht i => by
      have hp := ((Φ k).toEnd.mem_source_map (t, y)).2 (ha.trans_lt ht.1)
      have h1 := hs ((Φ k).toEnd.map (t, y))
      rw [hΦ.apply_map k _ hp, hQ k A hA t y ht.1] at h1
      exact congrArg (fun v : FormSpace => v i.succ) (h1 ht.1 ht.2)) hE
  obtain ⟨A', hA', hA'A, hA'D⟩ := exists_isConnection_continued hΦ hA (fun k => (hX k).isConnection)
    (by linarith : 0 ≤ a + 2) (by linarith : a + 2 < c) fun k p hp hpc =>
      (hX k).apply_eq ⟨hp.le, hpc⟩
  have hconst (k) : (Φ k).IsConstantAfter A' ⟦X k⟧ (c + 1) := ⟨X k, rfl, fun t y ht =>
    (hA'D k (t, y) (by linarith)).trans ((hX k).apply_eq_liftForm ht.le)⟩
  refine ⟨A', fun k => ⟦X k⟧, hA', hA'A, hconst, fun y hy => ?_, fun δ B hδ hB => ?_⟩
  · obtain ⟨k, p, hp, rfl⟩ := hΦ.exists_map_eq (x := y) (by linarith)
    rw [hΦ.apply_map k p hp] at hy
    have hp0 := ((Φ k).toEnd.mem_source_map p).1 hp
    rcases le_or_gt ((Φ k).toEnd.sign * p.1) (c + 1) with hyc | hyc
    · have hD (z : (Φ k).toEnd.Slice) : D k =ᶠ[𝓝 (p.1, z)] A' ∘ (Φ k).toEnd.map := by
        have h1 : Continuous fun q : ℝ × (Φ k).toEnd.Slice => (Φ k).toEnd.sign * q.1 := by fun_prop
        filter_upwards [(isOpen_lt continuous_const h1).mem_nhds (x := (p.1, z))
          (show a + 2 < (Φ k).toEnd.sign * p.1 by linarith)] with q hq
        exact (hA'D k q hq).symm
      have hf : 2 * (C * Real.exp (-κ' * min ((Φ k).toEnd.sign * p.1 - a)
          (c + r η - (Φ k).toEnd.sign * p.1))) ≤ η := by
        have h1 : r η - 1 ≤ min ((Φ k).toEnd.sign * p.1 - a) (c + r η - (Φ k).toEnd.sign * p.1) :=
          le_min (by linarith) (by linarith)
        refine le_trans (mul_le_mul_of_nonneg_left ((hexp (le_min_iff.1 h1).1
          (le_min_iff.1 h1).2).trans (mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.2 ?_))) two_pos.le) (le_trans ?_ (hsmall hη))
        · nlinarith
        · nlinarith [mul_pos hC (Real.exp_pos (-(κ' / 2) * (r η - 1)))]
      rw [(hQ k).equation_eq hA' (by linarith) hp0 hD, norm_liftForm]
      set m : ℝ := C * Real.exp (-κ' * min ((Φ k).toEnd.sign * p.1 - a)
        (c + r η - (Φ k).toEnd.sign * p.1))
      have hm : 0 ≤ m := by positivity
      refine ⟨le_trans ?_ hf, End.norm_curvature_zero_le η.2 fun i => ?_⟩
      · rw [PiLp.norm_eq_of_L2]
        refine Real.sqrt_le_iff.2 ⟨by positivity, (Finset.sum_le_sum fun i _ => pow_le_pow_left₀
          (norm_nonneg _) ((hX k).norm_equation_le ⟨hy, hyc⟩ i) 2).trans ?_⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        nlinarith [sq_nonneg m]
      · rw [End.curvature_map hA' hp0 (hD p.2)]
        exact ((hX k).norm_curvature_le ⟨hy, hyc⟩ i).trans ((le_mul_of_one_le_left hm
          one_le_two).trans hf)
    · have h1 := (hconst k).equation_eq_zero (hQ k) hA' hyc (by linarith) hp0
      exact ⟨(norm_eq_zero.2 h1.1).trans_le η.2, fun i => (norm_eq_zero.2 (h1.2 i)).trans_le η.2⟩
  · obtain ⟨w, hw⟩ := hΦ.exists_endGauge fun k => (hX k).mem_gaugeGroup
    have hrδ : r δ ≤ r η := hrη hη hδ
    have hrδ' := hr δ
    set m : ℝ≥0 := ⟨C * Real.exp (-(κ' / 2) * (r δ - 1)), by positivity⟩
    have hm : 2 * m * K ≤ δ := by
      have h1 : 2 * (C * Real.exp (-(κ' / 2) * (r δ - 1))) * K ≤ δ :=
        le_trans (le_of_eq (by ring)) (hsmall (hη.trans_le hδ))
      exact h1
    have key (y : M) (hy : a + r δ < τ y) : (F.IsSmoothAt w y ∧ ‖w y‖ = 1) ∧ 0 < τ y ∧
        ‖F.gaugeTransform w A' y - B y‖ ≤ m * (Real.exp (-(κ' / 2) * |τ y - a|) +
          Real.exp (-(κ' / 2) * |τ y - (c + r η)|)) := by
      have hy0 : 0 < τ y := by linarith
      obtain ⟨k, p, hp, rfl⟩ := hΦ.exists_map_eq hy0
      obtain ⟨h1, h2⟩ := hw k p hp
      refine ⟨h1, hy0, ?_⟩
      rw [hΦ.apply_map k p hp] at hy ⊢
      have hpa : a + 2 < (Φ k).toEnd.sign * p.1 := by linarith
      rw [h2 A' (D k) (hA'D k p hpa), hB k p.1 p.2 (by linarith)]
      rcases le_or_gt ((Φ k).toEnd.sign * p.1) (c + 1) with hpc | hpc
      · refine ((hX k).norm_sub_le ⟨hpa.le, hpc⟩).trans ((hexp (δ := δ) (by linarith)
          (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ m.2))
        rw [abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
        rcases min_choice ((Φ k).toEnd.sign * p.1 - a) (c + r η - (Φ k).toEnd.sign * p.1) with
          h3 | h3 <;> rw [h3]
        · exact le_add_of_nonneg_right (Real.exp_pos _).le
        · exact le_add_of_nonneg_left (Real.exp_pos _).le
      · rw [(hX k).gaugeTransform_eq hpc.le, sub_self, norm_zero]
        positivity
    refine ⟨B, rfl, w, fun y hy => ⟨(key y hy).1.1, (key y hy).1.2, (key y hy).2.2.trans ?_⟩,
      fun p hp => (hK _ a (c + r η) m _ (isOpen_lt continuous_const hτ).measurableSet
        (fun y hy => (key y hy).2) p hp).trans ?_⟩
    · have h1 (s : ℝ) : Real.exp (-(κ' / 2) * |τ y - s|) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (τ y - s)])
      have h2 : (2 * m * K : ℝ) ≤ δ := hm
      nlinarith [h1 a, h1 (c + r η), m.2, mul_nonneg m.2 (sub_nonneg.2 hK1')]
    · rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
      refine le_trans ?_ hm
      rw [mul_assoc]
      exact le_mul_of_one_le_left zero_le one_le_two

end FurtherProofs.InstantonKnot
