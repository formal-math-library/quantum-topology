/-
The averages of a perturbation with a compact domain are bounded.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Deformation
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Perturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Series

/-!
# Bounded averages

The averages of the constant function one by the majorant of a perturbation are bounded almost
everywhere.  If the perturbation only depends on the connection on a compact set, then the averages
can be changed on the exceptional set, where the estimates of the perturbation follow from those at
the points near by.

## Main result

* `FurtherProofs.Orbifold.Perturbation.HasCompactDomain.exists_majorant_one_le`: the averages of
  a perturbation with a compact domain may be taken bounded at all points.
-/

open scoped ENNReal NNReal Quaternion
open Set MeasureTheory
open FurtherProofs.PropertyP (FormSpace Majorant)

noncomputable section

namespace FurtherProofs.Orbifold

section Majorant

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} (J : Majorant μ)

/-- The points where the averages of the constant function one are too large. -/
private def excess : Set M := {x | (J.bound : ℝ≥0∞) < J.toFun (fun _ => 1) x}

private theorem measurableSet_excess : MeasurableSet (excess J) :=
  measurableSet_lt measurable_const (J.measurable measurable_const)

private theorem ae_notMem_excess : ∀ᵐ x ∂μ, x ∉ excess J := by
  have h1 := J.eLpNorm_le (f := fun _ => 1) (p := ∞) measurable_const le_top
  have h2 : eLpNorm (fun _ : M => (1 : ℝ≥0∞)) ∞ μ ≤ 1 :=
    eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ fun _ => le_rfl)
  exact (ae_le_eLpNormEssSup (f := J.toFun fun _ => 1)).mono fun x hx =>
    not_lt.2 (hx.trans (h1.trans (mul_le_of_le_one_right' h2)))

/-- Away from these points the averages are bounded by the largest value. -/
private theorem majorant_le_iSup {L : Set M}
    (hL : ∀ f h : M → ℝ≥0∞, EqOn f h L → J.toFun f = J.toFun h) {x : M} (hx : x ∉ excess J)
    (f : M → ℝ≥0∞) : J.toFun f x ≤ (J.bound + 1) * ⨆ y ∈ L, f y := by
  rcases eq_or_ne (⨆ y ∈ L, f y) ⊤ with h | h
  · rw [h, ENNReal.mul_top (by simp)]
    exact le_top
  lift (⨆ y ∈ L, f y) to ℝ≥0 using h with s hs
  have h1 : L.indicator f ≤ fun _ => (s : ℝ≥0∞) * 1 := fun y =>
    indicator_apply_le' (fun hy => by
      rw [mul_one, hs]
      exact le_iSup₂ (f := fun y _ => f y) y hy) fun _ => zero_le
  rw [hL f (L.indicator f) fun y hy => (indicator_of_mem hy f).symm, mul_comm]
  refine (J.mono h1 x).trans ?_
  rw [J.smul s measurable_const]
  exact mul_le_mul' le_rfl ((not_lt.1 hx).trans le_self_add)

open Classical in
/-- The averages, with the largest value at the exceptional points. -/
private def evened (L : Set M) : Majorant μ where
  toFun f := (excess J).piecewise (fun _ => (J.bound + 1) * ⨆ y ∈ L, f y) (J.toFun f)
  bound := J.bound
  mono {f h} hfh := piecewise_mono (fun _ _ => mul_le_mul' le_rfl (iSup₂_mono fun y _ => hfh y))
    fun x _ => J.mono hfh x
  add_le {f h} hf hh x := by
    by_cases hx : x ∈ excess J
    · simp only [Pi.add_apply, piecewise_eq_of_mem _ _ _ hx, ← mul_add]
      exact mul_le_mul' le_rfl (iSup₂_le fun y hy => add_le_add
        (le_iSup₂ (f := fun y _ => f y) y hy) (le_iSup₂ (f := fun y _ => h y) y hy))
    · simp only [Pi.add_apply, piecewise_eq_of_notMem _ _ _ hx]
      exact J.add_le hf hh x
  smul c f hf := by
    funext x
    by_cases hx : x ∈ excess J
    · simp only [piecewise_eq_of_mem _ _ _ hx, ← ENNReal.mul_iSup]
      exact mul_left_comm _ _ _
    · simp only [piecewise_eq_of_notMem _ _ _ hx, J.smul c hf]
  measurable hf := Measurable.piecewise (measurableSet_excess J) measurable_const (J.measurable hf)
  eLpNorm_le {f p} hf hp := by
    have h1 : (excess J).piecewise (fun _ => (J.bound + 1) * ⨆ y ∈ L, f y) (J.toFun f) =ᵐ[μ]
        J.toFun f := (ae_notMem_excess J).mono fun _ hx => piecewise_eq_of_notMem _ _ _ hx
    exact (eLpNorm_congr_ae h1).trans_le (J.eLpNorm_le hf hp)

variable {J} {L : Set M} {x : M}

open Classical in
private theorem evened_of_mem (hx : x ∈ excess J) (f : M → ℝ≥0∞) :
    (evened J L).toFun f x = (J.bound + 1) * ⨆ y ∈ L, f y :=
  piecewise_eq_of_mem _ (fun _ => (J.bound + 1) * ⨆ y ∈ L, f y) (J.toFun f) hx

open Classical in
private theorem evened_of_notMem (hx : x ∉ excess J) (f : M → ℝ≥0∞) :
    (evened J L).toFun f x = J.toFun f x :=
  piecewise_eq_of_notMem _ (fun _ => (J.bound + 1) * ⨆ y ∈ L, f y) (J.toFun f) hx

private theorem evened_one_le : (evened J L).toFun (fun _ => 1) x ≤ (J.bound + 1 : ℝ≥0) := by
  rw [ENNReal.coe_add]
  by_cases hx : x ∈ excess J
  · rw [evened_of_mem hx]
    exact mul_le_of_le_one_right' (iSup₂_le fun _ _ => le_rfl)
  · rw [evened_of_notMem hx]
    exact (not_lt.1 hx).trans le_self_add

private theorem evened_congr (hL : ∀ f h : M → ℝ≥0∞, EqOn f h L → J.toFun f = J.toFun h)
    {f h : M → ℝ≥0∞} (hfh : EqOn f h L) : (evened J L).toFun f = (evened J L).toFun h := by
  funext x
  by_cases hx : x ∈ excess J
  · rw [evened_of_mem hx, evened_of_mem hx]
    exact congrArg _ (biSup_congr fun y hy => hfh hy)
  · rw [evened_of_notMem hx, evened_of_notMem hx, hL f h hfh]

/-- **The closure argument.**  An estimate at the other points holds at the exceptional ones. -/
private theorem le_of_mem_excess [TopologicalSpace M] [μ.IsOpenPosMeasure] {φ : M → ℝ≥0∞}
    (hφ : Continuous φ) {c : ℝ≥0∞} (h : ∀ y ∉ excess J, φ y ≤ c) (x : M) : φ x ≤ c :=
  (isClosed_le hφ continuous_const).closure_subset_iff.2 h
    (Measure.dense_of_ae (ae_notMem_excess J) x)

end Majorant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- **The averages of a perturbation with a compact domain** may be taken bounded at all points. -/
theorem Perturbation.HasCompactDomain.exists_majorant_one_le {P : Perturbation F}
    (hP : P.HasCompactDomain) : ∃ P₁ : Perturbation F, P₁.toFun = P.toFun ∧ P₁.deriv = P.deriv ∧
      P₁.support = P.support ∧ P₁.HasCompactDomain ∧
        ∃ C : ℝ≥0, ∀ x, P₁.majorant.toFun (fun _ => 1) x ≤ C := by
  obtain ⟨L, hL, hPL⟩ := hP
  have h0 {f : M → ℝ≥0∞} {x y : M} (hx : x ∈ excess P.majorant) (hy : y ∉ excess P.majorant) :
      P.majorant.toFun f y ≤ (evened P.majorant L).toFun f x :=
    (majorant_le_iSup _ hPL hy f).trans_eq (evened_of_mem hx f).symm
  have hc {φ : M → ℝ≥0∞} (hφ : Continuous φ) (x : M) {c : ℝ≥0∞}
      (h : ∀ y, (∀ f, P.majorant.toFun f y ≤ (evened P.majorant L).toFun f x) → φ y ≤ c) :
      φ x ≤ c := by
    by_cases hx : x ∈ excess P.majorant
    · exact le_of_mem_excess (μ := T.volume) hφ (fun y hy => h y fun _ => h0 hx hy) x
    · exact h x fun f => (evened_of_notMem hx f).ge
  have hn {f : M → FormSpace} (hf : F.values.IsSmooth f) : Continuous fun x => ‖f x‖ₑ :=
    hf.continuous_orderSize 0
  have hg {f : M → FormSpace} (hf : F.values.IsSmooth f) :
      Continuous fun x => ‖F.values.gradient f x‖ₑ :=
    (MetricBundle.isSmooth_gradient hf).continuous_orderSize 0
  have hm {A B : M → FormSpace} {f : M → ℍ[ℝ]} (hA : F.IsConnection A) (hB : F.IsConnection B)
      (hf : F.IsSmooth f) : Continuous fun x =>
        ‖WithLp.toLp 2 fun i => f x * P.toFun B x i - P.toFun A x i * f x‖ₑ := by
    have h1 := (F.isParallelPairing_mul.flip.tensor T.values).isSmooth (P.isSmooth hB) hf
    have h2 := (F.isParallelPairing_mul.tensor T.values).isSmooth (P.isSmooth hA) hf
    refine (continuous_congr fun x => congrArg enorm (PiLp.ext fun i => ?_)).1 (hn (h1.sub h2))
    simp
  have hs {a : M → FormSpace} (ha : F.IsConnection a) :
      eLpNorm ((evened P.majorant L).toFun fun y => ‖a y‖ₑ) 6 T.volume ≤
        P.bound * eLpNorm (F.forms.orderSize 1 a) 2 T.volume := by
    have h1 : (evened P.majorant L).toFun (fun y => ‖a y‖ₑ) =ᵐ[T.volume]
        P.majorant.toFun fun y => ‖a y‖ₑ :=
      (ae_notMem_excess P.majorant).mono fun x hx => evened_of_notMem hx _
    exact (eLpNorm_congr_ae h1).trans_le (P.eLpNorm_six_le ha)
  exact ⟨{
    toFun := P.toFun
    deriv := P.deriv
    majorant := evened P.majorant L
    bound := P.bound
    support := P.support
    isSmooth := P.isSmooth
    apply_zero := P.apply_zero
    re_eq_zero := P.re_eq_zero
    eq_zero := P.eq_zero
    enorm_mul_sub_le := fun x hA hB hf => hc (hm hA hB hf) x fun y hy =>
      (P.enorm_mul_sub_le y hA hB hf).trans (hy _)
    enorm_le := P.enorm_le
    enorm_gradient_le := fun x hA => hc (hg (P.isSmooth hA)) x fun y hy =>
      (P.enorm_gradient_le y hA).trans (add_le_add le_rfl (hy _))
    isSmooth_deriv := P.isSmooth_deriv
    deriv_add := P.deriv_add
    deriv_smul := P.deriv_smul
    enorm_deriv_le := fun x hA ha => hc (hn (P.isSmooth_deriv hA ha)) x fun y hy =>
      (P.enorm_deriv_le y hA ha).trans (hy _)
    enorm_sub_le := fun x hA ha =>
      hc (hn (((P.isSmooth (hA.add ha)).sub (P.isSmooth hA)).sub (P.isSmooth_deriv hA ha))) x
        fun y hy => (P.enorm_sub_le y hA ha).trans (pow_le_pow_left' (hy _) 2)
    enorm_deriv_sub_le := fun x hA ha hb =>
      hc (hn ((P.isSmooth_deriv (hA.add hb) ha).sub (P.isSmooth_deriv hA ha))) x
        fun y hy => (P.enorm_deriv_sub_le y hA ha hb).trans (mul_le_mul' (hy _) (hy _))
    enorm_gradient_deriv_le := fun x hA ha => hc (hg (P.isSmooth_deriv hA ha)) x fun y hy =>
      (P.enorm_gradient_deriv_le y hA ha).trans (add_le_add (hy _) (mul_le_mul' (hy _) (hy _)))
    enorm_secondDifference_le := fun x hA ha hb hd =>
      hc (hn ((((P.isSmooth_deriv ((hA.add hb).add hd) ha).sub
        (P.isSmooth_deriv (hA.add hb) ha)).sub (P.isSmooth_deriv (hA.add hd) ha)).add
          (P.isSmooth_deriv hA ha))) x fun y hy => (P.enorm_secondDifference_le y hA ha hb hd).trans
            (mul_le_mul' (mul_le_mul' (hy _) (hy _)) (hy _))
    exists_isCompact := fun _ => ⟨L, hL, fun f h e x _ => congrFun (evened_congr hPL e) x⟩
    eLpNorm_six_le := hs
    orderSize_le := fun m => by
      obtain ⟨C, hC⟩ := P.orderSize_le m
      exact ⟨C, fun A x R hA hR h => hc ((P.isSmooth hA).continuous_orderSize m) x fun y hy =>
        hC A y R hA hR fun i h1 h2 => (hy _).trans (h i h1 h2)⟩
    orderSize_deriv_le := fun m => by
      obtain ⟨C, hC⟩ := P.orderSize_deriv_le m
      exact ⟨C, fun A a x R B hA ha hR h h' =>
        hc ((P.isSmooth_deriv hA ha).continuous_orderSize m) x fun y hy =>
          hC A a y R B hA ha hR (fun i h1 h2 => (hy _).trans (h i h1 h2))
            fun i h1 => (hy _).trans (h' i h1)⟩ },
    rfl, rfl, rfl, ⟨L, hL, fun _ _ => evened_congr hPL⟩, _, fun _ => evened_one_le⟩

end FurtherProofs.Orbifold
