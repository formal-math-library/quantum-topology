/-
Integrals along the parts of paths.
-/
import Canon.FurtherTheory.FinitePart

/-!
# Integrals along the part of a path from a point on

## Main results

* `FurtherTheory.integralAlong_cut`: the integrals of forms along the part from the time `s` on are
  those over `[s, 1]`.
* `FurtherTheory.inversePrimeForm_cut`: so are those of the prime form.
* `FurtherTheory.primeFactor_cut`: the factor of the kernel made of prime forms for such paths.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold

namespace FurtherTheory

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {a b s t : ℝ}

/-- A function on `[a, b]` that is zero before `s` is integrated over `[s, b]`. -/
theorem integral_eq_of_eq_zero {Φ Ψ : ℝ → ℂ} (hs : s ∈ Icc a b) (h0 : ∀ t ∈ Ioo a s, Φ t = 0)
    (h1 : ∀ t ∈ Ioo s b, Φ t = Ψ t) : ∫ t in a..b, Φ t = ∫ t in s..b, Ψ t := by
  have h2 : ∀ᵐ t, t ∈ Ioc a b → Φ t = (Ioc s b).indicator Ψ t := by
    filter_upwards [MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton s),
      MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton b)] with t hts htb ht
    rcases lt_or_gt_of_ne (show t ≠ s from hts) with h | h
    · rw [h0 t ⟨ht.1, h⟩, indicator_of_notMem fun h' => h.not_gt h'.1]
    · rw [h1 t ⟨h, ht.2.lt_of_ne htb⟩, indicator_of_mem (show t ∈ Ioc s b from ⟨h, ht.2⟩)]
  rw [intervalIntegral.integral_of_le (hs.1.trans hs.2), intervalIntegral.integral_of_le hs.2,
    MeasureTheory.setIntegral_congr_ae measurableSet_Ioc h2,
    MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hs.1)]

/-- Before `s` the part of a path rests. -/
theorem formAlong_cut_of_lt (η : X → ℂ) (γ : ℝ → X) (h : t < s) : formAlong η (cut s γ) t = 0 := by
  have h1 : extChartAt 𝓘(ℂ) (cut s γ t) ∘ cut s γ =ᶠ[𝓝 t]
      fun _ => extChartAt 𝓘(ℂ) (cut s γ t) (γ (min 1 s)) := by
    filter_upwards [Iio_mem_nhds h] with r (hr : r < s)
    exact congrArg (fun q => extChartAt 𝓘(ℂ) (cut s γ t) (γ (min 1 q))) (max_eq_left hr.le)
  rw [formAlong, velocity, h1.deriv_eq, deriv_const, mul_zero]

/-- After `s` it is the path. -/
theorem formAlong_cut_of_gt (η : X → ℂ) (γ : ℝ → X) (h : s < t) (h1 : t < 1) :
    formAlong η (cut s γ) t = formAlong η γ t := by
  have h2 : cut s γ =ᶠ[𝓝 t] γ := by
    filter_upwards [Ioo_mem_nhds h h1] with r hr
    rw [cut, max_eq_right hr.1.le, min_eq_right hr.2.le]
  rw [formAlong, formAlong, velocity, velocity, h2.self_of_nhds,
    (h2.fun_comp (extChartAt 𝓘(ℂ) (γ t))).deriv_eq]

/-- The integral of a function times a form along the part of a path. -/
theorem integral_mul_formAlong_cut (hs : s ∈ Icc (0 : ℝ) 1) (w : ℝ → ℂ) (η : X → ℂ) (γ : ℝ → X) :
    ∫ t in (0 : ℝ)..1, cut s w t * formAlong η (cut s γ) t = ∫ t in s..1, w t * formAlong η γ t :=
  integral_eq_of_eq_zero hs (fun t ht => by rw [formAlong_cut_of_lt _ _ ht.2, mul_zero])
    fun t ht => by rw [formAlong_cut_of_gt _ _ ht.1 ht.2, cut, max_eq_right ht.1.le,
      min_eq_right ht.2.le]

/-- The integral of a form along the part of a path. -/
theorem integralAlong_cut (hs : s ∈ Icc (0 : ℝ) 1) (η : X → ℂ) (γ : ℝ → X) :
    integralAlong η (cut s γ) = ∫ t in s..1, formAlong η γ t :=
  integral_eq_of_eq_zero hs (fun _ ht => formAlong_cut_of_lt _ _ ht.2)
    fun _ ht => formAlong_cut_of_gt _ _ ht.1 ht.2

/-- The integral of a form in two points along the parts of two paths. -/
theorem iteratedIntegral_two_cut (hs : s ∈ Icc (0 : ℝ) 1) (B : X → X → ℂ) (γ δ : ℝ → X) :
    iteratedIntegral 2 ![cut s γ, cut s δ] (fun p => B (p 0) (p 1)) =
      ∫ a in s..1, ∫ b in s..1, formAlong (fun p => formAlong (B p) δ b) γ a := by
  refine (integralAlong_cut hs (fun p => integralAlong (B p) (cut s δ)) γ).trans ?_
  refine congrArg (fun F : ℝ → ℂ => ∫ a in s..1, F a) (funext fun a => ?_)
  rw [formAlong, integralAlong_cut hs, ← intervalIntegral.integral_mul_const]
  rfl

variable [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ}
  {A B : Fin g → ℝ → X} (S : EynardOrantin.SpectralCurve x ℓ A B)

/-- The prime form of the part of a path is taken over the times after `s`. -/
theorem inversePrimeForm_cut (hs : s ∈ Icc a b) (hb : b ≤ 1) (γ : ℝ → X) :
    inversePrimeForm S (cut s γ) a b = inversePrimeForm S γ s b := by
  have h0 : ∀ {t}, t ∈ Ioo s b → ∀ η : X → ℂ, formAlong η (cut s γ) t = formAlong η γ t :=
    fun ht η => formAlong_cut_of_gt η γ ht.1 (ht.2.trans_le hb)
  have h1 : ∫ t in a..b, formAlong S.du (cut s γ) t = ∫ t in s..b, formAlong S.du γ t :=
    integral_eq_of_eq_zero hs (fun _ ht => formAlong_cut_of_lt _ _ ht.2) fun _ ht => h0 ht _
  rw [inversePrimeForm, inversePrimeForm, h1]
  congr 3
  refine integral_eq_of_eq_zero hs (fun p hp => ?_) fun p hp => ?_
  · simp [formAlong_cut_of_lt _ _ hp.2]
  · refine integral_eq_of_eq_zero hs (fun q hq => ?_) fun q hq => ?_
    · simp only [formAlong_cut_of_lt _ _ hq.2]
      simp [formAlong]
    · have h2 : ∫ r in q..p, formAlong S.du (cut s γ) r = ∫ r in q..p, formAlong S.du γ r :=
        intervalIntegral.integral_congr fun r hr =>
          h0 ⟨(lt_min hq.1 hp.1).trans_le hr.1, hr.2.trans_lt (max_lt hq.2 hp.2)⟩ _
      rw [h2, h0 hp, h0 hp, h0 hq]
      simp only [h0 hq]

/-- The factor made of prime forms for the parts of two paths. -/
theorem primeFactor_cut (hs : s ∈ Ioo (0 : ℝ) 1) {γ δ : ℝ → X} {c d : ℂ}
    (hc : Tendsto (inversePrimeForm S γ s) (𝓝[<] 1) (𝓝 c))
    (hd : Tendsto (inversePrimeForm S δ s) (𝓝[<] 1) (𝓝 d)) :
    primeFactor S ![cut s γ, cut s δ] =
      Complex.exp (∫ a in s..1, ∫ b in s..1, formAlong (fun p => formAlong (S.bergman p) δ b) γ a) *
        (c * d) := by
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  have h2 : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const.sub continuous_id).tendsto' _ _ (sub_zero _)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using sub_lt_self _ hε
  have h3 : ∀ {γ : ℝ → X} {c : ℂ}, Tendsto (inversePrimeForm S γ s) (𝓝[<] 1) (𝓝 c) →
      limUnder (𝓝[>] 0) (fun ε => inversePrimeForm S (cut s γ) ε (1 - ε)) = c := fun {γ} _ h => by
    refine ((h.comp h2).congr' ?_).limUnder_eq
    filter_upwards [Ioo_mem_nhdsGT (lt_min hs.1 (sub_pos.2 hs.2))] with ε hε
    exact (inversePrimeForm_cut S ⟨(hε.2.trans_le (min_le_left _ _)).le,
      (lt_sub_comm.1 (hε.2.trans_le (min_le_right _ _))).le⟩ (sub_le_self _ hε.1.le) γ).symm
  rw [← iteratedIntegral_two_cut ⟨hs.1.le, hs.2.le⟩, primeFactor, Fin.prod_univ_two,
    Fin.prod_univ_two, h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one]
  exact congrArg₂ _ rfl (congrArg₂ _ (h3 hc) (h3 hd))

end FurtherTheory

end
