/-
Making closed transversals of foliations of codimension one continuously differentiable.
-/
import Canon.Lemmas.FurtherNotions.Taut.Join
import Canon.Lemmas.Topology.Pseudogroup.CoorientableSmooth
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Closed transversals made differentiable

A closed transversal of a foliation of codimension one is first taken in the topological sense: it
is continuous, and it crosses the plaques of every chart monotonically.  When the foliation has
continuously differentiable charts, such a curve can be replaced by a continuously differentiable
one that crosses the leaves with non-zero speed and meets the same leaves.

In a convex box of a chart, the curve is blended with a straight piece that rises slowly.  The
piece is above the curve where the weight of the blend grows and below it where the weight falls,
so that the blend still crosses the plaques monotonically.  This is done near finitely many
parameters first, and then between them.

## Main results

* `FurtherNotions.Smoothing.exists_flatten`: the change in one box.
* `FurtherNotions.Smoothing.exists_crossing`: the differentiable closed transversal.
* `FurtherNotions.isTaut_iff_isTopologicallyTaut`: for such a foliation, tautness and topological
  tautness agree.
-/

namespace FurtherNotions.Smoothing

open Set Filter Topology.Pseudogroup
open scoped _root_.Manifold _root_.Topology ContDiff

/-- A smooth weight that rises from zero to one and falls back to zero. -/
theorem exists_weight {a a' b' b : ℝ} (ha : a < a') (hab : a' ≤ b') (hb : b' < b) :
    ∃ w : ℝ → ℝ, ∃ α β : ℝ, a < α ∧ α < a' ∧ b' < β ∧ β < b ∧ ContDiff ℝ 1 w ∧
      (∀ t, 0 ≤ w t ∧ w t ≤ 1) ∧ (∀ t ∈ Icc α β, w t = 1) ∧ MonotoneOn w (Iic β) ∧
      AntitoneOn w (Ici α) ∧ (∀ᶠ t in 𝓝 a, w t = 0) ∧ ∀ᶠ t in 𝓝 b, w t = 0 := by
  set α := a + 2 * (a' - a) / 3 with hα
  set β := b - 2 * (b - b') / 3 with hβ
  set α₀ := a + (a' - a) / 3 with hα₀
  set β₀ := b - (b - b') / 3 with hβ₀
  have h1 : 0 < α - α₀ := by rw [hα, hα₀]; linarith
  have h2 : 0 < β₀ - β := by rw [hβ, hβ₀]; linarith
  set u : ℝ → ℝ := fun t => Real.smoothTransition ((t - α₀) / (α - α₀)) with hu
  set v : ℝ → ℝ := fun t => Real.smoothTransition ((β₀ - t) / (β₀ - β)) with hv
  have hαβ : α < β := by rw [hα, hβ]; linarith
  have hu1 : ∀ t, α ≤ t → u t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div h1).2 (by linarith))
  have hv1 : ∀ t, t ≤ β → v t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div h2).2 (by linarith))
  have hu0 : ∀ t, t ≤ α₀ → u t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le)
  have hv0 : ∀ t, β₀ ≤ t → v t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le)
  refine ⟨fun t => u t * v t, α, β, by rw [hα]; linarith, by rw [hα]; linarith,
    by rw [hβ]; linarith, by rw [hβ]; linarith, ?_, fun t => ⟨?_, ?_⟩, fun t ht => ?_,
    fun s hs t ht hst => ?_, fun s hs t ht hst => ?_, ?_, ?_⟩
  · exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  · simp only [hu1 t ht.1, hv1 t ht.2, mul_one]
  · simp only [hv1 s hs, hv1 t ht, mul_one]
    exact Real.smoothTransition.monotone (by gcongr)
  · simp only [hu1 s hs, hu1 t ht, one_mul]
    exact Real.smoothTransition.monotone (by gcongr)
  · filter_upwards [Iio_mem_nhds (show a < α₀ by rw [hα₀]; linarith)] with t ht
    rw [hu0 t (le_of_lt ht), zero_mul]
  · filter_upwards [Ioi_mem_nhds (show β₀ < b by rw [hβ₀]; linarith)] with t ht
    rw [hv0 t (le_of_lt ht), mul_zero]

/-- Blending an increasing function with a slowly increasing line through one of its values gives an
increasing function, with a positive derivative where the given function has one. -/
theorem exists_slope_aux {y w : ℝ → ℝ} {a b α β : ℝ} (ha : a < α) (hαβ : α < β) (hb : β < b)
    (hy : StrictMonoOn y (Icc a b)) (hw : ContDiff ℝ 1 w) (hw01 : ∀ t, 0 ≤ w t ∧ w t ≤ 1)
    (hw1 : ∀ t ∈ Icc α β, w t = 1) (hup : MonotoneOn w (Iic β)) (hdown : AntitoneOn w (Ici α))
    {m : ℝ} (hm : m ∈ Ioo α β) {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ η ∧
      StrictMonoOn (fun t => (1 - w t) * y t + w t * (y m + κ * (t - m))) (Icc a b) ∧
      ∀ t ∈ Ioo a b, deriv y t ≠ 0 →
        deriv (fun t => (1 - w t) * y t + w t * (y m + κ * (t - m))) t ≠ 0 := by
  have hαI : α ∈ Icc a b := ⟨ha.le, by linarith⟩
  have hβI : β ∈ Icc a b := ⟨by linarith, hb.le⟩
  have hmI : m ∈ Icc a b := ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hba : 0 < b - a := by linarith
  have h1 : 0 < y m - y α := sub_pos.2 (hy hαI hmI hm.1)
  have h2 : 0 < y β - y m := sub_pos.2 (hy hmI hβI hm.2)
  set κ := min η (min (y m - y α) (y β - y m) / (b - a)) with hκ
  have hκ0 : 0 < κ := lt_min hη (div_pos (lt_min h1 h2) hba)
  have hκ1 : κ * (b - a) ≤ min (y m - y α) (y β - y m) := by
    rw [← le_div_iff₀ hba]; exact min_le_right _ _
  set ℓ : ℝ → ℝ := fun t => y m + κ * (t - m) with hℓ
  have hlow : ∀ t ∈ Icc a b, t ≤ α → y t ≤ ℓ t := fun t ht hta => by
    have e1 := hy.monotoneOn ht hαI hta
    have e2 : κ * (m - t) ≤ κ * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.1, hmI.2]) hκ0.le
    have e3 := hκ1.trans (min_le_left _ _)
    simp only [hℓ]
    nlinarith
  have hhigh : ∀ t ∈ Icc a b, β ≤ t → ℓ t ≤ y t := fun t ht hta => by
    have e1 := hy.monotoneOn hβI ht hta
    have e2 : κ * (t - m) ≤ κ * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2, hmI.1]) hκ0.le
    have e3 := hκ1.trans (min_le_right _ _)
    simp only [hℓ]
    nlinarith
  have hℓmono : ∀ s t, s < t → ℓ s < ℓ t := fun s t hst => by
    simp only [hℓ]
    nlinarith
  have pos : ∀ s t, y s < y t → ℓ s < ℓ t → ∀ c, 0 ≤ c → c ≤ 1 →
      0 < (1 - c) * (y t - y s) + c * (ℓ t - ℓ s) := fun s t h3 h4 c hc hc' => by
    rcases eq_or_lt_of_le hc with rfl | hc
    · simpa using h3
    · have := mul_pos hc (sub_pos.2 h4)
      have := mul_nonneg (sub_nonneg.2 hc') (sub_pos.2 h3).le
      linarith
  have hleft : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → t ≤ m →
      (1 - w s) * y s + w s * ℓ s < (1 - w t) * y t + w t * ℓ t := fun s hs t ht hst htm => by
    have e1 := pos s t (hy hs ht hst) (hℓmono s t hst) (w t) (hw01 t).1 (hw01 t).2
    have e2 : 0 ≤ (w t - w s) * (ℓ s - y s) := by
      rcases le_total s α with h | h
      · exact mul_nonneg (sub_nonneg.2 (hup (show s ≤ β by linarith) (show t ≤ β by
          linarith [hm.2]) hst.le)) (sub_nonneg.2 (hlow s hs h))
      · rw [hw1 s ⟨h, by linarith [hm.2]⟩, hw1 t ⟨by linarith, by linarith [hm.2]⟩]
        simp
    linarith
  have hright : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → m ≤ s →
      (1 - w s) * y s + w s * ℓ s < (1 - w t) * y t + w t * ℓ t := fun s hs t ht hst hsm => by
    have e1 := pos s t (hy hs ht hst) (hℓmono s t hst) (w s) (hw01 s).1 (hw01 s).2
    have e2 : 0 ≤ (w t - w s) * (ℓ t - y t) := by
      rcases le_total β t with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hdown (show α ≤ s by
          linarith [hm.1]) (show α ≤ t by linarith [hm.1]) hst.le)) (sub_nonpos.2 (hhigh t ht h))
      · rw [hw1 s ⟨by linarith [hm.1], by linarith⟩, hw1 t ⟨by linarith [hm.1], h⟩]
        simp
    linarith
  refine ⟨κ, hκ0, min_le_left _ _, fun s hs t ht hst => ?_, fun t ht hd => ?_⟩
  · rcases le_total t m with h | h
    · exact hleft s hs t ht hst h
    · rcases le_total m s with h' | h'
      · exact hright s hs t ht hst h'
      · rcases eq_or_lt_of_le h with rfl | h
        · exact hleft s hs _ ht hst le_rfl
        · rcases eq_or_lt_of_le h' with rfl | h'
          · exact hright _ hs t ht hst le_rfl
          · exact (hleft s hs m hmI h' le_rfl).trans (hright m hmI t ht h le_rfl)
  · have hyd : DifferentiableAt ℝ y t := differentiableAt_of_deriv_ne_zero hd
    have hwd : DifferentiableAt ℝ w t := hw.differentiable one_ne_zero t
    have hℓd : HasDerivAt ℓ κ t := by
      have h := (((hasDerivAt_id t).sub_const m).const_mul κ).const_add (y m)
      rwa [mul_one] at h
    have hz := ((hwd.hasDerivAt.const_sub 1).mul hyd.hasDerivAt).add (hwd.hasDerivAt.mul hℓd)
    have hy0 : 0 < deriv y t := by
      refine lt_of_le_of_ne ?_ hd.symm
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact hy.monotoneOn.derivWithin_nonneg
    have hs : 0 ≤ deriv w t * (ℓ t - y t) := by
      rcases lt_or_ge t β with h | h
      · have e1 : 0 ≤ deriv w t := by
          rw [← derivWithin_of_mem_nhds (Iic_mem_nhds h)]
          exact hup.derivWithin_nonneg
        rcases le_or_gt t α with h' | h'
        · exact mul_nonneg e1 (sub_nonneg.2 (hlow t ⟨ht.1.le, ht.2.le⟩ h'))
        · have e2 : deriv w t ≤ 0 := by
            rw [← derivWithin_of_mem_nhds (Ici_mem_nhds h')]
            exact hdown.derivWithin_nonpos
          rw [le_antisymm e2 e1, zero_mul]
      · have e2 : deriv w t ≤ 0 := by
          rw [← derivWithin_of_mem_nhds (Ici_mem_nhds (show α < t by linarith))]
          exact hdown.derivWithin_nonpos
        exact mul_nonneg_of_nonpos_of_nonpos e2 (sub_nonpos.2 (hhigh t ⟨ht.1.le, ht.2.le⟩ h))
    have hp : 0 < (1 - w t) * deriv y t + w t * κ := by
      rcases eq_or_lt_of_le (hw01 t).1 with h | h
      · rw [← h]; simpa using hy0
      · have := mul_pos h hκ0
        have := mul_nonneg (sub_nonneg.2 (hw01 t).2) hy0.le
        linarith
    refine ne_of_gt ?_
    refine lt_of_lt_of_eq ?_ hz.deriv.symm
    linarith

/-- Blending a strictly monotone function with a slowly moving line through one of its values gives
a strictly monotone function, with a non-zero derivative where the given function has one. -/
theorem exists_slope {y w : ℝ → ℝ} {a b α β : ℝ} (ha : a < α) (hαβ : α < β) (hb : β < b)
    (hy : StrictMonoOn y (Icc a b) ∨ StrictAntiOn y (Icc a b)) (hw : ContDiff ℝ 1 w)
    (hw01 : ∀ t, 0 ≤ w t ∧ w t ≤ 1) (hw1 : ∀ t ∈ Icc α β, w t = 1) (hup : MonotoneOn w (Iic β))
    (hdown : AntitoneOn w (Ici α)) {m : ℝ} (hm : m ∈ Ioo α β) {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, κ ≠ 0 ∧ |κ| ≤ η ∧
      (StrictMonoOn (fun t => (1 - w t) * y t + w t * (y m + κ * (t - m))) (Icc a b) ∨
        StrictAntiOn (fun t => (1 - w t) * y t + w t * (y m + κ * (t - m))) (Icc a b)) ∧
      ∀ t ∈ Ioo a b, deriv y t ≠ 0 →
        deriv (fun t => (1 - w t) * y t + w t * (y m + κ * (t - m))) t ≠ 0 := by
  rcases hy with hy | hy
  · obtain ⟨κ, h0, h1, h2, h3⟩ := exists_slope_aux ha hαβ hb hy hw hw01 hw1 hup hdown hm hη
    exact ⟨κ, h0.ne', (abs_of_pos h0).le.trans h1, Or.inl h2, h3⟩
  · obtain ⟨κ, h0, h1, h2, h3⟩ := exists_slope_aux ha hαβ hb (y := fun t => - y t)
      (fun s hs t ht hst => neg_lt_neg (hy hs ht hst)) hw hw01 hw1 hup hdown hm hη
    have he : (fun t => (1 - w t) * y t + w t * (y m + -κ * (t - m))) =
        fun t => -((1 - w t) * -y t + w t * (-y m + κ * (t - m))) := funext fun t => by ring
    refine ⟨-κ, neg_ne_zero.2 h0.ne', by rwa [abs_neg, abs_of_pos h0], Or.inr ?_,
      fun t ht hd => ?_⟩
    · rw [he]
      exact fun s hs t ht hst => neg_lt_neg (h2 hs ht hst)
    · rw [he, deriv.fun_neg, neg_ne_zero]
      exact h3 t ht (by rwa [deriv.fun_neg, neg_ne_zero])

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

/-- The function of period one that agrees with `g` on `[a, a + 1)`. -/
noncomputable def wrap (g : ℝ → M) (a t : ℝ) : M := g (t - ⌊t - a⌋)

omit [TopologicalSpace M] in
/-- The function that repeats a piece of `g` has period one. -/
theorem wrap_periodic (g : ℝ → M) (a : ℝ) : Function.Periodic (wrap g a) 1 := fun t => by
  simp only [wrap]
  rw [show t + 1 - a = t - a + 1 by ring, Int.floor_add_one]
  push_cast
  congr 1
  ring

omit [TopologicalSpace M] in
/-- On the interval that is repeated, the periodic function is the given one. -/
theorem wrap_of_mem (g : ℝ → M) {a t : ℝ} (ht : t ∈ Ico a (a + 1)) : wrap g a t = g t := by
  have h : ⌊t - a⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simp [wrap, h]

omit [TopologicalSpace M] in
/-- If `g` repeats with period one near `a`, the periodic function agrees near each parameter with
a translate of `g`. -/
theorem wrap_eventuallyEq {g : ℝ → M} {a : ℝ} (hg : ∀ᶠ s in 𝓝 a, g (s + 1) = g s) (t : ℝ) :
    wrap g a =ᶠ[𝓝 t] fun s => g (s - ⌊t - a⌋) := by
  set k := ⌊t - a⌋ with hk
  have h0 : (k : ℝ) ≤ t - a := Int.floor_le _
  have h1 : t - a < k + 1 := Int.lt_floor_add_one _
  rcases eq_or_lt_of_le h0 with h | h
  · have hc : Tendsto (fun s : ℝ => s - k) (𝓝 t) (𝓝 a) := by
      have : Continuous fun s : ℝ => s - k := by fun_prop
      simpa [show t - k = a by linarith] using this.tendsto t
    filter_upwards [hc.eventually hg, Ioo_mem_nhds (show t - 1 < t by linarith)
      (show t < t + 1 by linarith)] with s hs hst
    rcases lt_or_ge s t with hlt | hge
    · have : ⌊s - a⌋ = k - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith [hst.1], by
        push_cast; linarith⟩
      simp only [wrap, this]
      rw [← hs]
      congr 1
      push_cast
      ring
    · have : ⌊s - a⌋ = k := Int.floor_eq_iff.2 ⟨by linarith, by linarith [hst.2]⟩
      simp only [wrap, this]
  · filter_upwards [Ioo_mem_nhds (show a + k < t by linarith) (show t < a + k + 1 by linarith)]
      with s hs
    have : ⌊s - a⌋ = k := Int.floor_eq_iff.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [wrap, this]

variable {F : CodimensionFoliation n 1 M}

/-- The curve `γ` is continuous at `t` and crosses the plaques of every chart monotonically
there. -/
def TransAt (F : CodimensionFoliation n 1 M) (γ : ℝ → M) (t : ℝ) : Prop :=
  ContinuousAt γ t ∧ ∀ φ ∈ F.charts, γ t ∈ φ.source → ∃ δ > 0,
    StrictMonoOn (fun s => (φ (γ s)).2 0) (Ioo (t - δ) (t + δ)) ∨
      StrictAntiOn (fun s => (φ (γ s)).2 0) (Ioo (t - δ) (t + δ))

/-- A closed transversal is a curve of period one that is transverse at each parameter. -/
theorem isClosedTransversal_iff {γ : ℝ → M} :
    IsClosedTransversal F γ ↔ Function.Periodic γ 1 ∧ ∀ t, TransAt F γ t :=
  ⟨fun h => ⟨h.2.1, fun t => ⟨h.1.continuousAt, h.2.2 t⟩⟩,
    fun h => ⟨continuous_iff_continuousAt.2 fun t => (h.2 t).1, h.1, fun t => (h.2 t).2⟩⟩

/-- Being transverse at a parameter depends only on the curve near it. -/
theorem TransAt.congr {γ γ' : ℝ → M} {t : ℝ} (h : TransAt F γ t) (he : γ' =ᶠ[𝓝 t] γ) :
    TransAt F γ' t := by
  refine ⟨h.1.congr he.symm, fun φ hφ ht => ?_⟩
  obtain ⟨δ, hδ, hm⟩ := h.2 φ hφ (he.self_of_nhds ▸ ht)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 he
  have hI : ∀ s ∈ Ioo (t - min δ ε) (t + min δ ε), s ∈ Ioo (t - δ) (t + δ) ∧ γ' s = γ s :=
    fun s hs => ⟨⟨by linarith [hs.1, min_le_left δ ε], by linarith [hs.2, min_le_left δ ε]⟩, hb (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, min_le_right δ ε])⟩
  refine ⟨min δ ε, lt_min hδ hε, hm.imp (fun hm a ha b hb hab => ?_)
    fun hm a ha b hb hab => ?_⟩
  · simp only [(hI a ha).2, (hI b hb).2]
    exact hm (hI a ha).1 (hI b hb).1 hab
  · simp only [(hI a ha).2, (hI b hb).2]
    exact hm (hI a ha).1 (hI b hb).1 hab

/-- Translating the parameter keeps a curve transverse. -/
theorem TransAt.comp_sub {γ : ℝ → M} {t : ℝ} (c : ℝ) (h : TransAt F γ (t - c)) :
    TransAt F (fun s => γ (s - c)) t := by
  refine ⟨h.1.comp (f := fun s : ℝ => s - c) (by fun_prop), fun φ hφ ht => ?_⟩
  obtain ⟨δ, hδ, hm⟩ := h.2 φ hφ ht
  have hI : ∀ s ∈ Ioo (t - δ) (t + δ), s - c ∈ Ioo (t - c - δ) (t - c + δ) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact ⟨δ, hδ, hm.imp (fun hm a ha b hb hab => hm (hI a ha) (hI b hb) (by linarith))
    fun hm a ha b hb hab => hm (hI a ha) (hI b hb) (by linarith)⟩

/-- A continuous function of a real variable that is strictly monotone near each parameter of an
interval is strictly monotone on the interval. -/
theorem strictMonoOn_or_of_locally {y : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn y (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∃ δ > 0, StrictMonoOn y (Ioo (t - δ) (t + δ)) ∨
      StrictAntiOn y (Ioo (t - δ) (t + δ))) :
    StrictMonoOn y (Icc a b) ∨ StrictAntiOn y (Icc a b) := by
  refine ContinuousOn.strictMonoOn_of_injOn_Icc' hab hc ?_
  have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → y s ≠ y t := fun s hs t ht hst he => by
    obtain ⟨c, hcI, hce⟩ := exists_isLocalExtr_Ioo hst
      (hc.mono (Icc_subset_Icc hs.1 ht.2)) he
    obtain ⟨δ, hδ, hm⟩ := h c ⟨by linarith [hs.1, hcI.1], by linarith [ht.2, hcI.2]⟩
    have hnear : ∀ P : ℝ → Prop, (∀ᶠ x in 𝓝 c, P x) → (∃ x ∈ Ioo (c - δ) c, P x) ∧
        ∃ x ∈ Ioo c (c + δ), P x := fun P hP => by
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hP
      have h1 := lt_min hδ hε
      have h2 := min_le_left δ ε
      have h3 := min_le_right δ ε
      refine ⟨⟨c - min δ ε / 2, ⟨by linarith, by linarith⟩, hb ?_⟩,
        c + min δ ε / 2, ⟨by linarith, by linarith⟩, hb ?_⟩
      · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hcc : c ∈ Ioo (c - δ) (c + δ) := ⟨by linarith, by linarith⟩
    have hl : ∀ x ∈ Ioo (c - δ) c, x ∈ Ioo (c - δ) (c + δ) := fun x hx =>
      ⟨hx.1, by linarith [hx.2]⟩
    have hr : ∀ x ∈ Ioo c (c + δ), x ∈ Ioo (c - δ) (c + δ) := fun x hx =>
      ⟨by linarith [hx.1], hx.2⟩
    rcases hce with hmin | hmax
    · obtain ⟨⟨x, hx, hx'⟩, z, hz, hz'⟩ := hnear _ hmin
      rcases hm with hm | hm
      · exact (hm (hl x hx) hcc hx.2).not_ge hx'
      · exact (hm hcc (hr z hz) hz.1).not_ge hz'
    · obtain ⟨⟨x, hx, hx'⟩, z, hz, hz'⟩ := hnear _ hmax
      rcases hm with hm | hm
      · exact (hm hcc (hr z hz) hz.1).not_ge hz'
      · exact (hm (hl x hx) hcc hx.2).not_ge hx'
  intro s hs t ht he
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key s hs t ht hlt he
  · exact key t ht s hs hlt he.symm

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} [ChartedSpace H M]

/-- Translating the parameter keeps the non-zero speed across the leaves. -/
theorem crossesAt_comp_sub {γ : ℝ → M} {t : ℝ} (c : ℝ) (h : CrossesAt I F γ (t - c)) :
    CrossesAt I F (fun s => γ (s - c)) t := by
  have h' := CrossesAt.comp_affine (c := 1) (d := -c) (t := t) one_ne_zero
    (by rwa [one_mul, ← sub_eq_add_neg])
  simpa only [one_mul, ← sub_eq_add_neg] using h'

/-- A closed transversal can be changed in an interval that it spends in a convex box of a
continuously differentiable chart, so that it becomes continuously differentiable, with non-zero
transverse speed, in a smaller interval, stays so where it was so, and still meets the leaves that
it met. -/
theorem exists_flatten {γ : ℝ → M} (hγ : IsClosedTransversal F γ)
    {φ : OpenPartialHomeomorph M (SlicedModel n)} (hφ : IsC1Chart I F φ) {p : SlicedModel n}
    {r : ℝ} (hball : Metric.ball p r ⊆ φ.target) {a a' b' b : ℝ} (h1 : a < a') (h2 : a' ≤ b')
    (h3 : b' < b) (h4 : b < a + 1)
    (hin : ∀ t ∈ Icc a b, γ t ∈ φ.source ∧ φ (γ t) ∈ Metric.ball p r) :
    ∃ γ', IsClosedTransversal F γ' ∧ (∀ t ∈ Icc b (a + 1), γ' t = γ t) ∧
      (∀ t ∈ Icc a b, γ' t ∈ φ.source ∧ φ (γ' t) ∈ Metric.ball p r) ∧
      (∀ t ∈ Icc a' b', CrossesAt I F γ' t) ∧
      (∀ t, CrossesAt I F γ t → CrossesAt I F γ' t) ∧ ∀ t, ∃ s, γ' s ∈ leaf F (γ t) := by
  obtain ⟨w, α, β, hα, hα', hβ', hβ, hw, hw01, hw1, hup, hdown, hwa, hwb⟩ :=
    exists_weight h1 h2 h3
  obtain ⟨hper, htr⟩ := isClosedTransversal_iff.1 hγ
  set y : ℝ → ℝ := fun t => (φ (γ t)).2 0 with hy
  set c : ℝ → SlicedModel n := fun t => φ (γ t) with hc
  have hcc : ContinuousOn c (Icc a b) := φ.continuousOn.comp hγ.1.continuousOn fun t ht =>
    (hin t ht).1
  have hyc : ContinuousOn y (Icc a b) := (PiLp.continuous_apply 2 _ 0).comp_continuousOn
    (continuous_snd.comp_continuousOn hcc)
  have hab : a < b := by linarith
  have hym := strictMonoOn_or_of_locally hab.le hyc fun t ht =>
    (htr t).2 φ hφ.1 (hin t (Ioo_subset_Icc_self ht)).1
  have hαβ : α < β := by linarith
  set m := (α + β) / 2 with hm
  have hmI : m ∈ Ioo α β := ⟨by linarith, by linarith⟩
  have hmab : m ∈ Icc a b := ⟨by linarith [hmI.1], by linarith [hmI.2]⟩
  -- the flat piece stays in the box
  obtain ⟨η₀, hη₀, hη⟩ : ∃ η₀ > 0, ∀ s : ℝ, |s| < η₀ →
      (((c m).1, coordOne (y m + s)) : SlicedModel n) ∈ Metric.ball p r := by
    have hcont : Continuous fun s : ℝ => (((c m).1, coordOne (y m + s)) : SlicedModel n) := by
      fun_prop
    have h0 : (((c m).1, coordOne (y m + 0)) : SlicedModel n) ∈ Metric.ball p r := by
      rw [add_zero, hy, coordOne_apply_zero]
      exact (hin m hmab).2
    obtain ⟨η₀, hη₀, h⟩ := Metric.eventually_nhds_iff.1
      (hcont.continuousAt.eventually (Metric.isOpen_ball.mem_nhds h0))
    exact ⟨η₀, hη₀, fun s hs => h (by rwa [Real.dist_eq, sub_zero])⟩
  have hη' : 0 < η₀ / (2 * (b - a)) := div_pos hη₀ (by linarith)
  obtain ⟨κ, hκ0, hκ, hzm, hzd⟩ := exists_slope hα hαβ hβ hym hw hw01 hw1 hup hdown hmI hη'
  set z : ℝ → ℝ := fun t => (1 - w t) * y t + w t * (y m + κ * (t - m)) with hz
  set l : ℝ → SlicedModel n := fun t => ((c m).1, coordOne (y m + κ * (t - m))) with hl
  have hlball : ∀ t ∈ Icc a b, l t ∈ Metric.ball p r := fun t ht => hη _ (by
    rw [abs_mul]
    have e1 : |t - m| ≤ b - a := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hmab.1, hmab.2]
    have e2 : |κ| * |t - m| ≤ η₀ / (2 * (b - a)) * (b - a) :=
      mul_le_mul hκ e1 (abs_nonneg _) hη'.le
    have e3 : η₀ / (2 * (b - a)) * (b - a) = η₀ / 2 := by
      field_simp [(sub_pos.2 hab).ne']
    linarith)
  set q : ℝ → SlicedModel n := fun t => (1 - w t) • c t + w t • l t with hq
  have hqz : ∀ t, (q t).2 0 = z t := fun t => rfl
  have hqball : ∀ t ∈ Icc a b, q t ∈ Metric.ball p r := fun t ht =>
    (convex_ball p r) (hin t ht).2 (hlball t ht) (sub_nonneg.2 (hw01 t).2) (hw01 t).1 (by ring)
  have hlc : ContDiff ℝ 1 l := contDiff_const.prodMk (coordOne.contDiff.comp (by fun_prop))
  have hqc : ContinuousOn q (Icc a b) :=
    ((continuous_const.sub hw.continuous).continuousOn.smul hcc).add
      (hw.continuous.smul hlc.continuous).continuousOn
  classical
  set g : ℝ → M := fun t => if t ∈ Ioo a b then φ.symm (q t) else γ t with hg
  have hq0 : ∀ t ∈ Icc a b, w t = 0 → φ.symm (q t) = γ t := fun t ht h0 => by
    simp only [hq, h0, sub_zero, one_smul, zero_smul, add_zero, hc]
    exact φ.left_inv (hin t ht).1
  have hga : ∀ᶠ s in 𝓝 a, g s = γ s := hwa.mono fun s hs => by
    simp only [hg]
    split_ifs with h
    · exact hq0 s (Ioo_subset_Icc_self h) hs
    · rfl
  have hgb : ∀ᶠ s in 𝓝 b, g s = γ s := hwb.mono fun s hs => by
    simp only [hg]
    split_ifs with h
    · exact hq0 s (Ioo_subset_Icc_self h) hs
    · rfl
  have hgout : ∀ s, b ≤ s → g s = γ s := fun s hs => by
    simp only [hg]
    exact if_neg fun h => h.2.not_ge hs
  have hcl : ∀ᶠ s in 𝓝 a, g (s + 1) = g s := by
    filter_upwards [hga, Ioi_mem_nhds (show b - 1 < a by linarith)] with s hs hs'
    rw [hs, hgout _ (by linarith [show b - 1 < s from hs']), hper]
  -- near each parameter of a period the new curve is the old one or lies in the chart
  have hgerm : ∀ s ∈ Ico a (a + 1), g =ᶠ[𝓝 s] γ ∨ s ∈ Ioo a b := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with rfl | h
    · exact Or.inl hga
    · rcases lt_trichotomy s b with h' | rfl | h'
      · exact Or.inr ⟨h, h'⟩
      · exact Or.inl hgb
      · exact Or.inl (Filter.eventually_of_mem (Ioi_mem_nhds h') fun u hu => hgout u (le_of_lt hu))
  have hgin : ∀ s ∈ Ioo a b, g =ᶠ[𝓝 s] fun u => φ.symm (q u) := fun s hs =>
    Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun u hu => if_pos hu
  have hgI : ∀ s ∈ Icc a b, g s = φ.symm (q s) := fun s hs => by
    simp only [hg]
    split_ifs with h
    · rfl
    · have h0 : w s = 0 := by
        rcases eq_or_lt_of_le hs.1 with rfl | h'
        · exact hwa.self_of_nhds
        · rcases eq_or_lt_of_le hs.2 with rfl | h''
          · exact hwb.self_of_nhds
          · exact absurd ⟨h', h''⟩ h
      exact (hq0 s hs h0).symm
  have hφq : ∀ s ∈ Icc a b, φ (φ.symm (q s)) = q s := fun s hs =>
    φ.right_inv (hball (hqball s hs))
  have hheight : ∀ s ∈ Ioo a b, (fun u => (φ (φ.symm (q u))).2 0) =ᶠ[𝓝 s] z := fun s hs =>
    Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun u hu => by
      simp only [hφq u (Ioo_subset_Icc_self hu), hqz]
  have hgc : ∀ s ∈ Ioo a b, ContDiffAt ℝ 1 q s → deriv z s ≠ 0 → CrossesAt I F g s :=
    fun s hs h hd => by
      have hs' := hball (hqball s (Ioo_subset_Icc_self hs))
      refine CrossesAt.congr ⟨(φ.continuousAt_symm hs').comp h.continuousAt, φ, hφ,
        φ.map_target hs', h.congr_of_eventuallyEq (Filter.eventually_of_mem
          (Ioo_mem_nhds hs.1 hs.2) fun u hu => hφq u (Ioo_subset_Icc_self hu)), ?_⟩ (hgin s hs).symm
      show deriv (fun u => (φ (φ.symm (q u))).2 0) s ≠ 0
      rwa [(hheight s hs).deriv_eq]
  have hgt : ∀ s ∈ Ico a (a + 1), TransAt F g s := fun s hs => by
    rcases hgerm s hs with h | h
    · exact (htr s).congr h
    · have hqa : ContinuousAt (fun u => φ.symm (q u)) s :=
        (φ.continuousAt_symm (hball (hqball s (Ioo_subset_Icc_self h)))).comp
          (hqc.continuousAt (Icc_mem_nhds h.1 h.2))
      refine TransAt.congr ⟨hqa, transverseAt_of_chart hqa hφ.1
        (φ.map_target (hball (hqball s (Ioo_subset_Icc_self h)))) ?_⟩ (hgin s h)
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 isOpen_Ioo s h
      rw [Real.ball_eq_Ioo] at hsub
      refine ⟨δ, hδ, hzm.imp (fun hm u hu v hv huv => ?_) fun hm u hu v hv huv => ?_⟩
      · simp only [hφq u (Ioo_subset_Icc_self (hsub hu)), hφq v (Ioo_subset_Icc_self (hsub hv)),
          hqz]
        exact hm (Ioo_subset_Icc_self (hsub hu)) (Ioo_subset_Icc_self (hsub hv)) huv
      · simp only [hφq u (Ioo_subset_Icc_self (hsub hu)), hφq v (Ioo_subset_Icc_self (hsub hv)),
          hqz]
        exact hm (Ioo_subset_Icc_self (hsub hu)) (Ioo_subset_Icc_self (hsub hv)) huv
  have hfl : ∀ t : ℝ, t - ⌊t - a⌋ ∈ Ico a (a + 1) := fun t =>
    ⟨by linarith [Int.floor_le (t - a)], by linarith [Int.lt_floor_add_one (t - a)]⟩
  have hw' := wrap_eventuallyEq hcl
  have hperk : ∀ (k : ℤ) (t : ℝ), γ (t - k) = γ t := fun k t => by
    simpa using hper.sub_int_mul_eq k (x := t)
  have hcross : ∀ t : ℝ, CrossesAt I F g (t - ⌊t - a⌋) → CrossesAt I F (wrap g a) t := fun t h =>
    (crossesAt_comp_sub _ h).congr (hw' t).symm
  have hIco : ∀ t ∈ Icc a b, t ∈ Ico a (a + 1) := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have hval : ∀ t ∈ Icc a b, wrap g a t = φ.symm (q t) := fun t ht => by
    rw [wrap_of_mem g (hIco t ht), hgI t ht]
  refine ⟨wrap g a, isClosedTransversal_iff.2 ⟨wrap_periodic g a, fun t =>
    ((hgt _ (hfl t)).comp_sub _).congr (hw' t)⟩, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => hcross t ?_, fun t => ?_⟩
  · rcases eq_or_lt_of_le ht.2 with rfl | h
    · rw [wrap_periodic, wrap_of_mem g ⟨le_rfl, by linarith⟩, hga.self_of_nhds, hper]
    · rw [wrap_of_mem g ⟨by linarith [ht.1], h⟩, hgout t ht.1]
  · rw [hval t ht, hφq t ht]
    exact ⟨φ.map_target (hball (hqball t ht)), hqball t ht⟩
  · have htab : t ∈ Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hfloor : ⌊t - a⌋ = 0 :=
      Int.floor_eq_zero_iff.2 ⟨by linarith [htab.1], by linarith [htab.2]⟩
    refine hcross t ?_
    rw [hfloor, Int.cast_zero, sub_zero]
    have hone : ∀ᶠ u in 𝓝 t, w u = 1 := Filter.eventually_of_mem
      (Ioo_mem_nhds (show α < t by linarith [ht.1]) (show t < β by linarith [ht.2]))
      fun u hu => hw1 u (Ioo_subset_Icc_self hu)
    refine hgc t htab (hlc.contDiffAt.congr_of_eventuallyEq (hone.mono fun u hu => ?_)) ?_
    · simp only [hq, hu, sub_self, zero_smul, one_smul, zero_add]
    · have he : z =ᶠ[𝓝 t] fun u => y m + κ * (u - m) := hone.mono fun u hu => by
        simp only [hz, hu, sub_self, zero_mul, one_mul, zero_add]
      have hd := (((hasDerivAt_id t).sub_const m).const_mul κ).const_add (y m)
      rw [mul_one] at hd
      rw [he.deriv_eq]
      exact hd.deriv.trans_ne hκ0
  · rename_i h
    have h' : CrossesAt I F γ (t - ⌊t - a⌋) := by
      have e : (fun s => γ (s - -(⌊t - a⌋ : ℝ))) = γ := funext fun s => by
        have := hperk (-⌊t - a⌋) s
        rwa [Int.cast_neg] at this
      rw [← e]
      refine crossesAt_comp_sub _ ?_
      rwa [sub_neg_eq_add, sub_add_cancel]
    rcases hgerm _ (hfl t) with h'' | h''
    · exact h'.congr h''.symm
    · have hcd := h'.deriv_ne_zero hφ (hin _ (Ioo_subset_Icc_self h'')).1
      exact hgc _ h'' (((contDiffAt_const.sub hw.contDiffAt).smul hcd.1).add
        (hw.contDiffAt.smul hlc.contDiffAt)) (hzd _ h'' hcd.2)
  · have hs := hfl t
    set s := t - ⌊t - a⌋ with hsdef
    have hγs : γ s = γ t := hperk _ t
    by_cases hsab : s ∈ Icc a b
    · have hzc : ContinuousOn z (Icc a b) :=
        ((continuous_const.sub hw.continuous).continuousOn.mul hyc).add
          (hw.continuous.mul (by fun_prop)).continuousOn
      have hza : z a = y a := by simp [hz, hwa.self_of_nhds]
      have hzb : z b = y b := by simp [hz, hwb.self_of_nhds]
      have hmem : y s ∈ uIcc (z a) (z b) := by
        rw [hza, hzb]
        rcases hym with hm | hm
        · exact mem_uIcc.2 (Or.inl ⟨hm.monotoneOn (left_mem_Icc.2 hab.le) hsab hsab.1,
            hm.monotoneOn hsab (right_mem_Icc.2 hab.le) hsab.2⟩)
        · exact mem_uIcc.2 (Or.inr ⟨hm.antitoneOn hsab (right_mem_Icc.2 hab.le) hsab.2,
            hm.antitoneOn (left_mem_Icc.2 hab.le) hsab hsab.1⟩)
      obtain ⟨u, hu, huz⟩ := intermediate_value_uIcc (uIcc_of_le hab.le ▸ hzc) hmem
      rw [uIcc_of_le hab.le] at hu
      refine ⟨u, ?_⟩
      rw [hval u hu, ← hγs]
      refine mem_leaf_of_mem_box hφ.1 hball (hin s hsab).1
        (φ.map_target (hball (hqball u hu))) (hin s hsab).2 ?_ ?_
      · rw [hφq u hu]; exact hqball u hu
      · rw [hφq u hu, ← coordOne_apply_zero (q u).2, ← coordOne_apply_zero (φ (γ s)).2, hqz, huz]
    · refine ⟨s, ?_⟩
      have hsb : b ≤ s := le_of_not_ge fun h => hsab ⟨hs.1, h⟩
      rw [wrap_of_mem g hs, hgout s hsb, hγs]
      exact mem_leaf_self F _

/-- A closed transversal can be changed near one parameter, its values there staying in a given
neighbourhood, so that it crosses the leaves near that parameter with non-zero speed. -/
theorem exists_crossing_near (hF : ∀ x, ∃ φ, IsC1Chart I F φ ∧ x ∈ φ.source) {γ : ℝ → M}
    (hγ : IsClosedTransversal F γ) (t₀ : ℝ) {U : Set M} (hU : U ∈ 𝓝 (γ t₀)) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 2) :
    ∃ γ', IsClosedTransversal F γ' ∧ (∃ a b, t₀ - ε < a ∧ a < t₀ ∧ t₀ < b ∧ b < t₀ + ε ∧
        (∀ t ∈ Icc b (a + 1), γ' t = γ t) ∧ ∀ t ∈ Icc a b, γ' t ∈ U) ∧
      (∃ δ > 0, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), CrossesAt I F γ' t) ∧
      (∀ t, CrossesAt I F γ t → CrossesAt I F γ' t) ∧ ∀ t, ∃ s, γ' s ∈ leaf F (γ t) := by
  obtain ⟨φ, hφ, ht⟩ := hF (γ t₀)
  have hV : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 (φ (γ t₀)) :=
    inter_mem (φ.open_target.mem_nhds (φ.map_source ht))
      ((φ.continuousAt_symm (φ.map_source ht)).preimage_mem_nhds (by rwa [φ.left_inv ht]))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.1
    ((hγ.1.continuousAt.eventually (φ.open_source.mem_nhds ht)).and
      (((φ.continuousAt ht).comp hγ.1.continuousAt).eventually (Metric.ball_mem_nhds _ hr)))
  set d := min η ε / 2 with hd
  have hd0 : 0 < d := half_pos (lt_min hη hε)
  have hdη : d < η := (half_lt_self (lt_min hη hε)).trans_le (min_le_left _ _)
  have hdε : d < ε := (half_lt_self (lt_min hη hε)).trans_le (min_le_right _ _)
  obtain ⟨γ', h1, h2, h3, h4, h5, h6⟩ := exists_flatten hγ hφ
    (fun q hq => (hball hq).1) (a := t₀ - d) (a' := t₀ - d / 2) (b' := t₀ + d / 2) (b := t₀ + d)
    (by linarith) (by linarith) (by linarith) (by linarith) fun t ht => hb (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
  refine ⟨γ', h1, ⟨t₀ - d, t₀ + d, by linarith, by linarith, by linarith, by linarith, h2,
    fun t ht => ?_⟩, ⟨d / 2, half_pos hd0, h4⟩, h5, h6⟩
  have := (hball (h3 t ht).2).2
  rwa [mem_preimage, φ.left_inv (h3 t ht).1] at this

/-- For a foliation with continuously differentiable charts, a closed transversal can be replaced
by one that is continuously differentiable, crosses the leaves everywhere with non-zero speed and
meets the same leaves. -/
theorem exists_crossing (hF : ∀ x, ∃ φ, IsC1Chart I F φ ∧ x ∈ φ.source) {γ : ℝ → M}
    (hγ : IsClosedTransversal F γ) :
    ∃ γ', Function.Periodic γ' 1 ∧ (∀ t, CrossesAt I F γ' t) ∧
      ∀ t, ∃ s, γ' s ∈ leaf F (γ t) := by
  have trans : ∀ {γ₁ γ₂ γ₃ : ℝ → M}, (∀ t, ∃ s, γ₂ s ∈ leaf F (γ₁ t)) →
      (∀ t, ∃ s, γ₃ s ∈ leaf F (γ₂ t)) → ∀ t, ∃ s, γ₃ s ∈ leaf F (γ₁ t) := fun h h' t => by
    obtain ⟨s, hs⟩ := h t
    obtain ⟨u, hu⟩ := h' s
    exact ⟨u, leaf_eq_of_mem hs ▸ hu⟩
  obtain ⟨γ₀, hγ₀, -, ⟨δ₀, hδ₀, hc₀⟩, -, hl₀⟩ :=
    exists_crossing_near hF hγ 0 univ_mem (ε := 1 / 2) (by norm_num) le_rfl
  -- small pieces of the curve lie in boxes
  choose φ hφ hx using fun t => hF (γ₀ t)
  choose r hr hball using fun t =>
    Metric.isOpen_iff.1 (φ t).open_target _ ((φ t).map_source (hx t))
  set O : ℝ → Set M := fun t => (φ t).source ∩ φ t ⁻¹' Metric.ball (φ t (γ₀ t)) (r t) with hO
  have hOo : ∀ t, IsOpen (O t) := fun t => (φ t).isOpen_inter_preimage Metric.isOpen_ball
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (fun t => (hOo t).preimage hγ₀.1) fun t _ => mem_iUnion.2
      ⟨t, hx t, Metric.mem_ball_self (hr t)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (1 / δ))
  have hN2 : (2 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNδ : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN0, ← div_lt_iff₀' hδ]
    exact (le_max_right _ _).trans_lt hN
  have hN1 : 1 / (N : ℝ) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hN2
  set d := 1 / (N : ℝ) with hd
  have hd0 : 0 < d := by positivity
  have hNd : N * d = 1 := by rw [hd]; field_simp
  have hle : ∀ i : ℕ, i < N → (i + 1 : ℝ) * d ≤ 1 := fun i hi => by
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right ?_ hd0.le) hNd
    exact_mod_cast hi
  have hnode : ∀ i : ℕ, i < N → ∃ x, ∀ t ∈ Icc (i * d) ((i + 1) * d), γ₀ t ∈ O x := fun i hi => by
    have h1 : (i + 1 : ℝ) * d ≤ 1 := hle i hi
    have h2 : (0 : ℝ) ≤ i * d := by positivity
    obtain ⟨x, hx⟩ := hleb (i * d) ⟨h2, by linarith⟩
    refine ⟨x, fun t ht => hx ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  choose! x hxO using hnode
  have main : ∀ j : ℕ, j ≤ N → ∃ γ', IsClosedTransversal F γ' ∧
      (∀ t, ∃ s, γ' s ∈ leaf F (γ t)) ∧
      (∃ ε > 0, ∀ t ∈ Icc 0 (j * d + ε), CrossesAt I F γ' t) ∧
      ∀ i, j ≤ i → i < N → ∀ t ∈ Icc (i * d) ((i + 1) * d), γ' t ∈ O (x i) := by
    intro j
    induction j with
    | zero =>
      exact fun _ => ⟨γ₀, hγ₀, hl₀, ⟨δ₀, hδ₀, fun t ht => hc₀ t ⟨by linarith [ht.1], by
        simpa using ht.2⟩⟩, fun i _ hi => hxO i hi⟩
    | succ j ih =>
      intro hj
      obtain ⟨γ₁, hγ₁, hl₁, ⟨ε, hε, hc₁⟩, hO₁⟩ := ih (by lia)
      have hjN : j < N := by lia
      have hj0 : (0 : ℝ) ≤ j * d := by positivity
      have hj1 := hle j hjN
      have hsucc : ((j + 1 : ℕ) : ℝ) = j + 1 := by push_cast; rfl
      rw [hsucc]
      set s : ℝ := (j + 1) * d with hs
      have hsj : s = j * d + d := by rw [hs]; ring
      -- cross the leaves near the next node
      obtain ⟨U, hU, hU₁, hU₂⟩ : ∃ U ∈ 𝓝 (γ₁ s), U ⊆ O (x j) ∧
          (j + 1 < N → U ⊆ O (x (j + 1))) := by
        have e1 : O (x j) ∈ 𝓝 (γ₁ s) :=
          (hOo _).mem_nhds (hO₁ j le_rfl hjN s ⟨by linarith, le_rfl⟩)
        by_cases h : j + 1 < N
        · refine ⟨O (x j) ∩ O (x (j + 1)), inter_mem e1 ((hOo _).mem_nhds
            (hO₁ (j + 1) (by lia) h s ?_)), inter_subset_left, fun _ => inter_subset_right⟩
          rw [hsucc]
          exact ⟨le_rfl, by linarith⟩
        · exact ⟨O (x j), e1, subset_rfl, fun h' => absurd h' h⟩
      obtain ⟨γ₂, hγ₂, ⟨a, b, ha, has, hsb, hb, hout, hin⟩, ⟨δ₁, hδ₁, hc₂⟩, hk₂, hl₂⟩ :=
        exists_crossing_near hF hγ₁ s hU hd0 hN1.le
      have hbefore : ∀ t ∈ Icc (j * d) s, γ₂ t ∈ O (x j) := fun t ht => by
        rcases le_or_gt a t with h | h
        · exact hU₁ (hin t ⟨h, by linarith [ht.2]⟩)
        · rw [← hγ₂.2.1 t, hout (t + 1) ⟨by linarith [ht.1], by linarith⟩, hγ₁.2.1]
          exact hO₁ j le_rfl hjN t ht
      have hafter : ∀ i, j + 1 ≤ i → i < N → ∀ t ∈ Icc (i * d) ((i + 1) * d), γ₂ t ∈ O (x i) := by
        intro i hi hiN t ht
        have e1 : s ≤ i * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hd0.le
        rcases le_or_gt t b with h | h
        · have e2 : (i : ℝ) * d < (j + 2 : ℝ) * d := by linarith [ht.1]
          have e3 : i < j + 2 := by exact_mod_cast lt_of_mul_lt_mul_right e2 hd0.le
          obtain rfl : i = j + 1 := by lia
          exact hU₂ hiN (hin t ⟨by linarith [ht.1], h⟩)
        · rw [hout t ⟨h.le, by linarith [ht.2, hle i hiN]⟩]
          exact hO₁ i (by lia) hiN t ht
      -- then cross the leaves between the two nodes
      have hm1 := lt_min hε (show 0 < d / 3 by linarith)
      have hm2 := lt_min hδ₁ (show 0 < d / 3 by linarith)
      obtain ⟨γ₃, hγ₃, hout₃, -, hc₃, hk₃, hl₃⟩ := exists_flatten hγ₂ (hφ (x j)) (hball (x j))
        (a := j * d) (a' := j * d + min ε (d / 3)) (b' := s - min δ₁ (d / 3)) (b := s)
        (by linarith) (by linarith [min_le_right ε (d / 3), min_le_right δ₁ (d / 3)])
        (by linarith) (by linarith) hbefore
      refine ⟨γ₃, hγ₃, trans (trans hl₁ hl₂) hl₃, ⟨δ₁, hδ₁, fun t ht => ?_⟩,
        fun i hi hiN t ht => ?_⟩
      · rcases le_or_gt t (j * d + ε) with h | h
        · exact hk₃ t (hk₂ t (hc₁ t ⟨ht.1, h⟩))
        · rcases le_or_gt (s - δ₁) t with h' | h'
          · exact hk₃ t (hc₂ t ⟨h', ht.2⟩)
          · exact hc₃ t ⟨by linarith [min_le_left ε (d / 3)], by
              linarith [min_le_left δ₁ (d / 3)]⟩
      · have e1 : s ≤ i * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hd0.le
        rw [hout₃ t ⟨by linarith [ht.1], by linarith [ht.2, hle i hiN]⟩]
        exact hafter i hi hiN t ht
  obtain ⟨γ', hγ', hl, ⟨ε, hε, hc⟩, -⟩ := main N le_rfl
  refine ⟨γ', hγ'.2.1, fun t => ?_, hl⟩
  have h := hc (t - ⌊t⌋) ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
  refine (crossesAt_comp_sub _ h).congr (Eventually.of_forall fun s => ?_)
  simpa using hγ'.2.1.sub_int_mul_eq ⌊t⌋ (x := s)

end FurtherNotions.Smoothing

namespace FurtherNotions

open Topology.Pseudogroup Smoothing
open scoped _root_.Manifold

/-- A foliation of codimension one with continuously differentiable charts is taut exactly when it
is taut in the topological sense. -/
theorem isTaut_iff_isTopologicallyTaut {n : ℕ} {M : Type*} [TopologicalSpace M] {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    [ChartedSpace H M] [IsManifold I 1 M] {F : CodimensionFoliation n 1 M}
    (hF : ∀ x, ∃ φ, IsC1Chart I F φ ∧ x ∈ φ.source) : IsTaut I F ↔ IsTopologicallyTaut F := by
  refine ⟨fun h x => (h.2 x).imp fun γ hγ => ⟨hγ.1.isClosedTransversal, hγ.2⟩,
    fun h => ⟨hasContinuousTangentField_of_isC1Chart hF, fun x => ?_⟩⟩
  obtain ⟨γ, hγ, t, ht⟩ := h x
  obtain ⟨γ', hp, hc, hl⟩ := exists_crossing hF hγ
  obtain ⟨s, hs⟩ := hl t
  exact ⟨γ', (isC1ClosedTransversal_iff hF).2 ⟨hp, hc⟩, s, leaf_eq_of_mem ht ▸ hs⟩

end FurtherNotions
