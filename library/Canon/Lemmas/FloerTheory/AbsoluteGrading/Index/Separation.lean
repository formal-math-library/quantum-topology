/-
Composites of two pushes by small times keep points off the curves through them.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.PushIndependence
import Canon.Lemmas.FloerAnalysis.IND.Push

/-!
# Separation under two pushes

If a compact set has a tangent line at a point and two fields point to one side of the line, then
composites of their pushes by small times of one sign move neither the point onto the set nor the
set onto the point.  Hence for a finite set of points and finitely many such sets all small times
keep them apart.

## Main definitions

* `FloerTheory.AbsoluteGrading.IsTangentTo`: the tangent line of a set at a point.

## Main results

* `FloerTheory.AbsoluteGrading.isTangentTo_circle`: the circles of a family.
* `FloerTheory.AbsoluteGrading.eventually_pushApartTwo`: the separation.
-/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.TransverseField HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- Near `p`, in the chart at `p`, the points of `A` are close to real multiples of `w`, to first
order. -/
def IsTangentTo (A : Set S) (p : S) (w : ℂ) : Prop :=
  ∀ η > (0 : ℝ), ∀ᶠ a in 𝓝[A] p,
    ∃ r : ℝ, ‖chartAt ℂ p a - chartAt ℂ p p - r • w‖ ≤ η * |r|

/-- A subset is tangent as well. -/
theorem IsTangentTo.mono {A B : Set S} {p : S} {w : ℂ} (h : IsTangentTo B p w) (hAB : A ⊆ B) :
    IsTangentTo A p w := fun η hη => (h η hη).filter_mono (nhdsWithin_mono p hAB)

variable [RiemannSurface S]

/-- A circle of a family is tangent to its velocity. -/
theorem isTangentTo_circle {c : Fin d → Circle → S} (hc : IsCurveFamily c) (k : Fin d)
    (t : Circle) : IsTangentTo (range (c k)) (c k t) (velocity (c k) t) := by
  intro η hη
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective t
  have he := ((hc.continuous k).isClosedEmbedding (hc.injective k)).isEmbedding.map_nhds_eq
    (Circle.exp θ₀)
  have ho : IsOpenMap Circle.exp := Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
  rw [← he, eventually_map, ← ho.map_nhds_eq Circle.exp.continuous.continuousAt, eventually_map]
  filter_upwards [Asymptotics.isLittleO_iff.1
    (hasDerivAt_velocity (hc.contMDiff k) θ₀).isLittleO hη] with θ hθ
  exact ⟨θ - θ₀, by simpa using hθ⟩

variable {Φ Φ' : ℝ → S → S} {V V' : S → ℂ}

/-- **A point and a set tangent at it** are kept apart by composites of two pushes at small times
of one sign, if both fields point to one side of the tangent. -/
theorem eventually_pushApartTwo_point (hΦ : IsPush Φ V) (hΦ' : IsPush Φ' V') {A : Set S}
    (hA : IsCompact A) (p : S)
    (h : p ∈ A → ∃ w, IsTangentTo A p w ∧ 0 < (conj w * V p).im * (conj w * V' p).im) :
    ∀ᶠ s in 𝓝 (0 : ℝ), PushApartTwo Φ Φ' {p} A s ∧ PushApartTwo Φ Φ' A {p} s := by
  have hev : ∀ᶠ x : ℝ × ℝ in 𝓝 0, ∀ a ∈ A, a ∈ A → 0 ≤ x.1 * x.2 → ¬ (x.1 = 0 ∧ x.2 = 0) →
      Φ' x.1 (Φ x.2 p) ≠ a ∧ Φ' x.1 (Φ x.2 a) ≠ p := by
    refine hA.eventually_forall_of_forall_eventually fun a ha => ?_
    have hc1 : Continuous fun z : (ℝ × ℝ) × S => Φ' z.1.1 (Φ z.1.2 p) :=
      hΦ'.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (hΦ.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_const)))
    have hc2 : Continuous fun z : (ℝ × ℝ) × S => Φ' z.1.1 (Φ z.1.2 z.2) :=
      hΦ'.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (hΦ.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    by_cases hap : a = p
    swap
    · filter_upwards [(isOpen_ne_fun hc1 continuous_snd).mem_nhds (x := ((0 : ℝ × ℝ), a))
          (by simpa [hΦ.apply_zero, hΦ'.apply_zero] using Ne.symm hap),
        (isOpen_ne_fun hc2 continuous_const).mem_nhds (x := ((0 : ℝ × ℝ), a))
          (by simpa [hΦ.apply_zero, hΦ'.apply_zero] using hap)] with z h1 h2 _ _ _
      exact ⟨h1, h2⟩
    subst hap
    obtain ⟨w, hw, hside⟩ := h ha
    set φ := chartAt ℂ a
    have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) a
    obtain ⟨W₁, H, hW₁, h01, -, hH, he, hv⟩ := hΦ.exists_quotient φ hφ
    obtain ⟨W₂, H', hW₂, h02, -, hH', he', hv'⟩ := hΦ'.exists_quotient φ hφ
    set c := (conj w * V a).im
    set c' := (conj w * V' a).im
    have hκ : 0 < min |c| |c'| :=
      lt_min (abs_pos.2 (left_ne_zero_of_mul hside.ne'))
        (abs_pos.2 (right_ne_zero_of_mul hside.ne'))
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun e => by simp [c, e] at hside
    set C := 2 * (‖V a‖ + ‖V' a‖ + 1) / ‖w‖ with hC
    have hC0 : 0 ≤ C := by positivity
    set η := min (min 1 (‖w‖ / 2)) (min |c| |c'| / (2 * ‖w‖ * (C + 1))) with hη
    have hη0 : 0 < η := by positivity
    have near : ∀ {G : ℝ × S → ℂ} {W : Set (ℝ × S)} {U : S → ℂ}, IsOpen W → ContinuousOn G W →
        ((0 : ℝ), a) ∈ W → G (0, a) = U a → ∀ {f : (ℝ × ℝ) × S → ℝ × S}, Continuous f →
          f ((0 : ℝ × ℝ), a) = (0, a) →
          ∀ᶠ z in 𝓝 ((0 : ℝ × ℝ), a), f z ∈ W ∧ ‖G (f z) - U a‖ ≤ η := by
      intro G W U hW hG hmem hG0 f hf hf0
      have ht : Tendsto f (𝓝 ((0 : ℝ × ℝ), a)) (𝓝 (0, a)) := hf0 ▸ hf.tendsto _
      have h := ((hG.continuousAt (hW.mem_nhds hmem)).tendsto.sub_const (U a)).norm
      rw [hG0, sub_self, norm_zero] at h
      exact ht.eventually ((hW.eventually_mem hmem).and
        ((h.eventually (eventually_lt_nhds hη0)).mono fun x hx => hx.le))
    have m0 : a ∈ φ.source := mem_chart_source ℂ a
    have g0 : H (0, a) = V a := (hv a m0).trans (component_chartAt V a)
    have g0' : H' (0, a) = V' a := (hv' a m0).trans (component_chartAt V' a)
    have n1 := near hW₁ hH (h01 a m0) g0 (f := fun z => (z.1.2, a))
      ((continuous_snd.comp continuous_fst).prodMk continuous_const) rfl
    have n2 := near hW₁ hH (h01 a m0) g0 (f := fun z => (z.1.2, z.2))
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd) rfl
    have n3 := near hW₂ hH' (h02 a m0) g0' (f := fun z => (z.1.1, Φ z.1.2 a))
      ((continuous_fst.comp continuous_fst).prodMk (hΦ.continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_const))) (by simp [hΦ.apply_zero])
    have n4 := near hW₂ hH' (h02 a m0) g0' (f := fun z => (z.1.1, Φ z.1.2 z.2))
      ((continuous_fst.comp continuous_fst).prodMk (hΦ.continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) (by simp [hΦ.apply_zero])
    have n5 : ∀ᶠ z : (ℝ × ℝ) × S in 𝓝 ((0 : ℝ × ℝ), a), z.2 ∈ A →
        ∃ r : ℝ, ‖φ z.2 - φ a - r • w‖ ≤ η * |r| :=
      ((continuous_snd (X := ℝ × ℝ) (Y := S)).tendsto ((0 : ℝ × ℝ), a)).eventually
        (eventually_nhdsWithin_iff.1 (hw η hη0))
    filter_upwards [n1, n2, n3, n4, n5] with z ⟨z1, b1⟩ ⟨z2, b2⟩ ⟨z3, b3⟩ ⟨z4, b4⟩ hz5 hzA
      hsign hne
    set u := z.1.1
    set v := z.1.2
    obtain ⟨r, hr⟩ := hz5 hzA
    have step : ∀ {x : S}, (v, x) ∈ W₁ → ‖H (v, x) - V a‖ ≤ η → (u, Φ v x) ∈ W₂ →
        ‖H' (u, Φ v x) - V' a‖ ≤ η →
        ‖φ (Φ' u (Φ v x)) - φ x - (v • V a + u • V' a)‖ ≤ η * (|u| + |v|) := by
      intro x x1 y1 x2 y2
      have q1 : φ (Φ v x) - φ x = v • H (v, x) := he _ x1
      have q2 : φ (Φ' u (Φ v x)) - φ (Φ v x) = u • H' (u, Φ v x) := he' _ x2
      have : φ (Φ' u (Φ v x)) - φ x - (v • V a + u • V' a) =
          v • (H (v, x) - V a) + u • (H' (u, Φ v x) - V' a) := by
        rw [smul_sub, smul_sub, ← q1, ← q2]
        abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [mul_le_mul_of_nonneg_left y1 (abs_nonneg v),
        mul_le_mul_of_nonneg_left y2 (abs_nonneg u)]
    have final : ∀ ρ : ℝ,
        ‖ρ • w - (v • V a + u • V' a)‖ ≤ η * |ρ| + η * (|u| + |v|) → False := by
      intro ρ hρ
      set m := |u| + |v| with hm
      have hm0 : 0 < m := by
        rcases not_and_or.1 hne with h0 | h0 <;>
          linarith [abs_pos.2 h0, abs_nonneg u, abs_nonneg v]
      have h1 : ‖w‖ * |ρ| ≤ (‖V a‖ + ‖V' a‖) * m + (η * |ρ| + η * m) := by
        have e1 := norm_le_norm_add_norm_sub' (ρ • w) (v • V a + u • V' a)
        have e2 := norm_add_le (v • V a) (u • V' a)
        simp only [norm_smul, Real.norm_eq_abs] at e1 e2
        nlinarith [mul_nonneg (abs_nonneg u) (norm_nonneg (V a)),
          mul_nonneg (abs_nonneg v) (norm_nonneg (V' a))]
      have hρC : |ρ| ≤ C * m := by
        have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
        have hη2 : η ≤ ‖w‖ / 2 := (min_le_left _ _).trans (min_le_right _ _)
        rw [hC, div_mul_eq_mul_div, le_div_iff₀ hw0]
        nlinarith [abs_nonneg ρ]
      have him : min |c| |c'| * m ≤ ‖w‖ * (η * |ρ| + η * m) := by
        have e : (conj w * (ρ • w - (v • V a + u • V' a))).im = -(v * c + u * c') := by
          simp [c, c', Complex.mul_im]
          ring
        have e2 := (Complex.abs_im_le_norm (conj w * (ρ • w - (v • V a + u • V' a)))).trans_eq
          (norm_mul _ _)
        have hadd : |v * c + u * c'| = |v * c| + |u * c'| := by
          have hp : 0 ≤ v * c * (u * c') := by
            nlinarith [mul_nonneg hsign hside.le]
          exact (abs_add_eq_add_abs_iff _ _).2 (mul_nonneg_iff.1 hp)
        rw [e, abs_neg, hadd, abs_mul, abs_mul, Complex.norm_conj] at e2
        nlinarith [mul_le_mul_of_nonneg_left (min_le_left |c| |c'|) (abs_nonneg v),
          mul_le_mul_of_nonneg_left (min_le_right |c| |c'|) (abs_nonneg u),
          mul_le_mul_of_nonneg_left hρ (norm_nonneg w)]
      have hη3 : η * (2 * ‖w‖ * (C + 1)) ≤ min |c| |c'| :=
        (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      nlinarith [mul_le_mul_of_nonneg_left hρC (mul_nonneg hw0.le hη0.le)]
    refine ⟨fun e => final r ?_, fun e => final (-r) ?_⟩
    · have h1 := step z1 b1 z3 b3
      rw [e] at h1
      have hsplit : r • w - (v • V a + u • V' a) =
          (φ z.2 - φ a - (v • V a + u • V' a)) - (φ z.2 - φ a - r • w) := by abel
      rw [hsplit]
      exact (norm_sub_le _ _).trans (by linarith)
    · have h1 := step z2 b2 z4 b4
      rw [e] at h1
      have hsplit : (-r) • w - (v • V a + u • V' a) =
          (φ a - φ z.2 - (v • V a + u • V' a)) + (φ z.2 - φ a - r • w) := by
        rw [neg_smul]
        abel
      rw [hsplit, abs_neg]
      exact (norm_add_le _ _).trans (by linarith)
  obtain ⟨ε, hε, hεx⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  have hin : ∀ {u v : ℝ}, |u| + |v| ≤ |s| → dist ((u, v) : ℝ × ℝ) 0 < ε := fun {u v} huv => by
    simpa [Prod.dist_eq] using max_lt
        (((le_add_of_nonneg_right (abs_nonneg v)).trans huv).trans_lt hs : |u| < ε)
      (((le_add_of_nonneg_left (abs_nonneg u)).trans huv).trans_lt hs : |v| < ε)
  refine ⟨fun u v huv hsign h0 x hx y hy => ?_, fun u v huv hsign h0 x hx y hy => ?_⟩
  · rw [mem_singleton_iff.1 hx]
    exact (hεx (hin huv) y hy hy hsign h0).1
  · rw [mem_singleton_iff.1 hy]
    exact (hεx (hin huv) x hx hx hsign h0).2

/-- **Finitely many points and sets tangent at them** are kept apart by composites of two pushes at
all small times of one sign. -/
theorem eventually_pushApartTwo (hΦ : IsPush Φ V) (hΦ' : IsPush Φ' V') {W : Set S} (hW : W.Finite)
    {ι : Type*} [Finite ι] {A : ι → Set S} (hA : ∀ i, IsCompact (A i))
    (h : ∀ p ∈ W, ∀ i, p ∈ A i →
      ∃ w, IsTangentTo (A i) p w ∧ 0 < (conj w * V p).im * (conj w * V' p).im) :
    ∀ᶠ s in 𝓝 (0 : ℝ), PushApartTwo Φ Φ' W (⋃ i, A i) s ∧ PushApartTwo Φ Φ' (⋃ i, A i) W s := by
  filter_upwards [(eventually_all_finite hW).2 fun p hp =>
    eventually_all.2 fun i => eventually_pushApartTwo_point hΦ hΦ' (hA i) p (h p hp i)] with s hs
  refine ⟨fun u v huv hsign h0 x hx y hy => ?_, fun u v huv hsign h0 x hx y hy => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact (hs x hx i).1 u v huv hsign h0 x rfl y hi
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact (hs y hy i).2 u v huv hsign h0 x hi y rfl

end FloerTheory.AbsoluteGrading
