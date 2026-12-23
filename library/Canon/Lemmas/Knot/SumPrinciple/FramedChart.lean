/-
Framed charts of a knot at a surface from a box chart of the surface.
-/
import Canon.Lemmas.Knot.SumPrinciple.BoxChart
import Canon.Lemmas.Knot.SumPrinciple.BoxClamp
import Canon.Lemmas.Knot.SumPrinciple.FlatGerm
import Canon.Lemmas.Knot.SumPrinciple.GermChart
import Canon.Lemmas.Knot.SumPrinciple.PresentedSphere

/-!
# Framed charts from box charts

A knot that crosses a surface `S` transversally at two points of a box chart `κ` of `S` has a
framed chart at `S`: a chart `τ` of `S` that carries the unit circle to the knot near the two
crossings.  The chart is `τ = κ ∘ T ∘ σ`, where `T` is a germ chart of the knot read in `κ`
(`Knot.exists_germChart`: a diffeomorphism of `ℝ³` preserving the plane `x₀ = 0` that carries
the unit circle to the germs of the knot at the two crossings and the segment between
`(0, 1, 0)` and `(0, -1, 0)` to the segment between the crossing points) and `σ` squeezes `ℝ³`
into a thin box around that segment, so that the image of `τ` stays in a prescribed
neighbourhood of the image of the segment and the loop `τ (cos t, sin t, 0)` meets the knot only
along the two germs.

## Main results

* `Knot.IsBoxChart.exists_germ`: the knot read in the chart, a smooth curve germ.
* `Knot.exists_thin_embedding`: the squeeze `σ`.
* `Knot.exists_isFramedChart_of_isBoxChart`: the framed chart.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

/-- **The germ of a curve in a box chart.**  For a box chart `κ` and a smooth curve `j` the curve
`g = κ⁻¹ ∘ j` is defined and smooth on the open set of the parameters at which `j` lies in the
image of the chart; its velocity at such a parameter is the vector that the differential of `κ`
takes to the velocity of `j`. -/
theorem IsBoxChart.exists_germ {S N : Set (EuclideanSpace ℝ (Fin 3))}
    {κ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hκ : IsBoxChart S N κ)
    {j : ℝ → EuclideanSpace ℝ (Fin 3)} (hj : ContDiff ℝ ∞ j) :
    ∃ g : ℝ → EuclideanSpace ℝ (Fin 3), IsOpen (j ⁻¹' range κ) ∧
      ContDiffOn ℝ ∞ g (j ⁻¹' range κ) ∧ (∀ t x, j t = κ x → g t = x) ∧
      ∀ t x v, j t = κ x → fderiv ℝ κ x v = deriv j t → HasDerivAt g v t := by
  have hopen : IsOpen (j ⁻¹' range κ) := hκ.isOpen_range.preimage hj.continuous
  have hleft : ∀ x, Function.invFun κ (κ x) = x := Function.leftInverse_invFun hκ.injective
  have hgat : ∀ t x, j t = κ x → ContDiffAt ℝ ∞ (fun s => Function.invFun κ (j s)) t := by
    intro t x htx
    have h1 : ContDiffAt ℝ ∞ (Function.invFun κ) (j t) := by
      rw [htx]
      exact SmoothPush.contDiffAt_invFun hκ.contDiff hκ.injective
        (fun y => (hκ.det_pos y).ne') x
    exact h1.comp t hj.contDiffAt
  refine ⟨fun s => Function.invFun κ (j s), hopen, ?_, ?_, ?_⟩
  · rintro t ⟨x, hx⟩
    exact (hgat t x hx.symm).contDiffWithinAt
  · intro t x htx
    simp only [htx, hleft]
  · intro t x v htx hv
    have hgd : HasDerivAt (fun s => Function.invFun κ (j s))
        (deriv (fun s => Function.invFun κ (j s)) t) t :=
      ((hgat t x htx).differentiableAt (by simp)).hasDerivAt
    have hgt : Function.invFun κ (j t) = x := by rw [htx, hleft]
    -- `κ ∘ g = j` near `t`
    have hev : (fun s => κ (Function.invFun κ (j s))) =ᶠ[𝓝 t] j := by
      filter_upwards [hopen.mem_nhds (show t ∈ j ⁻¹' range κ from ⟨x, htx.symm⟩)] with s hs
      exact Function.invFun_eq hs
    have h1 : HasDerivAt (fun s => κ (Function.invFun κ (j s)))
        (fderiv ℝ κ x (deriv (fun s => Function.invFun κ (j s)) t)) t := by
      have hκd : HasFDerivAt κ (fderiv ℝ κ x) (Function.invFun κ (j t)) := by
        rw [hgt]
        exact ((hκ.contDiff.differentiable (by simp)) x).hasFDerivAt
      exact hκd.comp_hasDerivAt t hgd
    have h2 : HasDerivAt j (fderiv ℝ κ x (deriv (fun s => Function.invFun κ (j s)) t)) t :=
      h1.congr_of_eventuallyEq hev.symm
    have h3 : fderiv ℝ κ x (deriv (fun s => Function.invFun κ (j s)) t) = fderiv ℝ κ x v := by
      rw [hv]
      exact h2.deriv.symm
    have hinj : Function.Injective (fderiv ℝ κ x) :=
      ((fderiv ℝ κ x).toContinuousLinearEquivOfDetNeZero (hκ.det_pos x).ne').injective
    rw [← hinj h3]
    exact hgd

/-- **Thin embedding.**  For every `ε > 0` there is a smooth injective map `σ` of `ℝ³` into the
box `|x₀| < ε`, `|x₁| < 1 + ε`, `|x₂| < ε`, with positive Jacobian determinant, that preserves
the plane `x₀ = 0` and does not move the points of the unit circle of the plane `x₂ = 0` with
`|x₀| ≤ η`, for some `0 < η < ε`, while it lifts the other points of this circle off the plane
`x₂ = 0`. -/
theorem exists_thin_embedding {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ σ ∧
      Function.Injective σ ∧ (∀ x, 0 < (fderiv ℝ σ x).det) ∧ (∀ x, σ x 0 = 0 ↔ x 0 = 0) ∧
      (∀ x, |σ x 0| < ε ∧ |σ x 1| < 1 + ε ∧ |σ x 2| < ε) ∧
      ∃ η, 0 < η ∧ η < ε ∧ (∀ t, |Real.cos t| ≤ η → σ (unknotCurve t) = unknotCurve t) ∧
        ∀ t, η < |Real.cos t| → σ (unknotCurve t) 2 ≠ 0 := by
  obtain ⟨s₀, hs₀, hd₀, hid₀, hb₀⟩ :=
    SmoothReparam.exists_clamp (a := ε / 2) (b := ε) (by positivity) (by linarith)
  obtain ⟨s₁, hs₁, hd₁, hid₁, hb₁⟩ :=
    SmoothReparam.exists_clamp (a := 1) (b := 1 + ε) one_pos (by linarith)
  obtain ⟨s₂, hs₂, hd₂, hid₂, hb₂⟩ :=
    SmoothReparam.exists_clamp (a := ε / 4) (b := ε / 2) (by positivity) (by linarith)
  set η : ℝ := ε / 4 with hη
  have hηpos : 0 < η := by positivity
  -- the bump: zero exactly on `[-η, η]`, with values in `[0, ε / 2]`
  set w : ℝ → ℝ := fun x => ε / 4 * (Real.smoothTransition ((x - η) / η) +
    Real.smoothTransition ((-x - η) / η)) with hw
  have hws : ContDiff ℝ ∞ w := by
    have h1 : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition ((x - η) / η) :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    have h2 : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition ((-x - η) / η) :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.neg.sub contDiff_const).div_const _)
    exact contDiff_const.mul (h1.add h2)
  have hw0 : ∀ x, |x| ≤ η → w x = 0 := by
    intro x hx
    have hx' := abs_le.mp hx
    have h1 : Real.smoothTransition ((x - η) / η) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hηpos.le)
    have h2 : Real.smoothTransition ((-x - η) / η) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hηpos.le)
    simp only [hw, h1, h2, add_zero, mul_zero]
  have hwpos : ∀ x, η < |x| → 0 < w x := by
    intro x hx
    have h1 := Real.smoothTransition.nonneg ((x - η) / η)
    have h2 := Real.smoothTransition.nonneg ((-x - η) / η)
    have h3 : 0 < Real.smoothTransition ((x - η) / η) + Real.smoothTransition ((-x - η) / η) := by
      rcases lt_abs.mp hx with h | h
      · have := Real.smoothTransition.pos_of_pos (div_pos (show 0 < x - η by linarith) hηpos)
        linarith
      · have := Real.smoothTransition.pos_of_pos (div_pos (show 0 < -x - η by linarith) hηpos)
        linarith
    simp only [hw]
    positivity
  have hwle : ∀ x, |w x| ≤ ε / 2 := by
    intro x
    have h1 := Real.smoothTransition.nonneg ((x - η) / η)
    have h2 := Real.smoothTransition.nonneg ((-x - η) / η)
    have h3 := Real.smoothTransition.le_one ((x - η) / η)
    have h4 := Real.smoothTransition.le_one ((-x - η) / η)
    have h5 : 0 ≤ w x := by
      simp only [hw]
      positivity
    rw [abs_of_nonneg h5]
    simp only [hw]
    nlinarith
  set s : Fin 3 → ℝ → ℝ := ![s₀, s₁, s₂] with hs
  have hss : ∀ i, ContDiff ℝ ∞ (s i) := by
    intro i
    fin_cases i
    · exact hs₀
    · exact hs₁
    · exact hs₂
  have hsd : ∀ i u, 0 < deriv (s i) u := by
    intro i
    fin_cases i
    · exact hd₀
    · exact hd₁
    · exact hd₂
  obtain ⟨σ, hσs, hσi, hσd, hσ⟩ := exists_coordwise_embedding s hss hsd hws
  have hσ0 : ∀ x, σ x 0 = s₀ (x 0) := fun x => by rw [hσ]; simp [hs]
  have hσ1 : ∀ x, σ x 1 = s₁ (x 1) := fun x => by rw [hσ]; simp [hs]
  have hσ2 : ∀ x, σ x 2 = s₂ (x 2) + w (x 0) := fun x => by rw [hσ]; simp [hs]
  have hmono₀ : StrictMono s₀ := strictMono_of_deriv_pos hd₀
  have hs₀0 : s₀ 0 = 0 := hid₀ 0 (by simpa using (by positivity : (0 : ℝ) ≤ ε / 2))
  have hs₂0 : s₂ 0 = 0 := hid₂ 0 (by simpa using (by positivity : (0 : ℝ) ≤ ε / 4))
  refine ⟨σ, hσs, hσi, hσd, fun x => ?_, fun x => ⟨?_, ?_, ?_⟩, η, hηpos, by rw [hη]; linarith,
    fun t ht => ?_, fun t ht => ?_⟩
  · rw [hσ0]
    constructor
    · intro h
      exact hmono₀.injective (h.trans hs₀0.symm)
    · intro h
      rw [h, hs₀0]
  · rw [hσ0]
    exact hb₀ _
  · rw [hσ1]
    exact hb₁ _
  · rw [hσ2]
    calc |s₂ (x 2) + w (x 0)| ≤ |s₂ (x 2)| + |w (x 0)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (hb₂ _) (hwle _)
      _ = ε := by ring
  · have hc : |Real.cos t| ≤ ε / 2 := by rw [hη] at ht; linarith
    have hsin : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
    rw [hσ]
    simp only [unknotCurve, hs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    simp [hid₀ _ hc, hid₁ _ hsin, hs₂0, hw0 _ ht]
  · rw [hσ2]
    have h1 : (unknotCurve t) 2 = 0 := by simp [unknotCurve]
    have h2 : (unknotCurve t) 0 = Real.cos t := by simp [unknotCurve]
    rw [h1, h2, hs₂0, zero_add]
    exact (hwpos _ ht).ne'

/-- The points of `ℝ³` with `|x₀| < ε`, `|x₁| < 1 + ε`, `|x₂| < ε` lie within distance `3ε` of
the segment from `(0, -1, 0)` to `(0, 1, 0)`. -/
theorem exists_dist_segment_lt {ε : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (h0 : |x 0| < ε)
    (h1 : |x 1| < 1 + ε) (h2 : |x 2| < ε) :
    ∃ y ∈ Icc (-1 : ℝ) 1, dist x !₂[0, y, 0] < 3 * ε := by
  have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg _) h0
  refine ⟨max (-1) (min 1 (x 1)), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩
  have hc : |x 1 - max (-1) (min 1 (x 1))| < ε := by
    obtain ⟨h1l, h1r⟩ := abs_lt.mp h1
    rcases le_total (x 1) 1 with h | h
    · rw [min_eq_right h]
      rcases le_total (-1) (x 1) with h' | h'
      · rw [max_eq_right h']
        simpa using hε
      · rw [max_eq_left h', abs_lt]
        constructor <;> linarith
    · rw [min_eq_left h, max_eq_right (by norm_num), abs_lt]
      constructor <;> linarith
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' (by positivity), Fin.sum_univ_three]
  simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, sub_zero, sq_abs]
  have e0 : x 0 ^ 2 < ε ^ 2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ h0 (abs_nonneg _) two_ne_zero
  have e2 : x 2 ^ 2 < ε ^ 2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ h2 (abs_nonneg _) two_ne_zero
  have e1 : (x 1 - max (-1) (min 1 (x 1))) ^ 2 < ε ^ 2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ hc (abs_nonneg _) two_ne_zero
  nlinarith

/-- **Framed charts exist.**  Let `κ` be a box chart of `S`, and `K` a knot that meets `S` only
at the parameters with `cos t = 0`, at the points `κ a` and `κ b` of the chart, which it crosses
transversally from the side `x₀ > 0` of the chart to the side `x₀ < 0` at `π / 2` and back at
`3π / 2`.  Then for every open set `O` that contains the image under `κ` of the segment from `a`
to `b` there is a framed chart `τ` of `K` at `S` with range inside `O` and inside the range of
`κ`, and `η > 0` such that `K t = τ (cos t, sin t, 0)` for `|cos t| ≤ η`, while the loop
`τ (cos t', sin t', 0)` meets `K` at no other parameter `t`. -/
theorem exists_isFramedChart_of_isBoxChart
    {S N : Set (EuclideanSpace ℝ (Fin 3))}
    {κ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hκ : IsBoxChart S N κ)
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hK : ∀ t, K 0 t ∈ S → Real.cos t = 0)
    {a b va vb : EuclideanSpace ℝ (Fin 3)}
    (ha : κ a = K 0 (Real.pi / 2)) (hb : κ b = K 0 (3 * Real.pi / 2))
    (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (hva : fderiv ℝ κ a va = deriv (K 0) (Real.pi / 2)) (hva0 : va 0 < 0)
    (hvb : fderiv ℝ κ b vb = deriv (K 0) (3 * Real.pi / 2)) (hvb0 : 0 < vb 0)
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, κ ((1 - s) • a + s • b) ∈ O) :
    ∃ τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsFramedChart S (K 0) τ ∧
      range τ ⊆ O ∧ range τ ⊆ range κ ∧
      ∃ η > 0, (∀ t, |Real.cos t| ≤ η → K 0 t = τ (unknotCurve t)) ∧
        ∀ t t', K 0 t = τ (unknotCurve t') → |Real.cos t| ≤ η := by
  have hπ := Real.pi_pos
  have hKs : ContDiff ℝ ∞ (K 0) := K.contDiff 0
  -- Step 1: the germ of the knot in the chart and its germ chart
  obtain ⟨g, hUo, hgs, hgx, hgd⟩ := hκ.exists_germ hKs
  have h₁U : Real.pi / 2 ∈ K 0 ⁻¹' range κ := ⟨a, ha⟩
  have h₂U : 3 * Real.pi / 2 ∈ K 0 ⁻¹' range κ := ⟨b, hb⟩
  have hga : g (Real.pi / 2) = a := hgx _ _ ha.symm
  have hgb : g (3 * Real.pi / 2) = b := hgx _ _ hb.symm
  have hκg : ∀ t ∈ K 0 ⁻¹' range κ, κ (g t) = K 0 t := by
    rintro t ⟨x, hx⟩
    rw [hgx t x hx.symm, hx]
  have hproj : ∀ {t : ℝ} {v : EuclideanSpace ℝ (Fin 3)}, HasDerivAt g v t →
      HasDerivAt (fun t => g t 0) (v 0) t := fun {t v} h =>
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t h
  have hd₁ : deriv (fun t => g t 0) (Real.pi / 2) < 0 := by
    rw [(hproj (hgd _ a va ha.symm hva)).deriv]
    exact hva0
  have hd₂ : 0 < deriv (fun t => g t 0) (3 * Real.pi / 2) := by
    rw [(hproj (hgd _ b vb hb.symm hvb)).deriv]
    exact hvb0
  have hne : g (Real.pi / 2) ≠ g (3 * Real.pi / 2) := by
    rw [hga, hgb]
    intro hab
    have h1 : K 0 (Real.pi / 2) = K 0 (3 * Real.pi / 2) := by rw [← ha, ← hb, hab]
    obtain ⟨-, k, hk⟩ := K.injective h1
    have h2 : ((2 * k + 1 : ℤ) : ℝ) = 0 := by
      push_cast
      have h3 : (2 * (k : ℝ) + 1) * Real.pi = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact h4
      · exact absurd h4 hπ.ne'
    have h5 : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h2
    omega
  obtain ⟨T, hTs, hTb, hTd, -, hTzero, hTseg, η₀, hη₀, hTg⟩ :=
    exists_germChart hUo hgs h₁U h₂U (by rw [hga]; exact ha0) (by rw [hgb]; exact hb0) hne hd₁
      hd₂
  rw [hga, hgb] at hTseg
  -- Step 2: the knot is the image of the unit circle under `κ ∘ T` near the two crossings
  have hper : Function.Periodic (fun t => K 0 t = κ (T (unknotCurve t))) (2 * Real.pi) := by
    intro t
    simp only
    rw [K.periodic 0 t, periodic_unknotCurve t]
  have hloc : ∀ t, t ∈ K 0 ⁻¹' range κ →
      (|t - Real.pi / 2| < η₀ ∨ |t - 3 * Real.pi / 2| < η₀) → K 0 t = κ (T (unknotCurve t)) := by
    intro t htU ht
    rw [hTg t ht, hκg t htU]
  have hshift : ∀ (c : ℝ) (m : ℤ) (t : ℝ), c ∈ K 0 ⁻¹' range κ →
      (∀ u, |u - c| < η₀ → u ∈ K 0 ⁻¹' range κ → K 0 u = κ (T (unknotCurve u))) →
      t - m * (2 * Real.pi) = c → ∀ᶠ s in 𝓝 t, K 0 s = κ (T (unknotCurve s)) := by
    intro c m t hc hloc' htc
    have hcont : Filter.Tendsto (fun s : ℝ => s - m * (2 * Real.pi)) (𝓝 t) (𝓝 c) := by
      rw [← htc]
      exact (continuous_id.sub continuous_const).continuousAt
    have h1 : ∀ᶠ u in 𝓝 c, u ∈ K 0 ⁻¹' range κ := hUo.mem_nhds hc
    have h2 : ∀ᶠ u in 𝓝 c, |u - c| < η₀ := by
      filter_upwards [Metric.ball_mem_nhds c hη₀] with u hu
      rwa [Metric.mem_ball, Real.dist_eq] at hu
    filter_upwards [hcont.eventually h1, hcont.eventually h2] with s hs1 hs2
    have h3 := hloc' _ hs2 hs1
    rwa [(K.periodic 0).sub_int_mul_eq, periodic_unknotCurve.sub_int_mul_eq] at h3
  have hnear : ∀ t, Real.cos t = 0 → ∀ᶠ s in 𝓝 t, K 0 s = κ (T (unknotCurve s)) := by
    intro t ht
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp ht
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · refine hshift (Real.pi / 2) m t h₁U (fun u hu huU => hloc u huU (Or.inl hu)) ?_
      rw [hk]
      push_cast
      ring
    · refine hshift (3 * Real.pi / 2) m t h₂U (fun u hu huU => hloc u huU (Or.inr hu)) ?_
      rw [hk]
      push_cast
      ring
  obtain ⟨η₁, hη₁, hwin⟩ := exists_pos_forall_abs_cos_lt hper hnear
  -- Step 3: the rest of the knot is a closed set off the plane of the chart
  set Z : Set (EuclideanSpace ℝ (Fin 3)) := K 0 '' {t | η₁ ≤ |Real.cos t|} with hZ
  have hZc : IsClosed Z := by
    have h2π := Real.two_pi_pos
    have hA : IsClosed {t : ℝ | η₁ ≤ |Real.cos t|} :=
      isClosed_le continuous_const (continuous_abs.comp Real.continuous_cos)
    have hZeq : Z = K 0 '' ({t | η₁ ≤ |Real.cos t|} ∩ Icc 0 (2 * Real.pi)) := by
      apply Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩
        have hmem := toIcoMod_mem_Ico h2π 0 t
        have heq : toIcoMod h2π 0 t = t - toIcoDiv h2π 0 t * (2 * Real.pi) := by
          rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
        refine ⟨toIcoMod h2π 0 t, ⟨?_, hmem.1, ?_⟩, ?_⟩
        · show η₁ ≤ |Real.cos (toIcoMod h2π 0 t)|
          rw [heq, Real.cos_sub_int_mul_two_pi]
          exact ht
        · have := hmem.2
          linarith
        · rw [heq, (K.periodic 0).sub_int_mul_eq]
      · exact image_mono inter_subset_left
    rw [hZeq]
    exact ((isCompact_Icc.inter_left hA).image hKs.continuous).isClosed
  have hplane : ∀ y : EuclideanSpace ℝ (Fin 3), y 0 = 0 → κ (T y) ∉ Z := by
    rintro y hy ⟨t, ht, htK⟩
    have h1 : K 0 t ∈ S := by
      rw [htK, hκ.mem_iff, hTzero]
      exact hy
    have h2 := hK t h1
    have h3 : η₁ ≤ |Real.cos t| := ht
    rw [h2, abs_zero] at h3
    linarith
  -- the open set of the points that `κ ∘ T` takes into `O` off the rest of the knot
  set W : Set (EuclideanSpace ℝ (Fin 3)) := (fun y => κ (T y)) ⁻¹' (O \ Z) with hW
  have hWo : IsOpen W :=
    (hO.sdiff hZc).preimage (hκ.contDiff.continuous.comp hTs.continuous)
  set I : Set (EuclideanSpace ℝ (Fin 3)) :=
    (fun y : ℝ => (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3))) '' Icc (-1 : ℝ) 1 with hI
  have hIc : IsCompact I := by
    refine isCompact_Icc.image ?_
    have h : Continuous fun y : ℝ => (![0, y, 0] : Fin 3 → ℝ) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_id
      · exact continuous_const
    exact (PiLp.continuous_toLp 2 _).comp h
  have hIW : I ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 : (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) = !₂[0, 1 - 2 * ((1 - y) / 2), 0] := by
      rw [show 1 - 2 * ((1 - y) / 2) = y by ring]
    refine ⟨?_, hplane _ (by simp)⟩
    show κ (T !₂[0, y, 0]) ∈ O
    rw [h1, hTseg]
    exact hseg _ ⟨by linarith [hy.2], by linarith [hy.1]⟩
  obtain ⟨δ, hδ, hthick⟩ := hIc.exists_thickening_subset_open hWo hIW
  set ε : ℝ := min (δ / 3) η₁ with hε
  have hεpos : 0 < ε := lt_min (by positivity) hη₁
  have hbox : ∀ x : EuclideanSpace ℝ (Fin 3), |x 0| < ε → |x 1| < 1 + ε → |x 2| < ε → x ∈ W := by
    intro x h0 h1 h2
    obtain ⟨y, hy, hd⟩ := exists_dist_segment_lt h0 h1 h2
    refine hthick (Metric.mem_thickening_iff.mpr ⟨_, ⟨y, hy, rfl⟩, lt_of_lt_of_le hd ?_⟩)
    have := min_le_left (δ / 3) η₁
    linarith
  -- Step 4: the thin embedding and the chart
  obtain ⟨σ, hσs, hσi, hσd, hσ0, hσbox, η, hη, hηε, hσC, hσlift⟩ := exists_thin_embedding hεpos
  have hηη₁ : η < η₁ := lt_of_lt_of_le hηε (min_le_right _ _)
  have hσW : ∀ x, σ x ∈ W := fun x => hbox _ (hσbox x).1 (hσbox x).2.1 (hσbox x).2.2
  have hdiff : ∀ {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      ContDiff ℝ ∞ f → ∀ x, DifferentiableAt ℝ f x := fun hf x =>
    hf.differentiable (by simp) x
  have hτs : ContDiff ℝ ∞ (κ ∘ T ∘ σ) := hκ.contDiff.comp (hTs.comp hσs)
  have hτi : Function.Injective (κ ∘ T ∘ σ) := hκ.injective.comp (hTb.injective.comp hσi)
  have hτd : ∀ x, 0 < (fderiv ℝ (κ ∘ T ∘ σ) x).det := by
    intro x
    rw [CoordinateUpdate.det_fderiv_comp (hdiff hκ.contDiff _) (hdiff (hTs.comp hσs) x),
      CoordinateUpdate.det_fderiv_comp (hdiff hTs _) (hdiff hσs x)]
    exact mul_pos (hκ.det_pos _) (mul_pos (hTd _) (hσd _))
  have hτS : ∀ x, (κ ∘ T ∘ σ) x ∈ S ↔ x 0 = 0 := by
    intro x
    rw [Function.comp_apply, Function.comp_apply, hκ.mem_iff, hTzero, hσ0]
  -- Step 5: the germ
  have hgermτ : ∀ t, |Real.cos t| ≤ η → K 0 t = (κ ∘ T ∘ σ) (unknotCurve t) := by
    intro t ht
    rw [Function.comp_apply, Function.comp_apply, hσC t ht]
    exact hwin t (lt_of_le_of_lt ht hηη₁)
  refine ⟨κ ∘ T ∘ σ, ⟨hτs, hτi, hτd, hτS, ⟨η, hη, fun t ht => hgermτ t ht.le⟩, hK⟩, ?_, ?_,
    η, hη, hgermτ, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (hσW x).1
  · rintro _ ⟨x, rfl⟩
    exact ⟨T (σ x), rfl⟩
  · -- Step 6: the loop meets the knot only along the germ
    intro t t' htt'
    have h1 : K 0 t ∉ Z := by
      rw [htt']
      exact (hσW (unknotCurve t')).2
    have h2 : |Real.cos t| < η₁ := by
      by_contra hc
      exact h1 ⟨t, not_lt.mp hc, rfl⟩
    have h3 : κ (T (unknotCurve t)) = κ (T (σ (unknotCurve t'))) := by
      rw [← hwin t h2, htt']
      rfl
    have h4 : unknotCurve t = σ (unknotCurve t') := hTb.injective (hκ.injective h3)
    by_cases hc' : |Real.cos t'| ≤ η
    · rw [hσC t' hc'] at h4
      have h5 : Real.cos t = Real.cos t' := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h4
        simpa [unknotCurve] using this
      rw [h5]
      exact hc'
    · exfalso
      apply hσlift t' (not_le.mp hc')
      rw [← h4]
      simp [unknotCurve]

end Knot
