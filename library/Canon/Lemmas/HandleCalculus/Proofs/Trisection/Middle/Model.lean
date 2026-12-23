/-
The smoothed middle piece is a model.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.ConnectedSublevel
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.Critical
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.Extension

/-!
# The middle piece

Over a level below the zeros of index two, with a side in normal form near their descending
circles, the smoothed middle corner is, for a long push, a small scale, a smaller radius of
rounding and a smaller smoothing, a sublevel diffeomorphic to a model: corrected near the centres
it has there only low critical points, and is connected, each of them being joined to the part of
the side well below zero.

## Main results

* `HandleCalculus.Trisect.isConnected_lt_of_criticalPoints`.
* `HandleCalculus.Trisect.IsTubeSide.exists_model_image_middleCorner`.
-/

noncomputable section

open Set Filter Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  [CompactSpace M]

/-- An open sublevel of a Morse function is connected if its critical points are in a connected
part of it. -/
theorem isConnected_lt_of_criticalPoints {f : M → ℝ} (hf : IsMorseFunction (𝓡 4) f) {S : Set M}
    (hS : IsConnected S) (hsub : ∀ x ∈ S, f x < 0)
    (hmem : ∀ p, IsCriticalPoint (𝓡 4) f p → f p < 0 → p ∈ S) :
    IsConnected {x | f x < 0} := by
  obtain ⟨X, hX⟩ := hf.exists_isPseudoGradient
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX.contMDiff_field
  have hψ := hX.isLyapunovFlow hf hφ
  obtain ⟨y, hy⟩ := hS.nonempty
  refine ⟨⟨y, hsub y hy⟩, isPreconnected_of_forall y fun x (hx : f x < 0) => ?_⟩
  obtain ⟨p, hp, hlim⟩ := hψ.reverse.exists_tendsto x
  have hbot : Tendsto (fun t => φ t x) atBot (𝓝 p) := by
    simpa [Function.comp_def] using hlim.comp tendsto_neg_atBot_atTop
  have hmono : ∀ t ≤ 0, f (φ t x) ≤ f x := fun t ht => by
    by_cases hc : IsCriticalPoint (𝓡 4) f x
    · rw [hφ.eq_self_of_field_eq_zero hX.contMDiff_field (hX.eq_zero x hc)]
    · simpa [hφ.map_zero] using (hX.strictMono_height hφ hf.1 hc).monotone ht
  have hfp : f p ≤ f x := le_of_tendsto ((hf.1.continuous.tendsto p).comp hbot)
    (by filter_upwards [eventually_le_atBot 0] with t ht using hmono t ht)
  set R : Set M := (fun t => φ t x) '' Iic 0
  have hR : IsPreconnected R := isPreconnected_Iic.image _
    (hφ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hpR : p ∈ closure R := mem_closure_of_tendsto hbot
    (by filter_upwards [eventually_le_atBot 0] with t ht using ⟨t, ht, rfl⟩)
  have hR' : IsPreconnected (insert p R) := hR.subset_closure (subset_insert p R)
    (insert_subset hpR subset_closure)
  refine ⟨S ∪ insert p R, union_subset hsub (insert_subset (hfp.trans_lt hx) ?_), Or.inl hy,
    Or.inr (Or.inr ⟨0, self_mem_Iic, hφ.map_zero x⟩),
    hS.isPreconnected.union p (hmem p (hX.eq_zero_iff.1 hp) (hfp.trans_lt hx))
      (mem_insert p R) hR'⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (hmono t ht).trans_lt hx

variable {m : ℕ} {f ν Q : M → ℝ} {X : M → E4} {φ : ℝ → M → M} {C : Fin m → ℂ × ℂ → M}
  {a τ κ A B c R s δ η ε h₀ : ℝ}

namespace IsTubeSide

variable (hS : IsTubeSide f X φ C a ν τ κ A B) (hD : IsBoxData f X φ C a)
include hS hD

omit [CompactSpace M] in
/-- The side is constant along a segment of an orbit whose ends are in the collar. -/
theorem eq_of_abs_lt {x : M} {t u : ℝ} (ht : |f (φ t x) + a| < κ) (hu : |f (φ u x) + a| < κ) :
    ν (φ t x) = ν (φ u x) := by
  wlog htu : t ≤ u generalizing t u
  · exact (this hu ht (le_of_not_ge htu)).symm
  have hd : ∀ r, HasDerivAt (fun r => ν (φ r x))
      (differential (𝓡 4) 𝓘(ℝ, ℝ) ν (φ r x) (X (φ r x))) r := fun r =>
    hD.isFlow.hasDerivAt_comp (hS.contMDiff.mdifferentiable (by simp)) x r
  obtain ⟨t1, t2⟩ := abs_lt.1 ht
  obtain ⟨u1, u2⟩ := abs_lt.1 hu
  refine (constant_of_has_deriv_right_zero (fun r _ => (hd r).continuousAt.continuousWithinAt)
    (fun r hr => ?_) u (right_mem_Icc.2 htu)).symm
  refine ((hd r).congr_deriv (hS.rate_eq_zero _ (abs_lt.2 ⟨?_, ?_⟩))).hasDerivWithinAt
  · linarith [hD.monotone_height x hr.1]
  · linarith [hD.monotone_height x hr.2.le]

omit hS [T2Space M] [CompactSpace M] in
/-- A level between `-1` and the centres is a cut. -/
theorem isFlowCut_sub {r : ℝ} (h1 : -1 < r) (h2 : r < 0) : IsFlowCut X fun x => f x - r := by
  refine ⟨hD.morse.1.sub contMDiff_const, fun x hx => ?_⟩
  rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) (fun x => f x - r) x = differential (𝓡 4) 𝓘(ℝ, ℝ) f x from
    (((hD.morse.1 x).mdifferentiableAt (by simp)).hasMFDerivAt.sub
      (hasMFDerivAt_const r x)).mfderiv.trans (sub_zero _)]
  refine hD.pseudoGradient.pos x fun hc => ?_
  obtain ⟨i, hi⟩ := hD.exists_eq_center x hc (by linarith) (by linarith)
  have : f x = 0 := by rw [← hi, hD.apply_box i 0 (by simp [boxDomain])]; simp
  linarith

/-- The points of the level reach the cut a little above it. -/
theorem exists_flow_eq (h0 : 0 < h₀) (h1 : h₀ < κ) {y : M} (hy : f y = -a) :
    ∃ t, f (φ t y) = -a + h₀ := by
  have ha := hD.pos
  have hκ := hS.depth_le
  have hpos : 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) f y (X y) :=
    hS.rate_pos hD (by rw [hy]; simpa using hS.depth_pos)
  have hnc : ¬IsCriticalPoint (𝓡 4) f y := fun hc => by
    rw [hD.pseudoGradient.eq_zero y hc, map_zero] at hpos
    exact lt_irrefl _ hpos
  have hsm := hD.pseudoGradient.strictMono_height hD.isFlow hD.morse.1 hnc
  obtain ⟨q, hq, hlim⟩ := (hD.pseudoGradient.isLyapunovFlow hD.morse hD.isFlow).exists_tendsto y
  have hfq : -a < f q := by
    have h2 : f y < f (φ 1 y) := by simpa [hD.isFlow.map_zero] using hsm one_pos
    refine lt_of_lt_of_le (hy ▸ h2) (ge_of_tendsto ((hD.morse.1.continuous.tendsto q).comp hlim) ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht using hsm.monotone ht
  have hq1 : -a + h₀ < f q := by
    by_cases hlt : f q < 1
    · obtain ⟨i, hi⟩ := hD.exists_eq_center q (hD.pseudoGradient.eq_zero_iff.1 hq)
        (by linarith [hD.lt_quarter]) hlt
      rw [← hi, hD.apply_box i 0 (by simp [boxDomain])]
      simp
      linarith
    · linarith
  obtain ⟨T, hT, hT0⟩ := ((((hD.morse.1.continuous.tendsto q).comp hlim).eventually
    (eventually_gt_nhds hq1)).and (eventually_ge_atTop 0)).exists
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hT0
    ((hD.morse.1.continuous.comp (hD.isFlow.continuous.comp
      (continuous_id.prodMk continuous_const))).continuousOn)
    (show -a + h₀ ∈ Icc (f (φ 0 y)) (f (φ T y)) from
      ⟨by rw [hD.isFlow.map_zero, hy]; linarith, hT.le⟩)
  exact ⟨t, ht⟩

variable (hs : ∀ x, -a ≤ f x → f (φ s x) ≤ 3 * a / 2 →
    ∃ i z, C i z = x ∧ ‖z.1‖ ^ 2 < 2 * a ∧ ‖z.2‖ ^ 2 < 2 * a ∧
      ‖z.2‖ ^ 2 * Real.exp (2 * s) < 2 * a)
  (hR : ∀ x, |ν x| ≤ R) (hQ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ Q)
  (hQb : ∀ x, -(a / 2) ≤ Q x ∧ Q x ≤ -(a / 4))
  (hQC : ∀ i z, ‖z.1‖ ^ 2 ≤ 4 * a → ‖z.2‖ ^ 2 ≤ 4 * a →
    Q (C i z) = boxBump (a / 2) (1 / 48) z)
  (hsc : IsMiddleScale a τ κ c R s δ η ε)
  (hc : 0 < c) {S : Set M} (hSc : IsConnected S) (hSa : ∀ y ∈ S, f y = -a ∧ ν y ≤ -c)
  (hScore : ∀ i, C i ((Real.sqrt a : ℂ), 0) ∈ S)
  (hSlift : ∀ x, |f x + a| < κ → ν x < 0 → IsCriticalPoint (𝓡 4) ν x →
    (∀ i, ∀ z ∈ boxDomain, ‖z.2‖ ^ 2 ≤ τ → C i z ≠ x) → ∃ t, φ t x ∈ S)
include hs hR hQ hQb hQC hsc hc hSc hSa hScore hSlift

omit hS hD hs hQ hQb hQC hc hScore hSlift [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- The scale times the depth is below the collar. -/
theorem scale_mul_lt : δ * c < κ / 8 := by
  obtain ⟨y, hy⟩ := hSc.nonempty
  obtain ⟨-, h⟩ := hSa y hy
  nlinarith [neg_abs_le (ν y), hR y, hsc.scale_lt, hsc.scale_pos]

omit hs hQ hQb hQC hScore hSlift [T2Space M] [CompactSpace M] in
/-- At height between `δ c / 2` and the collar and well below zero in the side, the corner is
negative. -/
theorem middleCorner_neg_of {x : M} (h1 : δ * c / 2 ≤ f x + a)
    (h2 : f x + a + 2 * δ * ν x ≤ -(δ * c) ∨ f (φ s x) - a ≤ -a) :
    middleCorner f ν φ a s δ η ε x < 0 := by
  have hδc := scale_mul_lt hR hsc hSc hSa
  have := hsc.soft_lt_scale
  have := hS.depth_le
  have := hD.pos
  have hrm : roundMin η (f x + a + 2 * δ * ν x) (f (φ s x) - a) ≤ -(δ * c / 2) := by
    rcases h2 with h | h
    · refine (roundMin_le_left hsc.radius_pos).trans ?_
      linarith [mul_pos hsc.scale_pos hc]
    · refine (roundMin_le_right hsc.radius_pos).trans ?_
      linarith
  have h3 := softMax_le hsc.soft_pos (-(f x + a))
    (roundMin η (f x + a + 2 * δ * ν x) (f (φ s x) - a))
  have h4 : max (-(f x + a)) (roundMin η (f x + a + 2 * δ * ν x) (f (φ s x) - a)) ≤ -(δ * c / 2) :=
    max_le (by linarith) hrm
  show softMax ε _ _ < 0
  linarith [hsc.soft_pos]

/-- **For such parameters the corrected corner has a Morse extension with low points below zero
and connected open sublevel.** -/
theorem exists_model_image_of_scale (o : ManifoldOrientation (𝓡 4) M) :
    ∃ (k : ℕ) (G : E4 → M), IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ G (Trisection.model k) ∧
      InjOn G (Trisection.model k) ∧
      G '' Trisection.model k = {x | middleCorner f ν φ a s δ η ε x ≤ 0} := by
  have ha := hD.pos
  have hκ := hS.depth_le
  have hκ0 := hS.depth_pos
  have hδ := hsc.scale_pos
  have hδc := scale_mul_lt hR hsc hSc hSa
  have hδc0 : 0 < δ * c := mul_pos hδ hc
  have hdeep : ∀ y, |f y + a| < κ → ν y < 0 → IsCriticalPoint (𝓡 4) ν y →
      (∀ i, ∀ z ∈ boxDomain, ‖z.2‖ ^ 2 ≤ τ → C i z ≠ y) → ν y ≤ -c := fun y h1 h2 h3 h4 => by
    obtain ⟨t, ht⟩ := hSlift y h1 h2 h3 h4
    obtain ⟨e1, e2⟩ := hSa _ ht
    have := hS.eq_of_abs_lt hD (x := y) (t := 0) (u := t) (by rwa [hD.isFlow.map_zero])
      (by rw [e1]; simpa using hκ0)
    rw [hD.isFlow.map_zero] at this
    linarith
  set F := correctedCorner f ν Q φ a s δ η ε
  have hsmall : 20 * ε < a := hsc.soft_lt.trans_le hκ
  have hsign := correctedCorner_sign (f := f) (ν := ν) (φ := φ) (a := a) (s := s) (δ := δ)
    (η := η) (fun y => (hQb y).2) hsc.soft_pos hsmall
  have hFs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F := (contDiff_softMax ε).contMDiff.comp
    ((contMDiff_middleCorner hD.morse.1 hS.contMDiff hD.isFlow a s δ η ε).prodMk_space hQ)
  have hlow := fun x hx hle =>
    hS.isLowPoint_of_isCriticalPoint hD hs hR hQ hQb hQC hsc (x := x) hx hle hdeep
  obtain ⟨g, hg, hgF, hgle⟩ := exists_morse_extension hFs
    (fun x hx hcx => (hlow x hcx hx.le).2.2.1.ne hx) fun x hle hcx => (hlow x hcx hle).1
  have hgc : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ≤ 0 → IsCriticalPoint (𝓡 4) F p ∧ F p ≤ 0 :=
    fun p hp hle => ⟨(isCriticalPoint_iff_of_eventuallyEq (hgF p ((hgle p).1 hle))).1 hp,
      (hgle p).1 hle⟩
  have hglt : ∀ x, g x < 0 ↔ middleCorner f ν φ a s δ η ε x < 0 := fun x => by
    rw [← (hsign x).2]
    change g x < 0 ↔ F x < 0
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rwa [← (hgF x ((hgle x).1 h.le)).eq_of_nhds]
    · rwa [(hgF x h.le).eq_of_nhds]
  -- the part of the level well below zero, raised, and the segments up to the critical points
  set h₀ := δ * c / 2 with hh₀
  have h₀0 : 0 < h₀ := by positivity
  have h₀κ : h₀ < κ := by linarith
  set k : M → ℝ := fun x => f x - (-a + h₀)
  have hk : IsFlowCut X k := isFlowCut_sub hD (by linarith [hD.lt_quarter]) (by linarith)
  have hcr : ∀ y ∈ S, y ∈ IsFlowCut.crossed φ k := fun y hy => by
    obtain ⟨t, ht⟩ := hS.exists_flow_eq hD h₀0 h₀κ (hSa y hy).1
    exact ⟨t, show f (φ t y) - (-a + h₀) = 0 by rw [ht, sub_self]⟩
  set P := crossPoint φ k
  have hP : ∀ y ∈ S, f (P y) + a = h₀ := fun y hy => by
    have : f (P y) - (-a + h₀) = 0 := apply_crossPoint (hcr y hy)
    linarith
  have hneg : ∀ y ∈ S, middleCorner f ν φ a s δ η ε (P y) < 0 := fun y hy => by
    refine hS.middleCorner_neg_of hD hR hsc hc hSc hSa (hP y hy).ge (Or.inl ?_)
    obtain ⟨e1, e2⟩ := hSa y hy
    have e : ν (P y) = ν y := by
      have := hS.eq_of_abs_lt hD (x := y) (t := 0) (u := -IsFlowCut.crossTime φ k y)
        (by rw [hD.isFlow.map_zero, e1]; simpa using hκ0)
        (by
          show |f (P y) + a| < κ
          rw [hP y hy, abs_of_pos h₀0]; exact h₀κ)
      rw [hD.isFlow.map_zero] at this
      exact this.symm
    rw [hP y hy, e]
    nlinarith [mul_le_mul_of_nonneg_left e2 hδ.le]
  set U₀ := P '' S
  have hU₀ : IsConnected U₀ := hSc.image _ fun y hy =>
    (contMDiffAt_crossPoint hk hD.isFlow (hcr y hy)).continuousAt.continuousWithinAt
  have hseg : ∀ p, IsCriticalPoint (𝓡 4) g p → g p < 0 → ∃ T : Set M, IsPreconnected T ∧
      p ∈ T ∧ (T ∩ U₀).Nonempty ∧ ∀ x ∈ T, middleCorner f ν φ a s δ η ε x < 0 := by
    intro p hp hpneg
    obtain ⟨hpF, hple⟩ := hgc p hp hpneg.le
    obtain ⟨-, -, -, hcase⟩ := hlow p hpF hple
    rcases hcase with ⟨i, rfl⟩ | ⟨hlev, hcol, hνneg, hνc, hout⟩
    · -- a centre: along the first axis
      set r₁ := Real.sqrt (a - h₀)
      have hr₁ : r₁ ^ 2 = a - h₀ := Real.sq_sqrt (by linarith)
      have hr₁0 : 0 < r₁ := Real.sqrt_pos.2 (by linarith)
      have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
      have hsqa0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
      have hr2 : r₁ < 2 := by nlinarith [hD.lt_quarter]
      have hd : ∀ r : ℝ, 0 ≤ r → r < 2 → ((r : ℂ), (0 : ℂ)) ∈ (boxDomain : Set (ℂ × ℂ)) :=
        fun r h1 h2 => ⟨by simp [abs_of_nonneg h1, h2], by simp⟩
      refine ⟨(fun r : ℝ => C i ((r : ℂ), 0)) '' Icc 0 r₁, isPreconnected_Icc.image _
        fun r hr => ((((hD.box i).isLocalDiffeomorphAt _ (hd r hr.1
          (hr.2.trans_lt hr2))).contMDiffAt.continuousAt).comp (f := fun r : ℝ => ((r : ℂ), (0:ℂ)))
            (by fun_prop)).continuousWithinAt, ⟨0, ⟨le_rfl, hr₁0.le⟩, by simp [Prod.mk_zero_zero]⟩,
        ⟨C i ((r₁ : ℂ), 0), ⟨r₁, ⟨hr₁0.le, le_rfl⟩, rfl⟩, C i ((Real.sqrt a : ℂ), 0), hScore i, ?_⟩,
        ?_⟩
      · have hflow : φ (Real.log (Real.sqrt a / r₁)) (C i ((Real.sqrt a : ℂ), 0)) =
            C i ((r₁ : ℂ), 0) := by
          have e : boxFlow (Real.log (Real.sqrt a / r₁)) (((Real.sqrt a : ℂ), 0) : ℂ × ℂ) =
              ((r₁ : ℂ), 0) := by
            rw [boxFlow_apply, Real.exp_neg, Real.exp_log (by positivity), inv_div, smul_zero,
              Complex.real_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ hsqa0.ne']
          rw [(hD.box i).flow_eq _ (hd _ hsqa0.le (by nlinarith [hD.lt_quarter])) _
            (by rw [e]; exact hd r₁ hr₁0.le hr2), e]
        refine (crossPoint_eq_of_flow_eq hk hD.isFlow hflow ?_).2
        show f (C i ((r₁ : ℂ), 0)) - (-a + h₀) = 0
        rw [hD.apply_box i _ (hd r₁ hr₁0.le hr2)]
        simp [hr₁]
        ring
      · rintro _ ⟨r, hr, rfl⟩
        have hr' := hd r hr.1 (hr.2.trans_lt hr2)
        have hrr : r ^ 2 ≤ a - h₀ := hr₁ ▸ pow_le_pow_left₀ hr.1 hr.2 2
        have he : Real.exp (-(2 * s)) ≤ 1 := by linarith [hsc.exp_le]
        refine hS.middleCorner_neg_of hD hR hsc hc hSc hSa ?_ (Or.inr ?_)
        · rw [hD.apply_box i _ hr']
          simp
          linarith
        · have hrs : boxFlow s ((r : ℂ), (0 : ℂ)) ∈ (boxDomain : Set (ℂ × ℂ)) := by
            obtain ⟨e1, e2⟩ := norm_sq_boxFlow s ((r : ℂ), (0 : ℂ))
            refine mem_boxDomain_of_sq ?_ ?_
            · rw [e1]
              have := mul_le_of_le_one_left (sq_nonneg ‖(r : ℂ)‖) he
              have : ‖(r : ℂ)‖ < 2 := hr'.1
              nlinarith [norm_nonneg (r : ℂ)]
            · rw [e2]; simp
          rw [hD.apply_push hr' hrs, boxUpper]
          simp only [norm_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div]
          linarith [mul_nonneg (Real.exp_pos (-(2 * s))).le (sq_nonneg ‖(r : ℂ)‖)]
    · -- a lift: along its orbit
      obtain ⟨t, ht⟩ := hSlift p hcol hνneg hνc hout
      obtain ⟨t', ht'⟩ := hS.exists_flow_eq hD h₀0 h₀κ (hSa _ ht).1
      rw [← hD.isFlow.map_add] at ht'
      have hν0 : ν p ≤ -c := hdeep p hcol hνneg hνc hout
      refine ⟨(fun r => φ r p) '' uIcc (t' + t) 0, isPreconnected_uIcc.image _
        (hD.isFlow.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn,
        ⟨0, right_mem_uIcc, hD.isFlow.map_zero p⟩,
        ⟨φ (t' + t) p, ⟨_, left_mem_uIcc, rfl⟩, φ t p, ht, ?_⟩, ?_⟩
      · refine (crossPoint_eq_of_flow_eq hk hD.isFlow (t := t') (by rw [hD.isFlow.map_add]) ?_).2
        show f (φ (t' + t) p) - (-a + h₀) = 0
        rw [ht', sub_self]
      · rintro _ ⟨r, hr, rfl⟩
        have hhp : h₀ ≤ f p + a := by nlinarith
        have hmem : h₀ ≤ f (φ r p) + a ∧ f (φ r p) + a ≤ f p + a := by
          have h1 := hD.monotone_height p
          rcases le_total (t' + t) 0 with h | h
          · rw [uIcc_of_le h] at hr
            have a1 := h1 hr.1
            have a2 := h1 hr.2
            simp only [hD.isFlow.map_zero, ht'] at a1 a2
            constructor <;> linarith
          · rw [uIcc_of_ge h] at hr
            have a1 := h1 hr.1
            have a2 := h1 hr.2
            have a3 := h1 h
            simp only [hD.isFlow.map_zero, ht'] at a1 a2 a3
            constructor <;> linarith
        have e := hS.eq_of_abs_lt hD (x := p) (t := r) (u := 0)
          (abs_lt.2 ⟨by linarith [hmem.1], by linarith [hmem.2, (abs_lt.1 hcol).2]⟩)
          (by rwa [hD.isFlow.map_zero])
        rw [hD.isFlow.map_zero] at e
        refine hS.middleCorner_neg_of hD hR hsc hc hSc hSa (by linarith [hmem.1]) (Or.inl ?_)
        rw [e]
        nlinarith [hmem.2, mul_le_mul_of_nonneg_left hν0 hδ.le]
  choose! T hTc hTp hTU hTneg using hseg
  obtain ⟨u₀, hu₀⟩ := hU₀.nonempty
  set W : Set M := ⋃₀ insert U₀ ((fun p => U₀ ∪ T p) '' {p | IsCriticalPoint (𝓡 4) g p ∧ g p < 0})
  have hW : IsConnected W := by
    refine ⟨⟨u₀, U₀, mem_insert _ _, hu₀⟩, isPreconnected_sUnion u₀ _ ?_ ?_⟩
    · rintro V (rfl | ⟨p, -, rfl⟩)
      exacts [hu₀, Or.inl hu₀]
    · rintro V (rfl | ⟨p, hp, rfl⟩)
      · exact hU₀.isPreconnected
      · obtain ⟨z, hzT, hzU⟩ := hTU p hp.1 hp.2
        exact hU₀.isPreconnected.union z hzU hzT (hTc p hp.1 hp.2)
  have hconn := isConnected_lt_of_criticalPoints hg hW (fun x ⟨V, hV, hx⟩ => ?_)
    fun p hp hlt => ⟨U₀ ∪ T p, Or.inr ⟨p, ⟨hp, hlt⟩, rfl⟩, Or.inr (hTp p hp hlt)⟩
  swap
  · rw [hglt]
    rcases hV with rfl | ⟨p, hp, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hx
      exact hneg y hy
    · rcases hx with ⟨y, hy, rfl⟩ | hx
      · exact hneg y hy
      · exact hTneg p hp.1 hp.2 x hx
  obtain ⟨k', G, hG, hGi, hGe⟩ := exists_model_image_of_connected o hg
    (fun p hp e => by
      obtain ⟨hpF, hple⟩ := hgc p hp e.le
      rw [(hgF p hple).eq_of_nhds] at e
      exact (hlow p hpF hple).2.2.1.ne e)
    (fun p hp hlt => by
      obtain ⟨hpF, hple⟩ := hgc p hp hlt.le
      exact (hlow p hpF hple).2.1.congr (chartHessian_congr_of_eventuallyEq (hgF p hple)))
    hconn
  exact ⟨k', G, hG, hGi, hGe.trans (Set.ext fun x => (hgle x).trans (hsign x).1)⟩

omit hs hR hQ hQb hQC hsc hc hSc hSa hScore hSlift

/-- **The smoothed middle piece is a model**: for a long push, a small scale, a smaller radius of
rounding and a smaller smoothing. -/
theorem exists_model_image_middleCorner (o : ManifoldOrientation (𝓡 4) M) :
    ∃ s₀ : ℝ, ∀ s, s₀ ≤ s → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ (k : ℕ) (G : E4 → M), IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ G (Trisection.model k) ∧
        InjOn G (Trisection.model k) ∧
        G '' Trisection.model k = {x | middleCorner f ν φ a s δ η ε x ≤ 0} := by
  obtain ⟨c, hc, S, hSc, hSa, hScore, hSlift⟩ := hS.connected
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hS.contMDiff.continuous.continuousOn
  replace hR : ∀ x, |ν x| ≤ R := fun x => hR x trivial
  obtain ⟨Q, hQ, hQb, hQC⟩ := hD.exists_bump
  obtain ⟨S₁, hS₁⟩ := hD.exists_forall_mem_box
  have hev : ∀ᶠ s in atTop, Real.exp (-(2 * s)) ≤ 1 / 2 ∧
      2 * a * Real.exp (-(2 * s)) ≤ τ := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-(2 * s))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
    refine (h1.eventually (eventually_le_nhds one_half_pos)).and ?_
    have h2 := h1.const_mul (2 * a)
    rw [mul_zero] at h2
    exact h2.eventually (eventually_le_nhds hS.width_pos)
  obtain ⟨s₀, hs₀⟩ := (hev.and (eventually_ge_atTop S₁)).exists_forall_of_atTop
  refine ⟨s₀, fun s hs => ?_⟩
  obtain ⟨⟨he1, he2⟩, hsS⟩ := hs₀ s hs
  have hκ := hS.depth_pos
  filter_upwards [self_mem_nhdsWithin, ((continuous_id.mul continuous_const).tendsto' (0 : ℝ)
    (0 * R) rfl).mono_left nhdsWithin_le_nhds |>.eventually (eventually_lt_nhds
      (show 0 * R < κ / 8 by linarith))] with δ (hδ : 0 < δ) hδR
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show 0 < κ / 8 by positivity)]
    with η (hη : 0 < η) hη'
  filter_upwards [self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (show 0 < min (κ / 20) (δ * c / 20) by positivity)] with ε (hε : 0 < ε) hε'
  obtain ⟨hε1, hε2⟩ := lt_min_iff.1 hε'.2
  exact hS.exists_model_image_of_scale hD (hS₁ s hsS) hR hQ hQb hQC
    ⟨he1, he2, hδ, hδR, hη, hη'.2, hε, by linarith, by linarith⟩ hc hSc hSa hScore hSlift o

end IsTubeSide

end HandleCalculus.Trisect

end
