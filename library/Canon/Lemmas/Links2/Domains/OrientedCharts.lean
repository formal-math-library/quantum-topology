/-
The end points of the boundary of a two-chain do not depend on the crossing charts.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Published2.Domains.Basic

/-!
# Crossing charts that keep the orientation

Two crossing charts at one point of a Riemann surface that keep the orientation differ, to first
order, by a diagonal matrix with positive determinant.  So a quarter of the one is the same or the
opposite quarter of the other, and the corner condition may be read in either.

## Main results

* `Published2.Domains.isTwoChain_indicator_iff`: a function that is constant on the regions gives a
  two-chain.
* `Published2.Domains.hasEndpoints_congr`: the end points depend on the values off the curves.
* `Published2.Domains.endpoint_eq`: the coefficient of an end point is the same in both charts.
* `Published2.Domains.HasEndpoints.unique`: the end points are unique.
* `Published2.Domains.hasEndpoints_iff_forall`: the condition may be asked in all the charts.
-/

noncomputable section

open Set Metric Filter Topology Complex

open FloerAnalysis FloerAnalysis.CornerChart Manifold3

namespace Published2.Domains

variable {S : Type*} [TopologicalSpace S] {A B : Set S} {f : S → ℤ} {p : S}
  {c c' : OpenPartialHomeomorph (univ : Set S) ℂ}

/-- A function gives a two-chain, when its values on the curves are replaced by zero, exactly if it
is constant on the regions. -/
theorem isTwoChain_indicator_iff {C : Set S} : IsTwoChain C (Cᶜ.indicator f) ↔
    ∀ p ∉ C, ∀ q ∈ connectedComponentIn Cᶜ p, f q = f p := by
  refine (and_iff_right fun p hp => indicator_of_notMem (by simpa using hp) f).trans
    (forall₄_congr fun p hp q hq => ?_)
  rw [indicator_of_mem (connectedComponentIn_subset _ _ hq), indicator_of_mem hp]

variable [ChartedSpace ℂ S]

/-- The end points depend only on the values off the curves. -/
theorem hasEndpoints_congr {g k : S → ℤ} (h : ∀ p ∉ A ∪ B, f p = g p) :
    HasEndpoints A B f k ↔ HasEndpoints A B g k := by
  refine and_congr_right fun _ => forall₂_congr fun p _ => exists_congr fun χ =>
    and_congr_right fun hχ => and_congr_right fun _ => ?_
  have e (j : ZMod 4) : f (quadrantPoint χ j) = g (quadrantPoint χ j) :=
    h _ (hχ.cornerSet_subset j ⟨_, middle_mem_sector j, rfl⟩).2
  rw [e, e, e, e]

/-- Two crossing charts that keep the orientation differ by two equal signs: along the axes the one
is the other, possibly turned by half a turn. -/
theorem exists_equal_signs (hc : IsCrossingChart univ A B p c) (hc' : IsCrossingChart univ A B p c')
    {L L' : ℂ →L[ℝ] ℂ} (hL : HasFDerivAt (fun z => chartAt ℂ p (c.symm z : S)) L 0)
    (hL' : HasFDerivAt (fun z => chartAt ℂ p (c'.symm z : S)) L' 0) (hd : 0 < L.det)
    (hd' : 0 < L'.det) :
    ∃ (r : ℝ) (e : ℤ), 0 < r ∧ (e = 1 ∨ e = -1) ∧ ∀ z ∈ ball (0 : ℂ) r, c.symm z ∈ c'.source ∧
      (z.re ≠ 0 → 0 < (e : ℝ) * (z.re * (c' (c.symm z)).re)) ∧
      (z.im ≠ 0 → 0 < (e : ℝ) * (z.im * (c' (c.symm z)).im)) := by
  obtain ⟨r, e₁, e₂, hr, hr1, h₁, h₂, hT⟩ := exists_signs hc hc'
  set φ := chartAt ℂ p with hφ
  have h0c : (0 : ℂ) ∈ c.target := by rw [hc.1]; simp
  have h0c' : (0 : ℂ) ∈ c'.target := by rw [hc'.1]; simp
  have hps : p ∈ φ.source := mem_chart_source ℂ p
  have hpt : φ p ∈ φ.target := φ.map_source hps
  have hp' : c' ⟨p, mem_univ p⟩ = 0 := by
    rw [← c'.right_inv h0c']
    exact congrArg c' (Subtype.ext hc'.2.1.symm)
  have hp's : (⟨p, mem_univ p⟩ : (univ : Set S)) ∈ c'.source := by
    have : c'.symm 0 = ⟨p, mem_univ p⟩ := Subtype.ext hc'.2.1
    exact this ▸ c'.map_target h0c'
  set T : ℂ → ℂ := fun z => c' (c.symm z) with hTdef
  have hT0 : T 0 = 0 := (congrArg c' (Subtype.ext hc.2.1)).trans hp'
  -- the transition is differentiable at the centre, with a positive determinant
  set E' := L'.toContinuousLinearEquivOfDetNeZero hd'.ne'
  set M : ℂ →L[ℝ] ℂ := (E'.symm : ℂ →L[ℝ] ℂ).comp L with hM
  have hTd : HasFDerivAt T M 0 := by
    have hcont : ContinuousAt (fun w : ℂ => (⟨φ.symm w, mem_univ _⟩ : (univ : Set S))) (φ p) :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.2 (φ.continuousAt_symm hpt)
    have hval : (⟨φ.symm (φ p), mem_univ _⟩ : (univ : Set S)) = ⟨p, mem_univ p⟩ :=
      Subtype.ext (φ.left_inv hps)
    have hinv : HasFDerivAt (fun w : ℂ => c' ⟨φ.symm w, mem_univ _⟩) (E'.symm : ℂ →L[ℝ] ℂ) (φ p) :=
      by
      refine HasFDerivAt.of_local_left_inverse (f := fun z => φ (c'.symm z : S)) ?_ ?_ ?_
      · exact (c'.continuousAt hp's).comp_of_eq hcont hval
      · rw [hval, hp']
        exact hL'.congr_fderiv (by ext; simp [E'])
      · filter_upwards [φ.open_target.eventually_mem hpt,
          hcont.preimage_mem_nhds (hval ▸ c'.open_source.mem_nhds hp's)] with w hw hw'
        rw [c'.left_inv hw']
        exact φ.right_inv hw
    have hF0 : φ (c.symm 0 : S) = φ p := congrArg φ hc.2.1
    refine ((hF0 ▸ hinv).comp (0 : ℂ) hL).congr_of_eventuallyEq ?_
    have hsrc : ∀ᶠ z in 𝓝 (0 : ℂ), (c.symm z : S) ∈ φ.source :=
      (continuous_subtype_val.continuousAt.comp (c.continuousAt_symm h0c)).preimage_mem_nhds
        (φ.open_source.mem_nhds (by rw [Function.comp_apply, hc.2.1]; exact hps))
    filter_upwards [hsrc] with z hz
    exact congrArg c' (Subtype.ext (φ.left_inv hz).symm)
  have hMdet : 0 < M.det := by
    show 0 < LinearMap.det ((E'.toLinearEquiv.symm : ℂ →ₗ[ℝ] ℂ) ∘ₗ (L : ℂ →ₗ[ℝ] ℂ))
    rw [LinearMap.det_comp, LinearEquiv.det_coe_symm]
    exact mul_pos (inv_pos.2 hd') hd
  have hdir : ∀ v : ℂ, HasDerivAt (fun t : ℝ => T (t • v)) (M v) 0 := fun v => by
    have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact hTd.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have hsign : ∀ (K : ℂ →L[ℝ] ℝ) (v : ℂ) (e : ℤ), K v = 1 →
      (∀ z ∈ ball (0 : ℂ) r, K z ≠ 0 → 0 < (e : ℝ) * (K z * K (T z))) →
      0 ≤ (e : ℝ) * K (M v) := by
    intro K v e hKv hpos
    have hd1 : HasDerivAt (fun t : ℝ => (e : ℝ) * K (T (t • v))) ((e : ℝ) * K (M v)) 0 :=
      (K.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hdir v)).const_mul _
    refine ge_of_tendsto hd1.tendsto_slope_zero_right ?_
    have hsm : ∀ᶠ t : ℝ in 𝓝[>] 0, t • v ∈ ball (0 : ℂ) r := by
      have hc : Continuous fun t : ℝ => t • v := by fun_prop
      exact nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (by simpa using hr)))
    filter_upwards [hsm, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    have hKt : K (t • v) = t := by rw [map_smul, hKv, smul_eq_mul, mul_one]
    have := hpos _ ht (by rw [hKt]; exact ht0.ne')
    rw [hKt] at this
    simp only [zero_add, zero_smul, hT0, map_zero, mul_zero, sub_zero, smul_eq_mul]
    rw [mul_comm t, ← mul_assoc, mul_comm] at this
    exact mul_nonneg (inv_nonneg.2 ht0.le) (nonneg_of_mul_nonneg_right this.le ht0)
  have hre : 0 ≤ (e₁ : ℝ) * (M 1).re :=
    hsign Complex.reCLM 1 e₁ (by simp) fun z hz => (hT z hz).2.1
  have him : 0 ≤ (e₂ : ℝ) * (M Complex.I).im :=
    hsign Complex.imCLM Complex.I e₂ (by simp) fun z hz => (hT z hz).2.2
  -- the real axis goes to the real axis
  have hM1 : (M 1).im = 0 := by
    have hzero : ∀ᶠ t : ℝ in 𝓝 0, (T (t • (1 : ℂ))).im = 0 := by
      have hlin : Continuous fun t : ℝ => t • (1 : ℂ) := by fun_prop
      filter_upwards [hlin.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (show (0 : ℝ) • (1 : ℂ) ∈ ball (0 : ℂ) r by simpa using hr))]
        with t ht
      have hm := (hT _ ht).1
      have hb := hc'.2.2 _ (hc'.1 ▸ c'.map_source hm)
      rw [c'.left_inv hm] at hb
      exact hb.1.1 ((hc.2.2 _ (ball_subset_ball hr1 ht)).1.2 (by simp))
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hdir 1)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  have hdet2 : M.det = (M 1).re * (M Complex.I).im - (M Complex.I).re * (M 1).im := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  rw [hdet2, hM1, mul_zero, sub_zero] at hMdet
  have he : e₁ = e₂ := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp at hre him ⊢ <;> nlinarith
  subst he
  exact ⟨r, e₁, hr, h₁, hT⟩

variable (hf : ∀ p ∉ A ∪ B, ∀ q ∈ connectedComponentIn (A ∪ B)ᶜ p, f q = f p)
include hf

/-- Two crossing charts at one point that keep the orientation give the same coefficient of the end
point. -/
theorem endpoint_eq (hc : IsCrossingChart univ A B p c) (hc' : IsCrossingChart univ A B p c')
    (hL : ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => chartAt ℂ p (c.symm z : S)) L 0 ∧ 0 < L.det)
    (hL' : ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => chartAt ℂ p (c'.symm z : S)) L 0 ∧ 0 < L.det) :
    f (quadrantPoint c 1) + f (quadrantPoint c 3) - f (quadrantPoint c 0) - f (quadrantPoint c 2) =
      f (quadrantPoint c' 1) + f (quadrantPoint c' 3) - f (quadrantPoint c' 0) -
        f (quadrantPoint c' 2) := by
  obtain ⟨L, hL, hd⟩ := hL
  obtain ⟨L', hL', hd'⟩ := hL'
  obtain ⟨r, e, hr, he, hT⟩ := exists_equal_signs hc hc' hL hL' hd hd'
  have h := apply_quadrantPoint_eq hf hc hc' hr he he hT
  have k := alternate_quarterFlip he he fun j => f (quadrantPoint c' j)
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  rw [hee, one_mul] at k
  simp only [h]
  linarith

/-- The end points of the boundary are unique. -/
theorem HasEndpoints.unique {g g' : S → ℤ} (h : HasEndpoints A B f g) (h' : HasEndpoints A B f g') :
    g = g' := by
  funext p
  by_cases hp : p ∈ A ∩ B
  · obtain ⟨c, hc, hL, e⟩ := h.2 p hp
    obtain ⟨c', hc', hL', e'⟩ := h'.2 p hp
    rw [e, e', endpoint_eq hf hc hc' hL hL']
  · rw [h.1 p hp, h'.1 p hp]

/-- Where there are crossing charts that keep the orientation, the condition on the end points may
be asked in all of them. -/
theorem hasEndpoints_iff_forall {g : S → ℤ} (hex : ∀ p ∈ A ∩ B, ∃ c, IsCrossingChart univ A B p c ∧
      ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => chartAt ℂ p (c.symm z : S)) L 0 ∧ 0 < L.det) :
    HasEndpoints A B f g ↔ (∀ p ∉ A ∩ B, g p = 0) ∧ ∀ p ∈ A ∩ B, ∀ c, IsCrossingChart univ A B p c →
      (∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => chartAt ℂ p (c.symm z : S)) L 0 ∧ 0 < L.det) →
      g p = f (quadrantPoint c 1) + f (quadrantPoint c 3) - f (quadrantPoint c 0) -
        f (quadrantPoint c 2) := by
  refine and_congr_right fun _ => forall₂_congr fun p hp => ⟨?_, fun h => ?_⟩
  · rintro ⟨c, hc, hL, e⟩ c' hc' hL'
    rw [e, endpoint_eq hf hc hc' hL hL']
  · obtain ⟨c, hc, hL⟩ := hex p hp
    exact ⟨c, hc, hL, h c hc hL⟩

end Published2.Domains
