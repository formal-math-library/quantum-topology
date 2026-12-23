/-
The map to the circle of a closure along the rays of the collar.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.Shell
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Rays of the collar

In a closure of a sutured manifold `M` the map `F` to the circle turns to `-1` along the rays that
lead from the boundary of `M` inwards: the parameter of the ends of the middle piece grows with the
depth, and `F` is a function of it.

## Main result

* `MonopoleKnot.Sides.IsSide.exists_hasDerivAt_re`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real
open Sutured (SuturedManifold)
open Complex (exp I)
open GaugeAnalysis.Closure

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

/-- Along a horizontal line the second parameter of the elbow grows. -/
private theorem exists_elbow_eq {r s : ℝ} (hr : 0 < r) (hs : s ∈ Ioo 0 (π / 2)) :
    ∃ ρ σ : ℝ → ℝ, ∃ D > 0, HasDerivAt σ D (elbow (r, s)).1 ∧ σ (elbow (r, s)).1 = s ∧
      ∀ᶠ t in 𝓝 (elbow (r, s)).1, 0 < ρ t ∧ elbow (ρ t, σ t) = (t, (elbow (r, s)).2) := by
  have hs' : s ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
  obtain ⟨e, he⟩ : ∃ e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ,
      (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ elbow (r, s) :=
    ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ elbow (r, s)).toLinearMap
      (injective_fderiv_elbow hr hs')).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  have h1 : HasStrictFDerivAt elbow (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) (r, s) :=
    he ▸ contDiff_elbow.contDiffAt.hasStrictFDerivAt (by simp)
  obtain ⟨⟨x, y⟩, hxy⟩ : ∃ p, p = elbow (r, s) := ⟨_, rfl⟩
  rw [← hxy]
  let c : ℝ → ℝ × ℝ := fun t => h1.localInverse elbow e (r, s) (t, y)
  have hc0 : c x = (r, s) := by
    simp only [c, hxy]
    exact h1.localInverse_apply_image
  have hc : HasDerivAt c (e.symm (1, 0)) x := by
    have h2 := h1.to_localInverse.hasFDerivAt
    rw [← hxy] at h2
    exact h2.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  have hev : ∀ᶠ t in 𝓝 x, elbow (c t) = (t, y) := by
    have h2 := h1.eventually_right_inverse
    rw [← hxy] at h2
    exact ((continuous_id.prodMk continuous_const).tendsto x).eventually h2
  obtain ⟨w, hw⟩ : ∃ w, w = e.symm (1, 0) := ⟨_, rfl⟩
  rw [← hw] at hc
  have hρ : HasDerivAt (fun t => (c t).1) w.1 x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hc
  have hσ : HasDerivAt (fun t => (c t).2) w.2 x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hc
  refine ⟨fun t => (c t).1, fun t => (c t).2, w.2, ?_, hσ, congrArg Prod.snd hc0, ?_⟩
  swap
  · filter_upwards [hev, hρ.continuousAt.eventually_const_lt (show 0 < (c x).1 by rwa [hc0])]
      with t h2 h3 using ⟨h3, h2⟩
  obtain ⟨dw, hdw, hdw'⟩ : ∃ d, 0 ≤ d ∧ HasDerivAt width d r :=
    ⟨_, monotone_width.deriv_nonneg, (contDiff_width.differentiable (by simp) r).hasDerivAt⟩
  obtain ⟨dc, hdc, hdc'⟩ : ∃ d, d ≤ 0 ∧ HasDerivAt switch d r :=
    ⟨_, antitone_switch.deriv_nonpos, (contDiff_switch.differentiable (by simp) r).hasDerivAt⟩
  have hr0 : (c x).1 = r := congrArg Prod.fst hc0
  have hs0 : (c x).2 = s := congrArg Prod.snd hc0
  rw [← hr0] at hdw' hdc'
  have h2 := (hdw'.comp x hρ).fun_mul hσ.sin
  have h3 := hρ.cosh.fun_mul
    (((hdc'.comp x hρ).fun_mul hσ.cos).fun_add ((hdc'.comp x hρ).const_sub 1))
  have h4 := h2.unique ((hasDerivAt_id' x).congr_of_eventuallyEq
    (hev.mono fun t ht => congrArg Prod.fst ht))
  have h5 := h3.unique ((hasDerivAt_const x y).congr_of_eventuallyEq
    (hev.mono fun t ht => congrArg Prod.snd ht))
  simp only [comp_apply, hr0, hs0] at h4 h5
  have h6 := Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans_le (half_le_self Real.pi_pos.le))
  have h7 := Real.cos_pos_of_mem_Ioo hs'
  have h8 : 0 < Real.sinh r * (switch r * Real.cos s + (1 - switch r)) +
      Real.cosh r * (dc * (Real.cos s - 1)) :=
    add_pos_of_pos_of_nonneg (mul_pos (Real.sinh_pos_iff.2 hr) (bracket_pos hs'))
      (mul_nonneg (Real.cosh_pos r).le (mul_nonneg_of_nonpos_of_nonpos hdc
        (sub_nonpos.2 (Real.cos_le_one s))))
  by_contra! h9
  have h10 : w.1 * (Real.sinh r * (switch r * Real.cos s + (1 - switch r)) +
      Real.cosh r * (dc * (Real.cos s - 1))) = Real.cosh r * switch r * Real.sin s * w.2 := by
    linear_combination h5
  have h11 : w.1 ≤ 0 := by
    refine nonpos_of_mul_nonpos_left (h10.trans_le (mul_nonpos_of_nonneg_of_nonpos ?_ h9)) h8
    exact mul_nonneg (mul_nonneg (Real.cosh_pos r).le (switch_nonneg r)) h6.le
  have h12 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hdw h6.le) h11
  have h13 := mul_nonpos_of_nonneg_of_nonpos (mul_pos (width_pos hr) h7).le h9
  linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M} {ε : ℝ}
  {P : Set M}

/-- The parameter of an end grows along the rays of the collar. -/
private theorem exists_sideCoord_eq (hP : γ.IsSide ε P) {y : (𝓡∂ 3).boundary M}
    (hy : y ∈ sideOpen γ P) {s : ℝ} (hs : s ∈ Ioo 0 (π / 2)) {x : ℝ} {m : (𝓡∂ 3).boundary M}
    (h : sideCoord γ ε (s, y) = (x, m)) : ∃ σ : ℝ → ℝ, ∃ D > 0, HasDerivAt σ D x ∧ σ x = s ∧
      ∀ᶠ t in 𝓝 x, ∃ y' ∈ sideOpen γ P, sideCoord γ ε (σ t, y') = (t, m) := by
  by_cases h1 : ∃ i p, 0 < p.2 ∧ join γ ε i p = y
  · obtain ⟨i, ⟨z, r⟩, hr, rfl⟩ := h1
    rw [sideCoord_join hP i hr] at h
    obtain ⟨h2, rfl⟩ := Prod.mk.inj h
    obtain ⟨ρ, σ, D, hD, h3, h4, h5⟩ := exists_elbow_eq hr hs
    obtain rfl : (elbow (r, s)).1 = x := h2
    refine ⟨σ, D, hD, h3, h4, h5.mono fun t ht => ⟨join γ ε i (z, ρ t),
      join_mem_sideOpen hP i ht.1.ne', ?_⟩⟩
    rw [sideCoord_join hP i ht.1]
    simp only [sideElbow, ht.2]
  · have h2 : ∀ s, sideCoord γ ε (s, y) = (Real.sin s, y) := fun s =>
      sideCoord_far hP (fun i p hp _ e => h1 ⟨i, p, hp, e⟩) s
    rw [h2] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have h3 := Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans_le (half_le_self Real.pi_pos.le))
    have h4 : Real.sin s < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hs.1, Real.pi_pos]) le_rfl hs.2
    refine ⟨Real.arcsin, 1 / √(1 - Real.sin s ^ 2), one_div_pos.2 (Real.sqrt_pos.2 (by nlinarith)),
      Real.hasDerivAt_arcsin ((lt_of_le_of_lt (by norm_num) h3).ne') h4.ne,
      Real.arcsin_sin (by linarith [hs.1, Real.pi_pos]) hs.2.le, ?_⟩
    filter_upwards [Ioo_mem_nhds (show -1 < Real.sin s from lt_of_le_of_lt (by norm_num) h3) h4]
        with t ht
    exact ⟨y, hy, by rw [h2, Real.sin_arcsin ht.1.le ht.2.le]⟩

variable {B : Bulk K γ d} {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} {S : Seam B E E' h} {k : S.Y → ℝ} {F : S.Y → ℂ} {δ : ℝ}

/-- The map to the circle along a ray that runs in an end. -/
private theorem exists_re_eq (hP : γ.IsSide ε P) (A : EndSurface γ ε P d)
    (hA : ∀ s ∈ Ioo 0 (π / 2), ∀ a,
      turn S (S.jW (endMap B A (s, a))) = exp ((-2 * angle ε s : ℝ) * I))
    {x : ℝ} (hx : 0 < x) {m : (𝓡∂ 3).boundary M} {s : ℝ} (hs : s ∈ Ioo 0 (π / 2)) {a : A.S}
    (e : B.jA (K.lift (x, m)) = endMap B A (s, a)) :
    ∃ σ : ℝ → ℝ, ∃ D > 0, HasDerivAt σ D x ∧ σ x ∈ Ioo 0 (π / 2) ∧ ∀ c, ∀ᶠ t in 𝓝 x,
      (cutMap 0 c (turn S (S.jW (B.jA (K.lift (t, m)))))).re =
        (c ^ 2 * Real.cos (σ t) ^ 2 - Real.sin (σ t) ^ 2) /
          (c ^ 2 * Real.cos (σ t) ^ 2 + Real.sin (σ t) ^ 2) := by
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ sideOpen γ P, A.kA y = a := by
    rcases A.cover a with h1 | ⟨q, hq, rfl⟩
    · exact h1
    rw [endMap_kB B A hP hq hs] at e
    obtain ⟨i, p, hp, hq', -⟩ := (B.eq_iff _ (K.lift_mem_interior hx) (q, angle ε s)
      ⟨hq, angle_mem hP.sq_eq_one hs⟩).1 e
    exact ⟨_, join_mem_sideOpen hP i hp.1.ne', (A.eq_iff _ (join_mem_sideOpen hP i hp.1.ne') q hq).2
      ⟨i, p, hp, hq', rfl⟩⟩
  have hv : sideCoord γ ε (s, y) = (x, m) := K.injOn_lift (x₂ := (x, m))
    ((sideCoord_fst hP (y := y) (s := s) ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩).1 hs.1).le hx.le
    (B.injOn_jA (sideMap_mem_interior K hP hy hs) (K.lift_mem_interior hx)
      ((endMap_kA B A hy s).symm.trans e.symm))
  obtain ⟨σ, D, hD, h1, rfl, h2⟩ := exists_sideCoord_eq hP hy hs hv
  refine ⟨σ, D, hD, h1, hs, fun c => ?_⟩
  filter_upwards [h2, h1.continuousAt.eventually (isOpen_Ioo.mem_nhds hs)] with t ⟨y', hy', h3⟩ ht
  have h4 : B.jA (K.lift (t, m)) = endMap B A (σ t, A.kA y') := by
    rw [endMap_kA B A hy', sideMap, h3]
  have h5 : Real.cos (angle ε (σ t)) ^ 2 = Real.cos (σ t) ^ 2 ∧
      Real.sin (angle ε (σ t)) ^ 2 = Real.sin (σ t) ^ 2 := by
    rcases mul_self_eq_one_iff.1 hP.sq_eq_one with rfl | rfl <;> simp
  rw [h4, hA _ ht, ← wind, re_wind, h5.1, h5.2]

/-- **The map to the circle turns to `-1` along the rays of the collar.** -/
theorem IsSide.exists_hasDerivAt_re (H : IsSide S k F δ) {x : ℝ} (hx : x ∈ Ioo 0 δ)
    (m : (𝓡∂ 3).boundary M) : ∃ a ≤ 0,
      HasDerivAt (fun t => (F (S.jW (B.jA (K.lift (t, m))))).re) a x ∧
        ((F (S.jW (B.jA (K.lift (x, m))))).im ≠ 0 → a < 0) := by
  have hk := (H.height_lift x hx.1 m).2 hx.2
  by_cases him : (F (S.jW (B.jA (K.lift (x, m))))).im = 0
  · refine ⟨0, le_rfl, ?_, fun h1 => absurd him h1⟩
    have h0 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞
        (fun v => S.jW (B.jA (K.lift v))) (x, m) :=
      ((K.isLocalDiffeomorphAt_lift (v := (x, m)) hx.1).comp _ _
        (B.isLocalDiffeomorphAt_jA _ (K.lift_mem_interior hx.1))).comp _ _
          (S.isLocalDiffeomorph_jW _)
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t => S.jW (B.jA (K.lift (t, m)))) x :=
      h0.contMDiffAt.comp (f := fun t => (t, m)) x (contMDiffAt_id.prodMk contMDiffAt_const)
    have h2 : DifferentiableAt ℝ (fun t => (F (S.jW (B.jA (K.lift (t, m))))).re) x :=
      ((Complex.reCLM.contDiff.contMDiff.comp H.contMDiff).contMDiffAt.comp x
        h1).contDiffAt.differentiableAt (by simp)
    have h3 : IsLocalExtr (fun t => (F (S.jW (B.jA (K.lift (t, m))))).re) x := by
      have h4 := Complex.normSq_eq_norm_sq (F (S.jW (B.jA (K.lift (x, m)))))
      rw [H.norm_eq_one, Complex.normSq_apply, him, mul_zero, add_zero, one_pow] at h4
      have h5 : ∀ y, |(F y).re| ≤ 1 := fun y =>
        (Complex.abs_re_le_norm _).trans_eq (H.norm_eq_one y)
      rcases mul_self_eq_one_iff.1 h4 with h6 | h6
      · exact .inr (Eventually.of_forall fun t => (abs_le.1 (h5 _)).2.trans_eq h6.symm)
      · exact .inl (Eventually.of_forall fun t => h6.trans_le (abs_le.1 (h5 _)).1)
    exact h3.deriv_eq_zero ▸ h2.hasDerivAt
  obtain ⟨c, hc, hF⟩ := H.exists_cutMap
  obtain ⟨σ, D, hD, h1, h2, h3⟩ : ∃ σ : ℝ → ℝ, ∃ D > 0, HasDerivAt σ D x ∧ σ x ∈ Ioo 0 (π / 2) ∧
      ∀ c, ∀ᶠ t in 𝓝 x, (cutMap 0 c (turn S (S.jW (B.jA (K.lift (t, m)))))).re =
        (c ^ 2 * Real.cos (σ t) ^ 2 - Real.sin (σ t) ^ 2) /
          (c ^ 2 * Real.cos (σ t) ^ 2 + Real.sin (σ t) ^ 2) := by
    have hinj := S.isOpenEmbedding_jW.injective
    have hE : ∀ s ∈ Ioo 0 (π / 2), ∀ a,
        turn S (S.jW (endMap B E (s, a))) = exp ((-2 * angle 1 s : ℝ) * I) := fun s hs a => by
      rw [← S.jS_neg s hs, turn_jS S (mem_bandOpens.2 ⟨neg_lt_neg hs.2,
        neg_lt_iff_pos_add.2 (add_pos (div_pos Real.pi_pos zero_lt_two) hs.1)⟩), angle_one, mul_neg,
            neg_mul]
    have hE' : ∀ s ∈ Ioo 0 (π / 2), ∀ a,
        turn S (S.jW (endMap B E' (s, a))) = exp ((-2 * angle (-1) s : ℝ) * I) := fun s hs a => by
      obtain ⟨a, rfl⟩ := h.surjective a
      refine (congrArg (turn S) (S.jS_pos s hs a).symm).trans ?_
      rw [turn_jS S (mem_bandOpens.2 ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩), angle_neg_one,
        show ((-2 * (π - s) : ℝ) : ℂ) * I = (2 * s : ℝ) * I - 2 * π * I by push_cast; ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rcases H.mem_outer _ hk with ⟨⟨u, a⟩, hu, e⟩ | ⟨⟨q, θ⟩, hq, e⟩
    · have hu' := mem_bandOpens.1 hu
      rcases lt_trichotomy u 0 with h0 | rfl | h0
      · have hs : -u ∈ Ioo 0 (π / 2) := ⟨neg_pos.2 h0, neg_lt.2 hu'.1⟩
        refine exists_re_eq γ.isSide_rPlus E hE hx.1 hs (a := a) (hinj ?_)
        rw [← S.jS_neg _ hs, neg_neg, e]
      · exact absurd e (S.jS_zero_ne _ _)
      · refine exists_re_eq γ.isSide_rMinus E' hE' hx.1 ⟨h0, hu'.2⟩ (a := h a) (hinj ?_)
        rw [← S.jS_pos u ⟨h0, hu'.2⟩, e]
    · have hq' := hq.2
      rcases lt_trichotomy θ (π / 2) with h0 | rfl | h0
      · refine exists_re_eq γ.isSide_rPlus E hE hx.1 ⟨hq'.1, h0⟩ (a := E.kB q) (hinj ?_)
        rw [endMap_kB B E γ.isSide_rPlus hq.1 ⟨hq'.1, h0⟩, angle_one]
        exact e.symm
      · refine absurd ?_ him
        obtain ⟨r, -, hr, -⟩ := H.exists_rates _ hk
        rw [hr, ← e, turn_middle S hq.1]
        simp
      · have hs : π - θ ∈ Ioo 0 (π / 2) := ⟨sub_pos.2 hq'.2, by linarith⟩
        refine exists_re_eq γ.isSide_rMinus E' hE' hx.1 hs (a := E'.kB q) (hinj ?_)
        rw [endMap_kB B E' γ.isSide_rMinus hq.1 hs, angle_neg_one, sub_sub_cancel]
        exact e.symm
  have hsin := Real.sin_pos_of_pos_of_lt_pi h2.1 (h2.2.trans_le (half_le_self Real.pi_pos.le))
  have hcos := Real.cos_pos_of_mem_Ioo
      ⟨neg_lt_iff_pos_add.2 (add_pos h2.1 (div_pos Real.pi_pos zero_lt_two)), h2.2⟩
  have hpos : 0 < c ^ 2 * Real.cos (σ x) ^ 2 + Real.sin (σ x) ^ 2 := by positivity
  have h4 := (((h1.cos.fun_pow 2).const_mul (c ^ 2)).fun_sub (h1.sin.fun_pow 2)).fun_div
    (((h1.cos.fun_pow 2).const_mul (c ^ 2)).fun_add (h1.sin.fun_pow 2)) hpos.ne'
  have h5 : 0 < 4 * c ^ 2 * Real.sin (σ x) * Real.cos (σ x) * D /
      (c ^ 2 * Real.cos (σ x) ^ 2 + Real.sin (σ x) ^ 2) ^ 2 := by positivity
  refine ⟨-(4 * c ^ 2 * Real.sin (σ x) * Real.cos (σ x) * D /
    (c ^ 2 * Real.cos (σ x) ^ 2 + Real.sin (σ x) ^ 2) ^ 2), neg_nonpos.2 h5.le, ?_, fun _ =>
        neg_lt_zero.2
        h5⟩
  refine (h4.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [← neg_div]
    congr 1
    have := Real.sin_sq_add_cos_sq (σ x)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    linear_combination (-4 * c ^ 2 * Real.sin (σ x) * Real.cos (σ x) * D) * this
  · filter_upwards [h3 c, Ioo_mem_nhds hx.1 hx.2] with t ht ht'
    rw [hF _ ((H.height_lift t ht'.1 m).2 ht'.2), ht]

end FurtherProofs.MonopoleKnot.Sides
