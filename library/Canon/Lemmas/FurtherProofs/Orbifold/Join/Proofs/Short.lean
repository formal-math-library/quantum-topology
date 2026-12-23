/-
Standard cobordisms of shrunk collars.
-/
import Canon.Lemmas.Analysis.BoundedIdentity
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.PlaneOrientation
import Canon.Lemmas.FurtherProofs.Excision.Proofs.SquareLift
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Half

/-!
# Standard cobordisms of shrunk collars

The collars of two copies of `S` are made short.  A cobordism which is standard near the part that
is glued in is the standard cobordism of the short collars.

## Main results

* `FurtherProofs.Orbifold.Join.exists_shrinking`: short heights.
* `FurtherProofs.Orbifold.Join.IsPair.exists_shrunk`: short collars.
* `FurtherProofs.Orbifold.Join.exists_isCobordism`: the standard cobordism.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open FurtherProofs.InstantonKnot.Join (contDiffAt_root)
open FarTopology.Excision

noncomputable section

namespace FurtherProofs.Orbifold.Join

/-- **Short heights**: an increasing function with small values which is linear near zero. -/
theorem exists_shrinking {ε : ℝ} (hε : 0 < ε) : ∃ (δ : ℝ) (κ : ℝ → ℝ), 0 < δ ∧ δ ≤ 1 ∧
    ContDiff ℝ ∞ κ ∧ (∀ x, 0 < deriv κ x) ∧ (∀ x, |x| ≤ 1 → κ x = δ * x) ∧ ∀ x, |κ x| < ε := by
  obtain ⟨k, hk, hk', h1, h2⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_eq_id
  have h0 : 0 < min 1 (ε / 2) := lt_min one_pos (half_pos hε)
  refine ⟨min 1 (ε / 2), fun x => min 1 (ε / 2) * k x, h0, min_le_left _ _, contDiff_const.mul hk,
    fun x => ?_, fun x hx => congrArg (_ * ·) (h1 x hx), fun x => ?_⟩
  · rw [deriv_const_mul _ (hk.differentiable (by simp) x)]
    exact mul_pos h0 (hk' x)
  · rw [abs_mul, abs_of_pos h0]
    nlinarith [h2 x, min_le_right 1 (ε / 2)]

/-! ### The plane -/

/-- An increasing bijection of the line which is linear near zero and the identity far out. -/
private theorem exists_times {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) : ∃ γ : ℝ → ℝ, ContDiff ℝ ∞ γ ∧
    (∀ x, 0 < deriv γ x) ∧ range γ = univ ∧ (∀ᶠ x in 𝓝 0, γ x = δ * x) ∧
      ∀ x, 1 ≤ |x| → γ x = x := by
  obtain ⟨f, hf, hf', h1, h2⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine (a := 1 / 2)
    (b := 1) (α₀ := δ) (β₀ := 0) (α₁ := 1) (β₁ := 0) (by norm_num) hδ one_pos (by linarith)
  obtain ⟨γ, hγ, hγ', h3, h4⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le (a := -1)
    (b := -1 / 2) (f₀ := id) (f₁ := f) (by norm_num) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) contDiffOn_id hf.contDiffOn (by simp) (fun t _ => hf' t) fun t ht => by
      rw [h1 t (by linarith [ht.2]), id]
      nlinarith [ht.2]
  have h5 (x : ℝ) (hx : 1 ≤ |x|) : γ x = x := by
    rcases le_abs'.1 hx with h5 | h5
    · exact h3 x h5
    · rw [h4 x (by linarith), h2 x h5, one_mul, add_zero]
  refine ⟨γ, hγ, hγ', eq_univ_of_forall fun y => mem_range_of_exists_le_of_exists_ge hγ.continuous
    ⟨-(|y| + 1), ?_⟩ ⟨|y| + 1, ?_⟩, ?_, h5⟩
  · rw [h5 _ (by rw [abs_neg]; exact le_abs.2 (.inl (by linarith [abs_nonneg y])))]
    linarith [neg_abs_le y]
  · rw [h5 _ (le_abs.2 (.inl (by linarith [abs_nonneg y])))]
    linarith [le_abs_self y]
  · filter_upwards [Icc_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
    rw [h4 x hx.1, h1 x hx.2, add_zero]

/-- The quotient of the stretching of the plane and the identity. -/
private def ratio (κ γ : ℝ → ℝ) (δ : ℝ) (m : ℂ) : ℂ :=
  δ + ⟨κ m.re - δ * m.re, γ m.im - δ * m.im⟩ * m⁻¹

/-- The points over one point of the plane. -/
private theorem square_eq_iff {w w' : ℂ} : square w = square w' ↔ w = w' ∨ w = -w' := by
  rw [square, square, mul_right_inj' (neg_ne_zero.2 Complex.I_ne_zero),
    sq_eq_sq_iff_eq_or_eq_neg]

/-- A stretching of the plane lifts to the double covering. -/
private theorem exists_lift {κ γ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hκ : ContDiff ℝ ∞ κ)
    (hκ' : ∀ x, 0 < deriv κ x) (hκ₀ : ∀ᶠ x in 𝓝 0, κ x = δ * x) (hγ : ContDiff ℝ ∞ γ)
    (hγ' : ∀ x, 0 < deriv γ x) (hγ₀ : ∀ᶠ x in 𝓝 0, γ x = δ * x) (hγr : range γ = univ) :
    ∃ P : ℂ → ℂ, (∀ w, square (P w) = ⟨κ (square w).re, γ (square w).im⟩) ∧
      Function.Injective P ∧ IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P ∧
        (∀ w, 0 < (fderiv ℝ P w).det) ∧ (∀ w, (square w).re ≠ 0 → (0 < (P w).re ↔ 0 < w.re)) ∧
          ∀ w, (square w).re = 0 → ∃ w', (square w').re = 0 ∧ P w' = w := by
  have hκm := strictMono_of_deriv_pos hκ'
  have hγm := strictMono_of_deriv_pos hγ'
  have hκ0 : κ 0 = 0 := by rw [hκ₀.self_of_nhds, mul_zero]
  have hγ0 : γ 0 = 0 := by rw [hγ₀.self_of_nhds, mul_zero]
  have hs {f : ℝ → ℝ} (hf : StrictMono f) (h0 : f 0 = 0) {x : ℝ} (hx : x ≠ 0) : 0 < f x * x := by
    rcases hx.lt_or_gt with h | h
    · exact mul_pos_of_neg_of_neg (h0 ▸ hf h) h
    · exact mul_pos (h0 ▸ hf h) h
  -- the quotient
  have h1 (m : ℂ) : m * ratio κ γ δ m = ⟨κ m.re, γ m.im⟩ := by
    rcases eq_or_ne m 0 with rfl | hm
    · apply Complex.ext <;> simp [hκ0, hγ0]
    · rw [ratio, mul_add, mul_left_comm, mul_inv_cancel₀ hm, mul_one]
      apply Complex.ext <;> simp <;> ring
  have h2 (m : ℂ) : 0 < (ratio κ γ δ m).re := by
    rcases eq_or_ne m 0 with rfl | hm
    · simpa [ratio]
    · have h3 : ratio κ γ δ m = ⟨κ m.re, γ m.im⟩ * m⁻¹ :=
        (eq_mul_inv_iff_mul_eq₀ hm).2 (by rw [mul_comm, h1])
      have h4 : (ratio κ γ δ m).re = (κ m.re * m.re + γ m.im * m.im) / Complex.normSq m := by
        rw [h3, Complex.mul_re, Complex.inv_re, Complex.inv_im]
        ring
      rw [h4]
      refine div_pos ?_ (Complex.normSq_pos.2 hm)
      rcases eq_or_ne m.re 0 with h5 | h5
      · have h6 : m.im ≠ 0 := fun h6 => hm (Complex.ext h5 h6)
        rw [h5, mul_zero, zero_add]
        exact hs hγm hγ0 h6
      · refine add_pos_of_pos_of_nonneg (hs hκm hκ0 h5) ?_
        rcases eq_or_ne m.im 0 with h6 | h6
        · rw [h6, mul_zero]
        · exact (hs hγm hγ0 h6).le
  have h0 : ∀ᶠ m in 𝓝 (0 : ℂ), ratio κ γ δ m = δ := by
    filter_upwards [(Complex.continuous_re.tendsto' 0 0 rfl).eventually hκ₀,
      (Complex.continuous_im.tendsto' 0 0 rfl).eventually hγ₀] with m h3 h4
    rw [ratio, h3, h4, sub_self, sub_self]
    exact (congrArg _ (zero_mul _)).trans (add_zero _)
  have h3 (m : ℂ) : ContDiffAt ℝ ∞ (ratio κ γ δ) m := by
    rcases eq_or_ne m 0 with rfl | hm
    · exact (contDiffAt_const (c := (δ : ℂ))).congr_of_eventuallyEq h0
    · have h3 : ContDiff ℝ ∞ fun m : ℂ => (⟨κ m.re - δ * m.re, γ m.im - δ * m.im⟩ : ℂ) :=
        Complex.equivRealProdCLM.symm.contDiff.comp
          (((hκ.comp Complex.reCLM.contDiff).sub (contDiff_const.mul Complex.reCLM.contDiff)).prodMk
            ((hγ.comp Complex.imCLM.contDiff).sub (contDiff_const.mul Complex.imCLM.contDiff)))
      exact contDiffAt_const.add (h3.contDiffAt.mul (contDiffAt_id.inv hm))
  -- the lift
  let r (w : ℂ) : ℂ := ratio κ γ δ (square w) ^ (2⁻¹ : ℂ)
  have hr (w : ℂ) : 0 < (r w).re := re_root_pos (h2 _)
  have hP (w : ℂ) : square (w * r w) = ⟨κ (square w).re, γ (square w).im⟩ := by
    rw [← h1, square, mul_pow, root_sq, ← mul_assoc]
    rfl
  have h4 (w : ℂ) : -w * r (-w) = -(w * r w) := by
    simp only [r, square, neg_sq, neg_mul]
  have h5 {w : ℂ} (hw : w * r w = 0) : w = 0 := (mul_eq_zero.1 hw).resolve_right fun h => by
    have h6 := hr w
    rw [h] at h6
    exact h6.false
  have hsq : AnalyticOnNhd ℂ square univ := fun w _ => analyticAt_const.mul (analyticAt_id.pow 2)
  have h6 : (fun w : ℂ => (δ : ℂ) ^ (2⁻¹ : ℂ) * w) =ᶠ[𝓝 0] fun w => w * r w := by
    have h7 : Tendsto square (𝓝 0) (𝓝 0) := by
      have h8 := (hsq 0 (mem_univ 0)).continuousAt
      rwa [ContinuousAt, show square 0 = 0 by simp [square]] at h8
    filter_upwards [h7.eventually h0] with w hw
    rw [mul_comm, ← hw]
  have hδr : (δ : ℂ) ^ (2⁻¹ : ℂ) ≠ 0 := fun h => by
    have h7 := re_root_pos (a := δ) (by simpa)
    rw [h] at h7
    exact h7.false
  have hPd (w : ℂ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w => w * r w) w := by
    rcases eq_or_ne w 0 with rfl | hw
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (Manifold.isLocalDiffeomorphAt_of_analyticAt (analyticAt_const.mul analyticAt_id)
          (by simpa using hδr)) h6
    · have h7 {v : ℂ} (hv : v ≠ 0) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ square v :=
        Manifold.isLocalDiffeomorphAt_of_analyticAt (hsq v (mem_univ v)) (by
          have h8 := (((hasDerivAt_id v).pow 2).const_mul (-Complex.I)).deriv
          refine ne_of_eq_of_ne h8 (by simpa))
      have hc := isLocalDiffeomorph_mul_conj Complex.I_ne_zero
      have h8 : ContDiffAt ℝ ∞ (fun w => w * r w) w := contDiffAt_id.mul (contDiffAt_root
        ((h3 _).comp w ((hsq w (mem_univ w)).contDiffAt.restrict_scalars ℝ)) (h2 _))
      refine .of_comp_left h8.continuousAt (h7 fun h => hw (h5 h)) ?_
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ((h7 hw).comp _ _
        ((hc _).comp _ _ ((isLocalDiffeomorphAt_timeStretch hγ hγ' _).comp _ _ ((hc _).comp _ _
          (isLocalDiffeomorphAt_timeStretch hκ hκ' _))))) (.of_forall fun w => ?_)
      refine Eq.trans ?_ (hP w).symm
      apply Complex.ext <;> simp
  refine ⟨fun w => w * r w, hP, fun w w' h => ?_, hPd, fun w => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have h7 := (hP w).symm.trans ((congrArg square h).trans (hP w'))
    have h8 := congrArg Complex.im h7
    rcases square_eq_iff.1 (Complex.ext (hκm.injective (congrArg Complex.re h7))
      (hγm.injective h8)) with h9 | rfl
    · exact h9
    · have h9 : -(w' * r w') = w' * r w' := (h4 w').symm.trans h
      rw [h5 (neg_eq_self.1 h9), neg_zero]
  · exact Manifold.det_fderiv_pos hPd (F := id) (hasDerivAt_id _)
      ((hasDerivAt_id (0 : ℂ)).const_mul ((δ : ℂ) ^ (2⁻¹ : ℂ))) (by simpa using hδr) h6.symm w
  · have h7 : 0 < (square (w * r w)).re * (square w).re := by
      rw [hP]
      exact hs hκm hκ0 hw
    rw [re_square, re_square] at h7
    have h8 : 0 < (w * r w).re * w.re + (w * r w).im * w.im := by
      have h9 : (w * r w).re * w.re + (w * r w).im * w.im = Complex.normSq w * (r w).re := by
        rw [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
        ring
      rw [h9]
      exact mul_pos (Complex.normSq_pos.2 fun h => hw (by simp [h, square])) (hr w)
    have h9 : 0 < ((w * r w).re * w.re) * ((w * r w).im * w.im) := by linarith
    refine pos_iff_pos_of_mul_pos ?_
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h9 with h | h
    · exact h.1
    · linarith [h.1, h.2]
  · obtain ⟨y, hy⟩ := hγr.ge (mem_univ (square w).im)
    obtain ⟨w', h7⟩ : ∃ w', square w' = ⟨0, y⟩ := by
      refine ⟨(Complex.I * ⟨0, y⟩) ^ (2⁻¹ : ℂ), ?_⟩
      rw [square, root_sq, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    have h8 : (square w').re = 0 := by rw [h7]
    have h9 : square (w' * r w') = square w := by
      rw [hP, h7]
      exact Complex.ext (hκ0.trans hw.symm) hy
    rcases square_eq_iff.1 h9 with h10 | h10
    · exact ⟨w', h8, h10⟩
    · exact ⟨-w', by rwa [square, neg_sq], (h4 w').trans (neg_eq_iff_eq_neg.2 h10)⟩

variable {S Y N : Type*} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace N]
  {u₀ : Bool → OpenPartialHomeomorph (ℝ × S) Y} {κ : ℝ → ℝ}

/-- **Short collars.** -/
theorem IsPair.exists_shrunk (h : IsPair u₀) (hκ : ContDiff ℝ ∞ κ) (hκ' : ∀ x, 0 < deriv κ x) :
    ∃ u : Bool → OpenPartialHomeomorph (ℝ × S) Y, IsPair u ∧
      ∀ b q, u b q = u₀ b (κ q.1, q.2) := by
  obtain ⟨e, he, rfl, -⟩ := exists_openPartialHomeomorph_of_deriv_pos hκ hκ'
  refine ⟨fun b => (e.prod (.refl S)).trans (u₀ b), ⟨fun b => ?_, ?_⟩, fun b q => rfl⟩
  · exact eq_univ_of_forall fun q => ⟨⟨he ▸ mem_univ q.1, mem_univ q.2⟩, h.mem_source b _⟩
  · exact h.disjoint.mono inter_subset_left inter_subset_left

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [OrbifoldSpace I Y] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [OrbifoldSpace I' S] {E₄ : Type*}
  [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] [FiniteDimensional ℝ E₄] {H₄ : Type*}
  [TopologicalSpace H₄] {I₄ : ModelWithCorners ℝ E₄ H₄} [OrbifoldSpace I₄ N] {n : ℕ}
  {T : MetricFrame I Y (n + 1)} {TS : MetricFrame I' S n} {TN : MetricFrame I₄ N (n + 2)}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {j₀ : OpenPartialHomeomorph (ℝ × Y) N}
  {k₀ : OpenPartialHomeomorph (ℝ × ℝ × S) N}

/-- **The standard cobordism of short collars**: the part `k₀` that is glued in is given near zero
heights. -/
theorem exists_isCobordism [Nonempty S] {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hκ : ContDiff ℝ ∞ κ)
    (hκ' : ∀ x, 0 < deriv κ x) (hκ₀ : ∀ x, |x| ≤ 1 → κ x = δ * x) (hκε : ∀ x, |κ x| < ε)
    (hu : ∀ b q, u b q = u₀ b (κ q.1, q.2))
    (hj₀ : j₀.source = {q | ∀ b s, u₀ b (0, s) ≠ q.2})
    (hk₀ : k₀.source = {p | |(square (toPlane p)).re| < ε})
    (hjk : ∀ p ∈ k₀.source, (square (toPlane p)).re ≠ 0 →
      k₀ p = j₀ (tube (u₀ (decide (0 < (toPlane p).re))) (planeMap square p)))
    (hc : j₀.targetᶜ = k₀ '' {p | (square (toPlane p)).re = 0}) (hj : T.cylinder.IsPositive TN j₀)
    (hk : TS.cylinder.cylinder.IsPositive TN k₀) :
    ∃ (j : OpenPartialHomeomorph (ℝ × Y) N) (k : OpenPartialHomeomorph (ℝ × ℝ × S) N) (γ : ℝ → ℝ),
      ContDiff ℝ ∞ γ ∧ (∀ s, 0 < deriv γ s) ∧ (∀ s, 1 ≤ |s| → γ s = s) ∧ IsCobordism u j k ∧
        T.cylinder.IsPositive TN j ∧ TS.cylinder.cylinder.IsPositive TN k ∧
          (∀ q, j q = j₀ (γ q.1, q.2)) ∧ ∀ p, ∃ q ∈ k₀.source, q.2.2 = p.2.2 ∧ k p = k₀ q := by
  obtain ⟨γ, hγ, hγ', hγr, hγ₀, hγ₁⟩ := exists_times hδ hδ'
  have hκ₁ : ∀ᶠ x in 𝓝 0, κ x = δ * x := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with x hx
    exact hκ₀ x (by simpa using hx)
  obtain ⟨P, hP, hPi, hPd, hPp, hPs, hPr⟩ := exists_lift hδ hκ hκ' hκ₁ hγ hγ' hγ₀ hγr
  have hκ0 : κ 0 = 0 := by rw [hκ₁.self_of_nhds, mul_zero]
  obtain ⟨g, hg, rfl, hgr, hg'⟩ := exists_openPartialHomeomorph_of_deriv_pos hγ hγ'
  have hks (p : ℝ × ℝ × S) : planeMap P p ∈ k₀.source := by
    rw [hk₀]
    show |(square (P (toPlane p))).re| < ε
    rw [hP]
    exact hκε _
  have hi : Function.Injective fun p : ℝ × ℝ × S => k₀ (planeMap P p) := fun p p' hp => by
    have h1 := k₀.injOn (hks p) (hks p') hp
    have h2 : toPlane p = toPlane p' := hPi (congrArg toPlane h1)
    exact Prod.ext (congrArg Complex.im h2)
      (Prod.ext (congrArg Complex.re h2) (congrArg (fun q => q.2.2) h1))
  have hloc (p : ℝ × ℝ × S) : ∃ e : OpenPartialHomeomorph (ℝ × ℝ × S) N, p ∈ e.source ∧
      e =ᶠ[𝓝 p] (fun p => k₀ (planeMap P p)) ∧ TS.cylinder.cylinder.IsPositive TN e := by
    obtain ⟨a, ha, h1, h2⟩ := (MetricBundle.trivial TS ℝ).agreesAt_planeMap (p := p) (hPd _) (hPp _)
    exact ⟨a.trans k₀, ⟨ha, (h1.eq_of_nhds ▸ hks p : a p ∈ k₀.source)⟩, h1.fun_comp k₀,
      h2.isPositive.trans hk⟩
  obtain ⟨k, hk1, hk2⟩ := MetricBundle.exists_openPartialHomeomorph isOpen_univ hi.injOn
    fun p _ => (hloc p).imp fun _ h1 => ⟨h1.1, h1.2.1⟩
  refine ⟨(g.prod (.refl Y)).trans j₀, k, g, hγ, hγ', hγ₁, ⟨?_, hk1, fun p hp => ?_, ?_⟩, ?_,
    .of_forall fun p _ => ?_, fun q => rfl, fun p => ⟨planeMap P p, hks p, rfl, hk2 p⟩⟩
  · have h1 (b : Bool) (s : S) : u b (0, s) = u₀ b (0, s) :=
      (hu b (0, s)).trans (congrArg (fun x => u₀ b (x, s)) hκ0)
    ext q
    have h2 : (g q.1, q.2) ∈ j₀.source ↔ ∀ b s, u₀ b (0, s) ≠ q.2 := by
      rw [hj₀]
      rfl
    simp only [h1]
    exact ⟨fun hq => h2.1 hq.2, fun hq => ⟨⟨hg ▸ mem_univ q.1, mem_univ q.2⟩, h2.2 hq⟩⟩
  · have h1 : (square (P (toPlane p))).re ≠ 0 := by
      rw [hP]
      exact fun h1 => hp ((strictMono_of_deriv_pos hκ').injective (h1.trans hκ0.symm))
    have h2 : decide (0 < (P (toPlane p)).re) = decide (0 < (toPlane p).re) :=
      decide_eq_decide.2 (hPs _ hp)
    refine (hk2 p).trans ((hjk _ (hks p) h1).trans (congrArg j₀ (Prod.ext ?_ ?_)))
    · exact congrArg Complex.im (hP (toPlane p))
    · refine Eq.trans ?_ (hu _ _).symm
      show u₀ (decide (0 < (P (toPlane p)).re)) ((square (P (toPlane p))).re, p.2.2) = _
      rw [h2, hP]
      rfl
  · have h1 : ((g.prod (.refl Y)).trans j₀).target = j₀.target := by
      refine inter_eq_left.2 fun z _ => ⟨?_, mem_univ _⟩
      exact (hgr.trans hγr) ▸ mem_univ _
    rw [h1, hc]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨w, hw, h2⟩ := hPr _ hp
      exact ⟨(w.im, w.re, p.2.2), hw, (hk2 _).trans (congrArg k₀ (Prod.ext (congrArg Complex.im h2)
        (Prod.ext (congrArg Complex.re h2) rfl)))⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨planeMap P p, ?_, (hk2 p).symm⟩
      show (square (P (toPlane p))).re = 0
      rw [hP, show (square (toPlane p)).re = 0 from hp]
      exact hκ0
  · exact ((MetricBundle.trivial T ℝ).isIdentification_refl.toIsIdentification.isPositive.prod
      (τ := g) hγ.contDiffOn hg' fun s _ => hγ' s).trans hj
  · obtain ⟨e, he, h1, h2⟩ := hloc p
    exact ⟨e, he, h1.trans (.of_forall fun p => (hk2 p).symm), h2⟩

end FurtherProofs.Orbifold.Join
