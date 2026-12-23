/-
The jumps of a function across a circle that passes a window.
-/
import Canon.Lemmas.FloerAnalysis.Stab.CrossFunction
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Passage

/-!
# Jumps in a window

A circle that passes a window from the left to the right runs there with positive speed to the
right.  So the jump of a function on the regions across the circle is the difference of the values
above and below it.

## Main results

* `FurtherProofs.ContactClass.IsPassage.exists_hasDerivAt`: the velocity in the window.
* `FurtherProofs.ContactClass.IsPassage.sub_eq_of_hasJump`: the jump.
-/

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Manifold3
open Complex (I)
open scoped Manifold Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {Ψ : OpenPartialHomeomorph S ℂ} {ω : ℂ} {r : ℝ} {d : ℕ} {c : Fin d → Circle → S} {k : Fin d}
  {g θ : ℝ → ℝ}

omit [RiemannSurface S] in
/-- The coordinates of a surface in those of a window. -/
theorem IsWindow.hasFDerivAt (hΨ : IsWindow Ψ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    HasFDerivAt (fun z => chartAt ℂ (Ψ.symm w) (Ψ.symm z))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ.symm w : ℂ →L[ℝ] ℂ) w := by
  have h := ((hΨ.contMDiffOn_symm.mdifferentiableOn one_ne_zero w hw).mdifferentiableAt
    (isOpen_ball.mem_nhds hw)).hasMFDerivAt.2
  simp only [writtenInExtChartAt, mfld_simps] at h
  exact hasFDerivWithinAt_univ.1 h

/-- The velocity of a circle, from that in a window. -/
theorem IsWindow.coordVelocity_eq (hΨ : IsWindow Ψ) (hc : IsCurveFamily c) {t : ℝ}
    (ht : c k (Circle.exp t) ∈ Ψ.source) {u : ℂ}
    (hu : HasDerivAt (fun t => Ψ (c k (Circle.exp t))) u t) :
    coordVelocity (c k) (c k (Circle.exp t)) (Circle.exp t) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ.symm (Ψ (c k (Circle.exp t))) : ℂ →L[ℝ] ℂ) u := by
  have hE := hΨ.hasFDerivAt (hΨ.target_eq ▸ Ψ.map_source ht)
  rw [Ψ.left_inv ht] at hE
  refine (hasDerivAt_coordVelocity (hc.contMDiff k) (mem_chart_source ℂ _)).unique
    ((hE.comp_hasDerivAt t hu).congr_of_eventuallyEq ?_)
  filter_upwards [(hc.contMDiff k).continuous.continuousAt.eventually
    (Ψ.open_source.mem_nhds ht)] with t' ht'
  simp only [Function.comp_apply, Ψ.left_inv ht']

/-- **The velocity of a passage** points to the right along the graph. -/
theorem IsPassage.exists_hasDerivAt (h : IsPassage Ψ ω r c k g θ) (hc : IsCurveFamily c)
    (hΨ : IsWindow Ψ) (hω : ‖ω‖ = 1) (hr : 1 / 4 ≤ r) (hr' : r ≤ 7 / 10) {x : ℝ}
    (hx : x ∈ Ioo (-r) r) :
    ∃ v : ℝ, 0 < v ∧ HasDerivAt (fun t => Ψ (c k (Circle.exp t)))
      (ω * (v + (deriv g x * v : ℝ) * I)) (θ x) := by
  have hxc := Ioo_subset_Icc_self hx
  have hgx := h.abs_lt x hxc
  have hω1 : conj ω * ω = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hω]
    simp
  have hball : ω * (x + g x * I) ∈ ball (0 : ℂ) 1 :=
    mem_ball_of_abs_le hω ((abs_le.2 hxc).trans hr') (hgx.le.trans (by norm_num))
  have hsrc : c k (Circle.exp (θ x)) ∈ Ψ.source := by
    rw [h.apply_eq x hxc]
    exact Ψ.map_target (hΨ.target_eq ▸ hball)
  have hval : Ψ (c k (Circle.exp (θ x))) = ω * (x + g x * I) := by
    rw [h.apply_eq x hxc, Ψ.right_inv (hΨ.target_eq ▸ hball)]
  set u : ℝ → ℂ := fun t => Ψ (c k (Circle.exp t)) with hu
  have hud : DifferentiableAt ℝ u (θ x) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) u (θ x) :=
      MDifferentiableAt.comp (θ x) (((hΨ.contMDiffOn _ hsrc).contMDiffAt
        (Ψ.open_source.mem_nhds hsrc)).mdifferentiableAt one_ne_zero)
        ((hc.contMDiff k).mdifferentiableAt one_ne_zero)
    exact h1.differentiableAt
  set a : ℝ → ℝ := fun t => (conj ω * u t).re with ha
  set b : ℝ → ℝ := fun t => (conj ω * u t).im with hb
  have hab : ∀ t, u t = ω * (a t + b t * I) := fun t => by
    rw [Complex.re_add_im, ← mul_assoc, mul_comm ω, hω1, one_mul]
  have ha0 : a (θ x) = x := by
    rw [ha]
    simp only [hu, hval, ← mul_assoc, hω1, one_mul]
    simp
  have hb0 : b (θ x) = g x := by
    rw [hb]
    simp only [hu, hval, ← mul_assoc, hω1, one_mul]
    simp
  have had : HasDerivAt a (conj ω * deriv u (θ x)).re (θ x) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (θ x) (hud.hasDerivAt.const_mul (conj ω))
  have hbd : HasDerivAt b (conj ω * deriv u (θ x)).im (θ x) :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (θ x) (hud.hasDerivAt.const_mul (conj ω))
  -- near the angle the curve is on the graph
  have hnear : ∀ᶠ t in 𝓝 (θ x), a t ∈ Icc (-r) r ∧ b t = g (a t) ∧ θ (a t) = t := by
    have e1 : ∀ᶠ t in 𝓝 (θ x), a t ∈ Icc (-r) r :=
      had.continuousAt.eventually (by rw [ha0]; exact Icc_mem_nhds hx.1 hx.2)
    have e2 : ∀ᶠ t in 𝓝 (θ x), b t ∈ Icc (-r) r := by
      refine hbd.continuousAt.eventually ?_
      rw [hb0]
      exact Icc_mem_nhds (by linarith [(abs_lt.1 hgx).1]) (by linarith [(abs_lt.1 hgx).2])
    have e3 : ∀ᶠ t in 𝓝 (θ x), c k (Circle.exp t) ∈ Ψ.source :=
      (hc.contMDiff k).continuous.continuousAt.eventually (Ψ.open_source.mem_nhds hsrc)
    have e4 : ∀ᶠ t in 𝓝 (θ x), |θ (a t) - t| < 2 * π := by
      have : ContinuousAt (fun t => |θ (a t) - t|) (θ x) :=
        ((h.continuous.continuousAt.comp had.continuousAt).sub continuousAt_id).abs
      refine this.eventually (gt_mem_nhds ?_)
      simp only [ha0, sub_self, abs_zero]
      exact Real.two_pi_pos
    filter_upwards [e1, e2, e3, e4] with t h1 h2 h3 h4
    have h5 : Ψ.symm (ω * (a t + b t * I)) = c k (Circle.exp t) := by
      rw [← hab, hu, Ψ.left_inv h3]
    have h6 : b t = g (a t) := (h.mem_iff _ h1 _ h2).1
      (h5 ▸ mem_iUnion.2 ⟨k, mem_range_self _⟩)
    refine ⟨h1, h6, ?_⟩
    have h7 : Circle.exp (θ (a t)) = Circle.exp t := hc.injective k (by
      rw [h.apply_eq _ h1, ← h6, h5])
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h7
    rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos,
      mul_lt_iff_lt_one_left Real.two_pi_pos] at h4
    have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
    rw [hm, this]
    simp
  have hbg : (conj ω * deriv u (θ x)).im = deriv g x * (conj ω * deriv u (θ x)).re := by
    refine hbd.unique ?_
    have hg := ((h.contDiffAt x hxc).differentiableAt one_ne_zero).hasDerivAt
    rw [← ha0] at hg
    exact ((hg.comp (θ x) had).congr_of_eventuallyEq (hnear.mono fun t ht => ht.2.1)).congr_deriv
      (by rw [ha0])
  have hder : deriv u (θ x) = ω * ((conj ω * deriv u (θ x)).re +
      (deriv g x * (conj ω * deriv u (θ x)).re : ℝ) * I) := by
    rw [← hbg, Complex.re_add_im, ← mul_assoc, mul_comm ω, hω1, one_mul]
  refine ⟨_, lt_of_le_of_ne ?_ fun h0 => ?_, by rw [← hder]; exact hud.hasDerivAt⟩
  · obtain ⟨N, hN, hN'⟩ := eventually_iff_exists_mem.1 hnear
    have hmono : MonotoneOn a N := fun t ht t' ht' htt => by
      obtain ⟨h1, -, h2⟩ := hN' t ht
      obtain ⟨h1', -, h2'⟩ := hN' t' ht'
      exact (h.strictMonoOn.le_iff_le h1 h1').1 (by rwa [h2, h2'])
    rw [← had.deriv, ← derivWithin_of_mem_nhds hN]
    exact hmono.derivWithin_nonneg
  · rw [← h0] at hder
    have hu0 : HasDerivAt u 0 (θ x) := by
      have := hud.hasDerivAt
      rwa [hder, mul_zero, Complex.ofReal_zero, zero_mul, add_zero, mul_zero] at this
    refine coordVelocity_ne_zero (hc.velocity_ne_zero k _) (mem_chart_source ℂ _)
      ((hΨ.coordVelocity_eq hc hsrc hu0).trans (map_zero _))

/-- **The jump across a passage** of a function on the regions is its value above less that below,
at the ends of a segment off the other curves. -/
theorem IsPassage.sub_eq_of_hasJump (h : IsPassage Ψ ω r c k g θ) (hc : IsCurveFamily c)
    (hΨ : IsWindow Ψ) (hω : ‖ω‖ = 1) (hr' : r ≤ 7 / 10) {x : ℝ} (hx : x ∈ Ioo (-r) r) {B : Set S}
    (hB : IsClosed B) {f : S → ℤ} (hf : ∀ u ∈ (circleSet c ∪ B)ᶜ,
      ∀ v ∈ connectedComponentIn (circleSet c ∪ B)ᶜ u, f v = f u) {q : ℝ} (hq : 1 / 4 ≤ q)
    (hqr : q ≤ r) (hoff : ∀ y ∈ Icc (-q) q, Ψ.symm (ω * (x + y * I)) ∉ B) {n : ℤ}
    (hn : HasJump f (c k) (θ x) n) :
    f (Ψ.symm (ω * (x + q * I))) - f (Ψ.symm (ω * (x + (-q : ℝ) * I))) = n := by
  have hxc := Ioo_subset_Icc_self hx
  obtain ⟨hg1, hg2⟩ := abs_lt.1 (h.abs_lt x hxc)
  have hcl : ∀ i, IsClosed (range (c i)) := fun i => (isCompact_range (hc.continuous i)).isClosed
  have hball : ∀ y ∈ Icc (-q) q, ω * (x + y * I) ∈ Ψ.target := fun y hy =>
    hΨ.target_eq ▸ mem_ball_of_abs_le hω ((abs_le.2 hxc).trans hr')
      ((abs_le.2 hy).trans (hqr.trans hr'))
  have hmem : ∀ y ∈ Icc (-q) q, Ψ.symm (ω * (x + y * I)) ∈ circleSet c ∪ B ↔ y = g x :=
    fun y hy => (or_iff_left (hoff y hy)).trans
      (h.mem_iff x hxc y ⟨(neg_le_neg hqr).trans hy.1, hy.2.trans hqr⟩)
  have hgq : g x ∈ Icc (-q) q := ⟨by linarith, by linarith⟩
  have hcont : ∀ {s : Set ℝ} {y : ℝ → ℝ}, Continuous y → MapsTo y s (Icc (-q) q) →
      ContinuousOn (fun t => Ψ.symm (ω * (x + y t * I))) s := fun hy hs =>
    Ψ.continuousOn_symm.comp (by fun_prop) fun t ht => hball _ (hs ht)
  set τ := min (q - g x) (g x + q)
  have hτ : 0 < τ := lt_min (by linarith) (by linarith)
  have hτ₁ : τ ≤ q - g x := min_le_left _ _
  have hτ₂ : τ ≤ g x + q := min_le_right _ _
  have hτm : ∀ t ∈ Icc (-τ) τ, g x + t ∈ Icc (-q) q := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsrc : c k (Circle.exp (θ x)) ∈ Ψ.source := by
    rw [h.apply_eq x hxc]
    exact Ψ.map_target (hball _ hgq)
  have hval : Ψ (c k (Circle.exp (θ x))) = ω * (x + g x * I) := by
    rw [h.apply_eq x hxc, Ψ.right_inv (hball _ hgq)]
  obtain ⟨v, hv, hder⟩ := h.exists_hasDerivAt hc hΨ hω (hq.trans hqr) hr' hx
  -- the vertical path through the crossing
  have hσ : HasDerivAt (fun t : ℝ => chartAt ℂ (c k (Circle.exp (θ x)))
      (Ψ.symm (ω * (x + (g x + t : ℝ) * I))))
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ.symm (ω * (x + g x * I)) : ℂ →L[ℝ] ℂ) (ω * I)) 0 := by
    have hE := hΨ.hasFDerivAt (hΨ.target_eq ▸ hball _ hgq)
    rw [← h.apply_eq x hxc] at hE
    refine hE.comp_hasDerivAt_of_eq (f := fun t : ℝ => ω * (x + (g x + t : ℝ) * I)) 0 ?_ (by simp)
    have h1 : HasDerivAt (fun t : ℝ => ((g x + t : ℝ) : ℂ)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (g x)).ofReal_comp
    simpa using ((h1.mul_const I).const_add (x : ℂ)).const_mul ω
  have hloc : ∀ᶠ y in 𝓝 (c k (Circle.exp (θ x))), y ∈ circleSet c ∪ B → y ∈ range (c k) := by
    have h1 : c k (Circle.exp (θ x)) ∉ (⋃ i ∈ {i | i ≠ k}, range (c i)) ∪ B := by
      rintro (h' | h')
      · obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 h'
        exact disjoint_left.1 (hc.disjoint hi) hi' (mem_range_self _)
      · exact hoff _ hgq (h.apply_eq x hxc ▸ h')
    filter_upwards [(((Set.toFinite _).isClosed_biUnion fun i _ => hcl i).union
      hB).isOpen_compl.mem_nhds h1] with y hy hyC
    rcases hyC with hyC | hyC
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hyC
      rcases eq_or_ne i k with rfl | hik
      · exact hi
      · exact absurd (Or.inl (mem_iUnion₂.2 ⟨i, hik, hi⟩)) hy
    · exact absurd (Or.inr hyC) hy
  have key := (HS.sub_eq_of_crossing_path ((isClosed_iUnion_of_finite hcl).union hB) hf
    (hc.injective k) (hc.contMDiff k) (hc.velocity_ne_zero k) hn hloc (mem_chart_source ℂ _) hτ
    (hcont (y := fun t => g x + t) (by fun_prop) hτm) (by simp [h.apply_eq x hxc])
    (fun t ht ht0 h' => ht0 (by simpa using (hmem _ (hτm t ht)).1 h')) hσ).1 (by
      rw [hΨ.coordVelocity_eq hc hsrc hder, hval]
      refine lt_of_lt_of_eq (mul_pos (hΨ.isOrientationPreservingOn _
        (hΨ.target_eq ▸ hball _ hgq)) ?_) (im_conj_map_mul_map _ _ _).symm
      have h1 : conj ω * ω = 1 := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hω]
        simp
      rw [map_mul, show ∀ a b : ℂ, conj ω * a * (ω * b) = conj ω * ω * (a * b) by intros; ring, h1]
      simpa using hv)
  have hconst : ∀ {a b : ℝ}, -q ≤ a → a ≤ b → b ≤ q → g x ∉ Icc a b →
      f (Ψ.symm (ω * (x + b * I))) = f (Ψ.symm (ω * (x + a * I))) := fun {a b} ha hab hb hgI => by
    have hsub : (fun y : ℝ => Ψ.symm (ω * (x + y * I))) '' Icc a b ⊆ (circleSet c ∪ B)ᶜ := by
      rintro _ ⟨y, hy, rfl⟩ h'
      exact hgI ((hmem y ⟨ha.trans hy.1, hy.2.trans hb⟩).1 h' ▸ hy)
    exact hf _ (hsub (mem_image_of_mem _ (left_mem_Icc.2 hab))) _
      ((isPreconnected_Icc.image _ (hcont continuous_id fun y hy =>
        ⟨ha.trans hy.1, hy.2.trans hb⟩)).subset_connectedComponentIn
          (mem_image_of_mem _ (left_mem_Icc.2 hab)) hsub (mem_image_of_mem _ (right_mem_Icc.2 hab)))
  rw [hconst (a := g x + τ) (by linarith) (by linarith) le_rfl (fun h => by linarith [h.1]),
    ← hconst (a := -q) (b := g x + -τ) le_rfl (by linarith) (by linarith)
      fun h => by linarith [h.2]]
  exact key

end FurtherProofs.ContactClass

end
