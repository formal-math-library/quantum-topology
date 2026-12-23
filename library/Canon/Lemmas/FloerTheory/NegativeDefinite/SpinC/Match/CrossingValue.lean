/-
The values at the pushes of a crossing against those of a point beside it.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Index.ChernValue
import Canon.Lemmas.FloerAnalysis.IND.Quarters

/-!
# Pushed values along an arc that leaves a crossing

A push along a field transverse to a curve and its opposite land on the two sides of the curve.
So the values of a domain at the two pushes are at a crossing the sum of two opposite quarters and
on an arc of one curve the sum of the two quarters beside it, and the first exceeds the second by
the jump across the other curve with the sign of the direction of the arc times that of the
crossing.

## Main results

* `FloerTheory.NegativeDefinite.exists_push_sum`: the sum at the two sides of a curve.
* `FloerTheory.NegativeDefinite.eventually_pushedValue_crossing_sub`: the difference.
-/

noncomputable section

open Set Metric Filter Topology Complex HeegaardFloer HeegaardFloer.CurveFamily
  HeegaardFloer.ModelDisk FloerAnalysis FloerAnalysis.TransverseField
open scoped Manifold ContDiff Real ComplexConjugate

namespace FloerTheory.NegativeDefinite

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The derivative of a push at time zero is the field. -/
theorem hasDerivAt_chartAt_push {Φ : ℝ → S → S} {V : S → ℂ} (hΦ : IsPush Φ V) (y : S) :
    HasDerivAt (fun e => chartAt ℂ y (Φ e y)) (V y) 0 := by
  obtain ⟨W, H, hW, hW0, -, hH, hHe, hH0⟩ :=
    hΦ.exists_quotient (chartAt ℂ y) (IsManifold.chart_mem_maximalAtlas y)
  have hy := mem_chart_source ℂ y
  have hc : Continuous fun e : ℝ => (e, y) := by fun_prop
  have hlim : Tendsto (fun e : ℝ => H (e, y)) (𝓝[≠] 0) (𝓝 (V y)) := by
    have h := ((hH.continuousAt (hW.mem_nhds (hW0 y hy))).comp_of_eq hc.continuousAt rfl).tendsto
    rw [Function.comp_apply, hH0 y hy, component_chartAt] at h
    exact h.mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  refine hlim.congr' ?_
  filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds
    (hc.continuousAt.preimage_mem_nhds (hW.mem_nhds (hW0 y hy))), self_mem_nhdsWithin]
    with e he he0
  have := hHe _ he
  simp only at this
  rw [slope_def_module, hΦ.apply_zero, sub_zero, this, smul_smul,
    inv_mul_cancel₀ (show e ≠ 0 from he0), one_smul]

omit [RiemannSurface S] in
/-- A property of the two opposite times holds for small times of either sign with it. -/
theorem eventually_ne_of_pos {p : ℝ → Prop} (hp : ∀ e, p e → p (-e))
    (h : ∀ᶠ e in 𝓝[>] (0 : ℝ), p e) : ∀ᶠ e in 𝓝[≠] (0 : ℝ), p e := by
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  refine ⟨?_, h⟩
  have ht : Tendsto (fun e : ℝ => -e) (𝓝[<] 0) (𝓝[>] 0) := by
    simpa using tendsto_neg_nhdsLT (a := (0 : ℝ))
  filter_upwards [ht.eventually h] with e he
  simpa using hp _ he

/-- **The sum at the two sides of a curve.**  A function locally constant off a curve has one sum
at the pushes of a point of it to both sides and at the two halves of every transverse path. -/
theorem exists_push_sum {c : Circle → S} (hinj : Function.Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {θ : ℝ} {f : S → ℤ}
    (hf : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∉ range c → ∀ᶠ z in 𝓝 y, f z = f y)
    {Φ : ℝ → S → S} {V : S → ℂ} (hΦ : IsPush Φ V)
    (hV : (conj (velocity c (Circle.exp θ)) * V (c (Circle.exp θ))).im ≠ 0) :
    ∃ N : ℤ, (∀ᶠ e in 𝓝[≠] (0 : ℝ),
        f (Φ e (c (Circle.exp θ))) + f (Φ (-e) (c (Circle.exp θ))) = N) ∧
      ∀ (x₀ : S), c (Circle.exp θ) ∈ (chartAt ℂ x₀).source → ∀ τ : ℝ → S,
        τ 0 = c (Circle.exp θ) → ContinuousAt τ 0 → ∀ w : ℂ,
        HasDerivAt (fun ε => chartAt ℂ x₀ (τ ε)) w 0 →
        (conj (coordVelocity c x₀ (Circle.exp θ)) * w).im ≠ 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), f (τ ε) + f (τ (-ε)) = N := by
  set y := c (Circle.exp θ) with hy
  have key : ∀ x₀ : S, y ∈ (chartAt ℂ x₀).source → ∃ M : ℤ, ∀ τ : ℝ → S, τ 0 = y →
      ContinuousAt τ 0 → ∀ w : ℂ, HasDerivAt (fun ε => chartAt ℂ x₀ (τ ε)) w 0 →
      (conj (coordVelocity c x₀ (Circle.exp θ)) * w).im ≠ 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), f (τ ε) + f (τ (-ε)) = M := fun x₀ hx₀ => by
    obtain ⟨L, R, hLR⟩ := exists_sides hinj hc hv hx₀ hf
    obtain ⟨-, hσ⟩ := hLR.self_of_nhds
    refine ⟨L + R, fun τ e1 e2 w e3 hw => ?_⟩
    rcases lt_or_gt_of_ne hw with h | h
    · have e3' : HasDerivAt (fun ε => chartAt ℂ x₀ (τ (-ε))) (-w) 0 := by
        simpa [Function.comp_def] using
          e3.scomp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) neg_zero.symm
      filter_upwards [hσ (fun ε => τ (-ε)) (by simpa using e1)
        (ContinuousAt.comp_of_eq e2 continuous_neg.continuousAt neg_zero) (-w) e3'
        (by rw [mul_neg, Complex.neg_im]; exact neg_pos.2 h)] with ε hε
      obtain ⟨-, -, h3, h4⟩ := hε
      rw [neg_neg] at h4
      rw [h4, h3, add_comm]
    · filter_upwards [hσ τ e1 e2 w e3 h] with ε hε
      rw [hε.2.2.1, hε.2.2.2]
  -- the side points relate the charts
  have h0 : sidePoint c θ 0 = y := by
    simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
    exact (chartAt ℂ _).left_inv (mem_chart_source ℂ _)
  have hcont : ContinuousAt (sidePoint c θ) 0 := by
    rw [ContinuousAt, h0]
    exact tendsto_sidePoint c θ
  have hside : ∀ x₀, y ∈ (chartAt ℂ x₀).source → (conj (coordVelocity c x₀ (Circle.exp θ)) *
      (Complex.I * coordVelocity c x₀ (Circle.exp θ))).im ≠ 0 := fun x₀ hx₀ => by
    rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im, Complex.ofReal_re]
    exact (Complex.normSq_pos.2 (coordVelocity_ne_zero (hv _) hx₀)).ne'
  obtain ⟨N, hN⟩ := key y (mem_chart_source ℂ y)
  refine ⟨N, eventually_ne_of_pos (fun e he => by rw [neg_neg, add_comm]; exact he) ?_,
    fun x₀ hx₀ τ e1 e2 w e3 hw => ?_⟩
  · refine hN (fun e => Φ e y) (hΦ.apply_zero y)
      (hΦ.continuous.comp (by fun_prop : Continuous fun e : ℝ => (e, y))).continuousAt (V y)
      (hasDerivAt_chartAt_push hΦ y) ?_
    rw [coordVelocity, tangentCoordChange_self (mem_extChartAt_source y)]
    exact hV
  · obtain ⟨M, hM⟩ := key x₀ hx₀
    obtain ⟨ε, h1, h2⟩ := ((hN _ h0 hcont _ (hasDerivAt_chartAt_sidePoint (mem_chart_source ℂ y))
      (hside y (mem_chart_source ℂ y))).and
      (hM _ h0 hcont _ (hasDerivAt_chartAt_sidePoint hx₀) (hside x₀ hx₀))).exists
    filter_upwards [hM τ e1 e2 w e3 hw] with ε' hε'
    rw [hε', ← h2, h1]

/-! ### Straightened coordinates at a point -/

/-- The quarters of the disc are open. -/
theorem isOpen_quarter (k : ZMod 4) : IsOpen (sector k) := by
  have he : sector k = ball (0 : ℂ) 1 ∩
      ({z : ℂ | 0 < (-1 : ℝ) ^ ((k.val + 1) / 2) * z.re} ∩
        {z : ℂ | 0 < (-1 : ℝ) ^ (k.val / 2) * z.im}) := by
    ext x; simp [Manifold3.mem_sector_iff]
  rw [he]
  exact isOpen_ball.inter ((isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_lt continuous_const (by fun_prop)))

variable {p : S} {Ψ : OpenPartialHomeomorph S ℂ} {c : Circle → S} {f : S → ℤ} {A B : Set S}

omit [RiemannSurface S] in
/-- A function constant off the axes of a straightening is constant near a point off them. -/
theorem eventually_eq_off_axes (hΨ : IsStraightening 1 p Ψ)
    (hax : ∀ z ∈ ball (0 : ℂ) 1, (Ψ.symm z ∈ A ↔ z.im = 0) ∧ (Ψ.symm z ∈ B ↔ z.re = 0))
    (hf : ∀ T : Set S, IsPreconnected T → T ⊆ (A ∪ B)ᶜ → ∀ z ∈ T, ∀ z' ∈ T, f z = f z') {y : S}
    (hy : y ∈ Ψ.source) (hre : (Ψ y).re ≠ 0) (him : (Ψ y).im ≠ 0) :
    ∀ᶠ y' in 𝓝 y, f y' = f y := by
  have hyb : Ψ y ∈ ball (0 : ℂ) 1 := hΨ.target_eq ▸ Ψ.map_source hy
  obtain ⟨k, hk⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 hyb) hre him
  filter_upwards [Ψ.open_source.mem_nhds hy,
    (Ψ.continuousAt hy).preimage_mem_nhds ((isOpen_quarter k).mem_nhds hk)] with y' hy' hk'
  have := Index.eq_of_mem_sector hf hΨ.target_eq hax hk' hk
  rwa [Ψ.left_inv hy', Ψ.left_inv hy] at this

/-- **The derivative of straightened coordinates along a curve on a line.** -/
theorem fderiv_straightening_apply (hΨ : IsStraightening 1 p Ψ)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) {z₀ δ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) {θ r : ℝ}
    (hs : ∀ᶠ t : ℝ in 𝓝 0, Ψ.symm (z₀ + t * δ) = c (Circle.exp (θ + r * t))) :
    fderiv ℝ (chartAt ℂ p ∘ Ψ.symm) z₀ δ = r * coordVelocity c p (Circle.exp θ) := by
  have hsrc : c (Circle.exp θ) ∈ (chartAt ℂ p).source := by
    have h := hs.self_of_nhds
    simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_zero] at h
    exact h ▸ hΨ.source_subset (Ψ.map_target (hΨ.target_eq ▸ hz₀))
  have hd := ((hΨ.contDiffOn.differentiableOn (by simp)).differentiableAt
    (isOpen_ball.mem_nhds hz₀)).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => z₀ + t * δ) δ 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const δ).const_add z₀
  have h1 := hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 := (hasDerivAt_coordVelocity hc hsrc).scomp_of_eq (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).const_mul r).const_add θ) (by simp)
  have h3 := h1.congr_of_eventuallyEq
    (f₁ := fun t : ℝ => chartAt ℂ p (c (Circle.exp (θ + r * t)))) ?_
  · rw [h3.unique (by simpa [Function.comp_def] using h2)]
  · filter_upwards [hs] with t ht
    simp [ht]

open Classical in
/-- **The pushes land on both sides.**  Where a linear coordinate vanishes only on a curve, just
one of two opposite pushes of a point of the curve makes it positive. -/
theorem eventually_one_side (hΨ : IsStraightening 1 p Ψ) (hinj : Function.Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {θ : ℝ} (hp : c (Circle.exp θ) = p) {D : ℂ →L[ℝ] ℝ}
    (hzero : ∀ y ∈ Ψ.source, D (Ψ y) = 0 → y ∈ range c) {δ : ℂ} (hδ : 0 < D δ)
    (htrans : (conj (velocity c (Circle.exp θ)) *
      fderiv ℝ (chartAt ℂ p ∘ Ψ.symm) 0 δ).im ≠ 0)
    {Φ : ℝ → S → S} {V : S → ℂ} (hΦ : IsPush Φ V)
    (hV : (conj (velocity c (Circle.exp θ)) * V p).im ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), (if 0 < D (Ψ (Φ s p)) then 1 else 0 : ℤ) +
      (if 0 < D (Ψ (Φ (-s) p)) then 1 else 0) = 1 := by
  subst hp
  set g : S → ℤ := fun y => if 0 < D (Ψ y) then 1 else 0 with hg
  have hloc : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∉ range c → ∀ᶠ y' in 𝓝 y, g y' = g y := by
    filter_upwards [Ψ.open_source.mem_nhds hΨ.mem_source] with y hy hyc
    have hne : D (Ψ y) ≠ 0 := fun h0 => hyc (hzero y hy h0)
    have hcont : ContinuousAt (fun y' => D (Ψ y')) y :=
      D.continuous.continuousAt.comp (Ψ.continuousAt hy)
    rcases hne.lt_or_gt with h | h
    · filter_upwards [hcont.eventually (eventually_lt_nhds h)] with y' hy'
      simp [hg, h.not_gt, hy'.not_gt]
    · filter_upwards [hcont.eventually (eventually_gt_nhds h)] with y' hy'
      simp [hg, h, hy']
  obtain ⟨N, hN, hNτ⟩ := exists_push_sum hinj hc hv hloc hΦ hV
  have h0b : (0 : ℂ) ∈ Ψ.target := hΨ.target_eq ▸ mem_ball_self one_pos
  have hl : HasDerivAt (fun η : ℝ => (η : ℂ) * δ) δ 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const δ
  have h := hNτ _ (mem_chart_source ℂ _) (fun η : ℝ => Ψ.symm ((η : ℂ) * δ))
    (by simp only [Complex.ofReal_zero, zero_mul]; rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source])
    ((Ψ.continuousAt_symm h0b).comp_of_eq (by fun_prop) (by simp)) _
    ((((hΨ.contDiffOn.differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasFDerivAt).comp_hasDerivAt_of_eq
        (0 : ℝ) hl (by simp))
    (by rw [coordVelocity, tangentCoordChange_self (mem_extChartAt_source _)]; exact htrans)
  have hsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, (η : ℂ) * δ ∈ Ψ.target ∧ ((-η : ℝ) : ℂ) * δ ∈ Ψ.target :=
    Eventually.filter_mono nhdsWithin_le_nhds <| Eventually.and
      ((by fun_prop : Continuous fun η : ℝ => (η : ℂ) * δ).continuousAt.preimage_mem_nhds
        (Ψ.open_target.mem_nhds (by simpa using h0b)))
      ((by fun_prop : Continuous fun η : ℝ => ((-η : ℝ) : ℂ) * δ).continuousAt.preimage_mem_nhds
        (Ψ.open_target.mem_nhds (by simpa using h0b)))
  obtain ⟨η, h1, ⟨a1, a2⟩, hη⟩ := (h.and (hsmall.and self_mem_nhdsWithin)).exists
  have hD : ∀ t : ℝ, D ((t : ℂ) * δ) = t * D δ := fun t => by
    rw [← Complex.real_smul, map_smul, smul_eq_mul]
  simp only [hg, Ψ.right_inv a1, Ψ.right_inv a2, hD] at h1
  rw [if_pos (mul_pos hη hδ), if_neg (mul_neg_of_neg_of_pos (neg_lt_zero.2 hη) hδ).not_gt] at h1
  filter_upwards [hN] with s hs
  exact hs.trans (by linarith)

variable {d : ℕ} {e e' : Fin d → Circle → S} {T : Set S} {P : S → ℤ} {je je' : Fin d → ℤ}
  {Φ : ℝ → S → S} {V : S → ℂ}

/-- **The values at the pushes along an arc.**  Off the other circles the sum at the two pushes is
one along an arc of a circle. -/
theorem eventually_pushedValue_arc (hΦ : IsPush Φ V) (he : IsCurveFamily e) {se : Fin d → ℝ}
    (hPe : PointsTo e se V) (hT : IsClosed T)
    (hP : ∀ K : Set S, IsPreconnected K → K ⊆ ((⋃ k, range (e k)) ∪ T)ᶜ →
      ∀ p ∈ K, ∀ q ∈ K, P p = P q)
    {i : Fin d} {u w : ℝ} (harc : ∀ t ∈ uIcc u w, e i (Circle.exp t) ∉ T) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), pushedValue Φ s P (e i (Circle.exp u)) =
      pushedValue Φ s P (e i (Circle.exp w)) := by
  obtain ⟨ε, hε, hsep⟩ := hΦ.exists_separation he hPe
  have hg : Continuous fun q : ℝ × ℝ => Φ q.1 (e i (Circle.exp q.2)) :=
    hΦ.continuous.comp (f := fun q : ℝ × ℝ => (q.1, e i (Circle.exp q.2)))
      (continuous_fst.prodMk ((he.continuous i).comp (Circle.exp.continuous.comp continuous_snd)))
  have hev : ∀ᶠ s : ℝ in 𝓝 0, ∀ t ∈ uIcc u w, Φ s (e i (Circle.exp t)) ∉ T := by
    refine isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht => ?_
    exact hg.continuousAt.preimage_mem_nhds (hT.isOpen_compl.mem_nhds
      (by simpa [hΦ.apply_zero] using harc t ht))
  have hneg : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hε),
    nhdsWithin_le_nhds hev, nhdsWithin_le_nhds (hneg.eventually hev), self_mem_nhdsWithin]
    with s hs h₁ h₂ (hs0 : s ≠ 0)
  have hs' : |s| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hs
  have one : ∀ r : ℝ, r ≠ 0 → |r| < ε → (∀ t ∈ uIcc u w, Φ r (e i (Circle.exp t)) ∉ T) →
      P (Φ r (e i (Circle.exp u))) = P (Φ r (e i (Circle.exp w))) := fun r hr0 hr h => by
    refine hP ((fun t => Φ r (e i (Circle.exp t))) '' uIcc u w) ?_ ?_ _ ⟨u, left_mem_uIcc, rfl⟩ _
      ⟨w, right_mem_uIcc, rfl⟩
    · exact isPreconnected_uIcc.image _
        (hg.comp (Continuous.prodMk_right r)).continuousOn
    · rintro _ ⟨t, ht, rfl⟩ (hmem | hmem)
      · obtain ⟨k, c', hc'⟩ := mem_iUnion.1 hmem
        refine hsep r 0 hr (by simpa using hε) (by simp) (fun h0 => hr0 h0.1) i k
          (Circle.exp t) c' ?_
        rw [hΦ.apply_zero]
        exact hc'.symm
      · exact h t ht hmem
  simp only [pushedValue, one s hs0 hs' h₁, one (-s) (neg_ne_zero.2 hs0) (by rwa [abs_neg]) h₂]

open Classical in
/-- **The pushed values at a crossing and beside it.**  Along an arc of the first family that
leaves a crossing with the second and meets no other circle, the values at the pushes of the
crossing exceed those at the pushes of the far end by the jump across the circle of the second
family, with the sign of the direction times that of the crossing. -/
theorem eventually_pushedValue_crossing_sub (hΦ : IsPush Φ V) (he : IsCurveFamily e)
    (he' : IsCurveFamily e') (hcross : Crosses e e') {se se' : Fin d → ℝ}
    (hPe : PointsTo e se V) (hPe' : PointsTo e' se' V) (hT : IsClosed T)
    (hP : ∀ K : Set S, IsPreconnected K →
      K ⊆ ((⋃ k, range (e k)) ∪ T ∪ ⋃ k, range (e' k))ᶜ → ∀ p ∈ K, ∀ q ∈ K, P p = P q)
    (hje : ∀ k, HasCircleJump P (otherCircles e (Manifold3.circleSet e' ∪ T) k) (e k) (je k))
    (hje' : ∀ k, HasCircleJump P (otherCircles e' (Manifold3.circleSet e ∪ T) k) (e' k) (je' k))
    {i j : Fin d} {θ φ w : ℝ} (hcr : e i (Circle.exp θ) = e' j (Circle.exp φ)) (hw : w ≠ θ)
    (hp : e i (Circle.exp θ) ∉ T)
    (harc : ∀ t ∈ uIcc θ w, t ≠ θ → e i (Circle.exp t) ∉ Manifold3.circleSet e' ∪ T) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      pushedValue Φ s P (e i (Circle.exp θ)) - pushedValue Φ s P (e i (Circle.exp w)) =
        if 0 < (w - θ) *
            (conj (velocity (e i) (Circle.exp θ)) * velocity (e' j) (Circle.exp φ)).im
          then je' j else -je' j := by
  set p := e i (Circle.exp θ) with hpdef
  set κ := (conj (velocity (e i) (Circle.exp θ)) * velocity (e' j) (Circle.exp φ)).im with hκ
  obtain ⟨r, σ, Ψ, hr, hr1, -, hσ, hΨ, hsub, hsa, hsb, hax₀⟩ :=
    exists_straightening_crossing (n := 1) one_ne_zero he he' hcross
      (fun k => by exact_mod_cast he.contMDiff k) (fun k => by exact_mod_cast he'.contMDiff k)
      hcr (hT.isOpen_compl.mem_nhds hp)
  set A : Set S := (⋃ k, range (e k)) ∪ T with hA
  set B : Set S := ⋃ k, range (e' k) with hB
  have hnT : ∀ y ∈ Ψ.source, y ∉ T := fun y hy => hsub hy
  have hax : ∀ z ∈ ball (0 : ℂ) 1, (Ψ.symm z ∈ A ↔ z.im = 0) ∧ (Ψ.symm z ∈ B ↔ z.re = 0) :=
    fun z hz => by
      have hzt : z ∈ Ψ.target := hΨ.target_eq ▸ hz
      have h := hax₀ (Ψ.symm z) (Ψ.map_target hzt)
      rw [Ψ.right_inv hzt] at h
      exact ⟨⟨fun ha => h.1.1 (ha.resolve_right (hnT _ (Ψ.map_target hzt))),
        fun hi => Or.inl (h.1.2 hi)⟩, h.2⟩
  have hball : ∀ {u : ℝ}, |u| < 1 → (u : ℂ) ∈ ball (0 : ℂ) 1 := fun hu => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hu
  -- the four quarters
  set q : ZMod 4 → ℤ := fun k => P (Ψ.symm ((1 + I) / 2 * I ^ k.val)) with hq
  have hquart : ∀ (k : ZMod 4) (z : ℂ), z ∈ sector k → P (Ψ.symm z) = q k := fun k z hz =>
    Index.eq_of_mem_sector hP hΨ.target_eq hax hz (Index.quarterMiddle_mem_sector k)
  have hJ : ∀ {c : Circle → S} {others : Set S} {k : ℤ}, HasCircleJump P others c k →
      ∀ a, c (Circle.exp a) ∉ others → HasJump P c a k := fun {c others k} h a ha => by
    filter_upwards [h _ ha] with η hη
    simp only [sidePoint, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
    exact hη
  -- the horizontal jumps
  have hnear : ∀ {u : ℝ}, |u| < 1 → ∀ g : ℝ → ℂ, Continuous g → g 0 = u →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ‖g η‖ < 1 := fun hu g hg hg0 =>
    (hg.norm.continuousAt.eventually (eventually_lt_nhds
      (by simpa [hg0] using mem_ball_zero_iff.1 (hball hu)))).filter_mono nhdsWithin_le_nhds
  have hhor : ∀ {u : ℝ}, |u| < 1 → u ≠ 0 → ∀ jp jm : ZMod 4,
      (∀ᶠ η : ℝ in 𝓝[>] 0, (u : ℂ) + η * I ∈ sector jp) →
      (∀ᶠ η : ℝ in 𝓝[>] 0, (u : ℂ) + (-η : ℝ) * I ∈ sector jm) → q jp - q jm = je i := by
    intro u hu hu0 jp jm hjp hjm
    refine (Index.hasJump_straightening (he.injective i) (he.contMDiff i)
      (he.velocity_ne_zero i) hr hΨ hsa hax hP hu hjp hjm hu0).unique (hJ (hje i) _ ?_)
    rw [← hsa u hu]
    rintro ((hm | hm) | hm)
    · exact hu0 (by simpa using ((hax _ (hball hu)).2.1 hm))
    · exact hnT _ (Ψ.map_target (hΨ.target_eq ▸ hball hu)) hm
    · simp only [mem_iUnion₂] at hm
      obtain ⟨k, hk, hkm⟩ := hm
      rw [hsa u hu] at hkm
      exact Set.disjoint_left.1 (he.disjoint hk) hkm (mem_range_self _)
  have hhalf : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hhalf' : |(-(1 / 2) : ℝ)| < 1 := by norm_num
  have v3 : (3 : ZMod 4).val = 3 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have h03 : q 0 - q 3 = je i := by
    refine hhor hhalf (by norm_num) 0 3 ?_ ?_
    · filter_upwards [hnear hhalf (fun η => ((1 / 2 : ℝ) : ℂ) + η * I) (by fun_prop) (by simp),
        self_mem_nhdsWithin] with η h (hη : (0 : ℝ) < η)
      exact Index.mem_sector_of_signs 0 h (by simp) (by simp [hη])
    · filter_upwards [hnear hhalf (fun η => ((1 / 2 : ℝ) : ℂ) + (-η : ℝ) * I) (by fun_prop)
        (by simp), self_mem_nhdsWithin] with η h (hη : (0 : ℝ) < η)
      exact Index.mem_sector_of_signs 3 h (by simp [v3]) (by simp [v3, hη])
  have h12 : q 1 - q 2 = je i := by
    refine hhor hhalf' (by norm_num) 1 2 ?_ ?_
    · filter_upwards [hnear hhalf' (fun η => ((-(1 / 2) : ℝ) : ℂ) + η * I) (by fun_prop)
        (by simp), self_mem_nhdsWithin] with η h (hη : (0 : ℝ) < η)
      exact Index.mem_sector_of_signs 1 h (by simp [v1]) (by simp [v1, hη])
    · filter_upwards [hnear hhalf' (fun η => ((-(1 / 2) : ℝ) : ℂ) + (-η : ℝ) * I) (by fun_prop)
        (by simp), self_mem_nhdsWithin] with η h (hη : (0 : ℝ) < η)
      exact Index.mem_sector_of_signs 2 h (by simp [v2]) (by simp [v2, hη])
  -- the derivative of the straightened coordinates
  set G := chartAt ℂ p ∘ Ψ.symm with hG
  have hGd : ∀ z ∈ ball (0 : ℂ) 1, HasFDerivAt G (fderiv ℝ G z) z := fun z hz =>
    ((hΨ.contDiffOn.differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasFDerivAt
  have hdet : ∀ z ∈ ball (0 : ℂ) 1, 0 < (conj (fderiv ℝ G z 1) * fderiv ℝ G z I).im :=
    fun z hz => (Index.im_conj_mul_eq_det _).symm ▸ hΨ.det_pos z hz
  have hvert : ∀ v : ℝ, |v| < 1 →
      fderiv ℝ G (v * I) I = σ * coordVelocity (e' j) p (Circle.exp (φ + σ * v)) := fun v hv =>
    fderiv_straightening_apply hΨ (he'.contMDiff j)
      (by simpa [mem_ball_zero_iff, Complex.norm_real] using hv) <| by
        filter_upwards [((continuous_abs.comp (continuous_const.add continuous_id)).continuousAt
          (x := (0 : ℝ))).eventually (eventually_lt_nhds (show |v + id 0| < 1 by simpa using hv))]
          with t ht
        simp only [Function.comp_apply, Pi.add_apply, id_eq] at ht
        rw [← add_mul, ← Complex.ofReal_add, hsb _ ht, mul_add, add_assoc]
  have hhorv : ∀ u : ℝ, |u| < 1 →
      fderiv ℝ G u 1 = r * coordVelocity (e i) p (Circle.exp (θ + r * u)) := fun u hu =>
    fderiv_straightening_apply hΨ (he.contMDiff i) (hball hu) <| by
        filter_upwards [((continuous_abs.comp (continuous_const.add continuous_id)).continuousAt
          (x := (0 : ℝ))).eventually (eventually_lt_nhds (show |u + id 0| < 1 by simpa using hu))]
          with t ht
        simp only [Function.comp_apply, Pi.add_apply, id_eq] at ht
        rw [mul_one, ← Complex.ofReal_add, hsa _ ht, mul_add, add_assoc]
  have hσ0 : σ ≠ 0 := fun h0 => by simp [h0] at hσ
  have hrange : ∀ y ∈ Ψ.source, (Ψ y).im = 0 → y ∈ range (e i) := fun y hy h0 => by
    have hyb := mem_ball_zero_iff.1 (hΨ.target_eq ▸ Ψ.map_source hy)
    refine ⟨Circle.exp (θ + r * (Ψ y).re), ?_⟩
    rw [← hsa _ ((abs_re_le_norm _).trans_lt hyb),
      show ((Ψ y).re : ℂ) = Ψ y from Complex.ext rfl (by simp [h0]), Ψ.left_inv hy]
  have hrange' : ∀ y ∈ Ψ.source, (Ψ y).re = 0 → y ∈ range (e' j) := fun y hy h0 => by
    have hyb := mem_ball_zero_iff.1 (hΨ.target_eq ▸ Ψ.map_source hy)
    refine ⟨Circle.exp (φ + σ * (Ψ y).im), ?_⟩
    rw [← hsb _ ((abs_im_le_norm _).trans_lt hyb),
      show ((Ψ y).im : ℂ) * I = Ψ y from Complex.ext (by simp [h0]) (by simp), Ψ.left_inv hy]
  -- the vertical jump
  have hΔ : q 1 - q 0 = if 0 < κ then je' j else -je' j := by
    set z₀ : ℂ := ((1 / 2 : ℝ) : ℂ) * I with hz₀def
    set a := φ + σ * (1 / 2) with ha
    have hz₀ : z₀ ∈ ball (0 : ℂ) 1 := by
      simp [hz₀def]
      norm_num
    have hz₀t : z₀ ∈ Ψ.target := hΨ.target_eq ▸ hz₀
    have hpt : Ψ.symm z₀ = e' j (Circle.exp a) := hsb _ hhalf
    have hout : e' j (Circle.exp a) ∉ otherCircles e' (Manifold3.circleSet e ∪ T) j := by
      rw [← hpt]
      rintro ((hm | hm) | hm)
      · have := (hax _ hz₀).1.1 (Or.inl hm)
        simp [hz₀def] at this
      · exact hnT _ (Ψ.map_target hz₀t) hm
      · simp only [mem_iUnion₂] at hm
        obtain ⟨k, hk, hkm⟩ := hm
        rw [hpt] at hkm
        exact Set.disjoint_left.1 (he'.disjoint hk) hkm (mem_range_self _)
    have hloc : ∀ᶠ y in 𝓝 (e' j (Circle.exp a)), y ∉ range (e' j) →
        ∀ᶠ y' in 𝓝 y, P y' = P y := by
      have hsrc : e' j (Circle.exp a) ∈ Ψ.source := hpt ▸ Ψ.map_target hz₀t
      have h1 : ∀ᶠ y in 𝓝 (e' j (Circle.exp a)), y ∈ Ψ.source ∧ 0 < (Ψ y).im := by
        refine Eventually.and (Ψ.open_source.mem_nhds hsrc) ?_
        refine (Complex.continuous_im.continuousAt.comp (Ψ.continuousAt hsrc)).eventually
          (eventually_gt_nhds ?_)
        rw [Function.comp_apply, ← hpt, Ψ.right_inv hz₀t]
        simp [hz₀def]
      filter_upwards [h1] with y hy hyc
      exact eventually_eq_off_axes hΨ hax hP hy.1 (fun h0 => hyc (hrange' y hy.1 h0)) hy.2.ne'
    obtain ⟨m, -, hm⟩ := exists_eventually_hasJump (he'.injective j) (he'.contMDiff j)
      (he'.velocity_ne_zero j) (x₀ := p) (hΨ.source_subset (hpt ▸ Ψ.map_target hz₀t)) hloc
    obtain ⟨hJ', hpath⟩ := hm.self_of_nhds
    obtain rfl : m = je' j := hJ'.unique (hJ (hje' j) _ hout)
    have hl : HasDerivAt (fun η : ℝ => z₀ + η) 1 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z₀
    have hwd : HasDerivAt (fun η : ℝ => chartAt ℂ p (Ψ.symm (z₀ + η))) (fderiv ℝ G z₀ 1) 0 :=
      (hGd _ hz₀).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have h0' : Ψ.symm (z₀ + ((0 : ℝ) : ℂ)) = e' j (Circle.exp a) := by simpa using hpt
    have hcc : ContinuousAt (fun η : ℝ => Ψ.symm (z₀ + η)) 0 :=
      (Ψ.continuousAt_symm hz₀t).comp_of_eq (by fun_prop) (by simp)
    have hneg : σ * (conj (coordVelocity (e' j) p (Circle.exp a)) * fderiv ℝ G z₀ 1).im < 0 := by
      have h := hdet z₀ hz₀
      rw [hz₀def, hvert _ hhalf, ← hz₀def, ← ha] at h
      simp only [mul_im, conj_re, conj_im, mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at h ⊢
      linarith
    have hland : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), P (Ψ.symm (z₀ + η)) = q 0 ∧
        P (Ψ.symm (z₀ + ((-η : ℝ) : ℂ))) = q 1 := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with η hη
      have hn' : ∀ t : ℝ, |t| < 1 / 4 → ‖z₀ + (t : ℂ)‖ < 1 := fun t ht =>
        (norm_add_le _ _).trans_lt (by simp [hz₀def]; linarith)
      refine ⟨hquart 0 _ (Index.mem_sector_of_signs 0
          (hn' η (by simpa [abs_of_pos hη.1] using hη.2))
          (by simp [hz₀def, hη.1]) (by simp [hz₀def])),
        hquart 1 _ (Index.mem_sector_of_signs 1 (hn' (-η) (by simpa [abs_of_pos hη.1] using hη.2))
          (by simp [v1, hz₀def, hη.1]) (by simp [v1, hz₀def]))⟩
    obtain ⟨hpos, hneg'⟩ := hpath (fun η : ℝ => Ψ.symm (z₀ + η)) h0' hcc _ hwd
    rcases lt_or_gt_of_ne hσ0 with hs | hs
    · have h := pos_of_mul_neg_right hneg hs.le
      obtain ⟨η, h1, h2, h3⟩ := ((hpos h).and hland).exists
      rw [h2, h3] at h1
      rw [if_neg fun hk => (mul_neg_of_neg_of_pos hs hk).not_gt hσ]
      linarith
    · have h := neg_of_mul_neg_right hneg hs.le
      obtain ⟨η, h1, h2, h3⟩ := ((hneg' h).and hland).exists
      rw [h2, h3] at h1
      rw [if_pos (pos_of_mul_pos_right hσ hs.le)]
      linarith
  set Δ := q 1 - q 0 with hΔdef
  -- the function near the crossing
  set g : S → ℤ := fun y => if 0 < (Ψ y).im then 1 else 0 with hgdef
  set g' : S → ℤ := fun y => if (Ψ y).re < 0 then 1 else 0 with hg'def
  have hval : ∀ y ∈ Ψ.source, y ∉ A → y ∉ B →
      P y = q 0 - je i + je i * g y + Δ * g' y := fun y hy hyA hyB => by
    have hyb : Ψ y ∈ ball (0 : ℂ) 1 := hΨ.target_eq ▸ Ψ.map_source hy
    have h2 := hax _ hyb
    rw [Ψ.left_inv hy] at h2
    have hre : (Ψ y).re ≠ 0 := fun h0 => hyB (h2.2.2 h0)
    have him : (Ψ y).im ≠ 0 := fun h0 => hyA (h2.1.2 h0)
    have hn := mem_ball_zero_iff.1 hyb
    have hPy : ∀ k, Ψ y ∈ sector k → P y = q k := fun k hk => by
      rw [← hquart k _ hk, Ψ.left_inv hy]
    simp only [hgdef, hg'def]
    rcases hre.lt_or_gt with hX | hX <;> rcases him.lt_or_gt with hY | hY
    · rw [hPy 2 (Index.mem_sector_of_signs 2 hn (by simp [v2, hX]) (by simp [v2, hY])),
        if_neg hY.not_gt, if_pos hX]
      linarith
    · rw [hPy 1 (Index.mem_sector_of_signs 1 hn (by simp [v1, hX]) (by simp [v1, hY])),
        if_pos hY, if_pos hX]
      linarith
    · rw [hPy 3 (Index.mem_sector_of_signs 3 hn (by simp [v3, hX]) (by simp [v3, hY])),
        if_neg hY.not_gt, if_neg hX.not_gt]
      linarith
    · rw [hPy 0 (Index.mem_sector_of_signs 0 hn (by simp [hX]) (by simp [hY])),
        if_pos hY, if_neg hX.not_gt]
      linarith
  have hp0 : Ψ.symm 0 = p := by rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hv1 : fderiv ℝ G 0 1 = r * velocity (e i) (Circle.exp θ) := by
    have h := hhorv 0 (by simp)
    rw [Complex.ofReal_zero, mul_zero, add_zero, coordVelocity,
      tangentCoordChange_self (mem_extChartAt_source _)] at h
    exact h
  have hvI : fderiv ℝ G 0 I = σ * velocity (e' j) (Circle.exp φ) := by
    have h := hvert 0 (by simp)
    rw [Complex.ofReal_zero, zero_mul, mul_zero, add_zero, coordVelocity, hcr,
      tangentCoordChange_self (mem_extChartAt_source _)] at h
    exact h
  have hdet0 := hdet 0 (mem_ball_self one_pos)
  have hg1 := eventually_one_side hΨ (he.injective i) (he.contMDiff i) (he.velocity_ne_zero i) rfl
    (D := Complex.imCLM) hrange (δ := I) (by simp) (fun h0 => by
      rw [hv1, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul, h0,
        mul_zero] at hdet0
      exact lt_irrefl _ hdet0) hΦ (right_ne_zero_of_mul (hPe i _).ne')
  have hg'1 := eventually_one_side hΨ (he'.injective j) (he'.contMDiff j) (he'.velocity_ne_zero j)
    hcr.symm (D := -Complex.reCLM) (fun y hy h0 => hrange' y hy (by simpa using h0))
    (δ := -1) (by simp) (fun h0 => by
      rw [map_neg, mul_neg, Complex.neg_im, neg_eq_zero] at h0
      have e1 : ∀ a b : ℂ, (conj a * ((σ : ℂ) * b)).im = -σ * (conj b * a).im := fun a b => by
        simp [mul_im]; ring
      rw [hvI, e1, h0, mul_zero] at hdet0
      exact lt_irrefl _ hdet0) hΦ (by
      rw [show e i (Circle.exp θ) = _ from hcr]; exact right_ne_zero_of_mul (hPe' j _).ne')
  -- the point of the arc in the chart
  set u := (w - θ) / (1 + |w - θ|) with hu
  have hden : 0 < 1 + |w - θ| := by positivity
  have hu1 : |u| < 1 := by
    rw [hu, abs_div, abs_of_pos hden, div_lt_one hden]; linarith
  have hwθ : w - θ ≠ 0 := sub_ne_zero.2 hw
  have hu0 : u ≠ 0 := div_ne_zero hwθ hden.ne'
  have hru : θ + r * u ∈ uIcc θ w := by
    set c := r / (1 + |w - θ|)
    have hc0 : 0 ≤ c := by positivity
    have hc1 : c ≤ 1 := (div_le_one hden).2 (by linarith [abs_nonneg (w - θ)])
    have e : θ + r * u = (1 - c) • θ + c • w := by simp [hu, c]; ring
    rw [e, ← segment_eq_uIcc]
    exact ⟨1 - c, c, by linarith, hc0, by ring, rfl⟩
  set y := e i (Circle.exp (θ + r * u)) with hy
  have hub : (u : ℂ) ∈ ball (0 : ℂ) 1 := hball hu1
  have hys : y ∈ Ψ.source := by
    rw [hy, ← hsa u hu1]; exact Ψ.map_target (hΨ.target_eq ▸ hub)
  have hlocP : ∀ᶠ z in 𝓝 y, z ∉ range (e i) → ∀ᶠ z' in 𝓝 z, P z' = P z := by
    have h1 : ∀ᶠ z in 𝓝 y, z ∈ Ψ.source ∧ (Ψ z).re ≠ 0 := by
      refine Eventually.and (Ψ.open_source.mem_nhds hys) ?_
      refine (Complex.continuous_re.continuousAt.comp (Ψ.continuousAt hys)).eventually_ne ?_
      rw [Function.comp_apply, hy, ← hsa u hu1, Ψ.right_inv (hΨ.target_eq ▸ hub),
        Complex.ofReal_re]
      exact hu0
    filter_upwards [h1] with z hz hzc
    exact eventually_eq_off_axes hΨ hax hP hz.1 hz.2 fun h0 => hzc (hrange z hz.1 h0)
  obtain ⟨M, hM, hMτ⟩ := exists_push_sum (he.injective i) (he.contMDiff i)
    (he.velocity_ne_zero i) hlocP hΦ (right_ne_zero_of_mul (hPe i _).ne')
  have hM1 : M = 2 * q 0 - je i + 2 * Δ * (if u < 0 then 1 else 0) := by
    have hl : HasDerivAt (fun η : ℝ => (u : ℂ) + η * I) I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).const_add (u : ℂ)
    have hv := hhorv u hu1
    have h := hMτ p (hΨ.source_subset hys) (fun η : ℝ => Ψ.symm ((u : ℂ) + η * I))
      (by simpa [hy] using hsa u hu1) ((Ψ.continuousAt_symm (hΨ.target_eq ▸ hub)).comp_of_eq
        (by fun_prop) (by simp)) _ ((hGd _ hub).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp))
      (fun h0 => by
        have h := hdet _ hub
        rw [hv, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul, h0, mul_zero] at h
        exact lt_irrefl _ h)
    obtain ⟨η, h1, hη, hn1, hn2⟩ := (h.and ((show ∀ᶠ η in 𝓝[>] (0 : ℝ),
      η ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT one_pos).and
      ((hnear hu1 (fun η => (u : ℂ) + η * I) (by fun_prop) (by simp)).and
        (hnear hu1 (fun η => (u : ℂ) + (-η : ℝ) * I) (by fun_prop) (by simp))))).exists
    have hmem : ∀ t : ℝ, t ≠ 0 → ‖(u : ℂ) + t * I‖ < 1 → P (Ψ.symm ((u : ℂ) + t * I)) =
        q 0 - je i + je i * (if 0 < t then 1 else 0) + Δ * (if u < 0 then 1 else 0) := by
      intro t ht hn
      have hb : (u : ℂ) + t * I ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hn
      have ht' := Ψ.map_target (hΨ.target_eq ▸ hb)
      rw [hval _ ht' (fun ha => ht (by simpa using (hax _ hb).1.1 ha))
        (fun ha => hu0 (by simpa using (hax _ hb).2.1 ha))]
      simp [hgdef, hg'def, Ψ.right_inv (hΨ.target_eq ▸ hb)]
    rw [hmem η hη.1.ne' hn1, hmem (-η) (neg_ne_zero.2 hη.1.ne') hn2, if_pos hη.1,
      if_neg (show ¬(0 : ℝ) < -η by linarith [hη.1])] at h1
    linarith
  have hmove : ∀ᶠ s in 𝓝[≠] (0 : ℝ), pushedValue Φ s P y =
      pushedValue Φ s P (e i (Circle.exp w)) := by
    refine eventually_pushedValue_arc hΦ he hPe (hT.union (isClosed_iUnion_of_finite fun k =>
      (isCompact_range (he'.continuous k)).isClosed)) (fun K hK hKs => hP K hK (by
        rwa [union_assoc])) fun t ht => ?_
    have htθ : t ≠ θ := by
      intro h0
      rw [mem_uIcc] at ht hru
      rcases hwθ.lt_or_gt with h | h
      · have : r * u < 0 := mul_neg_of_pos_of_neg hr (div_neg_of_neg_of_pos h hden)
        rcases ht with ⟨-, h2⟩ | ⟨-, h2⟩ <;> linarith
      · have : 0 < r * u := mul_pos hr (div_pos h hden)
        rcases ht with ⟨h2, -⟩ | ⟨h2, -⟩ <;> linarith
    exact fun hm => harc t (uIcc_subset_uIcc hru right_mem_uIcc ht) htθ hm.symm
  have hoffp : ∀ᶠ s in 𝓝[≠] (0 : ℝ), Φ s p ∈ Ψ.source ∧ Φ s p ∉ A ∧ Φ s p ∉ B := by
    obtain ⟨ε₁, hε₁, hs₁⟩ := hΦ.exists_separation he hPe
    obtain ⟨ε₂, hε₂, hs₂⟩ := hΦ.exists_separation he' hPe'
    have hc : Continuous fun s : ℝ => Φ s p :=
      hΦ.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, p))
    filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds
        (Ψ.open_source.mem_nhds (by rw [hΦ.apply_zero]; exact hΨ.mem_source))),
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min hε₁ hε₂)), self_mem_nhdsWithin]
      with s h1 h2 (h3 : s ≠ 0)
    obtain ⟨g1, g2⟩ := lt_min_iff.1 (by simpa [Metric.mem_ball, Real.dist_eq] using h2)
    refine ⟨h1, ?_, fun hm => ?_⟩
    · rintro (hm | hm)
      · obtain ⟨k, t, ht⟩ := mem_iUnion.1 hm
        refine hs₁ s 0 g1 (by simpa using hε₁) (by simp) (fun h0 => h3 h0.1) i k (Circle.exp θ) t ?_
        rw [hΦ.apply_zero]
        exact ht.symm
      · exact hnT _ h1 hm
    · obtain ⟨k, t, ht⟩ := mem_iUnion.1 hm
      refine hs₂ s 0 g2 (by simpa using hε₂) (by simp) (fun h0 => h3 h0.1) j k (Circle.exp φ) t ?_
      rw [hΦ.apply_zero, ← hcr]
      exact ht.symm
  have hnegT : Tendsto (fun s : ℝ => -s) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0) using neg_ne_zero.2 hs
  filter_upwards [hg1, hg'1, hM, hmove, hoffp, hnegT.eventually hoffp]
    with s s1 s2 s3 s4 ⟨p1, p2, p3⟩ ⟨m1, m2, m3⟩
  rw [← s4]
  simp only [pushedValue]
  rw [← hy] at s3
  rw [s3, hM1, hval _ p1 p2 p3, hval _ m1 m2 m3]
  have huw : u < 0 ↔ w - θ < 0 := by
    rw [hu, div_lt_iff₀ hden, zero_mul]
  have e1 : je i * g (Φ s p) + je i * g (Φ (-s) p) = je i := by
    rw [← mul_add]
    exact (congrArg _ s1).trans (mul_one _)
  have e2 : Δ * g' (Φ s p) + Δ * g' (Φ (-s) p) = Δ := by
    rw [← mul_add]
    have h : g' (Φ s p) + g' (Φ (-s) p) = 1 := by simpa [hg'def] using s2
    rw [h, mul_one]
  rcases hwθ.lt_or_gt with h | h <;>
    rcases (hcross i j _ _ hcr).lt_or_gt with hk | hk <;> rw [← hκ] at hk
  · rw [if_pos (huw.2 h), if_pos (mul_pos_of_neg_of_neg h hk)]
    rw [if_neg hk.not_gt] at hΔ
    linarith
  · rw [if_pos (huw.2 h), if_neg (mul_neg_of_neg_of_pos h hk).not_gt]
    rw [if_pos hk] at hΔ
    linarith
  · rw [if_neg (fun h' => (huw.1 h').not_gt h), if_neg (mul_neg_of_pos_of_neg h hk).not_gt]
    rw [if_neg hk.not_gt] at hΔ
    linarith
  · rw [if_neg (fun h' => (huw.1 h').not_gt h), if_pos (mul_pos h hk)]
    rw [if_pos hk] at hΔ
    linarith

end FloerTheory.NegativeDefinite

end
