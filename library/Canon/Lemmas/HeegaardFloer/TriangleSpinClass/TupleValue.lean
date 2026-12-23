/-
The first Chern class of a triangle from the turns against the fields of its first edge.
-/
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.EdgeFormula
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.EulerTerm
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.TurnChange
import Canon.Lemmas.FurtherNotions.TriangleChern.ChernPairing

/-!
# The first Chern class of a triangle from the turns against the fields of its first edge

The turns of the second and of the third family against the fields of the tuples of the first edge
of a triangle, at the two ends of the edge, give the value of the first Chern class of the triangle
on a triply periodic domain.

## Main results

* `FloerAnalysis.TriangleSpinClass.exists_isPushedTurn`: the turns along a curve off the poles.
* `FloerAnalysis.TriangleSpinClass.IsTupleField.eq_sum_of_hasTriangleChernPairing`: the value.
-/

open Set Filter HeegaardFloer PoleDegree FurtherNotions.TriangleChern
open FloerAnalysis.IND FloerAnalysis.TransverseField
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} [RiemannSurface S]

/-- Along a closed curve off the zeros and poles of two fields one turns a number of times against
the other. -/
theorem exists_isPushedTurn {V : S → ℂ} (hV : IsContinuousField V) {Φ : ℝ → S → S} (hΦ : IsPush Φ V)
    {Y : S → ℂ} {Q : Set S} (hQ : IsClosed Q)
    (hY : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (component Y φ) (φ.source \ Q))
    (hY0 : ∀ p ∉ Q, Y p ≠ 0) {γ : Circle → S} (hγ : Continuous γ) (hγQ : ∀ u, γ u ∉ Q)
    (hγV : ∀ u, V (γ u) ≠ 0) : ∃ n, IsPushedTurn V Φ Y γ n := by
  have hO : IsOpen ({p | V p ≠ 0} ∩ Qᶜ) := (isOpen_setOf_ne_zero hV).inter hQ.isOpen_compl
  have hc : Continuous fun z : ℝ × Circle => Φ z.1 (γ z.2) :=
    hΦ.continuous.comp (continuous_fst.prodMk (hγ.comp continuous_snd))
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ u ∈ (univ : Set Circle), Φ t (γ u) ∈ {p | V p ≠ 0} ∩ Qᶜ :=
    isCompact_univ.eventually_forall_of_forall_eventually fun u _ =>
      (hO.preimage hc).mem_nhds (x := (0, u))
        (by rw [mem_preimage, hΦ.apply_zero]; exact ⟨hγV u, hγQ u⟩)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hev
  have hdiv := continuousOn_div_field hV hY hY0
  have hper : ∀ r : ℝ, Function.Periodic (fun θ : ℝ =>
      V (Φ r (γ (Circle.exp θ))) / Y (Φ r (γ (Circle.exp θ)))) (2 * π) := fun r θ => by
    simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hmem : ∀ r, |r| < ε → ∀ u, V (Φ r (γ u)) ≠ 0 ∧ Φ r (γ u) ∉ Q := fun r hr u =>
    h (y := r) (by simpa using hr) u trivial
  obtain ⟨n, hn⟩ := SpinClass.exists_winds (g := fun θ : ℝ => V (Φ 0 (γ (Circle.exp θ))) /
    Y (Φ 0 (γ (Circle.exp θ)))) (hdiv.comp_continuous (hc.comp (f := fun θ : ℝ => ((0 : ℝ),
      Circle.exp θ)) (by fun_prop)) fun θ => (hmem 0 (by simpa using hε) _).2)
    (fun θ => div_ne_zero (hmem 0 (by simpa using hε) _).1 (hY0 _ (hmem 0 (by simpa using hε) _).2))
    (hper 0)
  refine ⟨n, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hr' : ∀ τ ∈ Icc (0 : ℝ) 1, |τ * r| < ε := fun τ hτ => by
    rw [abs_of_nonneg (mul_nonneg hτ.1 hr.1.le)]
    exact (mul_le_of_le_one_left hr.1.le hτ.2).trans_lt hr.2
  have key := SpinClass.winds_of_homotopy (G := fun τ θ => V (Φ (τ * r) (γ (Circle.exp θ))) /
    Y (Φ (τ * r) (γ (Circle.exp θ)))) (n := n)
    (hdiv.comp (hc.comp (f := fun z : ℝ × ℝ => (z.1 * r, Circle.exp z.2))
      (by fun_prop)).continuousOn fun z hz => (hmem _ (hr' _ hz.1) _).2)
    (fun τ hτ θ => div_ne_zero (hmem _ (hr' τ hτ) _).1 (hY0 _ (hmem _ (hr' τ hτ) _).2))
    (fun τ _ => hper _) (by simpa using hn)
  simpa using key

variable [Nonempty S]

/-- **The first Chern class of a triangle from the turns against the fields of its first edge.**
For the fields `Y t` of the tuples of the first edge of a triangle, let the second family turn `β`
times at the start of the edge and the third family `γ` times at its end, both pushed to the left.
Then the value of the class of the triangle on a triply periodic domain is the sum of the jumps
times these numbers increased by one. -/
theorem IsTupleField.eq_sum_of_hasTriangleChernPairing {a b c : Fin d → Circle → S} {z : S}
    (h : IsPointedTriple a b c z) {V : S → ℂ} (hV : IsContinuousField V)
    (hPa : PointsTo a (fun _ => 1) V) (hPb : PointsTo b (fun _ => 1) V)
    (hPc : PointsTo c (fun _ => 1) V) {Φ : ℝ → S → S} (hΦ : IsPush Φ V)
    {x y v : SymmetricProductSpace S d}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    {va : Fin d → ℝ → ℝ} (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va) {Y : ℝ → S → ℂ}
    (hY : IsTupleField V Φ a z (fun t k => a k (Circle.exp (va k (π * t - π / 2)))) Y)
    {β γ : Fin d → ℤ} (hβ : ∀ k, IsPushedTurn V Φ (Y 0) (b k) (β k))
    (hγ : ∀ k, IsPushedTurn V Φ (Y 1) (c k) (γ k)) {P : S → ℤ} {ja jb jc : Fin d → ℤ}
    (hP : HasPeriodicBoundary a b c z P ja jb jc) {l : ℤ}
    (hl : HasTriangleChernPairing z (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a))
      (torus (range ∘ b)) (torus (range ∘ c)) x y v) P l) :
    l = ∑ k, jb k * (β k + 1) + ∑ k, jc k * (γ k + 1) := by
  have ha := h.2.1.isCurveFamily
  have hb := h.2.2.1.isCurveFamily
  have hc := h.2.2.2.1.isCurveFamily
  have hcompact : CompactSpace S := h.1.compactSpace
  obtain ⟨-, σ, Z, sgn, -, -, -, -, hσ, hzero, hsgn, hZoff⟩ := exists_field_section h
  -- the tuple
  set q : ℝ → Fin d → S := fun t k => a k (Circle.exp (va k (π * t - π / 2))) with hq
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hqi : ∀ t, Function.Injective (q t) := fun t i j hij => by
    by_contra hne
    exact Set.disjoint_left.1 (ha.disjoint hne) (mem_range_self _) ⟨_, hij.symm⟩
  have hqc : ∀ k, ContinuousOn (fun t => q t k) (Icc 0 1) := fun k =>
    ((ha.continuous k).comp Circle.exp.continuous).comp_continuousOn ((hva.1 k).comp (by fun_prop)
      fun t ht => ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩)
  have hqz : ∀ t k, q t k ≠ z := fun t k e => h.2.1.2.2.2 (mem_iUnion.2 ⟨k, _, e⟩)
  have hcz : ∀ k u, c k u ≠ z := fun k u e => h.2.2.2.1.2.2.2 (mem_iUnion.2 ⟨k, u, e⟩)
  have hYc : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (component (Y 0) φ) (φ.source \ insert z (range (q 0))) := fun φ hφ =>
    (hY.continuousOn φ hφ).comp (f := fun p => ((0 : ℝ), p)) (by fun_prop) fun p hp =>
      ⟨h0, hp.1, hp.2⟩
  have hcq : ∀ k u, c k u ∉ insert z (range (q 0)) := by
    obtain ⟨⟨hxa, hxb⟩, -⟩ := mem_torus_of_isWhitneyTriangle hu
    rintro k u (e | ⟨i, e⟩)
    · exact hcz k u e
    · refine ne_of_mem_points h hxa hxb (q 0 i) ?_ k u e.symm
      have e' := hva.2 _ (left_mem_Icc.2 (by linarith [Real.pi_pos]))
      rw [ModelDisk.exp_neg_pi_div_two_mul_I, (diskExtension_vertices hu).1] at e'
      rw [← e']
      exact SymmetricProductSpace.mem_points_mk.2 ⟨i, by simp [hq]⟩
  -- the turns of the third family at the start of the edge
  choose n hn using fun k => exists_isPushedTurn hV hΦ ((finite_range (q 0)).insert z).isClosed hYc
    (hY.ne_zero 0 h0) (hc.continuous k) (hcq k) fun u => hPc.ne_zero k u
  have e₁ := fun k =>
    hY.eventually_turn_sub_eq hV hΦ hqc (fun t _ => hqi t) hc hPc hcz (hn k) (hγ k)
  have e₂ := eventually_eulerValue_eq h hV hPa hPb hPc hΦ hσ hzero hsgn hZoff (hqi 0) (hqz 0) hYc
    (hY.ne_zero 0 h0) (hY.winds 0 h0) (hY.isPushedTurn 0 h0) hβ hn hP
  obtain ⟨s, ⟨s₁, s₂⟩, s₃⟩ := (((eventually_all.2 e₁).and e₂).and
    (eventually_chern_eq_passNumber h hV hPa hPb hPc hΦ hσ hzero hsgn hZoff hu hva)).exists
  have key := s₃ P ja jb jc hP l hl
  have hq0 : ∀ k, a k (Circle.exp (va k (-(π / 2)))) = q 0 k := fun k => by simp [hq]
  have s₄ : ∀ k, 2 * passNumber (fun t => SymmetricProductSpace.mk fun l =>
      a l (Circle.exp (va l (π * t - π / 2)))) (fun _ => loopAt (Φ s ∘ c k) 0) = γ k - n k :=
    fun k => (s₁ k).symm
  simp only [hq0, s₄] at key
  rw [s₂, ← add_mul, ← Int.cast_add] at key
  have key' := Int.cast_injective (mul_right_cancel₀ Complex.two_pi_I_ne_zero key)
  simp only [mul_add, mul_sub, mul_one, mul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib] at key' ⊢
  linarith

end FloerAnalysis.TriangleSpinClass

end
