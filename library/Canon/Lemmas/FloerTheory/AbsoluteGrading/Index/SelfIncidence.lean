/-
The self-incidence of a triangle through the pairings of the positions of its vertices.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.PathLemma
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Tether

/-!
# The self-incidence through positions

The boundary of a Whitney triangle pairs with a pushed path as the windings at the pushes of its
ends differ.  So the boundary pairs to zero with cycles, and the windings at the pushes of the
first vertex are `d` times that at the basepoint and a pairing with the position of the vertex.
The winding of the self-incidence then is twice `d` times the multiplicity at the basepoint plus
terms at the three vertices, less the pairing of the differences of positions at the two incoming
vertices.

## Main results

* `FloerTheory.AbsoluteGrading.pairing_boundary_eq`: the boundary against a chain.
* `FloerTheory.AbsoluteGrading.winding_eq_of_path`: the winding along paths off the circles.
* `FloerTheory.AbsoluteGrading.selfIncidence_eq_positions`: the identity.
-/

noncomputable section

open Set Metric FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Increment HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily
  SymmetricProductSpace
open scoped Manifold ContDiff Topology Real

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {Φ : ℝ → S → S} {V : S → ℂ}
  {s : ℝ} {W : Set S}

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The opposite time is small as well. -/
theorem isSmallTime_neg (hs : IsSmallTime Φ a b c W s) : IsSmallTime Φ a b c W (-s) := by
  have h : ∀ {A B : Set S}, PushApart Φ A B s → PushApart Φ A B (-s) := fun {A B} h t t' ht ht' =>
    h t t' (by rwa [abs_neg] at ht) (by rwa [abs_neg] at ht')
  exact ⟨neg_ne_zero.2 hs.ne_zero, h hs.first, h hs.second, h hs.third, h hs.points⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The points of `W` are pushed apart from the first family. -/
theorem pushApart_first (hs : IsSmallTime Φ a b c W s) :
    PushApart Φ W (⋃ k, range (a k)) s :=
  fun t t' ht ht' hts h0 p hp q hq => hs.points t t' ht ht' hts h0 p hp q (Or.inl hq)

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The points of `W` are pushed apart from the second family. -/
theorem pushApart_second (hs : IsSmallTime Φ a b c W s) :
    PushApart Φ W (⋃ k, range (b k)) s :=
  fun t t' ht ht' hts h0 p hp q hq => hs.points t t' ht ht' hts h0 p hp q (Or.inr (Or.inl hq))

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The points of `W` are pushed apart from the third family. -/
theorem pushApart_third (hs : IsSmallTime Φ a b c W s) :
    PushApart Φ W (⋃ k, range (c k)) s :=
  fun t t' ht ht' hts h0 p hp q hq => hs.points t t' ht ht' hts h0 p hp q (Or.inr (Or.inr hq))

variable [RiemannSurface S] [Nonempty S]

/-- A path off the circles does not change the winding of a triangle. -/
theorem winding_eq_of_path (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u) {n : S → ℤ}
    (hn : ∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, c k t ≠ w) →
      HasWindingAt w u (n w)) {δ : ℝ → S} (hδ : Continuous δ)
    (hoff : ∀ t, δ t ∉ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k))) :
    n (δ 0) = n (δ 1) := by
  set U : Set S := (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k))
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
    (q := SymmetricProductSpace.mk) (a := a) (b := b) (c := c) hu
  obtain ⟨va, hva⟩ := exists_isBoundaryLift ha (hedge 0 (by omega))
  obtain ⟨vc, hvc⟩ := exists_isBoundaryLift hc (hedge 1 (by omega))
  obtain ⟨vb, hvb⟩ := exists_isBoundaryLift hb (hedge 2 (by omega))
  have hw : ∀ t, HasWindingAt (δ t) u (n (δ t)) := fun t =>
    hn _ (fun k r h => hoff t (Or.inl (mem_iUnion.2 ⟨k, r, h⟩)))
      (fun k r h => hoff t (Or.inr (Or.inl (mem_iUnion.2 ⟨k, r, h⟩))))
      fun k r h => hoff t (Or.inr (Or.inr (mem_iUnion.2 ⟨k, r, h⟩)))
  have hvert : ∀ p, p ∈ points x ∨ p ∈ points y ∨ p ∈ points v → ∀ t, p ≠ δ t := by
    obtain ⟨hfx, hfy, hfv⟩ := diskExtension_vertices hu
    intro p hp t h
    refine hoff t (h ▸ ?_)
    rcases hp with hp | hp | hp
    exacts [mem_circles_of_triangle hu (by simp) (hfx.symm ▸ hp),
      mem_circles_of_triangle hu (by simp) (hfy.symm ▸ hp),
      mem_circles_of_triangle hu (by simp) (hfv.symm ▸ hp)]
  have h := boundary_pairIncrement_eq ha hb hc hu hva hvc hvb hδ (hoff 0) (hoff 1) hvert (hw 0) (hw 1)
  have hzero : ∀ {e : Fin d → Circle → S}, IsCurveFamily e → (∀ k, range (e k) ⊆ U) →
      ∀ k p q, pairIncrement (e k ∘ Circle.exp) δ p q 0 1 = 0 := fun {e} he hsub k p q =>
    pairIncrement_eq_zero ((he.continuous k).comp Circle.exp.continuous) hδ fun r _ heq =>
      hoff r.2 (heq ▸ hsub k (mem_range_self _))
  rw [Finset.sum_eq_zero fun k _ => hzero ha (fun k => (subset_iUnion (fun k => range (a k)) k
      ).trans subset_union_left) k _ _,
    Finset.sum_eq_zero fun k _ => hzero hc (fun k => (subset_iUnion (fun k => range (c k)) k
      ).trans (subset_union_right.trans subset_union_right)) k _ _,
    Finset.sum_eq_zero fun k _ => hzero hb (fun k => (subset_iUnion (fun k => range (b k)) k
      ).trans (subset_union_left.trans subset_union_right)) k _ _] at h
  simp only [add_zero] at h
  have := Int.cast_injective (mul_right_cancel₀ Complex.two_pi_I_ne_zero
    (h.symm.trans (by simp : (0 : ℂ) = ((0 : ℤ) : ℂ) * (2 * π * Complex.I))))
  omega

omit [RiemannSurface S] [Nonempty S] in
/-- The pushes of a point of `W` lie off the circles. -/
theorem push_notMem_circles (hΦ : IsPush Φ V) (hs : IsSmallTime Φ a b c W s) {p : S} (hp : p ∈ W)
    {t : ℝ} (ht : t ≠ 0) (hts : |t| ≤ |s|) :
    Φ t p ∉ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)) :=
  fun h => hs.points.symm.ne hΦ.apply_zero ht hts h hp rfl

/-- The mean of the winding about the two pushes of a point. -/
def pushMean (Φ : ℝ → S → S) (s : ℝ) (n : S → ℤ) (p : S) : ℚ :=
  ((n (Φ s p) + n (Φ (-s) p) : ℤ) : ℚ) / 2

/-- The pushes of a basepoint off the circles do not change the winding. -/
theorem pushMean_basepoint (hΦ : IsPush Φ V) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c)
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u) (hs : IsSmallTime Φ a b c W s) {n : S → ℤ}
    (hn : ∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, c k t ≠ w) →
      HasWindingAt w u (n w)) {z : S} (hzW : z ∈ W)
    (hz : z ∉ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k))) :
    pushMean Φ s n z = n z := by
  have key : ∀ t : ℝ, |t| ≤ |s| → n (Φ t z) = n z := by
    intro t ht
    set δ : ℝ → S := fun r => Φ (max 0 (min 1 r) * t) z with hδ
    have hc' : Continuous δ := hΦ.continuous.comp
      (((continuous_const.max (continuous_const.min continuous_id)).mul continuous_const).prodMk
        continuous_const)
    have h := winding_eq_of_path ha hb hc hu hn hc' fun r => by
      rcases eq_or_ne (max 0 (min 1 r) * t) 0 with h0 | h0
      · simp only [hδ, h0, hΦ.apply_zero]
        exact hz
      · refine push_notMem_circles hΦ hs hzW h0 ?_
        rw [abs_mul, abs_of_nonneg (le_max_left _ _)]
        exact (mul_le_of_le_one_left (abs_nonneg t) (max_le zero_le_one (min_le_left _ _))).trans ht
    simp only [hδ, min_eq_right zero_le_one, max_self, zero_mul, hΦ.apply_zero, min_self,
      max_eq_right zero_le_one, one_mul] at h
    exact h.symm
  rw [pushMean, key s le_rfl, key (-s) (abs_neg s).le]
  push_cast
  exact add_self_div_two _

/-- **The boundary of a triangle against a chain**: minus the boundary of the chain evaluated on
the mean winding about the pushes. -/
theorem pairing_boundary_eq (hΦ : IsPush Φ V) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c)
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u) (hs : IsSmallTime Φ a b c W s)
    (hxW : ∀ p ∈ points x, p ∈ W) (hyW : ∀ p ∈ points y, p ∈ W) (hvW : ∀ p ∈ points v, p ∈ W)
    {va vc vb : Fin d → ℝ → ℝ}
    (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va) (hvc : IsBoundaryLift c u (π / 2) π vc)
    (hvb : IsBoundaryLift b u π (3 * π / 2) vb) {n : S → ℤ}
    (hn : ∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, c k t ≠ w) →
      HasWindingAt w u (n w)) {Q : Chain S} (hQ : IsPushable Φ s W Q) :
    pairing Φ s (arcs a (fun k => va k (-(π / 2))) (fun k => va k (π / 2)) +
        arcs c (fun k => vc k (π / 2)) (fun k => vc k π) +
        arcs b (fun k => vb k π) fun k => vb k (3 * π / 2)) Q =
      -chainBoundary (pushMean Φ s n) Q := by
  rw [← LinearMap.neg_apply]
  refine linearMap_apply_eq fun δ hδ => ?_
  obtain ⟨hfx, hfy, hfv⟩ := diskExtension_vertices hu
  have hπ := Real.pi_pos
  -- one push
  have one : ∀ t : ℝ, IsSmallTime Φ a b c W t → IsPushablePath Φ t W δ →
      ∑ k, crossCount (Φ t) (arc (a k) (va k (-(π / 2))) (va k (π / 2))) δ +
        ∑ k, crossCount (Φ t) (arc (c k) (vc k (π / 2)) (vc k π)) δ +
        ∑ k, crossCount (Φ t) (arc (b k) (vb k π) (vb k (3 * π / 2))) δ =
      n (Φ t (δ 0)) - n (Φ t (δ 1)) := by
    intro t ht hδt
    have hc' : Continuous (Φ t ∘ δ) := (continuous_push hΦ t).comp hδt.continuous
    have hoff : ∀ {p : S}, p ∈ W →
        Φ t p ∉ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)) := fun hp =>
      push_notMem_circles hΦ ht hp ht.ne_zero le_rfl
    have hw : ∀ {p : S}, p ∈ W → HasWindingAt (Φ t p) u (n (Φ t p)) := fun hp =>
      hn _ (fun k r h => hoff hp (Or.inl (mem_iUnion.2 ⟨k, r, h⟩)))
        (fun k r h => hoff hp (Or.inr (Or.inl (mem_iUnion.2 ⟨k, r, h⟩))))
        fun k r h => hoff hp (Or.inr (Or.inr (mem_iUnion.2 ⟨k, r, h⟩)))
    have hvert : ∀ p, p ∈ points x ∨ p ∈ points y ∨ p ∈ points v → ∀ r, p ≠ (Φ t ∘ δ) r :=
      fun p hp r => hδt.apart.ne hΦ.apply_zero ht.ne_zero le_rfl
        (hp.elim (hxW p) fun h => h.elim (hyW p) (hvW p)) (mem_range_self r)
    have h := boundary_pairIncrement_eq ha hb hc hu hva hvc hvb hc' (hoff hδt.start_mem)
      (hoff hδt.end_mem) hvert (hw hδt.start_mem) (hw hδt.end_mem)
    have edge : ∀ {e : Fin d → Circle → S} {p r : ℝ} {w : Fin d → ℝ → ℝ},
        IsCurveFamily e → PushApart Φ W (⋃ k, range (e k)) t → p ≤ r → IsBoundaryLift e u p r w →
        (∀ o ∈ points (diskExtension u (Complex.exp (p * Complex.I))), o ∈ W) →
        (∀ o ∈ points (diskExtension u (Complex.exp (r * Complex.I))), o ∈ W) → ∀ k,
        pairIncrement (e k ∘ Circle.exp) (Φ t ∘ δ) (w k p) (w k r) 0 1 =
          (crossCount (Φ t) (arc (e k) (w k p) (w k r)) δ : ℂ) * (2 * π * Complex.I) := by
      intro e p r w he hW hpr hw₁ hp hr k
      obtain ⟨hpk, hrk⟩ := ends_mem_of_isBoundaryLift hpr hw₁ rfl rfl hp hr k
      have hWk : PushApart Φ W (range (e k)) t := fun r₁ r₂ h₁ h₂ h₃ h₄ o ho o' ho' =>
        hW r₁ r₂ h₁ h₂ h₃ h₄ o ho o' (mem_iUnion.2 ⟨k, ho'⟩)
      have hγ := isPushablePath_arc (he.continuous k) hWk hpk hrk
      rw [crossCount_mul (continuous_push hΦ t) hγ.continuous hδt.continuous
          (endsApart_push hΦ ht.ne_zero hγ hδt),
        pairIncrement_arc_left (he.continuous k) hc'
          (fun o => ⟨hWk.symm.ne hΦ.apply_zero ht.ne_zero le_rfl (mem_range_self o) hδt.start_mem,
            hWk.symm.ne hΦ.apply_zero ht.ne_zero le_rfl (mem_range_self o) hδt.end_mem⟩)
          fun o => ⟨hδt.apart.ne hΦ.apply_zero ht.ne_zero le_rfl hpk (mem_range_self o),
            hδt.apart.ne hΦ.apply_zero ht.ne_zero le_rfl hrk (mem_range_self o)⟩]
    have ex : diskExtension u (Complex.exp ((-(π / 2) : ℝ) * Complex.I)) = x :=
      (congrArg (diskExtension u) exp_neg_pi_div_two_mul_I).trans hfx
    have ev : diskExtension u (Complex.exp ((π / 2 : ℝ) * Complex.I)) = v :=
      (congrArg (diskExtension u) exp_pi_div_two_mul_I').trans hfv
    have ey : diskExtension u (Complex.exp ((π : ℝ) * Complex.I)) = y :=
      (congrArg (diskExtension u) Complex.exp_pi_mul_I).trans hfy
    have ex' : diskExtension u (Complex.exp ((3 * π / 2 : ℝ) * Complex.I)) = x :=
      (congrArg (diskExtension u) exp_three_pi_div_two_mul_I).trans hfx
    simp only [edge ha (pushApart_first ht) (neg_le_self (div_nonneg hπ.le zero_le_two)) hva
        (ex ▸ hxW) (ev ▸ hvW),
      edge hc (pushApart_third ht) (half_le_self hπ.le) hvc (ev ▸ hvW) (ey ▸ hyW),
      edge hb (pushApart_second ht) (by linarith) hvb (ey ▸ hyW) (ex' ▸ hxW),
      ← Finset.sum_mul, ← add_mul] at h
    exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero h
  have e₁ := one s hs (hQ δ hδ)
  have e₂ := one (-s) (isSmallTime_neg hs) (hQ δ hδ).neg
  simp only [map_add, LinearMap.add_apply, arcs, map_sum, LinearMap.coe_sum, Finset.sum_apply,
    pairing_single_single, one_mul, LinearMap.neg_apply, chainBoundary_single, pairWeight,
    pushMean]
  have e₁' := congrArg (Int.cast : ℤ → ℚ) e₁
  have e₂' := congrArg (Int.cast : ℤ → ℚ) e₂
  push_cast at e₁' e₂' ⊢
  simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  linear_combination e₁' / 2 + e₂' / 2

/-- A box of arcs is the sum of their crossing counts. -/
theorem pushBox_eq_crossCount (hΦ : IsPush Φ V) (hs : s ≠ 0) {e e' : Fin d → Circle → S}
    (he : ∀ k, Continuous (e k)) (he' : ∀ k, Continuous (e' k))
    (hW : PushApart Φ W (⋃ k, range (e k)) s) (hW' : PushApart Φ W (⋃ k, range (e' k)) s)
    {p q r w : Fin d → ℝ} (hp : ∀ k, e k (Circle.exp (p k)) ∈ W)
    (hq : ∀ k, e k (Circle.exp (q k)) ∈ W) (hr : ∀ k, e' k (Circle.exp (r k)) ∈ W)
    (hw : ∀ k, e' k (Circle.exp (w k)) ∈ W) :
    pushBox (Φ s) e e' p q r w =
      ((∑ k, ∑ l, crossCount (Φ s) (arc (e k) (p k) (q k)) (arc (e' l) (r l) (w l)) : ℤ) : ℂ) *
        (2 * π * Complex.I) := by
  push_cast
  rw [pushBox, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hWk : PushApart Φ W (range (e k)) s := fun t t' ht ht' hts h0 o ho o' ho' =>
    hW t t' ht ht' hts h0 o ho o' (mem_iUnion.2 ⟨k, ho'⟩)
  have hWl : PushApart Φ W (range (e' l)) s := fun t t' ht ht' hts h0 o ho o' ho' =>
    hW' t t' ht ht' hts h0 o ho o' (mem_iUnion.2 ⟨l, ho'⟩)
  have hγ := isPushablePath_arc (he k) hWk (hp k) (hq k)
  have hδ := isPushablePath_arc (he' l) hWl (hr l) (hw l)
  rw [crossCount_mul (continuous_push hΦ s) hγ.continuous hδ.continuous
    (endsApart_push hΦ hs hγ hδ)]
  have h := pairIncrement_comp (γ := e k ∘ Circle.exp) (δ := (Φ s ∘ e' l) ∘ Circle.exp) (a := 0)
    (b := 1) (c := 0) (d' := 1) ((he k).comp Circle.exp.continuous)
    (((continuous_push hΦ s).comp (he' l)).comp Circle.exp.continuous)
    (α := fun t => p k + t * (q k - p k)) (β := fun t => r l + t * (w l - r l)) (by fun_prop)
    (by fun_prop)
    (fun o => by
      simp only [Function.comp_apply, zero_mul, add_zero, one_mul, add_sub_cancel]
      exact ⟨hWk.symm.ne hΦ.apply_zero hs le_rfl (mem_range_self _) (hr l),
        hWk.symm.ne hΦ.apply_zero hs le_rfl (mem_range_self _) (hw l)⟩)
    fun o => by
      simp only [Function.comp_apply, zero_mul, add_zero, one_mul, add_sub_cancel]
      exact ⟨hWl.ne hΦ.apply_zero hs le_rfl (hp k) (mem_range_self _),
        hWl.ne hΦ.apply_zero hs le_rfl (hq k) (mem_range_self _)⟩
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at h
  exact h.symm

omit [RiemannSurface S] [Nonempty S] in
/-- The pairing of two chains of arcs. -/
theorem pairing_arcs_arcs (e e' : Fin d → Circle → S) (p q r w : Fin d → ℝ) :
    pairing Φ s (arcs e p q) (arcs e' r w) =
      ((∑ k, ∑ l, crossCount (Φ s) (arc (e k) (p k) (q k)) (arc (e' l) (r l) (w l)) +
        ∑ k, ∑ l, crossCount (Φ (-s)) (arc (e k) (p k) (q k)) (arc (e' l) (r l) (w l)) : ℤ) : ℚ)
          / 2 := by
  simp only [arcs, map_sum, LinearMap.coe_sum, Finset.sum_apply, pairing_single_single,
    pairWeight, one_mul, Int.cast_add, Int.cast_sum, add_div, Finset.sum_div,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]

/-- **The winding of the self-incidence through positions.** -/
theorem selfIncidence_eq_positions (hΦ : IsPush Φ V) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hVa : ∀ k t, V (a k t) ≠ 0) (hVb : ∀ k t, V (b k t) ≠ 0)
    (hVc : ∀ k t, V (c k t) ≠ 0)
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u)
    (hs : IsSmallTime Φ a b c W s) (hxW : ∀ p ∈ points x, p ∈ W) (hyW : ∀ p ∈ points y, p ∈ W)
    (hvW : ∀ p ∈ points v, p ∈ W) {z : S} (hzW : z ∈ W)
    (hz : z ∉ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)))
    {τa τb τc : Tether S d} (hτa : IsTether Φ s W a z τa) (hτb : IsTether Φ s W b z τb)
    (hτc : IsTether Φ s W c z τc) {va vc vb : Fin d → ℝ → ℝ}
    (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va) (hvc : IsBoundaryLift c u (π / 2) π vc)
    (hvb : IsBoundaryLift b u π (3 * π / 2) vb) {n : S → ℤ}
    (hn : ∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, c k t ≠ w) →
      HasWindingAt w u (n w))
    {FR : ℂ → ℂ} (hFR : IsGlued (closedBall 0 1) (diskExtension u) (diskExtension u)
      (fun φ z => selfIncidence V φ.1 (diskExtension u z)) FR) {nR : ℤ}
    (hnR : HasWinding FR nR)
    {ax av cv cy bY bx : Fin d → ℝ} (hax : ax = fun k => va k (-(π / 2)))
    (hav : av = fun k => va k (π / 2)) (hcv : cv = fun k => vc k (π / 2))
    (hcy : cy = fun k => vc k π) (hbY : bY = fun k => vb k π)
    (hbx : bx = fun k => vb k (3 * π / 2)) :
    (nR : ℚ) = 2 * d * n z + pairing Φ s (position τa a ax) (position τb b bx) +
        pairing Φ s (position τb b bY) (position τc c cy) -
        pairing Φ s (position τa a av) (position τc c cv) +
        (tetherShift Φ s τb b bx - tetherShift Φ s τa a ax) +
        (tetherShift Φ s τc c cy - tetherShift Φ s τb b bY) -
        (tetherShift Φ s τc c cv - tetherShift Φ s τa a av) -
        pairing Φ s (position τa a ax - position τb b bx) (position τb b bY - position τc c cy) ∧
      ∀ Q : Chain S, IsPushable Φ s W Q → (∀ f, chainBoundary f Q = 0) →
        pairing Φ s ((position τa a ax - position τb b bx) +
          (position τb b bY - position τc c cy) - (position τa a av - position τc c cv)) Q = 0 := by
  have hs0 := hs.ne_zero
  have hπ := Real.pi_pos
  obtain ⟨hfx, hfy, hfv⟩ := diskExtension_vertices hu
  obtain ⟨px, hpx⟩ := mk_surjective x
  -- the ends of the lifts
  have ea := ends_mem_of_isBoundaryLift (neg_le_self (div_nonneg hπ.le zero_le_two)) hva
    ((congrArg (diskExtension u) exp_neg_pi_div_two_mul_I).trans hfx)
    ((congrArg (diskExtension u) exp_pi_div_two_mul_I').trans hfv) hxW hvW
  have ec := ends_mem_of_isBoundaryLift (half_le_self hπ.le) hvc
    ((congrArg (diskExtension u) exp_pi_div_two_mul_I').trans hfv)
    ((congrArg (diskExtension u) Complex.exp_pi_mul_I).trans hfy) hvW hyW
  have eb := ends_mem_of_isBoundaryLift (by linarith) hvb
    ((congrArg (diskExtension u) Complex.exp_pi_mul_I).trans hfy)
    ((congrArg (diskExtension u) exp_three_pi_div_two_mul_I).trans hfx) hyW hxW
  have mkx : mk (fun k => a k (Circle.exp (ax k))) = x := by
    rw [hax, hva.2 _ (left_mem_Icc.2 (neg_le_self (div_nonneg hπ.le zero_le_two)))]
    exact (congrArg (diskExtension u) exp_neg_pi_div_two_mul_I).trans hfx
  have mkx' : mk (fun k => b k (Circle.exp (bx k))) = x := by
    rw [hbx, hvb.2 _ (right_mem_Icc.2 (by linarith))]
    exact (congrArg (diskExtension u) exp_three_pi_div_two_mul_I).trans hfx
  have mky : mk (fun k => c k (Circle.exp (cy k))) = y := by
    rw [hcy, hvc.2 _ (right_mem_Icc.2 (half_le_self hπ.le))]
    exact (congrArg (diskExtension u) Complex.exp_pi_mul_I).trans hfy
  have mky' : mk (fun k => b k (Circle.exp (bY k))) = y := by
    rw [hbY, hvb.2 _ (left_mem_Icc.2 (by linarith))]
    exact (congrArg (diskExtension u) Complex.exp_pi_mul_I).trans hfy
  have mkv : mk (fun k => a k (Circle.exp (av k))) = v := by
    rw [hav, hva.2 _ (right_mem_Icc.2 (neg_le_self (div_nonneg hπ.le zero_le_two)))]
    exact (congrArg (diskExtension u) exp_pi_div_two_mul_I').trans hfv
  have mkv' : mk (fun k => c k (Circle.exp (cv k))) = v := by
    rw [hcv, hvc.2 _ (left_mem_Icc.2 (half_le_self hπ.le))]
    exact (congrArg (diskExtension u) exp_pi_div_two_mul_I').trans hfv
  have hWa := pushApart_first hs
  have hWb := pushApart_second hs
  have hWc := pushApart_third hs
  have eax : ∀ k, a k (Circle.exp (ax k)) ∈ W := fun k => hax ▸ (ea k).1
  have eav : ∀ k, a k (Circle.exp (av k)) ∈ W := fun k => hav ▸ (ea k).2
  have ecv : ∀ k, c k (Circle.exp (cv k)) ∈ W := fun k => hcv ▸ (ec k).1
  have ecy : ∀ k, c k (Circle.exp (cy k)) ∈ W := fun k => hcy ▸ (ec k).2
  have eby : ∀ k, b k (Circle.exp (bY k)) ∈ W := fun k => hbY ▸ (eb k).1
  have ebx : ∀ k, b k (Circle.exp (bx k)) ∈ W := fun k => hbx ▸ (eb k).2
  have P₁ := hτa.isPushable_position ha.continuous hWa eax
  have P₂ := hτa.isPushable_position ha.continuous hWa eav
  have P₃ := hτc.isPushable_position hc.continuous hWc ecv
  have P₄ := hτc.isPushable_position hc.continuous hWc ecy
  have P₅ := hτb.isPushable_position hb.continuous hWb eby
  have P₆ := hτb.isPushable_position hb.continuous hWb ebx
  -- the boundary
  set D : Chain S := (position τa a av - position τa a ax) +
    (position τc c cy - position τc c cv) + (position τb b bx - position τb b bY) with hD
  have hbd : ∀ Q, IsPushable Φ s W Q →
      pairing Φ s D Q = -chainBoundary (pushMean Φ s n) Q := fun Q hQ => by
    rw [← pairing_boundary_eq hΦ ha hb hc hu hs hxW hyW hvW hva hvc hvb hn hQ, hD]
    simp only [map_add, LinearMap.add_apply, ← hax, ← hav, ← hcv, ← hcy, ← hbY, ← hbx,
      pairing_arcs_eq_sub hΦ hs0 ha.continuous hWa hτa eax eav hQ,
      pairing_arcs_eq_sub hΦ hs0 hc.continuous hWc hτc ecv ecy hQ,
      pairing_arcs_eq_sub hΦ hs0 hb.continuous hWb hτb eby ebx hQ]
  have cyc : ∀ {g g' : Fin d → Circle → S} {τ τ' : Tether S d} {θ θ' : Fin d → ℝ},
      IsTether Φ s W g z τ → IsTether Φ s W g' z τ' →
      mk (fun k => g k (Circle.exp (θ k))) = mk (fun k => g' k (Circle.exp (θ' k))) →
      ∀ f, chainBoundary f (position τ g θ - position τ' g' θ') = 0 := fun h h' hm f => by
    rw [map_sub, h.chainBoundary_position, h'.chainBoundary_position, sum_eq_of_mk_eq f hm,
      sub_self]
  refine ⟨?_, fun Q hQ hQ0 => ?_⟩
  · -- the windings at the pushes of the first vertex
    have hN : ((∑ k, n (Φ s (px k)) + ∑ k, n (Φ (-s) (px k)) : ℤ) : ℚ) =
        2 * d * n z - 2 * pairing Φ s D (position τa a ax) := by
      rw [hbd _ P₁, hτa.chainBoundary_position,
        sum_eq_of_mk_eq (pushMean Φ s n) (mkx.trans hpx.symm),
        pushMean_basepoint hΦ ha hb hc hu hs hn hzW hz]
      simp only [pushMean, ← Finset.sum_div]
      push_cast
      rw [Finset.sum_add_distrib]
      ring
    have hneg := isSmallTime_neg hs
    have box : ∀ t : ℝ, IsSmallTime Φ a b c W t →
        (nR : ℤ) = (∑ k, n (Φ t (px k)) + ∑ k, n (Φ (-t) (px k))) -
          ((∑ k, ∑ l, crossCount (Φ t) (arc (c k) (cv k) (cy k)) (arc (a l) (ax l) (av l))) +
            (∑ k, ∑ l, crossCount (Φ t) (arc (b k) (bY k) (bx k)) (arc (a l) (ax l) (av l))) +
            ∑ k, ∑ l, crossCount (Φ t) (arc (b k) (bY k) (bx k)) (arc (c l) (cv l) (cy l))) := by
      intro t ht
      have h := selfIncidence_winding_eq hΦ ha hb hc hVa hVb hVc hu ht hxW hyW hvW hpx hva hvc
        hvb hn hFR hnR
      rw [← hax, ← hav, ← hcv, ← hcy, ← hbY, ← hbx,
        pushBox_eq_crossCount hΦ ht.ne_zero hc.continuous ha.continuous (pushApart_third ht)
          (pushApart_first ht) ecv ecy eax eav,
        pushBox_eq_crossCount hΦ ht.ne_zero hb.continuous ha.continuous (pushApart_second ht)
          (pushApart_first ht) eby ebx eax eav,
        pushBox_eq_crossCount hΦ ht.ne_zero hb.continuous hc.continuous (pushApart_second ht)
          (pushApart_third ht) eby ebx ecv ecy, ← add_mul, ← add_mul, ← sub_mul] at h
      exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero h
    have b₁ := congrArg (Int.cast : ℤ → ℚ) (box s hs)
    have b₂ := congrArg (Int.cast : ℤ → ℚ) (box (-s) hneg)
    rw [neg_neg] at b₂
    have c₁ := pairing_arcs_arcs (Φ := Φ) (s := s) c a cv cy ax av
    have c₂ := pairing_arcs_arcs (Φ := Φ) (s := s) b a bY bx ax av
    have c₃ := pairing_arcs_arcs (Φ := Φ) (s := s) b c bY bx cv cy
    have hCA : ∀ {g g' : Fin d → Circle → S} {τ τ' : Tether S d} {p q p' q' : Fin d → ℝ},
        IsCurveFamily g → IsCurveFamily g' → PushApart Φ W (⋃ k, range (g k)) s →
        PushApart Φ W (⋃ k, range (g' k)) s → IsTether Φ s W g z τ → IsTether Φ s W g' z τ' →
        (∀ k, g k (Circle.exp (p k)) ∈ W) → (∀ k, g k (Circle.exp (q k)) ∈ W) →
        (∀ k, g' k (Circle.exp (p' k)) ∈ W) → (∀ k, g' k (Circle.exp (q' k)) ∈ W) →
        pairing Φ s (arcs g p q) (arcs g' p' q') = pairing Φ s
          (position τ g q - position τ g p) (position τ' g' q' - position τ' g' p') := by
      intro g g' τ τ' p q p' q' hg hg' hW hW' h h' hp hq hp' hq'
      have hA := isPushable_arcs hg'.continuous hW' hp' hq'
      have hB := (h.isPushable_position hg.continuous hW hq).sub
        (h.isPushable_position hg.continuous hW hp)
      have hC := (h'.isPushable_position hg'.continuous hW' hq').sub
        (h'.isPushable_position hg'.continuous hW' hp')
      rw [pairing_arcs_eq_sub hΦ hs0 hg.continuous hW h hp hq hA, pairing_swap hΦ hs0 hB hA,
        pairing_arcs_eq_sub hΦ hs0 hg'.continuous hW' h' hp' hq' hB, pairing_swap hΦ hs0 hC hB,
        neg_neg]
    rw [hCA hc ha hWc hWa hτc hτa ecv ecy eax eav] at c₁
    rw [hCA hb ha hWb hWa hτb hτa eby ebx eax eav] at c₂
    rw [hCA hb hc hWb hWc hτb hτc eby ebx ecv ecy] at c₃
    have Z₁ := hbd _ (P₁.sub P₆)
    have Z₂ := hbd _ (P₅.sub P₄)
    have Z₃ := hbd _ (P₂.sub P₃)
    rw [cyc hτa hτb (mkx.trans mkx'.symm)] at Z₁
    rw [cyc hτb hτc (mky'.trans mky.symm)] at Z₂
    rw [cyc hτa hτc (mkv.trans mkv'.symm)] at Z₃
    have f₁ : pairing Φ s (position τa a ax) (position τa a av) =
        tetherShift Φ s τa a av - tetherShift Φ s τa a ax :=
      pairing_position_position hΦ hs0 ha.continuous hWa hs.first hτa eax
    have f₂ : pairing Φ s (position τc c cv) (position τc c cy) =
        tetherShift Φ s τc c cy - tetherShift Φ s τc c cv :=
      pairing_position_position hΦ hs0 hc.continuous hWc hs.third hτc ecv
    have f₃ : pairing Φ s (position τb b bY) (position τb b bx) =
        tetherShift Φ s τb b bx - tetherShift Φ s τb b bY :=
      pairing_position_position hΦ hs0 hb.continuous hWb hs.second hτb eby
    push_cast at b₁ b₂ c₁ c₂ c₃ hN
    simp only [hD, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at hN c₁ c₂ c₃ Z₁ Z₂ Z₃ ⊢
    linarith [pairing_self hΦ hs0 P₁, pairing_self hΦ hs0 P₂, pairing_self hΦ hs0 P₃,
      pairing_self hΦ hs0 P₄, pairing_self hΦ hs0 P₅, pairing_self hΦ hs0 P₆,
      pairing_swap hΦ hs0 P₁ P₂, pairing_swap hΦ hs0 P₁ P₃, pairing_swap hΦ hs0 P₁ P₄,
      pairing_swap hΦ hs0 P₁ P₅, pairing_swap hΦ hs0 P₁ P₆, pairing_swap hΦ hs0 P₂ P₃,
      pairing_swap hΦ hs0 P₂ P₄, pairing_swap hΦ hs0 P₂ P₅, pairing_swap hΦ hs0 P₂ P₆,
      pairing_swap hΦ hs0 P₃ P₄, pairing_swap hΦ hs0 P₃ P₅, pairing_swap hΦ hs0 P₃ P₆,
      pairing_swap hΦ hs0 P₄ P₅, pairing_swap hΦ hs0 P₄ P₆, pairing_swap hΦ hs0 P₅ P₆]
  · rw [show position τa a ax - position τb b bx + (position τb b bY - position τc c cy) -
      (position τa a av - position τc c cv) = -D by rw [hD]; abel, map_neg, LinearMap.neg_apply,
      hbd Q hQ, hQ0, neg_zero, neg_zero]

end FloerTheory.AbsoluteGrading
