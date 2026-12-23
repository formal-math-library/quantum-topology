/-
Contact diagrams are admissible.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.LoopIndex
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FurtherProofs.ContactClass.ContactPage
import Canon.Lemmas.FurtherProofs.ContactClass.PeriodicJumps

/-!
# Contact diagrams are admissible

At the middle of a strip of a page the region of the basepoint is on the right of the lower circle
before the crossing and on its left after it.  So a periodic domain without negative
multiplicities that avoids the basepoint vanishes there, and does not jump across the two circles.
If this holds for all lower circles the domain is zero: no winding of the arcs is needed.

## Main results

* `FurtherProofs.ContactClass.IsPage.eventually_eq_zero`: such a domain vanishes at the middle of
  a strip of a page.
* `FurtherProofs.ContactClass.isAdmissible_of_jump_eq_zero`: a diagram is admissible if no such
  domain jumps across a lower circle.
* `FurtherProofs.ContactClass.isAdmissible_of_isPage`: a diagram whose page meets every circle
  is admissible.
* `FurtherProofs.ContactClass.isAdmissible_of_isContactDiagram`: so is a contact diagram.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S}

omit [RiemannSurface S] in
/-- The middle of a strip of a page is a crossing of its two circles. -/
theorem IsPage.apply_half_mem {z : S} {J : Set (Fin d)} {Q : Set S} {G : Fin d → ℂ → S}
    (h : IsPage (range ∘ a) (range ∘ b) z J Q G) {i : Fin d} (hi : i ∈ J) :
    G i (1 / 2) ∈ range (a i) ∩ range (b i) := by
  have hhalf : (1 / 2 : ℂ) ∈ openStrip := by norm_num [openStrip]
  have hhalf' := openStrip_subset_closedStrip hhalf
  have hQ : G i (1 / 2) ∈ Q := (h.mem_iff i hi _ hhalf').2 hhalf.1
  exact ⟨((h.lower i hi).ge ⟨⟨1 / 2, ⟨hhalf', by norm_num⟩, rfl⟩, hQ⟩).1,
    ((h.upper i hi).ge ⟨⟨1 / 2, ⟨hhalf', by norm_num⟩, rfl⟩, hQ⟩).1⟩

/-- **The domain at the middle of a strip.**  Let a function on the regions without negative
values vanish at the basepoint.  If it has one jump all along a lower circle that crosses the page,
it vanishes near the middle of the strip. -/
theorem IsPage.eventually_eq_zero {z : S} {J : Set (Fin d)} {Q : Set S} {G : Fin d → ℂ → S}
    (h : IsPage (range ∘ a) (range ∘ b) z J Q G) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {f : S → ℤ}
    (hf : ∀ p ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ q ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ p, f q = f p)
    (h0 : ∀ p ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k), 0 ≤ f p) (hz : f z = 0) {i : Fin d}
    (hi : i ∈ J) {n : ℤ}
    (hn : ∀ θ, (∀ j, a i (Circle.exp θ) ∉ range (b j)) → HasJump f (a i) θ n) :
    ∀ᶠ y in 𝓝 (G i (1 / 2)), y ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k) → f y = 0 := by
  have hhalf : (1 / 2 : ℂ) ∈ openStrip := by norm_num [openStrip]
  obtain ⟨⟨u, hu⟩, v, hv⟩ := h.apply_half_mem hi
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
  obtain ⟨r, σ, Ψ, hr, -, -, -, hΨ, -, hpar, -, hax⟩ := exists_straightening_crossing (n := 1)
    one_ne_zero ha hb hab ha.contMDiff hb.contMDiff (hu.trans hv.symm) (U := univ) univ_mem
  obtain ⟨hq0, hq2⟩ := quarters_eq_zero isOpen_openStrip
    ((h.continuousOn i hi).mono openStrip_subset_closedStrip)
    ((h.injOn i hi).mono openStrip_subset_closedStrip) hhalf one_ne_zero (hu ▸ hΨ) hax hf
    (fun w hw => h.mem_lower_iff hi hw) (fun w hw => h.mem_upper_iff hi hw)
    (h.hasLocalDegree i hi) fun w hw hw' =>
      (h.apply_eq hf hi ⟨openStrip_subset_closedStrip hw, hw.1, hw'⟩).trans hz
  have hchart := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  have hq : ∀ j, 0 ≤ f (quadrantPoint (CornerChart.onUniv Ψ) j) := fun j => h0 _ (by
    have h' := hchart.cornerSet_subset j
    rw [← compl_eq_univ_sdiff] at h'
    exact h' ⟨_, CornerChart.middle_mem_sector j, rfl⟩)
  -- near the crossing the lower circle is off the upper ones
  have hoff : ∀ᶠ t in 𝓝[≠] θ, ∀ j, a i (Circle.exp t) ∉ range (b j) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Ioo_mem_nhds (a := θ - r) (b := θ + r) (by linarith) (by linarith))] with t ht ht' j hj
    have hu : |(t - θ) / r| < 1 := by
      rw [abs_div, abs_of_pos hr, div_lt_one hr, abs_lt]
      constructor <;> linarith [ht'.1, ht'.2]
    have hm : (((t - θ) / r : ℝ) : ℂ) ∈ Ψ.target := by
      rw [hΨ.target_eq, mem_ball_zero_iff, Complex.norm_real]
      exact hu
    have h1 := (hax _ (Ψ.map_target hm)).2.1 (by
      rw [hpar _ hu, mul_div_cancel₀ _ hr.ne', add_sub_cancel]
      exact mem_iUnion.2 ⟨j, hj⟩)
    rw [Ψ.right_inv hm, Complex.ofReal_re] at h1
    exact ht (sub_eq_zero.1 ((div_eq_zero_iff.1 h1).resolve_right hr.ne'))
  obtain ⟨hR, hL⟩ := DomainBoundary.eventually_hasJump_crossing ha hb hf hΨ hr hpar hax
  obtain ⟨t, ht, ht'⟩ :=
    (hR.and (hoff.filter_mono (nhdsWithin_mono θ fun t (ht : θ < t) => ht.ne'))).exists
  obtain ⟨s, hs, hs'⟩ :=
    (hL.and (hoff.filter_mono (nhdsWithin_mono θ fun t (ht : t < θ) => ht.ne))).exists
  have h1 := ht.unique (hn t ht')
  have h2 := hs.unique (hn s hs')
  have h3 := hq 1
  have h4 := hq 3
  have hall : ∀ j, f (quadrantPoint (CornerChart.onUniv Ψ) j) = 0 := fun j => by
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
    · exact hq0
    · omega
    · exact hq2
    · omega
  filter_upwards [(hu ▸ Ψ.open_source.mem_nhds hΨ.mem_source : Ψ.source ∈ 𝓝 (G i (1 / 2)))]
    with y hy hy'
  have h5 : Ψ y ∈ Metric.ball (0 : ℂ) 1 := hΨ.target_eq ▸ Ψ.map_source hy
  obtain ⟨j, hj⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 h5)
    (fun h => hy' (Or.inr ((hax y hy).2.2 h))) fun h => hy' (Or.inl ((hax y hy).1.2 h))
  have h6 := CornerChart.apply_eq_quadrantPoint hf hchart hj
  rwa [CornerChart.onUniv_symm_apply, Ψ.left_inv hy, hall] at h6

/-- A function that vanishes off the curves near a point of a circle does not jump there. -/
theorem jump_eq_zero_of_eventually (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {f : S → ℤ}
    (hf : ∀ p ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ q ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ p, f q = f p)
    {i : Fin d} {p : S} (hp : p ∈ range (a i))
    (h0 : ∀ᶠ y in 𝓝 p, y ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k) → f y = 0) {n : ℤ}
    (hn : ∀ θ, (∀ j, a i (Circle.exp θ) ∉ range (b j)) → HasJump f (a i) θ n) : n = 0 := by
  obtain ⟨u, rfl⟩ := hp
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have hT : {u | a i u ∈ ⋃ j, range (b j)}.Finite := by
    refine ((finite_curves_inter ha hb hab).preimage (ha.injective i).injOn).subset fun u hu => ?_
    exact ⟨mem_iUnion.2 ⟨i, u, rfl⟩, hu⟩
  have hexp := Circle.exp.continuous.continuousAt (x := θ)
  -- a point of the circle near the given one and off the other family
  obtain ⟨t, ht, hoff⟩ : ∃ t : ℝ, (∀ᶠ y in 𝓝 (a i (Circle.exp t)),
      y ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k) → f y = 0) ∧
      a i (Circle.exp t) ∉ ⋃ j, range (b j) := by
    have h1 := ((ha.continuous i).continuousAt.comp hexp).eventually h0.eventually_nhds
    have h2 := hexp.eventually ((hT.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
      (fun h => h.2 rfl : Circle.exp θ ∉ {u | a i u ∈ ⋃ j, range (b j)} \ {Circle.exp θ}))
    obtain ⟨t, ⟨h3, h4⟩, h5⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (show θ < θ + 2 * Real.pi by linarith [Real.pi_pos]))).exists
    refine ⟨t, h3, fun h => h4 ⟨h, fun he => ?_⟩⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    have h6 : (0 : ℝ) < m := by
      by_contra! hle
      nlinarith [h5.1, Real.pi_pos]
    have h7 : (m : ℝ) < 1 := by
      by_contra! hle
      nlinarith [h5.2, Real.pi_pos]
    have h8 : 0 < m := by exact_mod_cast h6
    have h9 : m < 1 := by exact_mod_cast h7
    omega
  have hoff' : ∀ j, a i (Circle.exp t) ∉ range (b j) := by simpa using hoff
  obtain ⟨m, hm, hm'⟩ := exists_eventually_hasJump (ha.injective i) (ha.contMDiff i)
    (ha.velocity_ne_zero i) (mem_chart_source ℂ (a i (Circle.exp t)))
    (DomainBoundary.eventually_locallyConstant ha hb hf hoff)
  rw [(hn t hoff').unique hm'.self_of_nhds.1]
  refine hm ?_
  obtain ⟨U, hU, hpU, hUa⟩ := exists_isOpen_arc ha i t (A := univ) univ_mem
  filter_upwards [ht, hU.mem_nhds hpU,
    (DomainBoundary.isClosed_curves hb).isOpen_compl.mem_nhds hoff] with y h1 h2 h3 h4
  refine h1 fun h => h.elim (fun h => ?_) h3
  obtain ⟨k, s, rfl⟩ := mem_iUnion.1 h
  obtain ⟨rfl, -⟩ := hUa k s h2
  exact h4 ⟨s, rfl⟩

end Surface

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- A diagram with circles is admissible if no function on the regions without negative values that
vanishes at the basepoint and has one jump all along each circle jumps across a lower circle. -/
theorem isAdmissible_of_jump_eq_zero {D : AnalyticDiagram o} (hd : 0 < D.genus + 1 - 1)
    (h : ∀ (f : D.Surface → ℤ) (A B : Fin (D.genus + 1 - 1) → ℤ),
      (∀ p ∉ (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k),
        ∀ q ∈ connectedComponentIn ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ p,
          f q = f p) →
      (∀ p ∉ (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k), 0 ≤ f p) → f D.basepoint = 0 →
      (∀ k θ, (∀ j, D.lower k (Circle.exp θ) ∉ range (D.upper j)) →
        HasJump f (D.lower k) θ (A k)) →
      (∀ k θ, (∀ j, D.upper k (Circle.exp θ) ∉ range (D.lower j)) →
        HasJump f (D.upper k) θ (B k)) → ∀ k, A k = 0) : D.IsAdmissible := by
  have hE : (AnalyticBridge.pointed D hd).IsAdmissible := by
    have ha := (AnalyticBridge.pointed D hd).isCurveFamily_lower
    have hb := (AnalyticBridge.pointed D hd).isCurveFamily_upper
    intro φ hφ hpos q hq
    have hreg := DomainBoundary.eq_on_regions_of_isPeriodicDomain hφ
    obtain ⟨A, B, hA, hB⟩ :=
      exists_jumps_of_isPeriodicDomain ha hb (AnalyticBridge.pointed D hd).crosses hφ
    have hz : φ D.basepoint = 0 := hφ.2.1 _ ⟨0, rfl⟩
    have h0 := h φ A B hreg (fun p hp => hpos p ⟨mem_univ p, hp⟩) hz hA hB
    have : Subsingleton (Fin (AnalyticBridge.pointed D hd).k) :=
      inferInstanceAs (Subsingleton (Fin 1))
    rw [← hz]
    exact (AnalyticBridge.pointed D hd).eq_of_forall_hasJump_zero_lower
      (fun p hp => DomainBoundary.eventually_eq_of_regions (DomainBoundary.isClosed_curves ha)
        (DomainBoundary.isClosed_curves hb) hreg hp)
      (fun k θ hθ => h0 k ▸ hA k θ hθ) hq.2 ((AnalyticBridge.pointed D hd).w_notMem 0)
  have := (PointedDiagram.isAdmissible_ofComplex_iff D.isDiagram hd (fun _ _ => ⟨rfl, rfl⟩)
    fun _ => rfl).1 hE
  rwa [range_const] at this

/-- **A diagram whose page meets every circle is admissible.** -/
theorem isAdmissible_of_isPage {D : AnalyticDiagram o} {Q : Set D.Surface}
    {G : Fin (D.genus + 1 - 1) → ℂ → D.Surface}
    (h : IsPage (range ∘ D.lower) (range ∘ D.upper) D.basepoint univ Q G) : D.IsAdmissible := by
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · have hc := D.isDiagram.isPointed
    have he : ∀ γ : Fin (D.genus + 1 - 1) → Circle → M, Manifold3.circleSet γ = ∅ := fun γ =>
      iUnion_eq_empty.2 fun i => absurd i.2 (by omega)
    intro φ hφ _ y hy
    rw [he, he, union_empty, sdiff_empty] at hy
    have hz := (hc.basepoint_mem 0).1
    rw [← hφ.2.1 _ rfl]
    refine hφ.1 _ ?_ y ?_
    · rwa [he, he, union_empty, sdiff_empty]
    · rw [he, he, union_empty, sdiff_empty]
      rwa [hc.isHeegaardSplitting.isConnected_inter.isPreconnected.connectedComponentIn hz]
  · obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
      (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
    exact isAdmissible_of_jump_eq_zero hd fun f A B hf h0 hz hA _ k =>
      jump_eq_zero_of_eventually ha hb hab hf (h.apply_half_mem (mem_univ k)).1
        (h.eventually_eq_zero ha hb hab hf h0 hz (mem_univ k) (hA k)) (hA k)

/-- **Contact diagrams are admissible.** -/
theorem isAdmissible_of_isContactDiagram
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {D : AnalyticDiagram (-o)}
    {x : D.Generator} (hx : IsContactDiagram o α D x) : D.IsAdmissible := by
  obtain ⟨n, L, π, F, -, -, -, -, h, -, -⟩ := exists_isPage hx
  exact isAdmissible_of_isPage h

end FurtherProofs.ContactClass
