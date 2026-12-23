/-
Tangent fields with finitely many zeros in a dense set.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Match.TangentField

/-!
# Fields with finitely many zeros in general position

A continuous tangent field of a closed surface changes off a closed set, on which it has no zeros,
to one with finitely many zeros, all in a given dense set.

## Main results

* `FurtherNotions.TriangleChern.exists_field_zeros_mem`: the field, with the indices of its zeros.
-/

noncomputable section

namespace FurtherNotions.TriangleChern

open Set Filter Topology Metric FloerAnalysis.TransverseField FloerTheory.NegativeDefinite PoleDegree
  FloerAnalysis.SpinClass
open scoped Manifold ContDiff Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {V : S → ℂ}

/-- **Moving one zero.**  A zero among finitely many moves into a dense set, while the field stays
the same on a closed set without the zero. -/
theorem exists_moved_zero (hV : IsContinuousField V) (hfin : {p | V p = 0}.Finite) {K : Set S}
    (hK : IsClosed K) {x : S} (hx : x ∉ K) {G : Set S} (hG : Dense G) :
    ∃ W, IsContinuousField W ∧ (∀ p ∈ K, W p = V p) ∧
      ∃ p ∈ G, ∀ y, W y = 0 → y = p ∨ V y = 0 ∧ y ≠ x := by
  set φ := chartAt ℂ x
  have hat := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  have hxs := mem_chart_source ℂ x
  have hL : IsClosed (K ∪ ({p | V p = 0} \ {x})) := hK.union (hfin.subset sdiff_subset).isClosed
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.1
    ((φ.symm.isOpen_inter_preimage hL.isOpen_compl).mem_nhds
      ⟨φ.map_source hxs, by simpa [φ.left_inv hxs] using hx⟩)
  obtain ⟨p, ⟨hps, hpd⟩, hpG⟩ := dense_iff_inter_open.1 hG _
    (φ.isOpen_inter_preimage (isOpen_ball : IsOpen (ball (φ x) (R / 4))))
    ⟨x, hxs, mem_ball_self (by linarith)⟩
  have hd : dist (φ p) (φ x) < R / 4 := hpd
  have hsub := (closedBall_subset_closedBall' (show R / 2 + dist (φ p) (φ x) ≤ R by
    linarith)).trans hball
  obtain ⟨W, hW, hWo, hWz⟩ := exists_cone hV hat (half_pos hR) (hsub.trans inter_subset_left) (by
    rintro _ ⟨u, hu, rfl⟩ hu0
    have hux : φ.symm u = x := by_contra fun hne =>
      (hsub (sphere_subset_closedBall hu)).2 (Or.inr ⟨hu0, hne⟩)
    rw [← φ.right_inv (hsub (sphere_subset_closedBall hu)).1, hux, mem_sphere, dist_comm] at hu
    linarith)
  refine ⟨W, hW, fun y hy => hWo y ?_, p, hpG, fun y hy => ?_⟩
  · rintro ⟨u, hu, rfl⟩
    exact (hsub hu).2 (Or.inl hy)
  · by_cases hyD : y ∈ φ.symm '' closedBall (φ p) (R / 2)
    · exact Or.inl ((hWz y hyD hy).trans (φ.left_inv hps))
    · refine Or.inr ⟨(hWo y hyD).symm.trans hy, fun e => hyD ⟨φ x, ?_, ?_⟩⟩
      · rw [mem_closedBall, dist_comm]
        linarith
      · rw [φ.left_inv hxs, e]

/-- The points at which a field is not zero are an open set. -/
theorem isOpen_setOf_ne_zero (hV : IsContinuousField V) : IsOpen {p | V p ≠ 0} :=
  isOpen_iff_mem_nhds.2 fun p (hp : V p ≠ 0) => by
    have hat := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
    have hs := (chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)
    filter_upwards [((hV _ hat).continuousAt hs).eventually_ne fun e =>
      hp ((component_eq_zero_iff hat V (mem_chart_source ℂ p)).1 e), hs] with q hq hqs
    exact fun e => hq ((component_eq_zero_iff hat V hqs).2 e)

/-- **Zeros in general position.**  A field on a closed surface without zeros on a closed set
agrees there with one with finitely many zeros, all in a given dense set. -/
theorem exists_field_zeros_mem [CompactSpace S] (hV : IsContinuousField V) {K : Set S}
    (hK : IsClosed K) (h0 : ∀ p ∈ K, V p ≠ 0) {G : Set S} (hG : Dense G) :
    ∃ W, IsContinuousField W ∧ (∀ p ∈ K, W p = V p) ∧ {p | W p = 0}.Finite ∧
      ∀ p, W p = 0 → p ∈ G := by
  obtain ⟨V₁, hV₁, hfin, hev⟩ := exists_finite_zeros hV hK (isOpen_setOf_ne_zero hV)
    h0 (by simp)
  have hVK : ∀ p ∈ K, V₁ p = V p := fun p hp =>
    (eventually_nhdsSet_iff_forall.1 hev p hp).self_of_nhds
  suffices key : ∀ (n : ℕ) (U : S → ℂ), IsContinuousField U → (∀ p ∈ K, U p = V p) →
      {p | U p = 0}.Finite → {p | U p = 0 ∧ p ∉ G}.ncard = n →
      ∃ W, IsContinuousField W ∧ (∀ p ∈ K, W p = V p) ∧ {p | W p = 0}.Finite ∧
        ∀ p, W p = 0 → p ∈ G from key _ V₁ hV₁ hVK hfin rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hU hUK hUfin hn
    by_cases hall : ∀ p, U p = 0 → p ∈ G
    · exact ⟨U, hU, hUK, hUfin, hall⟩
    push Not at hall
    obtain ⟨x, hx0, hxG⟩ := hall
    obtain ⟨W, hW, hWK, p, hpG, hWz⟩ := exists_moved_zero hU hUfin hK
      (fun hxK => h0 x hxK ((hUK x hxK).symm.trans hx0)) hG
    refine ih _ ?_ W hW (fun q hq => (hWK q hq).trans (hUK q hq))
      ((hUfin.insert p).subset fun y hy => (hWz y hy).imp_right And.left) rfl
    rw [← hn]
    refine ncard_lt_ncard (ssubset_iff_subset_not_subset.2 ⟨fun y hy => ?_, fun h =>
      ?_⟩) (hUfin.subset fun y hy => hy.1)
    · rcases hWz y hy.1 with rfl | h
      exacts [absurd hpG hy.2, ⟨h.1, hy.2⟩]
    · rcases hWz x (h ⟨hx0, hxG⟩).1 with rfl | h
      exacts [hxG hpG, h.2 rfl]

/-- A zero among finitely many has an index: the turns round all small circles. -/
theorem exists_index (hV : IsContinuousField V) (hfin : {p | V p = 0}.Finite) (q : S) :
    ∃ k : ℤ, ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => component V (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r * rim θ))) k := by
  set φ := chartAt ℂ q
  have hat := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q
  have hq := mem_chart_source ℂ q
  refine exists_winds_small_circles (f := fun u => component V φ (φ.symm u)) ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [(φ.symm.isOpen_inter_preimage
    (hfin.sdiff (t := {q})).isClosed.isOpen_compl).mem_nhds (x := φ q)
      ⟨φ.map_source hq, by simp [φ.left_inv hq]⟩] with u hu hne
  refine ⟨(continuousOn_component_symm hV hat).continuousAt (φ.open_target.mem_nhds hu.1),
    fun e => hu.2 ⟨(component_eq_zero_iff hat V (φ.map_target hu.1)).1 e, fun e' => hne ?_⟩⟩
  rw [mem_singleton_iff, ← (show φ.symm u = q from e'), φ.right_inv hu.1]

end FurtherNotions.TriangleChern
