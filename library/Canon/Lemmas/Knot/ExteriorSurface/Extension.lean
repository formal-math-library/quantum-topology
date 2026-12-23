/-
Spanning surfaces in the exterior of a link extend to spanning surfaces.
-/
import Canon.Lemmas.Knot.ExteriorSurface
import Canon.Lemmas.Knot.SurfaceLocal
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeDiscCharts
import Canon.Lemmas.Knot.TubeRotate

/-!
# A surface in the exterior of a link extends to a spanning surface

A spanning surface of a link can be defined as a surface bounded by the link, or as a surface in
the exterior of the link whose boundary meets each meridian transversally in one point.  A surface
of the second form is the part in the exterior of one of the first form.  In a suitable tube the new
part is a radius in each disc.

## Main result

* `Knot.Tube.exists_isSpanningSurface_inter_exterior`
-/

open Filter Metric Set Topology
open scoped Manifold ContDiff

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n} {T : Tube L} {S : Set M} {i : Fin n}

/-- **A surface in the exterior extends to a spanning surface** of the link. -/
theorem IsExteriorSurface.exists_isSpanningSurface (h : T.IsExteriorSurface S) :
    ∃ F, L.IsSpanningSurface F ∧ F ∩ T.exterior = S := by
  have := L.t2Space
  have hray {w : ℂ} : w = ‖w‖ ↔ w.im = 0 ∧ 0 ≤ w.re := by
    constructor
    · intro h1
      rw [h1]
      simp
    · rintro ⟨h1, h2⟩
      have h3 : w = (w.re : ℂ) := Complex.ext rfl h1
      rw [h3, Complex.norm_of_nonneg h2]
  choose c hc hn hp hS using fun i => h.exists_point i
  obtain ⟨T', hT', hE, hB⟩ := T.exists_rotate hc hn hp
  -- near the boundary the surface is a ray in each disc of the new tube
  obtain ⟨ρ, hρ1, hρ⟩ : ∃ ρ > 1, ∀ i t (w : ℂ), 1 ≤ ‖w‖ → ‖w‖ < ρ →
      (T' i (t, w) ∈ S ↔ w = ‖w‖) := by
    obtain ⟨b, hb, hbS⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (eventually_all.2 hS)
    have hb' : (1 : ℝ) < b := hb
    refine ⟨√b, Real.lt_sqrt_of_sq_lt (by simpa using hb'), fun i t w h1 h2 => ?_⟩
    have h3 : ‖w‖ ^ 2 ∈ Ico 1 b := ⟨one_le_pow₀ h1, (Real.lt_sqrt (norm_nonneg _)).1 h2⟩
    have hw0 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le h1).ne'
    have hc0 : c i (t, ‖w‖ ^ 2) ≠ 0 := fun h0 => by
      have h4 := hn i (t, ‖w‖ ^ 2)
      rw [h0, norm_zero] at h4
      exact zero_ne_one h4
    obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) = c i (t, ‖w‖ ^ 2) * (w / ‖w‖) :=
      ⟨⟨_, mem_sphere_zero_iff_norm.2 (by
        rw [norm_mul, hn, one_mul, norm_div, Complex.norm_real, norm_norm, div_self]
        exact_mod_cast hw0)⟩, rfl⟩
    have h4 := hbS h3 i t u
    rw [Real.sqrt_sq (norm_nonneg _), hu, mul_left_comm, mul_div_cancel₀ _ hw0, ← hT'] at h4
    rw [h4, mul_eq_left₀ hc0, div_eq_one_iff_eq hw0]
  have hTE {i t} {w : ℂ} : T' i (t, w) ∈ T.exterior ↔ 1 ≤ ‖w‖ := by
    rw [← hE, T'.apply_mem_exterior_iff]
  let B : Set M := ⋃ i, (fun p : ℝ × ℝ => T' i (p.1, p.2)) '' Icc 0 (2 * Real.pi) ×ˢ Icc 0 1
  have hBmem {i t} {w : ℂ} : T' i (t, w) ∈ B ↔ w = ‖w‖ ∧ ‖w‖ ≤ 1 := by
    constructor
    · intro h1
      obtain ⟨j, ⟨s, r⟩, ⟨-, hr⟩, h1⟩ := mem_iUnion.1 h1
      rw [← (T'.injective h1).2.1, Complex.norm_of_nonneg hr.1]
      exact ⟨rfl, hr.2⟩
    · rintro ⟨h1, h2⟩
      have h3 : Function.Periodic (fun t => T' i (t, w)) (2 * Real.pi) := fun t => T'.periodic i t w
      obtain ⟨s, hs, hst⟩ := h3.exists_mem_Ico₀ Real.two_pi_pos t
      refine mem_iUnion.2 ⟨i, (s, ‖w‖), ⟨Ico_subset_Icc_self hs, norm_nonneg _, h2⟩, ?_⟩
      simp only [← h1]
      exact hst.symm
  have hBc : B ⊆ T'.closedTube := by
    refine iUnion_subset fun i => ?_
    rintro _ ⟨⟨s, r⟩, ⟨-, hr⟩, rfl⟩
    rw [T'.apply_mem_closedTube_iff, Complex.norm_of_nonneg hr.1]
    exact hr.2
  have hmem {i t} {w : ℂ} (hw : ‖w‖ < ρ) : T' i (t, w) ∈ S ∪ B ↔ w.im = 0 ∧ 0 ≤ w.re := by
    rw [mem_union, hBmem, ← hray]
    rcases lt_or_ge ‖w‖ 1 with h1 | h1
    · have h2 : T' i (t, w) ∉ S := fun h3 => (hTE.1 (h.subset_exterior h3)).not_gt h1
      simp [h2, h1.le]
    · rw [hρ i t w h1 hw]
      tauto
  have hL {i t} {w : ℂ} : T' i (t, w) ∈ L.carrier ↔ w = 0 := by
    constructor
    · intro h1
      obtain ⟨j, s, h2⟩ := mem_iUnion.1 h1
      rw [← T'.core] at h2
      exact (T'.injective h2).2.1.symm
    · rintro rfl
      exact mem_iUnion.2 ⟨i, t, (T'.core i t).symm⟩
  obtain ⟨g, hg, hchart⟩ := T'.exists_disc_charts
  have hopen (A : Set ℂ) (hA : IsOpen A) : IsOpen (⋃ i, T' i '' (univ ×ˢ A)) :=
    isOpen_iUnion fun i => T'.isOpenMap i _ (isOpen_univ.prod hA)
  refine ⟨S ∪ B, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact h.isCompact.union (isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image
      ((T'.continuous i).comp (by fun_prop)))
  · -- every component reaches the link
    have hlink {i t} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
        (connectedComponentIn (S ∪ B) (T' i (t, r)) ∩ L.carrier).Nonempty := by
      have h1 : (fun r : ℝ => T' i (t, r)) '' Icc 0 1 ⊆ S ∪ B := by
        rintro _ ⟨r, hr, rfl⟩
        refine .inr (hBmem.2 ?_)
        rw [Complex.norm_of_nonneg hr.1]
        exact ⟨rfl, hr.2⟩
      have h2 : IsPreconnected ((fun r : ℝ => T' i (t, r)) '' Icc 0 1) :=
        isPreconnected_Icc.image _ ((T'.continuous i).comp (by fun_prop)).continuousOn
      exact ⟨T' i (t, (0 : ℝ)), h2.subset_connectedComponentIn ⟨r, hr, rfl⟩ h1
        ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩, hL.2 Complex.ofReal_zero⟩
    rintro p (hp | hp)
    · obtain ⟨q, hq, hqB⟩ := h.nonempty_inter p hp
      obtain ⟨i, hi⟩ := mem_iUnion.1 hqB
      rw [← hB i] at hi
      obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hi
      have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      have h1 := (hρ i t w hw1.ge (hw1.trans_lt hρ1)).1 (connectedComponentIn_subset _ _ hq)
      rw [hw1] at h1
      have h2 := connectedComponentIn_mono p (subset_union_left (s := S) (t := B)) hq
      rw [connectedComponentIn_eq h2, h1]
      exact hlink (right_mem_Icc.2 zero_le_one)
    · obtain ⟨i, ⟨t, r⟩, ⟨-, hr⟩, rfl⟩ := mem_iUnion.1 hp
      exact hlink hr
  · rintro p ⟨hp, hpL⟩
    by_cases h1 : p ∈ T'.closedTube
    · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 h1
      have hwρ : ‖w‖ < ρ := (mem_closedBall_zero_iff.1 hw).trans_lt hρ1
      obtain ⟨h2, h3⟩ := (hmem hwρ).1 hp
      have h4 : 0 < w.re := h3.lt_of_ne fun h4 => hpL (hL.2 (Complex.ext h4.symm h2))
      obtain ⟨φ, hφ, hpφ, hφU, hφg⟩ := hchart i (t, w) _ (hopen ({w | ‖w‖ < ρ} ∩ {w | 0 < w.re})
        ((isOpen_lt continuous_norm continuous_const).inter
          (isOpen_lt continuous_const Complex.continuous_re)))
        (mem_iUnion.2 ⟨i, (t, w), ⟨trivial, hwρ, h4⟩, rfl⟩)
      refine ⟨φ, hφ, hpφ, TopManifold.image_source_inter_eq_of_mem_iff _ _ _ fun x hx => ?_⟩
      obtain ⟨j, ⟨s, v⟩, ⟨-, hv, hv'⟩, rfl⟩ := mem_iUnion.1 (hφU hx)
      rw [hmem hv, mem_ofPred_eq, (hφg _ hx).1, hg]
      exact and_iff_left hv'.le
    · have h2 : p ∈ S := hp.resolve_right fun h2 => h1 (hBc h2)
      refine IsSurfaceAt.of_inter_eq T'.isClosed_closedTube.isOpen_compl h1 ?_
        (h.isSurfaceAt p ⟨h2, fun h3 => h1 ?_⟩)
      · rw [union_inter_distrib_right, (disjoint_compl_right_iff_subset.2 hBc).inter_eq,
          union_empty]
      · rw [T'.closedTube_eq]
        simp only [hB]
        exact .inr h3
  · rintro p hp
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    rw [← T'.core]
    obtain ⟨φ, hφ, hpφ, hφU, hφg⟩ := hchart i (t, 0) _ (hopen {w | ‖w‖ < ρ}
      (isOpen_lt continuous_norm continuous_const))
      (mem_iUnion.2 ⟨i, (t, 0), ⟨trivial, by simpa using zero_lt_one.trans hρ1⟩, rfl⟩)
    refine ⟨φ, hφ, hpφ, TopManifold.image_source_inter_eq_of_mem_iff _ _ _ fun x hx => ?_,
      TopManifold.image_source_inter_eq_of_mem_iff _ _ _ fun x hx => ?_⟩
    all_goals
      obtain ⟨j, ⟨s, v⟩, ⟨-, hv⟩, rfl⟩ := mem_iUnion.1 (hφU hx)
      rw [mem_ofPred_eq, (hφg _ hx).1, (hφg _ hx).2, hg]
    · exact hmem hv
    · rw [hL, Complex.ext_iff, and_comm]
      rfl
  · ext x
    constructor
    · rintro ⟨hx | hx, hxE⟩
      · exact hx
      · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 (hBc hx)
        have h1 := hTE.1 hxE
        exact (hρ i t w h1 ((mem_closedBall_zero_iff.1 hw).trans_lt hρ1)).2 (hBmem.1 hx).1
    · exact fun hx => ⟨.inl hx, h.subset_exterior hx⟩

/-- **A surface in the exterior of a link extends to a spanning surface of the link.**  Let `S` be a
compact surface, properly embedded in the exterior of a tube of the link, without closed components,
whose boundary meets each meridian transversally in one point.  Then `S` is the part in the exterior
of a spanning surface of the link. -/
theorem exists_isSpanningSurface_inter_exterior (T : Tube L) (hS : IsCompact S)
    (hE : S ⊆ T.exterior)
    (hc : ∀ p ∈ S, (connectedComponentIn S p ∩ ⋃ i, T.boundaryTorus i).Nonempty)
    (hi : ∀ p ∈ S \ ⋃ i, T.boundaryTorus i, IsSurfaceAt S p)
    (hm : ∀ i t, ∃! u : Circle, T i (t, u) ∈ S)
    (hb : ∀ i t (u : Circle), T i (t, u) ∈ S → ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M,
      T i (t, u) ∈ φ.source ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ T.exterior) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ y 1} ∧
      deriv (fun θ : ℝ => φ (T i (t, (u * Circle.exp θ : Circle))) 0) 0 ≠ 0) :
    ∃ F, L.IsSpanningSurface F ∧ F ∩ T.exterior = S :=
  IsExteriorSurface.exists_isSpanningSurface ⟨hS, hE, hc, hi, hm, hb⟩

end Knot.Tube
