/-
A plane diagram of a record with one more circle.
-/
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Manifold.ComplementCurvesBalls
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Grown

/-!
# A plane diagram with one more circle

A round circle in a region of the plane diagram of a record gives a plane diagram of the record
with one more circle in that region.

## Main definitions

* `FurtherNotions.Grown.regionSet`: the regions of the diagram with the circle.

## Main results

* `FurtherNotions.Grown.showsRegions_beside_at`: the diagram with a circle around any point shows the
  new record, with the regions that were there, without the disc.
-/

open BarNatan Diagram Knot Set Filter Metric
open scoped Topology

namespace FurtherNotions

variable {U : Set (EuclideanSpace ℝ (Fin 2))} {z : EuclideanSpace ℝ (Fin 2)}

/-- A preconnected set that avoids the unit circle around `z` lies on one side of it. -/
private theorem subset_of_disjoint_sphere {T : Set (EuclideanSpace ℝ (Fin 2))}
    (hT : IsPreconnected T) (h : ∀ x ∈ T, dist x z ≠ 1) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ T) :
    (dist q z < 1 → T ⊆ ball z 1) ∧ (1 < dist q z → T ⊆ (closedBall z 1)ᶜ) := by
  have hd : Disjoint (ball z 1) (closedBall z 1)ᶜ :=
    disjoint_compl_right_iff_subset.2 ball_subset_closedBall
  have hs : T ⊆ ball z 1 ∪ (closedBall z 1)ᶜ := fun x hx => by
    simpa using (h x hx).lt_or_gt
  exact ⟨fun h1 => hT.subset_left_of_subset_union isOpen_ball isClosed_closedBall.isOpen_compl
    hd hs ⟨q, hq, h1⟩, fun h1 => hT.subset_right_of_subset_union isOpen_ball
      isClosed_closedBall.isOpen_compl hd hs ⟨q, hq, by simpa using h1⟩⟩

/-- The open unit disc around `z` is a component of the complement of its boundary and a set away
from the disc of radius 2. -/
private theorem connectedComponentIn_centre (hU : closedBall z 2 ⊆ Uᶜ) :
    connectedComponentIn (sphere z 1 ∪ U)ᶜ z = ball z 1 := by
  have hb : ball z 1 ⊆ (sphere z 1 ∪ U)ᶜ := fun x hx => by
    rintro (h | h)
    · exact (mem_ball.1 hx).ne h
    · exact hU (closedBall_subset_closedBall one_le_two (ball_subset_closedBall hx)) h
  have h0 : z ∈ ball z 1 := mem_ball_self one_pos
  refine Subset.antisymm ?_ ((convex_ball z 1).isPreconnected.subset_connectedComponentIn h0 hb)
  refine (subset_of_disjoint_sphere isPreconnected_connectedComponentIn (fun x hx h => ?_)
    (mem_connectedComponentIn (hb h0))).1 (by simp)
  exact connectedComponentIn_subset _ _ hx (.inl h)

/-- A component of the complement of a set away from a disc of radius 2 is, without the closed
unit disc, a component of the complement of the set and the unit circle. -/
private theorem connectedComponentIn_sdiff (hU : closedBall z 2 ⊆ Uᶜ)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∉ U) : ∃ q' ∉ sphere z 1 ∪ U,
      connectedComponentIn Uᶜ q \ closedBall z 1 = connectedComponentIn (sphere z 1 ∪ U)ᶜ q' := by
  set V := connectedComponentIn Uᶜ q with hV
  have hVc : IsPreconnected V := isPreconnected_connectedComponentIn
  have hB : (V ∩ closedBall z 2).Nonempty → closedBall z 2 ⊆ V := by
    rintro ⟨x, hx, hx2⟩
    rw [hV, connectedComponentIn_eq hx]
    exact (convex_closedBall z 2).isPreconnected.subset_connectedComponentIn hx2 hU
  obtain ⟨q', hq', hq1⟩ : ∃ q' ∈ V, 1 < dist q' z := by
    rcases lt_or_ge 1 (dist q z) with h | h
    · exact ⟨q, mem_connectedComponentIn hq, h⟩
    · refine ⟨z + !₂[2, 0], hB ⟨q, mem_connectedComponentIn hq, h.trans one_le_two⟩ ?_, ?_⟩ <;>
        simp [dist_eq_norm, EuclideanSpace.norm_eq]
  have hc : IsPreconnected (V \ closedBall z 1) := by
    by_cases h : (V ∩ closedBall z 2).Nonempty
    · have := hVc.sdiff_iUnion_of_shell (κ := Unit) (A := fun _ => closedBall z 1)
        (N := fun _ => ball z 2) (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
        (fun _ => isOpen_ball) (fun _ => closedBall_subset_ball one_lt_two)
        (fun _ => ball_subset_closedBall.trans (hB h))
        (fun i j hij => (hij (Subsingleton.elim i j)).elim) fun _ => by
          rw [show ball z 2 \ closedBall z 1 = {x | 1 < ‖x - z‖ ∧ ‖x - z‖ < 2} by
            ext x; simp [and_comm, dist_eq_norm]]
          exact Manifold.isPreconnected_norm_sub_mem_Ioo (by simp [← Module.finrank_eq_rank]) z
            zero_le_one
      rwa [iUnion_const] at this
    · rwa [sdiff_eq_left.2]
      exact disjoint_left.2 fun x hx hx1 => h ⟨x, hx, closedBall_subset_closedBall one_le_two hx1⟩
  have hn : ∀ x ∈ V \ closedBall z 1, x ∉ sphere z 1 ∪ U := by
    rintro x ⟨hx, hx1⟩ (h | h)
    · exact hx1 (sphere_subset_closedBall h)
    · exact connectedComponentIn_subset _ _ hx h
  have hq2 : q' ∈ V \ closedBall z 1 := ⟨hq', by simpa using hq1⟩
  refine ⟨q', hn q' hq2, Subset.antisymm (hc.subset_connectedComponentIn hq2 hn)
    fun x hx => ⟨?_, ?_⟩⟩
  · rw [hV, connectedComponentIn_eq hq']
    exact connectedComponentIn_mono _ (compl_subset_compl.2 subset_union_right) hx
  · refine (subset_of_disjoint_sphere isPreconnected_connectedComponentIn (fun x hx h => ?_)
      (mem_connectedComponentIn (hn q' hq2))).2 hq1 hx
    exact connectedComponentIn_subset _ _ hx (.inl h)

namespace Grown

variable {b : Bool} {X Y : OrientedTangleDiagram []} {r : Fin X.regions} (G : Grown b X Y r)
  (C : Fin X.regions → Set (EuclideanSpace ℝ (Fin 2)))

/-- The regions with the unit circle around `z` as the new circle: its inside, and what lies outside
it of the regions `C` that were there. -/
def regionSet (z : EuclideanSpace ℝ (Fin 2)) (y : Fin Y.regions) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | y = G.inside ∧ dist x z < 1 ∨ ∃ a, y = G.region a ∧ x ∈ C a ∧ 1 < dist x z}

theorem regionSet_inside : G.regionSet C z G.inside = ball z 1 := by
  ext x
  simp [regionSet, (G.ne_inside _).symm]

theorem regionSet_region (a : Fin X.regions) :
    G.regionSet C z (G.region a) = C a \ closedBall z 1 := by
  ext x
  simp [regionSet, G.ne_inside, G.injective.eq_iff]

/-- A round circle, in either direction, runs over the whole unit circle around its centre. -/
private theorem range_circle {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ θ, p θ = z + !₂[Real.cos θ, if b then Real.sin θ else -Real.sin θ]) :
    range p = sphere z 1 := by
  ext x
  rw [mem_sphere, dist_eq_norm, EuclideanSpace.norm_eq]
  constructor
  · rintro ⟨θ, rfl⟩
    rw [hp]
    cases b <;> simp
  · intro hx
    obtain ⟨θ, hc, hs⟩ := exists_cos_eq_sin_eq (x := x 0 - z 0) (y := x 1 - z 1) (by simpa using hx)
    refine ⟨if b then θ else -θ, ?_⟩
    rw [hp]
    ext i
    fin_cases i <;> cases b <;> simp [hs, hc]

/-- To the left of a round circle is its inside if it runs counterclockwise, its outside if not. -/
private theorem leftOf_circle {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ θ, p θ = z + !₂[Real.cos θ, if b then Real.sin θ else -Real.sin θ]) (t : ℝ) :
    Knot.Frame.leftOf (deriv p t) = if b then -(p t - z) else p t - z := by
  have hd : HasDerivAt p !₂[-Real.sin t, if b then Real.cos t else -Real.cos t] t := by
    refine hasDerivAt_euclidean_iff.2 fun i => ?_
    simp only [hp]
    fin_cases i
    · exact (Real.hasDerivAt_cos t).const_add _
    · cases b
      exacts [(Real.hasDerivAt_sin t).neg.const_add _, (Real.hasDerivAt_sin t).const_add _]
  rw [hd.deriv, hp, Knot.Frame.leftOf, add_sub_cancel_left]
  ext i
  fin_cases i <;> cases b <;> simp

variable {C}

/-- A round circle in a region of the plane diagram of a record gives a plane diagram of the record
with one more circle there.  The regions that were there are the same outside the new circle. -/
theorem showsRegions_beside_at {Z : Frame X.toCode}
    {K : Frame (OrientedTangleDiagram.circles 1 fun _ => b).toCode}
    (h : K.diagram.Apart Z.diagram) (hC : ShowsRegions X Z C) (hr : closedBall z 2 ⊆ C r)
    (hn : K.n = 1)
    (hK : ∀ i θ, K.diagram i θ = z + !₂[Real.cos θ, if b then Real.sin θ else -Real.sin θ]) :
    ∃ C', ShowsRegions Y (K.beside G.codeUnion Z h) C' ∧
      ∀ a, C' (G.region a) = C a \ closedBall z 1 := by
  obtain ⟨hinj, hcomp, hcov, hbase, hdart, hloop⟩ := hC
  set U := ⋃ i, range (Z.diagram i)
  have hU : closedBall z 2 ⊆ Uᶜ := by
    obtain ⟨q, -, hq⟩ := hcomp r
    exact hr.trans (hq ▸ connectedComponentIn_subset _ _)
  have hrange : ⋃ i, range ((K.beside G.codeUnion Z h).diagram i) = sphere z 1 ∪ U := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.addCases (fun i hi => .inl ?_) (fun i hi => .inr ?_) i
      · rwa [Frame.beside_diagram, PlaneDiagram.beside_castAdd, range_circle (hK i)] at hi
      · rw [Frame.beside_diagram, PlaneDiagram.beside_natAdd] at hi
        exact mem_iUnion_of_mem i hi
    · rintro (hx | hx)
      · refine ⟨Fin.castAdd Z.n ⟨0, by omega⟩, ?_⟩
        rwa [Frame.beside_diagram, PlaneDiagram.beside_castAdd, range_circle (hK _)]
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        refine ⟨Fin.natAdd K.n i, ?_⟩
        rwa [Frame.beside_diagram, PlaneDiagram.beside_natAdd]
  have hlim (p v : EuclideanSpace ℝ (Fin 2)) :
      Tendsto (fun ε : ℝ => p + ε • v) (𝓝[>] 0) (𝓝 p) :=
    ((by fun_prop : Continuous fun ε : ℝ => p + ε • v).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  -- the curves that were there stay away from the unit disc
  have hZ (i t) : Z.diagram i t ∈ (closedBall z 1)ᶜ := fun h1 =>
    hU (closedBall_subset_closedBall one_le_two h1) (mem_iUnion_of_mem i (mem_range_self t))
  have hout (i t v) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Z.diagram i t + ε • v ∈ (closedBall z 1)ᶜ :=
    (hlim _ v).eventually_mem (isClosed_closedBall.isOpen_compl.mem_nhds (hZ i t))
  refine ⟨G.regionSet C z, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, G.regionSet_region C⟩
  · intro y y' e
    rcases G.cover y with rfl | ⟨a, rfl⟩ <;> rcases G.cover y' with rfl | ⟨a', rfl⟩
    · rfl
    · rw [regionSet_inside, regionSet_region] at e
      exact absurd (e.subset (mem_ball_self one_pos)).2 (by simp)
    · rw [regionSet_inside, regionSet_region] at e
      exact absurd (e.superset (mem_ball_self one_pos)).2 (by simp)
    · rw [regionSet_region, regionSet_region] at e
      obtain ⟨q, hq, hCq⟩ := hcomp a
      obtain ⟨q', -, hCq'⟩ := hcomp a'
      obtain ⟨x, hx, hxq⟩ := connectedComponentIn_sdiff hU hq
      have h1 := hxq.superset (mem_connectedComponentIn hx)
      have h2 := e.subset (hCq ▸ h1)
      rw [hCq'] at h2
      exact congrArg _ (hinj (by
        rw [hCq, hCq', connectedComponentIn_eq h1.1, connectedComponentIn_eq h2.1]))
  · rw [hrange]
    intro y
    rcases G.cover y with rfl | ⟨a, rfl⟩
    · refine ⟨z, ?_, ?_⟩
      · rintro (h0 | h0)
        · simp at h0
        · exact hU (by simp) h0
      · rw [regionSet_inside, connectedComponentIn_centre hU]
    · obtain ⟨q, hq, hCq⟩ := hcomp a
      rw [regionSet_region, hCq]
      exact connectedComponentIn_sdiff hU hq
  · rw [hrange]
    intro x hx
    rw [mem_compl_iff, mem_union, not_or, mem_sphere] at hx
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov hx.2)
    rcases lt_or_gt_of_ne hx.1 with h1 | h1
    · exact mem_iUnion_of_mem G.inside (.inl ⟨rfl, h1⟩)
    · exact mem_iUnion_of_mem (G.region a) (.inr ⟨a, rfl, ha, h1⟩)
  · rw [G.base, regionSet_region]
    exact fun hb => hbase ((hb.union isBounded_closedBall).subset fun x hx =>
      or_iff_not_imp_right.2 fun h1 => ⟨hx, h1⟩)
  · intro c p
    obtain ⟨c, rfl⟩ := G.cross.surjective c
    have hreg : Y.region (Sum.inr ⟨G.cross c, p⟩) = G.region (X.region (Sum.inr ⟨c, p⟩)) := by
      rw [← G.relabel_inr, G.region_relabel]
    have ho : Y.toCode.2.out (G.cross c, p) = X.toCode.2.out (c, p) := G.codeUnion.out_inr c p
    have hc : (K.beside G.codeUnion Z h).comp (G.cross c, p) = Fin.natAdd K.n (Z.comp (c, p)) :=
      Frame.besideComp_inr G.codeUnion K Z c p
    have hp : (K.beside G.codeUnion Z h).par (G.cross c, p) = Z.par (c, p) :=
      Frame.besidePar_inr G.codeUnion K Z c p
    rw [hreg, regionSet_region, ho, hc, hp, Frame.beside_diagram, PlaneDiagram.beside_natAdd]
    filter_upwards [hdart c p] with θ hθ
    filter_upwards [hθ, hout _ _ (-_)] with ε hε hε'
    exact ⟨hε, by simpa [sub_eq_add_neg] using hε'⟩
  · intro l t
    obtain ⟨l | l, rfl⟩ := G.loop.surjective l
    · have hl : (K.beside G.codeUnion Z h).diagram
          ((K.beside G.codeUnion Z h).loop (G.loop (.inl l))).1 = K.diagram (K.loop l).1 :=
        (congrArg (K.diagram.beside Z.diagram h).toFun
          (Frame.beside_loop_inl G.codeUnion K Z h l)).trans (PlaneDiagram.beside_castAdd _)
      rw [hl, G.left_new, G.sides_new, leftOf_circle (hK _)]
      have hp : ‖K.diagram (K.loop l).1 t - z‖ = 1 := mem_sphere_iff_norm.1
        ((range_circle (hK _)).subset (mem_range_self t))
      set p := K.diagram (K.loop l).1 t
      have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
      have hin : ∀ᶠ ε : ℝ in 𝓝[>] 0, p + ε • -(p - z) ∈ G.regionSet C z G.inside := by
        filter_upwards [hε] with ε hε
        refine .inl ⟨rfl, ?_⟩
        rw [dist_eq_norm, show p + ε • -(p - z) - z = (1 - ε) • (p - z) by module, norm_smul, hp,
          mul_one, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [hε.1, hε.2]
      have hex : ∀ᶠ ε : ℝ in 𝓝[>] 0, p + ε • (p - z) ∈ G.regionSet C z (G.region r) := by
        filter_upwards [hε] with ε hε
        have h1 : dist (p + ε • (p - z)) z = 1 + ε := by
          rw [dist_eq_norm, show p + ε • (p - z) - z = (1 + ε) • (p - z) by module, norm_smul, hp,
            mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [hε.1])]
        exact .inr ⟨r, rfl, hr (mem_closedBall.2 (by linarith [hε.2])), by linarith [hε.1]⟩
      by_cases hb : b = true
      · simp only [if_pos hb]
        exact ⟨hin, G.region r, G.ne_inside r, Sym2.eq_swap, mem_closure_of_tendsto (hlim p _) hex⟩
      · simp only [if_neg hb]
        exact ⟨hex, G.inside, (G.ne_inside r).symm, rfl, mem_closure_of_tendsto (hlim p _) hin⟩
    · have hl : (K.beside G.codeUnion Z h).diagram
          ((K.beside G.codeUnion Z h).loop (G.loop (.inr l))).1 = Z.diagram (Z.loop l).1 :=
        (congrArg (K.diagram.beside Z.diagram h).toFun
          (Frame.beside_loop_inr G.codeUnion K Z h l)).trans (PlaneDiagram.beside_natAdd _)
      obtain ⟨h1, a, ha, hs, hcl⟩ := hloop l t
      rw [hl, G.left, G.sides, regionSet_region, hs]
      refine ⟨?_, G.region a, G.injective.ne ha, rfl, ?_⟩
      · filter_upwards [h1, hout _ _ _] with ε hε hε'
        exact ⟨hε, hε'⟩
      · rw [regionSet_region, Set.sdiff_eq, inter_comm]
        exact isClosed_closedBall.isOpen_compl.inter_closure ⟨hZ _ t, hcl⟩

end Grown

end FurtherNotions
