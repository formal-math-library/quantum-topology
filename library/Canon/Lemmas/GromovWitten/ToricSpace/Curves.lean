import Canon.Lemmas.GromovWitten.ToricSpace.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Discs and lines in the toric threefold of a triangulation

Every vertex has a disc that meets its divisor once and no other divisor, and every interior side
has its compact invariant curve, a projective line through the fixed points of the two triangles.

## Main definitions

* `GromovWitten.ToricTriangulation.disc`: the disc of a vertex.
* `GromovWitten.ToricTriangulation.InteriorSide.line`: the invariant curve of a side.

## Main results

* `GromovWitten.ToricTriangulation.disc_eq_chartMap`: a disc in the chart of a triangle.
* `GromovWitten.ToricTriangulation.InteriorSide.chartMap_single`: an invariant curve in the charts
  of the two triangles.
-/

open Set

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

/-- Homogeneous coordinates that are one, except at one vertex. -/
def discPoint (p : X.Vertex) (u : ℂ) : X.coxSet :=
  ⟨Function.update 1 p u, by
    obtain ⟨σ, hσ⟩ := p.2
    refine ⟨σ, fun q hq => ?_⟩
    by_contra h
    have h1 : q ≠ p := fun h2 => h (h2 ▸ hσ)
    rw [Function.update_of_ne h1] at hq
    exact one_ne_zero hq⟩

/-- The disc of a vertex: all homogeneous coordinates are one, except at the vertex. -/
def disc (p : X.Vertex) : C(ℂ, X.ComplexPoints) where
  toFun u := point (discPoint p u)
  continuous_toFun := isQuotientMap_point.continuous.comp <| Continuous.subtype_mk
    (f := fun u : ℂ => Function.update (1 : X.Vertex → ℂ) p u)
    (continuous_const.update p continuous_id) _

theorem disc_mem_piece {p : X.Vertex} {u : ℂ} {A : Set (ℤ × ℤ)} (h : u ≠ 0 ∨ p.1 ∈ A) :
    disc p u ∈ X.piece A := by
  refine point_mem_piece.2 fun q hq => ?_
  change Function.update (1 : X.Vertex → ℂ) p u q ≠ 0
  by_cases hqp : q = p
  · subst hqp
    rw [Function.update_self]
    exact h.resolve_right hq
  · rw [Function.update_of_ne hqp]
    exact one_ne_zero

/-- The disc of a vertex in the chart of a triangle, away from its centre if the vertex does not lie
in the triangle. -/
theorem disc_eq_chartMap {p : X.Vertex} {u : ℂ} {σ : Fin X.numTriangles}
    (h : u ≠ 0 ∨ p.1 ∈ range (X.vertex σ)) :
    disc p u = X.chartMap σ fun i => u ^ X.bary σ i p.1 := by
  refine (chartMap_coordinate σ (discPoint p u)
    (point_mem_piece.1 (disc_mem_piece h))).symm.trans (congrArg _ (funext fun i => ?_))
  change ∏ q, Function.update (1 : X.Vertex → ℂ) p u q ^ X.bary σ i q.1 = _
  rw [Finset.prod_eq_single p _ (by simp), Function.update_self]
  intro q _ hq
  rw [Function.update_of_ne hq, Pi.one_apply, one_zpow]

theorem continuous_chartMap_single (σ : Fin X.numTriangles) (i : Fin 3) :
    Continuous fun u : ℂ => X.chartMap σ (Pi.single i u) :=
  (isOpenEmbedding_chartMap σ).continuous.comp (continuous_single (A := fun _ => ℂ) i)

namespace InteriorSide

variable (e : X.InteriorSide)

theorem vertex_target_succ : X.vertex e.target.1 (e.target.2 + 1) = e.start := e.2.1.symm

theorem vertex_target : X.vertex e.target.1 e.target.2 = e.finish := e.2.2.symm

/-- The third vertices of the two triangles of a side lie on different sides of it. -/
theorem bary_apex : X.bary e.target.1 (e.target.2 + 2) (X.apex e.source) = -1 := by
  have hrot (i : Fin 3) : i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by decide +revert
  have h := bary_vertex e.source.1 (e.source.2 + 2) (e.source.2 + 2)
  have h0 : X.vertex e.source.1 e.source.2 = X.vertex e.target.1 (e.target.2 + 1) :=
    e.vertex_target_succ.symm
  have h1 : X.vertex e.source.1 (e.source.2 + 1) = X.vertex e.target.1 e.target.2 :=
    e.vertex_target.symm
  rw [if_pos rfl, bary, (hrot _).1, (hrot _).2, h0, h1] at h
  rw [bary, (hrot _).1, (hrot _).2, apex]
  simp only [planeDet] at h ⊢
  linear_combination -h

/-- The third vertex of the first triangle of a side is no vertex of the second triangle. -/
theorem apex_source_notMem : X.apex e.source ∉ range (X.vertex e.target.1) := by
  rintro ⟨i, hi⟩
  have h := e.bary_apex
  rw [← hi, bary_vertex] at h
  split_ifs at h

/-- The class of the invariant curve of a side at the vertices of the second triangle. -/
theorem curveClass_vertex_target (k : Fin 3) :
    curveClass e (X.vertex e.target.1 k) = -X.bary e.target.1 k (X.apex e.source) := by
  have hrot (i : Fin 3) : i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 ∧
      i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 1 ≠ i + 2 := by decide +revert
  have hcases (i k : Fin 3) : k = i ∨ k = i + 1 ∨ k = i + 2 := by decide +revert
  have h1 := bary_vertex e.source.1 (e.source.2 + 2) (e.source.2 + 2)
  have h2 := bary_vertex e.target.1 (e.target.2 + 2) (e.target.2 + 2)
  have h3 : X.vertex e.source.1 (e.source.2 + 2) ≠ X.vertex e.target.1 k :=
    fun h => e.apex_source_notMem ⟨k, h.symm⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩ := hrot e.target.2
  rw [if_pos rfl, bary, (hrot _).2.2.1, (hrot _).2.2.2.1] at h1 h2
  have hs : X.vertex e.source.1 e.source.2 = X.vertex e.target.1 (e.target.2 + 1) :=
    e.vertex_target_succ.symm
  have hf : X.vertex e.source.1 (e.source.2 + 1) = X.vertex e.target.1 e.target.2 :=
    e.vertex_target.symm
  rw [hs, hf] at h1
  have hi (a b : Fin 3) : X.vertex e.target.1 a = X.vertex e.target.1 b ↔ a = b :=
    (X.vertex_injective _).eq_iff
  simp only [curveClass, Finsupp.add_apply, Finsupp.single_apply, apex, if_neg h3,
    ← e.vertex_target_succ, ← e.vertex_target, normalDegree, framing, hi, bary, planeDet,
    Prod.fst_sub, Prod.snd_sub] at h1 h2 ⊢
  obtain rfl | rfl | rfl := hcases e.target.2 k
  · simp only [hr5, hr6, if_true, if_false]
    linear_combination h1
  · simp only [hr1, hr2, hr5.symm, hr7.symm, if_true, if_false]
    linear_combination h2
  · simp only [hr3, hr4, hr6.symm, hr7, if_true, if_false]
    linear_combination -h1

/-- The class of the invariant curve of a side away from the second triangle. -/
theorem curveClass_of_notMem {q : ℤ × ℤ} (hq : q ∉ range (X.vertex e.target.1)) :
    curveClass e q = if X.apex e.source = q then 1 else 0 := by
  have h1 : X.apex e.target ≠ q := fun h => hq ⟨_, h⟩
  have h2 : e.start ≠ q := fun h => hq ⟨_, e.vertex_target_succ.trans h⟩
  have h3 : e.finish ≠ q := fun h => hq ⟨_, e.vertex_target.trans h⟩
  simp only [curveClass, Finsupp.add_apply, Finsupp.single_apply, if_neg h1, if_neg h2, if_neg h3,
    add_zero]

/-- The axis of the third vertex in the chart of the first triangle of a side, apart from the
origin, lies in the chart of the second triangle, with the inverse coordinate. -/
theorem chartMap_single {u : ℂ} (hu : u ≠ 0) :
    X.chartMap e.source.1 (Pi.single (e.source.2 + 2) u) =
      X.chartMap e.target.1 (Pi.single (e.target.2 + 2) u⁻¹) := by
  have hrot (i : Fin 3) : i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide +revert
  have hcases (i k : Fin 3) : k = i ∨ k = i + 1 ∨ k = i + 2 := by decide +revert
  have hprod (f : Fin 3 → ℂ) (i : Fin 3) : ∏ l, f l = f i * f (i + 1) * f (i + 2) := by
    rw [Fin.prod_univ_three]
    fin_cases i
    · rfl
    · exact mul_rotate _ _ _
    · exact (mul_rotate _ _ _).symm
  have hz (q : X.Vertex) (hq : q.1 ∉ range (X.vertex e.target.1)) :
      (X.chartPoint e.source.1 (Pi.single (e.source.2 + 2) u)).1 q ≠ 0 := by
    change Function.extend _ _ _ _ ≠ 0
    by_cases h : q.1 ∈ range (X.vertex e.source.1)
    · obtain ⟨l, hl⟩ := h
      rw [← hl, (X.vertex_injective _).extend_apply]
      obtain rfl | rfl | rfl := hcases e.source.2 l
      · exact (hq ⟨_, e.vertex_target_succ.trans hl⟩).elim
      · exact (hq ⟨_, e.vertex_target.trans hl⟩).elim
      · rwa [Pi.single_eq_same]
    · rw [Function.extend_apply' _ _ _ h]
      exact one_ne_zero
  refine (chartMap_coordinate e.target.1 _ hz).symm.trans (congrArg _ (funext fun k => ?_))
  change ∏ q : X.Vertex, Function.extend (X.vertex e.source.1) _ 1 q.1 ^ X.bary e.target.1 k q.1 = _
  rw [prod_triangle e.source.1 (fun q => Function.extend (X.vertex e.source.1)
    (Pi.single (e.source.2 + 2) u) 1 q ^ X.bary e.target.1 k q) fun q hq => by
      rw [Function.extend_apply' _ _ _ hq, Pi.one_apply, one_zpow]]
  simp only [(X.vertex_injective _).extend_apply]
  rw [hprod _ e.source.2, Pi.single_eq_same, Pi.single_eq_of_ne (hrot _).1,
    Pi.single_eq_of_ne (hrot _).2]
  have h0 : X.vertex e.source.1 e.source.2 = X.vertex e.target.1 (e.target.2 + 1) :=
    e.vertex_target_succ.symm
  have h1 : X.vertex e.source.1 (e.source.2 + 1) = X.vertex e.target.1 e.target.2 :=
    e.vertex_target.symm
  have h2 : X.bary e.target.1 (e.target.2 + 2) (X.vertex e.source.1 (e.source.2 + 2)) = -1 :=
    e.bary_apex
  rw [h0, h1, bary_vertex, bary_vertex]
  obtain rfl | rfl | rfl := hcases e.target.2 k
  · simp
  · simp
  · rw [h2, Pi.single_eq_same, if_neg (hrot _).2.symm, if_neg (hrot _).1.symm]
    simp

/-- The **compact invariant curve** of an interior side: the axis of the third vertex in the chart
of the first triangle, and the fixed point of the second triangle. -/
noncomputable def line : C(OnePoint ℂ, X.ComplexPoints) :=
  OnePoint.continuousMapMk
    ⟨fun u => X.chartMap e.source.1 (Pi.single (e.source.2 + 2) u),
      continuous_chartMap_single _ _⟩
    (X.chartMap e.target.1 0) <| by
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have h := ((continuous_chartMap_single e.target.1 (e.target.2 + 2)).tendsto 0).comp
      (Filter.tendsto_inv₀_cobounded (α := ℂ))
    rw [Pi.single_zero] at h
    refine h.congr' ?_
    filter_upwards [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem
      (i := 0) trivial] with u hu
    refine (e.chartMap_single fun h2 => hu ?_).symm
    simp [h2]

end InteriorSide

end GromovWitten.ToricTriangulation
