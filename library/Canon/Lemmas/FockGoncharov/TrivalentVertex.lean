/-
Vertices of valence three of a graph drawn on a space.
-/
import Canon.FockGoncharov.MarkedTrivalentGraph
import Mathlib.Topology.Order.IntermediateValue

/-!
# Vertices of valence three

* `FockGoncharov.IsMarkedTrivalentGraph.IsGraphOn.not_injOn_of_valence`: around a vertex of valence
  three a graph does not fit into the line.
-/

open Set
open scoped unitInterval Topology

namespace FockGoncharov.IsMarkedTrivalentGraph

variable {S : Type*} [TopologicalSpace S] {ι : Type*} {V : Finset S} {edge : ι → C(I, S)}

/-- The edge with the end `d`, run through from this end. -/
private def fromEnd (edge : ι → C(I, S)) (d : ι × Bool) : C(I, S) :=
  bif d.2 then (edge d.1).comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩ else edge d.1

private theorem fromEnd_zero (d : ι × Bool) : fromEnd edge d 0 = edgeEnd edge d := by
  rcases d with ⟨i, _ | _⟩
  · rfl
  · exact congrArg (edge i) unitInterval.symm_zero

private theorem fromEnd_mem_support (d : ι × Bool) (s : I) : fromEnd edge d s ∈ support V edge := by
  rcases d with ⟨i, _ | _⟩
  exacts [Or.inr (mem_iUnion.2 ⟨i, mem_range_self _⟩), Or.inr (mem_iUnion.2 ⟨i, mem_range_self _⟩)]

/-- Near their ends two edges do not meet. -/
private theorem IsGraphOn.eq_of_fromEnd_eq (hG : IsGraphOn V edge) {d e : ι × Bool} {s t : I}
    (hs : 0 < s) (hs' : (s : ℝ) < 1 / 2) (ht : (t : ℝ) < 1 / 2)
    (h : fromEnd edge d s = fromEnd edge e t) : d = e ∧ s = t := by
  have h0 : (0 : ℝ) < s := hs
  have h1 : s ≠ 0 ∧ s ≠ 1 ∧ unitInterval.symm s ≠ 0 ∧ unitInterval.symm s ≠ 1 := by
    simp only [ne_eq, Subtype.ext_iff, unitInterval.coe_symm_eq, Icc.coe_zero, Icc.coe_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  rcases d with ⟨i, _ | _⟩ <;> rcases e with ⟨j, _ | _⟩
  · obtain ⟨rfl, h2⟩ := hG.2 i j s t h1.1 h1.2.1 h
    exact ⟨rfl, h2⟩
  · have := congrArg Subtype.val (hG.2 i j _ (unitInterval.symm t) h1.1 h1.2.1 h).2
    rw [unitInterval.coe_symm_eq] at this
    linarith
  · have := congrArg Subtype.val (hG.2 i j (unitInterval.symm s) t h1.2.2.1 h1.2.2.2 h).2
    rw [unitInterval.coe_symm_eq] at this
    linarith
  · obtain ⟨rfl, h2⟩ := hG.2 i j (unitInterval.symm s) (unitInterval.symm t) h1.2.2.1 h1.2.2.2 h
    exact ⟨rfl, unitInterval.symm_bijective.injective h2⟩

/-- Around a vertex `v` of valence three a graph does not fit into the line: two of the three edges
would leave `v` on the same side. -/
theorem IsGraphOn.not_injOn_of_valence (hG : IsGraphOn V edge) {v : S} (hv : valence edge v = 3)
    {U : Set S} (hU : U ∈ 𝓝 v) {f : S → ℝ} (hf : ContinuousOn f (support V edge ∩ U)) :
    ¬ InjOn f (support V edge ∩ U) := by
  intro hinj
  obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ := ncard_eq_three.1 hv
  have hend : ∀ d ∈ ({x, y, z} : Set (ι × Bool)), fromEnd edge d 0 = v := fun d hd =>
    (fromEnd_zero d).trans (hs.symm.subset hd)
  -- the three edges stay in `U` up to some time `a`
  obtain ⟨a, ha0, ha, haU⟩ : ∃ a : I, 0 < a ∧ (a : ℝ) < 1 / 2 ∧
      ∀ d ∈ ({x, y, z} : Set (ι × Bool)), ∀ s ≤ a, fromEnd edge d s ∈ support V edge ∩ U := by
    have h : ∀ᶠ s in 𝓝 (0 : I), ∀ d ∈ ({x, y, z} : Set (ι × Bool)), fromEnd edge d s ∈ U :=
      (Set.toFinite _).eventually_all.2 fun d hd =>
        (fromEnd edge d).continuous.continuousAt.eventually_mem ((hend d hd).symm ▸ hU)
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨⟨min (1 / 3) (ε / 2), by positivity, (min_le_left _ _).trans (by norm_num)⟩,
      Subtype.coe_lt_coe.1 (by simpa using hε),
      (min_le_left _ _).trans_lt (by norm_num),
      fun d hd s hs => ⟨fromEnd_mem_support d s, h ?_ d hd⟩⟩
    have hs : (s : ℝ) ≤ min (1 / 3) (ε / 2) := hs
    rw [Subtype.dist_eq, Icc.coe_zero, Real.dist_0_eq_abs, abs_of_nonneg s.2.1]
    linarith [min_le_right (1 / 3) (ε / 2)]
  have hside : ∀ (r : ℝ), ∀ d ∈ ({x, y, z} : Set (ι × Bool)), ∀ e ∈ ({x, y, z} : Set (ι × Bool)),
      d ≠ e → 0 < r * (f (fromEnd edge d a) - f v) → 0 < r * (f (fromEnd edge e a) - f v) →
        False := by
    intro r d hd e he hde h1 h2
    wlog h : r * (f (fromEnd edge d a) - f v) ≤ r * (f (fromEnd edge e a) - f v) generalizing d e
    · exact this e he d hd hde.symm h2 h1 (le_of_not_ge h)
    have hc : ContinuousOn (fun s => f (fromEnd edge e s)) (Icc 0 a) :=
      hf.comp (fromEnd edge e).continuous.continuousOn fun s hs => haU e he s hs.2
    obtain ⟨t, ht, h3⟩ := intermediate_value_Icc ha0.le
      (continuousOn_const.mul (hc.sub continuousOn_const) : ContinuousOn
        (fun s => r * (f (fromEnd edge e s) - f v)) (Icc 0 a)) ⟨by simpa [hend e he] using h1.le, h⟩
    refine hde (hG.eq_of_fromEnd_eq ha0 ha ((Subtype.coe_le_coe.2 ht.2).trans_lt ha)
      (hinj (haU d hd a le_rfl) (haU e he t ht.2) ?_)).1
    have := mul_left_cancel₀ (left_ne_zero_of_mul h1.ne') h3
    linarith
  have h0 : ∀ d ∈ ({x, y, z} : Set (ι × Bool)),
      f (fromEnd edge d a) - f v < 0 ∨ 0 < f (fromEnd edge d a) - f v := by
    intro d hd
    refine lt_or_gt_of_ne fun h => ha0.ne' (hG.eq_of_fromEnd_eq (e := d) ha0 ha (t := 0) (by simp)
      (hinj (haU d hd a le_rfl) (haU d hd 0 ha0.le) ?_)).2
    rw [hend d hd]
    linarith
  have hx : x ∈ ({x, y, z} : Set (ι × Bool)) := by simp
  have hy : y ∈ ({x, y, z} : Set (ι × Bool)) := by simp
  have hz : z ∈ ({x, y, z} : Set (ι × Bool)) := by simp
  rcases h0 x hx with h1 | h1 <;> rcases h0 y hy with h2 | h2 <;> rcases h0 z hz with h3 | h3
  · exact hside (-1) x hx y hy hxy (by linarith) (by linarith)
  · exact hside (-1) x hx y hy hxy (by linarith) (by linarith)
  · exact hside (-1) x hx z hz hxz (by linarith) (by linarith)
  · exact hside 1 y hy z hz hyz (by linarith) (by linarith)
  · exact hside (-1) y hy z hz hyz (by linarith) (by linarith)
  · exact hside 1 x hx z hz hxz (by linarith) (by linarith)
  · exact hside 1 x hx y hy hxy (by linarith) (by linarith)
  · exact hside 1 x hx y hy hxy (by linarith) (by linarith)

end FockGoncharov.IsMarkedTrivalentGraph
