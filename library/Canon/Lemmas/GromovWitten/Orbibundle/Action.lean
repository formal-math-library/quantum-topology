/-
The action of the multiplicative group on the total space of an orbibundle.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Basic
import Mathlib.Topology.Algebra.MulAction

/-!
# The action on an orbibundle

Maps out of the total space of an orbibundle are continuous when they are so in the charts.  The
complex numbers act on the total space over the base, and zero moves it to the zero section.

## Main results

* `GromovWitten.Orbibundle.continuous_of_chart`.
* `GromovWitten.Orbibundle.mul_scale`, `GromovWitten.Orbibundle.zero_scale`.
-/

open Set StableMappingClass.Moduli

universe u

noncomputable section

namespace GromovWitten.Orbibundle

variable {D v : ℕ} {B : Type u} [TopologicalSpace B] {chart : B → OrbifoldChart D B}
  {w : Fin v → ℕ} (E : Orbibundle chart w)

/-- Every vector lies in the chart at its base point. -/
theorem exists_mem_source (x : E.Total) : ∃ q ∈ (E.chartAt (E.proj x)).source ×ˢ univ,
    (E.chartAt (E.proj x)).toFun q = x := by
  obtain ⟨y, hy⟩ := E.exists_eq x
  exact ⟨(0, y), ⟨(E.chartAt _).zero_mem, mem_univ _⟩, hy⟩

variable {E} in
/-- **Continuity in the charts**, with a parameter. -/
theorem continuous_of_chart {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    {F : S × E.Total → Y} (h : ∀ b, ContinuousOn
      (fun q : S × (Fin D → ℂ) × (Fin v → ℂ) => F (q.1, (E.chartAt b).toFun q.2))
      (univ ×ˢ (E.chartAt b).source ×ˢ univ)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ W hW => ?_
  obtain ⟨q, hq, hx⟩ := E.exists_mem_source x
  have hopen : IsOpen ((E.chartAt (E.proj x)).source ×ˢ (univ : Set (Fin v → ℂ))) :=
    (E.chartAt _).isOpen_source.prod isOpen_univ
  have h1 := (h (E.proj x)).continuousAt (x := (s, q))
    ((isOpen_univ.prod hopen).mem_nhds ⟨mem_univ _, hq⟩)
  have hW' : W ∈ nhds (F (s, (E.chartAt (E.proj x)).toFun q)) := by rwa [hx]
  obtain ⟨A, hA, C, hC, hAC⟩ := mem_nhds_prod_iff.1
    (Filter.inter_mem (h1 hW') ((isOpen_univ.prod hopen).mem_nhds ⟨mem_univ s, hq⟩))
  obtain ⟨C', hC'C, hC', hqC'⟩ := mem_nhds_iff.1 hC
  have hC's : C' ⊆ (E.chartAt (E.proj x)).source ×ˢ univ := fun c hc =>
    (hAC (mk_mem_prod (mem_of_mem_nhds hA) (hC'C hc))).2.2
  refine Filter.mem_map.2 (mem_nhds_prod_iff.2 ⟨A, hA, _,
    ((E.chartAt _).isOpen_image C' hC's hC').mem_nhds ⟨q, hqC', hx⟩, ?_⟩)
  rintro ⟨a, _⟩ ⟨ha, c, hc, rfl⟩
  exact (hAC (mk_mem_prod ha (hC'C hc))).1

/-- The number one acts as the identity. -/
theorem one_scale (x : E.Total) : E.scale 1 x = x := by
  obtain ⟨q, hq, hx⟩ := E.exists_mem_source x
  rw [← hx, E.scale_apply _ _ hq.1]
  congr 2
  exact funext fun i => by simp [weightScale]

/-- The action is multiplicative. -/
theorem mul_scale (s t : ℂ) (x : E.Total) : E.scale (s * t) x = E.scale s (E.scale t x) := by
  obtain ⟨q, hq, hx⟩ := E.exists_mem_source x
  rw [← hx, E.scale_apply _ _ hq.1, E.scale_apply _ _ hq.1, E.scale_apply _ _ hq.1]
  congr 2
  exact funext fun i => by simp [weightScale, mul_pow, mul_assoc]

/-- The action moves the vectors over their base points. -/
theorem proj_scale (t : ℂ) (x : E.Total) : E.proj (E.scale t x) = E.proj x := by
  obtain ⟨q, hq, hx⟩ := E.exists_mem_source x
  rw [← hx, E.scale_apply _ _ hq.1, (E.chartAt _).proj_apply _ hq.1,
    (E.chartAt _).proj_apply _ hq.1]

/-- The number zero moves every vector to the zero vector. -/
theorem zero_scale (x : E.Total) : E.scale 0 x = E.zero (E.proj x) := by
  obtain ⟨q, hq, hx⟩ := E.exists_mem_source x
  rw [← hx, E.scale_apply _ _ hq.1, (E.chartAt _).proj_apply _ hq.1, E.zero_apply _ _ hq.1]
  congr 2
  exact funext fun i => by simp [weightScale, (E.weight_pos i).ne']

end GromovWitten.Orbibundle
