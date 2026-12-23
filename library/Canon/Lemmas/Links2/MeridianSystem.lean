/-
Collections of meridian curves and the complement of the curves.
-/
import Canon.Lemmas.Links2.AttachingCircles.Embedded
import Canon.Published2.MeridianSystem

/-!
# Collections of meridian curves

The disjoint meridian curves of a handlebody whose classes are linearly independent are those that
together do not separate the boundary surface.

## Main results

* `Published2.Links.MeridianSystem.exists_isEmbedding`: meridian curves are embedded circles.
* `Published2.Links.MeridianSystem.isCollection_range_iff`: the criterion.
-/

open Function Metric Set Topology

namespace Published2.Links.MeridianSystem

open Published2.MeridianSystem

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {g : ℕ}
  {B : Set M} {Δ : Set (frontier B)}

/-- A meridian curve is an embedded circle of the boundary surface. -/
theorem exists_isEmbedding [T2Space (frontier B)] {D : Set M} {α : Set (frontier B)}
    (h : IsMeridianDisk B D ((↑) '' α)) :
    ∃ c : C(Circle, frontier B), IsEmbedding c ∧ range c = α := by
  obtain ⟨⟨f, ⟨U, -, hBU, hf⟩, hinj, -, -, hfα⟩, -⟩ := h
  have hsub : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u =>
    mem_closedBall_zero_iff.2 u.norm_coe.le
  have hmem : ∀ u : Circle, f u ∈ ((↑) '' α : Set M) := fun u =>
    hfα.subset (mem_image_of_mem f (mem_sphere_zero_iff_norm.2 u.norm_coe))
  let c : C(Circle, frontier B) := ⟨fun u => ⟨f u, image_subset_iff.2 (fun x _ => x.2) (hmem u)⟩,
    ((hf.continuousOn.mono hBU).comp_continuous continuous_subtype_val hsub).subtype_mk _⟩
  refine ⟨c, (c.continuous.isClosedEmbedding fun u v huv => Circle.ext
    (hinj (hsub u) (hsub v) (congrArg Subtype.val huv))).isEmbedding,
    Subtype.val_injective.image_injective ?_⟩
  rw [← hfα, ← range_comp]
  ext x
  exact ⟨fun ⟨u, hu⟩ => ⟨u, mem_sphere_zero_iff_norm.2 u.norm_coe, hu⟩,
    fun ⟨z, hz, hx⟩ => ⟨⟨z, hz⟩, hx⟩⟩

/-- **Collections of meridian curves.**  On a surface of genus `g` the curves `α i` form a
collection exactly when they are disjoint meridian curves off the distinguished disks and do not
separate the surface. -/
theorem isCollection_range_iff {α : Fin g → Set (frontier B)} :
    IsCollection g B Δ (range α) ↔ Surface.IsOfType (frontier B) g 0 0 ∧
      (∀ i, (∃ D, IsMeridianDisk B D ((↑) '' α i)) ∧ Disjoint (α i) Δ) ∧
      (Pairwise fun i j => Disjoint (α i) (α j)) ∧ IsConnected (⋃ i, α i)ᶜ := by
  refine and_congr_right fun hB => ⟨?_, ?_⟩
  · rintro ⟨c, hα, hc, hd, hli⟩
    have hinj : ∀ {i j}, range (c i) = range (c j) → i = j := fun {i j} h => by
      by_contra hij
      have h1 : Disjoint (range (c i)) (range (c j)) := hd hij
      exact (range_nonempty (c i)).ne_empty (disjoint_self.1 (h.symm ▸ h1))
    choose σ hσ using fun i => hα.subset (mem_range_self i)
    have hσi : Injective σ := Finite.injective_iff_surjective.2 fun j => by
      obtain ⟨i, hi⟩ := hα.superset (mem_range_self j)
      exact ⟨i, hinj ((hσ i).trans hi)⟩
    refine ⟨fun i => hσ i ▸ (hc (σ i)).2, fun i j hij => ?_, ?_⟩
    · show Disjoint (α i) (α j)
      rw [← hσ i, ← hσ j]
      exact hd (hσi.ne hij)
    · rw [← sUnion_range, hα, sUnion_range]
      exact (AttachingCircles.linearIndependent_curveClass_iff_of_isEmbedding hB
        (fun i => (hc i).1) hd).1 hli
  · rintro ⟨hα, hd, hconn⟩
    obtain ⟨e⟩ := FloerAnalysis.SmallGenus.nonempty_homeomorph_standard hB
    have : T2Space (frontier B) := e.symm.t2Space
    choose c hc hcα using fun i => exists_isEmbedding (hα i).1.choose_spec
    obtain rfl : (fun i => range (c i)) = α := funext hcα
    exact ⟨c, rfl, fun i => ⟨hc i, hα i⟩, hd,
      (AttachingCircles.linearIndependent_curveClass_iff_of_isEmbedding hB hc hd).2 hconn⟩

end Published2.Links.MeridianSystem
