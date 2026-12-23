/-
The two ends of an edge of an ideal triangulation.
-/
import Canon.Lemmas.Surface.PuncturedTriangulation

/-!
# The ends of an edge

The triangles of an ideal triangulation of a punctured surface close up in the closed surface: their
maps extend to the closed triangles, whose corners go to the punctures.  The closure of an edge then
contains two punctures at most, the images of the two ends of any side on this edge.

## Main results

* `FurtherNotions.LocallyPlanar.closure_edgeSet_inter`.
-/

open Filter Set Surface Topology

namespace FurtherNotions.LocallyPlanar

/-- **The ends of an edge.**  Let the maps of the triangles of an ideal triangulation, followed by a
map `ι` to a Hausdorff space, extend to continuous maps of the closed triangles that send the
corners off the range of `ι`.  Then the points of the closure of an edge off this range are the
images of the two ends of any side on the edge. -/
theorem closure_edgeSet_inter {S X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [T2Space X] {ι : S → X} (T : IdealTriangulation S F E) {φ : F → stdSimplex ℝ (Fin 3) → X}
    (hφ : ∀ f, Continuous (φ f)) (hT : ∀ f x, φ f (toSimplex x) = ι (T.faceMap f x))
    (hc : ∀ f k, φ f (triangleCorner k) ∉ range ι) (f : F) (k : Fin 3) :
    closure (ι '' T.edgeSet (T.side f k)) ∩ (range ι)ᶜ =
      {φ f (triangleCorner k), φ f (triangleCorner (k + 1))} := by
  have h3 : ∀ i k : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hzι⟩
    have hA : IsClosed (φ f '' {x | (x : Fin 3 → ℝ) (k + 2) = 0}) :=
      ((isClosed_eq ((continuous_apply (k + 2)).comp continuous_subtype_val)
        continuous_const).isCompact.image (hφ f)).isClosed
    obtain ⟨x, hx, rfl⟩ := closure_minimal (s := ι '' T.edgeSet (T.side f k)) (by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨f', k', t, hside, ht⟩ := IdealTriangulation.mem_edgeSet_iff_isSidePoint.1 hs
      obtain ⟨-, x, hx, -, rfl⟩ : ∃ t, T.IsSidePoint f k t s := by
        by_cases hne : (f', k') = (f, k)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
          exact ⟨t, ht⟩
        · exact ⟨1 - t, ht.opposite hne hside⟩
      exact ⟨toSimplex x, hx, hT f x⟩) hA hz
    by_cases h : ∃ i, (x : Fin 3 → ℝ) i = 1
    · obtain ⟨i, hi⟩ := h
      rw [eq_triangleCorner hi]
      obtain rfl | rfl | rfl := h3 i k
      · exact .inl rfl
      · exact .inr rfl
      · exact absurd (hx.symm.trans hi) zero_ne_one
    · exact absurd ⟨_, (hT f (ofSimplex x h)).symm⟩ hzι
  · -- the ends of the side are limits of its points
    have hend : ∀ (i : Fin 3) (a : ℝ), sideAt k a = Pi.single i 1 → a ∈ closure (Ioo (0 : ℝ) 1) →
        φ f (triangleCorner i) ∈ closure (ι '' T.edgeSet (T.side f k)) := by
      intro i a hi ha
      have hcont : Continuous (sideAt k) := continuous_pi fun j => by
        unfold sideAt
        split_ifs <;> fun_prop
      have hside : Tendsto (fun t : Ioo (0 : ℝ) 1 => sideAt k t) (comap Subtype.val (𝓝 a))
          (𝓝 (Pi.single i 1)) := hi ▸ (hcont.tendsto a).comp tendsto_comap
      have hlim : Tendsto (fun t : Ioo (0 : ℝ) 1 => toSimplex ⟨_, sideAt_mem k t.2.1 t.2.2⟩)
          (comap Subtype.val (𝓝 a)) (𝓝 (triangleCorner i)) :=
        tendsto_subtype_rng.2 hside
      have := mem_closure_iff_comap_neBot.1 ha
      refine mem_closure_of_tendsto (((hφ f).tendsto _).comp hlim) (.of_forall fun t => ?_)
      exact ⟨_, T.faceMap_mem_edgeSet (sideAt_add_two k t), (hT f _).symm⟩
    rw [closure_Ioo zero_ne_one] at hend
    rintro _ (rfl | rfl)
    · exact ⟨hend k 0 (by funext j; fin_cases k <;> fin_cases j <;> simp [sideAt]) (by simp),
        hc f k⟩
    · exact ⟨hend (k + 1) 1 (by funext j; fin_cases k <;> fin_cases j <;> simp [sideAt]) (by simp),
        hc f (k + 1)⟩

end FurtherNotions.LocallyPlanar
