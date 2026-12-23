/-
The parity of the number of Möbius circles of a nowhere singular line field.
-/
import Canon.Lemmas.FurtherTheory.LineFieldParity.Pushes
import Canon.Lemmas.FurtherTheory.LineFieldParity.Surface
import Canon.Lemmas.SimplicialComplex.BasisRealization

/-!
# Line fields without singular points

* `LineFieldParity.even_mobiusCount`: a line field without singular points is a Möbius band over
  an even number of boundary circles.
-/

open Set Topology Filter Geometry Geometry.SimplicialComplex

namespace LineFieldParity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X D : Set E}

/-- **Parity of the Möbius circles.**  A nowhere singular line field, of gleam `0`, has an even
number of Möbius circles. -/
theorem even_mobiusCount (L : RegionLineField ω X D) (h : L.singular = ∅) :
    Even L.mobiusCount := by
  have hC := L.surface_manifold
  obtain ⟨ε₀, hε₀, hQ⟩ := exists_isPairFamilyOn (isCompact_space_of_finite_faces hC.1) subset_rfl
    fun x hx => L.isPushOffAt x hx (by simp [h])
  -- one time for the points over the other circles
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ K ∈ {K | ∃ y ∈ (L.surface.boundary 2).space,
      K = connectedComponentIn (L.surface.boundary 2).space y}, ¬L.IsMobiusOn K →
        ∃ a, IsPointOf (fun z => L.pair z.1 z.2) (K ×ˢ Ioc 0 ε) a := by
    refine (isCycles_boundary hC).finite_components.eventually_all.2 fun K _ => ?_
    by_cases hK : L.IsMobiusOn K
    · exact Eventually.of_forall fun _ h => absurd hK h
    · obtain ⟨ε, hε, a, ha, hQa⟩ := not_not.1 hK
      filter_upwards [Ioc_mem_nhdsGT hε] with s hs _
      have hsub : K ×ˢ Ioc 0 s ⊆ K ×ˢ Ioc 0 ε :=
        Set.prod_mono_right (Ioc_subset_Ioc_right hs.2)
      exact ⟨a, ha.mono hsub, fun z hz => hQa z.1 hz.1 z.2 (hsub hz).2⟩
  obtain ⟨ε, hεK, hε⟩ := (hev.and (Ioc_mem_nhdsGT hε₀)).exists
  have hset : {K | (∃ y ∈ (L.surface.boundary 2).space,
      K = connectedComponentIn (L.surface.boundary 2).space y) ∧ L.IsMobiusOn K} =
      {K | (∃ y ∈ (L.surface.boundary 2).space,
        K = connectedComponentIn (L.surface.boundary 2).space y) ∧
          ¬∃ a, IsPointOf (fun z => L.pair z.1 z.2) (K ×ˢ Ioc 0 ε) a} := by
    ext K
    exact and_congr_right fun hK => ⟨fun hM ⟨a, ha, hQa⟩ => hM ⟨ε, hε.1, a, ha,
      fun y hy s hs => hQa (y, s) ⟨hy, hs⟩⟩, fun h => by_contra fun hM => h (hεK K hK hM)⟩
  rw [RegionLineField.mobiusCount, hset]
  exact even_ncard_circles hC (hQ.mono (Set.prod_mono_right (Ioc_subset_Ioc_right hε.2)))
    (convex_Ioc 0 ε) ⟨hε.1, le_rfl⟩

end LineFieldParity
