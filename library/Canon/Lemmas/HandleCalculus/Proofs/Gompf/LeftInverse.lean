/-
Smooth left inverses of discs in manifolds.
-/
import Canon.Lemmas.Manifold.FamilyIsotopy
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth left inverses of discs in manifolds

A map of a vector space to a manifold which is injective on a compact set and immersive there has a
smooth left inverse on this set which is defined on the whole manifold.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {σ : V → M}

/-- The chart at an interior point is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_extChartAt {x : M} (hx : I.IsInteriorPoint x) :
    IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ (extChartAt I x) x :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx
    (eventually_of_mem (chart_source_mem_nhds H x) fun _ hy => contMDiffAt_extChartAt' hy)
    (isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)).bijective

/-- An immersion has a smooth left inverse near each of its points which lie in the interior. -/
theorem exists_contMDiffOn_leftInverse_near {x₀ : V} (hx₀ : I.IsInteriorPoint (σ x₀))
    (hσ : ∀ᶠ x in 𝓝 x₀, ContMDiffAt 𝓘(ℝ, V) I ∞ σ x)
    (hd : Injective (mfderiv 𝓘(ℝ, V) I σ x₀)) :
    ∃ (g : M → V) (U : Set M), U ∈ 𝓝 (σ x₀) ∧ ContMDiffOn I 𝓘(ℝ, V) ∞ g U ∧
      ∀ᶠ x in 𝓝 x₀, g (σ x) = x := by
  have hχ := isLocalDiffeomorphAt_extChartAt (I := I) hx₀
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (hσ.and
    (hσ.self_of_nhds.continuousAt.eventually_mem (extChartAt_source_mem_nhds (I := I) (σ x₀))))
  have hg : ContDiffOn ℝ ∞ (extChartAt I (σ x₀) ∘ σ) O := contMDiffOn_iff_contDiffOn.1
    (contMDiffOn_extChartAt.comp (fun x hx => (hO x hx).1.contMDiffWithinAt) fun x hx => by
      rw [mem_preimage, ← extChartAt_source I]
      exact (hO x hx).2)
  have hgd : Injective (fderiv ℝ (extChartAt I (σ x₀) ∘ σ) x₀) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp x₀ (hχ.mdifferentiableAt (by simp))
      (hσ.self_of_nhds.mdifferentiableAt (by simp))]
    exact (hχ.mfderivToContinuousLinearEquiv (by simp)).injective.comp hd
  obtain ⟨h, W, hWo, hxW, hh, hhg⟩ := Manifold.exists_contDiffOn_leftInverse_near hOo hxO hg hgd
  exact ⟨h ∘ extChartAt I (σ x₀), (extChartAt I (σ x₀)).source ∩ extChartAt I (σ x₀) ⁻¹' W,
    inter_mem (extChartAt_source_mem_nhds _)
      ((continuousAt_extChartAt (I := I) (σ x₀)).preimage_mem_nhds (hWo.mem_nhds hxW)),
    hh.contMDiffOn.comp (contMDiffOn_extChartAt.mono fun y hy => by
      rw [← extChartAt_source I]
      exact hy.1) fun y hy => hy.2, hhg⟩

/-- **A smooth left inverse on a compact set.** -/
theorem exists_contMDiff_leftInverse [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
    {C : Set V}
    (hC : IsCompact C) (hσ : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, V) I ∞ σ y)
    (hinj : InjOn σ C) (hd : ∀ x ∈ C, Injective (mfderiv 𝓘(ℝ, V) I σ x)) :
    ∃ Ψ : M → V, ContMDiff I 𝓘(ℝ, V) ∞ Ψ ∧ ∀ x ∈ C, Ψ (σ x) = x := by
  have hcont : ContinuousOn σ C := fun x hx =>
    (hσ x hx).self_of_nhds.continuousAt.continuousWithinAt
  obtain ⟨Ψ, hΨ⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) I (F := V)
    (t := fun y => {v | ∀ x ∈ C, σ x = y → v = x})
    (fun y v hv w hw a b _ _ hab x hx hxy => by
      rw [hv x hx hxy, hw x hx hxy]
      exact Convex.combo_self hab x) fun y₀ => by
    by_cases hy₀ : y₀ ∈ σ '' C
    · obtain ⟨x₀, hx₀, rfl⟩ := hy₀
      obtain ⟨g, U, hU, hg, hgσ⟩ := exists_contMDiffOn_leftInverse_near
        (BoundarylessManifold.isInteriorPoint) (hσ x₀ hx₀) (hd x₀ hx₀)
      obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 hgσ
      have hK : IsClosed (σ '' (C \ W)) :=
        ((hC.diff hWo).image_of_continuousOn (hcont.mono sdiff_subset)).isClosed
      refine ⟨U ∩ (σ '' (C \ W))ᶜ, inter_mem hU (hK.isOpen_compl.mem_nhds ?_), g,
        hg.mono inter_subset_left, ?_⟩
      · rintro ⟨x, ⟨hx, hxW'⟩, he⟩
        exact hxW' (hinj hx hx₀ he ▸ hxW)
      · rintro _ ⟨-, hy⟩ x hx rfl
        exact hW x (by_contra fun h => hy ⟨x, ⟨hx, h⟩, rfl⟩)
    · exact ⟨(σ '' C)ᶜ, (hC.image_of_continuousOn hcont).isClosed.isOpen_compl.mem_nhds hy₀,
        fun _ => 0, contMDiffOn_const, fun y hy x hx hxy => (hy ⟨x, hx, hxy⟩).elim⟩
  exact ⟨Ψ, Ψ.contMDiff, fun x hx => hΨ (σ x) x hx rfl⟩

end HandleCalculus.Gompf
