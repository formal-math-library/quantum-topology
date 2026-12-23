/-
The topological orientation of a smooth oriented 3-manifold.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.SmoothPiece

/-!
# A smooth oriented 3-manifold as a piece of itself

The classes of the positive simplices of the charts of a smooth oriented 3-manifold form an
orientation of the topological manifold, for which the identity is an oriented piece.

## Main results

* `FurtherTheorems.HomologySphereFiltration.exists_isOrientedPiece_id`: the orientation.
-/

open AlgebraicTopology Set Topology TopManifold Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.HomologySphereFiltration

open FiniteTypeFoundations FiniteTypeFoundations.LocalDegree

variable {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace Space W]

/-- The classes of an orientation of a smooth manifold, in any name of the dimension. -/
theorem exists_classes_hasSimplexClass [IsManifold (𝓡 3) 1 W] {n : ℕ} (hn : n ≠ 0)
    (e : finrank ℝ Space = n) (o : Manifold.Orientation (𝓡 3) W) :
    ∃ μ : ∀ w : W, homologyAlong ℤ ({w} : Set W) n,
      (∀ w, Submodule.span ℤ {μ w} = ⊤) ∧ IsLocallyConsistent ℤ n μ ∧
      ∀ w, HasSimplexClass (Manifold.continuousOn_extChartAt_symm_interior (I := 𝓡 3) w) w
        (Orientation.reindex ℝ Space (finCongr e) (o.toFun w)) (μ w) := by
  subst e
  obtain ⟨μ, h1, h2, h3⟩ := o.exists_isLocallyConsistent hn
  refine ⟨μ, h1, h2, fun w => ?_⟩
  simp only [finCongr_refl, Orientation.reindex_refl]
  exact h3 w

/-- A space with charts into Euclidean space is a manifold. -/
theorem isTopologicalManifold_of_chartedSpace [SecondCountableTopology W] :
    IsTopologicalManifold 3 W :=
  isTopologicalManifold_of_forall_exists_euclidean_chart fun x =>
    ⟨chartAt Space x, mem_chart_source Space x⟩

omit [T2Space W] in
/-- All its points are interior points. -/
theorem mem_manifoldInterior_of_chartedSpace (x : W) : x ∈ manifoldInterior 3 W :=
  notMem_boundary_of_mem_source (chartAt Space x) (mem_chart_source Space x)

/-- A locally consistent family of generators on all of a manifold without boundary. -/
theorem isFamilyOn_manifoldInterior [SecondCountableTopology W] {μ : ClassFamily 3 W}
    (hloc : IsLocallyConsistent ℤ 3 μ) (hgen : ∀ w, Submodule.span ℤ {μ w} = ⊤) :
    IsFamilyOn μ (manifoldInterior 3 W) := by
  have hu : manifoldInterior 3 W = univ :=
    eq_univ_of_forall mem_manifoldInterior_of_chartedSpace
  rw [hu]
  have := regularSpace_of_manifold (isTopologicalManifold_of_chartedSpace (W := W))
  have hi : IsOpenEmbedding (Subtype.val : ↥(univ : Set W) → W) :=
    isOpen_univ.isOpenEmbedding_subtypeVal
  obtain ⟨κ, hκ⟩ := homologyAlong.exists_map_eq (R := ℤ) _ hi μ
  refine ⟨isOpen_univ, fun x _ => ⟨(chartAt Space x).trans
      Homeomorph.ulift.symm.toOpenPartialHomeomorph, by simp⟩, κ,
    hloc.of_map_eq _ hi hκ, fun p => ?_, hκ⟩
  refine (span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map ℤ _ hi p 3) _).1 ?_
  rw [hκ]
  exact hgen p

/-- **An oriented smooth manifold is a piece of itself**, for one topological orientation. -/
theorem exists_isOrientedPiece_id [SecondCountableTopology W] [IsManifold (𝓡 3) ∞ W]
    (oW : Manifold.Orientation (𝓡 3) W) :
    ∃ o : TopManifold.Orientation 3 W, IsOrientedPiece oW o (id : W → W) := by
  obtain ⟨μ, hgen, hloc, hcl⟩ :=
    exists_classes_hasSimplexClass (by norm_num) finrank_euclideanSpace_fin oW
  obtain ⟨o, ho⟩ := exists_orientation isTopologicalManifold_of_chartedSpace
    (isFamilyOn_manifoldInterior hloc hgen)
  refine ⟨o, IsOpenEmbedding.id, fun w => ?_⟩
  have hw : w ∈ manifoldInterior 3 W := mem_manifoldInterior_of_chartedSpace w
  have key : ∀ (D : Set Space) (_ : D = interior (extChartAt (𝓡 3) w).target)
      (hg : ContinuousOn (extChartAt (𝓡 3) w).symm D), HasSimplexClass hg w
        (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin) (oW.toFun w)) (μ w) := by
    rintro _ rfl _
    exact hcl w
  have h := key _ (isOpen_extChartAt_target w).interior_eq.symm (continuousOn_extChartAt_symm w)
  rw [← ho w hw, ← localClass_eq o ⟨w, hw⟩] at h
  exact ⟨continuousOn_extChartAt_symm w, hw, h⟩

end FurtherTheorems.HomologySphereFiltration

end
