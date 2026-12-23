/-
A sphere with four punctures and a point of its decorated Teichmüller space.
-/
import Canon.Lemmas.Surface.LocallyPlanarSphere
import Canon.Lemmas.Teichmuller.LambdaProportional

/-!
# A decorated sphere with four punctures

* `Published2.exists_decoratedSphere`: the round sphere without four points has a hyperbolic metric
  of finite area with horocycles of a given length.
-/

open Set Teichmuller

namespace Published2

/-- The round sphere without some four points has a hyperbolic metric of finite area, with
horocycles of any given length at the four punctures. -/
theorem exists_decoratedSphere (h : {r : ℝ // 0 < r}) :
    ∃ (U : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (x : DecoratedSpace (Subtype.val : U → _)),
      Surface.IsPuncturedSurface (Subtype.val : U → _) 0 4 ∧ ∀ q, x.horocycleLength q = h := by
  have hc : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one).isConnected
  have : Infinite (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    refine infinite_coe_iff.2 (hc.isPreconnected.infinite_of_nontrivial
      ⟨EuclideanSpace.single 0 1, by simp, -EuclideanSpace.single 0 1, by simp, fun h => ?_⟩)
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    norm_num at this
  obtain ⟨W, hW⟩ :=
    Infinite.exists_subset_card_eq (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 4
  let U : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨(W : Set _)ᶜ, W.finite_toSet.isClosed.isOpen_compl⟩
  have hr : (range (Subtype.val : U → _))ᶜ = (W : Set _) := by
    rw [show range (Subtype.val : U → _) = (W : Set _)ᶜ from Subtype.range_coe, compl_compl]
  have hS : Surface.IsPuncturedSurface (Subtype.val : U → _) 0 4 :=
    ⟨Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm),
      U.isOpen.isOpenEmbedding_subtypeVal,
      by rw [hr]; exact W.finite_toSet, by rw [hr, ncard_coe_finset, hW]⟩
  obtain ⟨-, F, E, T, -⟩ := hS.isLocallyPlanar_sphere le_rfl
  obtain ⟨x, -⟩ := exists_point_lambdaLength hS T (y := fun _ => 1) fun _ => one_pos
  exact ⟨U, ⟨x.forget, fun _ => h⟩, hS, fun _ => rfl⟩

end Published2
