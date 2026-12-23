/-
Closed oriented three-manifolds with homeomorphic topological orientations.
-/
import Canon.Bordism.DiffeoClass
import Canon.Lemmas.FurtherProofs.UniversalPairing.Recognition.Proofs.TopologicalOrientation

/-!
# Orientedly homeomorphic closed three-manifolds are diffeomorphic

A homeomorphism of closed smooth oriented three-manifolds which preserves the topological
orientations is isotopic to a diffeomorphism, which preserves the smooth orientations.  So the class
of a closed oriented three-manifold depends on its topology alone.

* `UniversalPairing.mk_eq_of_homeomorph_of_preservesOn`.
-/

open AlgebraicTopology Set Filter Topology Manifold TopManifold BordismB

open scoped ContDiff unitInterval

noncomputable section

namespace UniversalPairing

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **Closed manifolds whose topological orientations correspond** under a homeomorphism have the
same class. -/
theorem mk_eq_of_homeomorph_of_preservesOn {X Y : ClosedOrientedManifold 3}
    {oX : TopManifold.Orientation 3 X.carrier} {oY : TopManifold.Orientation 3 Y.carrier}
    (hX : IsTopologicalOrientation X.orientation oX)
    (hY : IsTopologicalOrientation Y.orientation oY) (ψ : X.carrier ≃ₜ Y.carrier)
    (h : oX.PreservesOn oY ψ univ) : DiffeoClass.mk X = DiffeoClass.mk Y := by
  have hM : ∀ Z : ClosedOrientedManifold 3, IsTopologicalManifold 3 Z.carrier := fun Z => by
    have : SecondCountableTopology Z.carrier :=
      ChartedSpace.secondCountable_of_sigmaCompact E3 Z.carrier
    exact .of_chartedSpace_euclideanSpace
  obtain ⟨T, hT, -, hreg⟩ := Canon.Smoothing.exists_isIsotopicToIdRel_regular ψ
    (isCompact_univ (X := X.carrier)) isClosed_empty (empty_subset _) isOpen_univ
    (subset_univ _)
  have hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (T.trans ψ) := fun x => hreg (Or.inl (mem_univ x))
  have hTo : X.orientation.HomeomorphPreserves X.orientation T := by
    obtain ⟨H, hH, -⟩ := hT.exists_homotopy
    let F : I → X.carrier ≃ₜ X.carrier := fun t =>
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hH t))
        (H.continuous.comp (by fun_prop))
    have h1 : F 1 = T := Homeomorph.ext fun x => H.map_one_left x
    rw [← h1]
    exact Surface.homeomorphPreserves_of_isotopy (F := F) H.continuous
      (Homeomorph.ext fun x => H.map_zero_left x)
      (fun _ _ _ => BoundarylessManifold.isInteriorPoint) 1
  refine DiffeoClass.mk_eq_mk.2 ⟨hd.diffeomorphOfBijective (T.trans ψ).bijective, fun x => ?_⟩
  have hbij : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (T.trans ψ) x) := by
    rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hd x) (by simp)]
    exact ((hd x).mfderivToContinuousLinearEquiv (by simp)).bijective
  refine (Orientation.preservesAt_or_neg X.orientation Y.orientation hbij).resolve_right
    fun hneg => ?_
  have hXi : ∀ x : X.carrier, x ∈ manifoldInterior 3 X.carrier := fun x {_} =>
    notMem_boundary_of_mem_source (chartAt E3 x) (mem_chart_source _ x)
  obtain ⟨φ, hφ, hs⟩ := exists_positive_coordinates (hM X) X.orientation (hXi x)
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ φ.source, φ w = x := ⟨φ.symm x, φ.map_target hφ, φ.right_inv hφ⟩
  let φ' : OpenPartialHomeomorph E3 X.carrier := φ.trans T.toOpenPartialHomeomorph
  have hw' : w ∈ φ'.source := ⟨hw, trivial⟩
  have h1 : X.orientation.HasLocalSign φ' w 1 := (hs w hw).comp_homeomorphPreserves
    (φ.continuousAt hw) BoundarylessManifold.isInteriorPoint hTo
  have hψ : IsOpenEmbedding ((univ : Set X.carrier).domRestrict ψ) :=
    ψ.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  have h2 : Y.orientation.HasLocalSign (ψ ∘ φ') w 1 :=
    (hX.carries_iff_hasLocalSign hY (hM X) (hM Y) isOpen_univ hψ hw' (mem_univ _) h1).1
      ((KneserMilnor.preservesOn_iff (hM X) (hM Y) isOpen_univ hψ).1 h _ (mem_univ _) (hXi _))
  have h3 : Y.orientation.HasLocalSign (ψ ∘ φ') w (-1) := by
    have := ((hs w hw).comp_preservesAt φ.open_source φ.continuousOn φ.injOn hw (hd _) hneg).neg
    rwa [Orientation.neg_neg] at this
  exact absurd (h2.unique φ.open_source ((T.trans ψ).continuous.comp_continuousOn φ.continuousOn)
    (fun a ha b hb e => φ.injOn ha hb ((T.trans ψ).injective e)) hw h3) (by norm_num)

end UniversalPairing
