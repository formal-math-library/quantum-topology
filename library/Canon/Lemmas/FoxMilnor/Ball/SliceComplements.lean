/-
The complements of a slice disc of a homology ball, in the double of the ball and in its boundary.
-/
import Canon.Lemmas.FoxMilnor.Ball.DiscComplement
import Canon.Lemmas.FoxMilnor.Ball.DoubleMeridian
import Canon.Lemmas.TopManifold.CollarDouble.Tubes
import Canon.Lemmas.SingularHomology.HomologyOfPoint

/-!
# The complements of a slice disc of a homology ball

Let `X` be a Hausdorff `4`-manifold with boundary `Y` that has the integral homology of a point,
and let `D` be a slice disc in `X`.  The lift `Σ` of `D` to the double of `X` along `Y` with a
collar is a flat `2`-sphere, and `D ∩ Y` is a knot in `Y`.  Suppose that the complement of the
knot in `Y` is path connected with infinite cyclic first integral homology.  This file collects
what the proof of the Fox–Milnor theorem uses about the complements of `Σ` in the double and of
the knot in `Y`:

* the complement of the knot in `Y` carries the first homology of the complement of `D` in `X`
  (`FoxMilnor.surjective_homology_complInclusion_of_isSliceDisc`);
* the complement of `Σ` is path connected, its first integral homology is infinite cyclic, and
  its rational homology vanishes above degree one when that of the knot complement does
  (`FoxMilnor.pathConnectedSpace_compl_lift`,
  `FoxMilnor.nonempty_homology_one_compl_lift_addEquiv`,
  `FoxMilnor.subsingleton_homology_rat_compl_lift`);
* every point of `Σ`, and every point of the knot, has a flat chart with a product box whose
  punctured part carries the first homology of the complement
  (`FoxMilnor.exists_surjective_tube_lift`, `FoxMilnor.exists_surjective_tube_boundary`).

All of it comes from one fact about the ball, that the meridians of `D` at one of its points
generate the first homology of its complement (`FoxMilnor.exists_isCarriedNear_of_isSliceDisc`),
by propagation along `Σ` (`TopManifold.CollarDouble.isCarriedNear_compl_lift`) and the
Mayer–Vietoris sequence of the double.
-/

open Set Metric Topology CategoryTheory AlgebraicTopology TopManifold SingularHomology

namespace FoxMilnor

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  {Y D K : Set X}

/-- The complement of a slice disc in the boundary carries the first homology of its complement
in an acyclic `4`-manifold. -/
theorem surjective_homology_complInclusion_of_isSliceDisc
    (hX : IsAcyclic (ModuleCat.of ℤ ℤ) (Set.univ : Set X)) (hY : Y = boundary 4 X)
    (hD : IsSliceDisc D K) :
    Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (CollarDouble.complInclusion Y D))).hom := by
  obtain ⟨x₀, hx₀, -, h₀⟩ := exists_isCarriedNear_of_isSliceDisc hX hD
  obtain ⟨k, hkD, hkY⟩ := hD.nonempty_inter_boundary
  exact CollarDouble.surjective_homology_complInclusion hx₀ h₀
    hD.isPathConnected.isConnected.isPreconnected (fun z hz => hD.hasFlatChartAt_lift hY hz)
    (y := ⟨k, hY ▸ hkY⟩) hkD

section Inputs

variable [PathConnectedSpace ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ]

/-- The complement of the lift of a slice disc in the double of a homology ball is path
connected. -/
theorem pathConnectedSpace_compl_lift (hX : HasHomologyOfPoint ℤ X) (hD : IsSliceDisc D K) :
    PathConnectedSpace ↥(CollarDouble.lift Y D)ᶜ := by
  have := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_compl_of_isSliceDisc hX.isAcyclic_univ hD)
  obtain ⟨y₀⟩ := (inferInstance : Nonempty ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ)
  exact CollarDouble.pathConnectedSpace_compl_lift Y D y₀

/-- The first integral homology of the complement of the lift of a slice disc in the double of a
homology ball is infinite cyclic, when that of the complement of the disc in the boundary is. -/
theorem nonempty_homology_one_compl_lift_addEquiv (hX : HasHomologyOfPoint ℤ X)
    (hY : Y = boundary 4 X) (hD : IsSliceDisc D K)
    (hC : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ) ≃+ ℤ)) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(CollarDouble.lift Y D)ᶜ) ≃+ ℤ) := by
  have := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_compl_of_isSliceDisc hX.isAcyclic_univ hD)
  exact CollarDouble.nonempty_homology_compl_lift_addEquiv_int Y D
    (nonempty_homology_one_compl_addEquiv_of_isSliceDisc hX.isAcyclic_univ hD) hC
    (surjective_homology_complInclusion_of_isSliceDisc hX.isAcyclic_univ hY hD)

/-- The rational homology of the complement of the lift of a slice disc in the double of a
homology ball vanishes above degree one, when that of the complement of the disc in the boundary
does. -/
theorem subsingleton_homology_rat_compl_lift (hX : HasHomologyOfPoint ℤ X)
    (hY : Y = boundary 4 X) (hD : IsSliceDisc D K)
    (hC : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ) ≃+ ℤ))
    (hCℚ : ∀ k, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ)))
    (k : ℕ) (hk : 2 ≤ k) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of ↥(CollarDouble.lift Y D)ᶜ)) := by
  have := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_compl_of_isSliceDisc hX.isAcyclic_univ hD)
  exact CollarDouble.subsingleton_homology_rat_compl_lift Y D
    (nonempty_homology_one_compl_addEquiv_of_isSliceDisc hX.isAcyclic_univ hD) hC
    (surjective_homology_complInclusion_of_isSliceDisc hX.isAcyclic_univ hY hD)
    (subsingleton_homology_compl_of_isSliceDisc hX.isAcyclic_univ hD) hCℚ k hk

/-- **Chart tubes of the lift of a slice disc**: every point of the lift of a slice disc to the
double of a homology ball has a flat chart and a product box in it whose punctured part carries
the first integral homology of the complement of the lift. -/
theorem exists_surjective_tube_lift (hX : HasHomologyOfPoint ℤ X) (hY : Y = boundary 4 X)
    (hD : IsSliceDisc D K)
    (hC : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ) ≃+ ℤ)) :
    ∀ x ∈ CollarDouble.lift Y D,
      ∃ Φ : OpenPartialHomeomorph ↥(collarDouble Y) (EuclideanSpace ℝ (Fin (2 + 2))),
        x ∈ Φ.source ∧
        Φ '' (Φ.source ∩ CollarDouble.lift Y D) = Φ.target ∩ coordPlane (2 + 2) 2 ∧
        ∃ (T₀ : Set (EuclideanSpace ℝ (Fin 2))) (δ : ℝ), IsOpen T₀ ∧ Convex ℝ T₀ ∧
          Φ x ∈ FoxMilnor.flatCoord 2 '' (T₀ ×ˢ ball (0 : ℂ) δ) ∧
          FoxMilnor.flatCoord 2 '' (T₀ ×ˢ ball (0 : ℂ) δ) ⊆ Φ.target ∧
          ∃ hsub : Φ.symm '' (FoxMilnor.flatCoord 2 '' (T₀ ×ˢ ball (0 : ℂ) δ) \
              coordPlane (2 + 2) 2) ⊆ (CollarDouble.lift Y D)ᶜ,
            Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ ℤ)).map (SingularHomology.subspaceInclusion hsub)).hom := by
  exact forall_exists_tube_lift_of_isAcyclic hX.isAcyclic_univ hY hD hC
    (surjective_homology_complInclusion_of_isSliceDisc hX.isAcyclic_univ hY hD)

/-- **Chart tubes of the boundary of a slice disc**: every point of the boundary of a slice disc
in a homology ball has a flat chart in the boundary of the ball and a product box in it whose
punctured part carries the first integral homology of the complement of the boundary of the
disc. -/
theorem exists_surjective_tube_boundary (hX : HasHomologyOfPoint ℤ X) (hY : Y = boundary 4 X)
    (hD : IsSliceDisc D K)
    (hC : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ) ≃+ ℤ)) :
    ∀ x ∈ (Subtype.val ⁻¹' D : Set ↥Y),
      ∃ Φ : OpenPartialHomeomorph ↥Y (EuclideanSpace ℝ (Fin (1 + 2))),
        x ∈ Φ.source ∧
        Φ '' (Φ.source ∩ (Subtype.val ⁻¹' D : Set ↥Y)) = Φ.target ∩ coordPlane (1 + 2) 1 ∧
        ∃ (T₀ : Set (EuclideanSpace ℝ (Fin 1))) (δ : ℝ), IsOpen T₀ ∧ Convex ℝ T₀ ∧
          Φ x ∈ FoxMilnor.flatCoord 1 '' (T₀ ×ˢ ball (0 : ℂ) δ) ∧
          FoxMilnor.flatCoord 1 '' (T₀ ×ˢ ball (0 : ℂ) δ) ⊆ Φ.target ∧
          ∃ hsub : Φ.symm '' (FoxMilnor.flatCoord 1 '' (T₀ ×ˢ ball (0 : ℂ) δ) \
              coordPlane (1 + 2) 1) ⊆ (Subtype.val ⁻¹' D : Set ↥Y)ᶜ,
            Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ ℤ)).map (SingularHomology.subspaceInclusion hsub)).hom := by
  have := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_compl_of_isSliceDisc hX.isAcyclic_univ hD)
  obtain ⟨x₀, hx₀, -, h₀⟩ := exists_isCarriedNear_of_isSliceDisc hX.isAcyclic_univ hD
  intro y hy
  have hflat : HasFlatChartAt (1 + 2) 1 (Subtype.val ⁻¹' D : Set ↥Y) y := by
    subst hY
    rcases hD.isProperSubmanifold.2.2 y.1 hy with hα | hβ
    · exact absurd y.2 hα.notMem_boundary
    · exact hβ.hasFlatChartAt_boundary
  exact exists_flat_tube_of_isCarriedNear hy hflat
    (CollarDouble.isCarriedNear_compl_preimage_val
      (nonempty_homology_one_compl_addEquiv_of_isSliceDisc hX.isAcyclic_univ hD) hC
      (surjective_homology_complInclusion_of_isSliceDisc hX.isAcyclic_univ hY hD) hx₀ h₀
      (hD.isPathConnected_lift hY).isConnected.isPreconnected
      (fun z hz => hD.hasFlatChartAt_lift hY hz) hy)

end Inputs

end FoxMilnor
