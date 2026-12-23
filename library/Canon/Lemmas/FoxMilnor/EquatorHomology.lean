/-
The equator carries the first homology of the complement of a double.
-/
import Canon.Lemmas.FoxMilnor.DoubleCollar
import Canon.Lemmas.SingularHomology.MayerVietorisSymmetric
import Canon.Lemmas.SingularHomology.Basic

/-!
# The first homology of the complement of a double comes from the equator

Let `D` be a closed nonempty subset of the closed unit ball of `ℝⁿ` such that the complement of
its double in the unit sphere of `ℝⁿ⁺¹` has infinite cyclic first integral homology, and such
that the complement of the double in the equator is path connected.  Then the inclusion of the
complement in the equator is surjective on first integral homology
(`FoxMilnor.surjective_homology_equatorCompl`): the two pieces of the complement are exchanged by
the reflection and meet in a collar of the equator, which deforms onto the equator.
-/

open Metric Set TopManifold CategoryTheory AlgebraicTopology
open scoped unitInterval

namespace FoxMilnor

variable {n : ℕ} {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}

/-- The reflection carries the lower piece onto the upper piece. -/
theorem reflectCompl_image_lowerPiece (D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    reflectCompl D '' lowerPiece D = upperPiece D := by
  rw [← reflectCompl_image_upperPiece, image_image]
  simp

/-- The inclusion of the equator into its collar is a homotopy equivalence: the collar deforms
onto the equator along the meridians. -/
noncomputable def equatorCollarHomotopyEquiv (hD : IsClosed D) (hne : D.Nonempty) :
    ContinuousMap.HomotopyEquiv ↥(equator n ⁻¹' double n D)ᶜ ↥(collarCompl D) where
  toFun := ⟨fun y => ⟨equatorCompl D y, equatorCompl_mem_collarCompl hD hne y⟩,
    (continuous_equatorCompl D).subtype_mk _⟩
  invFun := ⟨collarProj D, continuous_collarProj D⟩
  left_inv :=
    ⟨{ toFun := fun p => p.2
       continuous_toFun := continuous_snd
       map_zero_left := fun y => (collarProj_equatorCompl D y _).symm
       map_one_left := fun _ => rfl }⟩
  right_inv := ContinuousMap.Homotopic.symm
    ⟨{ toFun := collarSlide D
       continuous_toFun := continuous_collarSlide D
       map_zero_left := collarSlide_zero D
       map_one_left := fun w => Subtype.ext (collarSlide_one D w) }⟩

/-- The collar of the equator is path connected when the complement of the double in the equator
is. -/
theorem isPathConnected_collarCompl (hD : IsClosed D) (hne : D.Nonempty)
    [PathConnectedSpace ↥(equator n ⁻¹' double n D)ᶜ] : IsPathConnected (collarCompl D) := by
  have hsub : range (equatorCompl D) ⊆ collarCompl D := by
    rintro _ ⟨y, rfl⟩
    exact equatorCompl_mem_collarCompl hD hne y
  obtain ⟨x₀, hx₀, hjoin⟩ := isPathConnected_range (continuous_equatorCompl D)
  refine ⟨x₀, hsub hx₀, fun {w} hw => ?_⟩
  have h1 : JoinedIn (collarCompl D) x₀ (equatorCompl D (collarProj D ⟨w, hw⟩)) :=
    (hjoin (mem_range_self _)).mono hsub
  have h2 : JoinedIn (collarCompl D) w (equatorCompl D (collarProj D ⟨w, hw⟩)) :=
    ⟨{ toFun := fun t => (collarSlide D (t, ⟨w, hw⟩) : ↥(double n D)ᶜ)
       continuous_toFun := continuous_subtype_val.comp ((continuous_collarSlide D).comp
        (continuous_id.prodMk continuous_const))
       source' := by rw [collarSlide_zero]
       target' := collarSlide_one D ⟨w, hw⟩ }, fun t => (collarSlide D (t, ⟨w, hw⟩)).2⟩
  exact h1.trans h2.symm

/-- The inclusion of the collar of the equator into the complement of the double is surjective on
first integral homology, when that homology is infinite cyclic and the complement of the double
in the equator is path connected. -/
theorem surjective_homology_collarCompl (hD : IsClosed D) (hne : D.Nonempty)
    [PathConnectedSpace ↥(equator n ⁻¹' double n D)ᶜ]
    (hH : Nonempty (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(double n D)ᶜ) ≃+ ℤ)) :
    Function.Surjective (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(collarCompl D), ↥(double n D)ᶜ)))).hom := by
  have key : ∀ W : Set ↥(double n D)ᶜ, upperPiece D ∩ lowerPiece D = W → IsPathConnected W →
      Function.Surjective (((singularHomologyFunctor (ModuleCat ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥W, ↥(double n D)ᶜ)))).hom := by
    rintro W rfl hW
    exact SingularHomology.surjective_map_inter_of_homeomorph_swap (reflectCompl D)
      (isOpen_upperPiece D) (isOpen_lowerPiece D) (upperPiece_union_lowerPiece hD hne)
      (reflectCompl_image_upperPiece D) (reflectCompl_image_lowerPiece D) hW hH
  exact key _ (upperPiece_inter_lowerPiece D) (isPathConnected_collarCompl hD hne)

/-- **The first homology of the complement of a double comes from the equator.**  The inclusion
of the complement of the double in the equator into the complement of the double in the sphere is
surjective on first integral homology, when that homology is infinite cyclic and the complement
in the equator is path connected. -/
theorem surjective_homology_equatorCompl (hD : IsClosed D) (hne : D.Nonempty)
    [PathConnectedSpace ↥(equator n ⁻¹' double n D)ᶜ]
    (hH : Nonempty (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(double n D)ᶜ) ≃+ ℤ)) :
    Function.Surjective (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (⟨equatorCompl D, continuous_equatorCompl D⟩ :
        C(↥(equator n ⁻¹' double n D)ᶜ, ↥(double n D)ᶜ)))).hom := by
  have h1 := surjective_homology_collarCompl hD hne hH
  have h2 : Function.Surjective (((singularHomologyFunctor (ModuleCat ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (equatorCollarHomotopyEquiv hD hne).toFun)).hom :=
    (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ ℤ) 1
      (equatorCollarHomotopyEquiv hD hne)).surjective
  have h3 : ((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (⟨equatorCompl D, continuous_equatorCompl D⟩ :
        C(↥(equator n ⁻¹' double n D)ᶜ, ↥(double n D)ᶜ)))
      = ((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom (equatorCollarHomotopyEquiv hD hne).toFun) ≫
        ((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(collarCompl D), ↥(double n D)ᶜ))) := by
    rw [← Functor.map_comp]
    rfl
  rw [h3, ModuleCat.hom_comp]
  exact h1.comp h2

end FoxMilnor
