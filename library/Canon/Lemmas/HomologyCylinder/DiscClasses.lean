/-
The fundamental classes of the disc and the 3-ball along the two hemispheres.
-/
import Canon.Lemmas.HomologyCylinder.DiscModel
import Canon.Lemmas.SingularHomology.Basic

/-!
# The classes of the disc and the ball

A generator of the ball modulo its sphere and one of the disc modulo its circle correspond under
both hemispheres, with opposite signs.

## Main results

* `HomologyCylinder.Disc.exists_classes`: the pair of generators.
* `HomologyCylinder.Disc.orientation_plus_of_eq`, `HomologyCylinder.Disc.orientation_minus_of_eq`:
  the two equations, stated on sets equal to the sphere and the circle.
-/

open CategoryTheory Set Metric AlgebraicTopology TopManifold

noncomputable section

namespace HomologyCylinder.Disc

/-- A generator of the ball modulo its sphere, with the class of the disc which the upper
hemisphere carries to its boundary and the lower one to the negative of its boundary. -/
theorem exists_classes :
    ∃ (d : relativeHomology ℤ (univ : Set D2) (ballSphere 2) (subset_univ _) 2)
      (z : relativeHomology ℤ (univ : Set D3) (ballSphere 3) (subset_univ _) 3),
      Submodule.span ℤ {d} = ⊤ ∧ Submodule.span ℤ {z} = ⊤ ∧
      ∀ ε : ℤˣ, (relativeHomology.fromAbsolute ℤ (ballSphere 3) (range (hemisphere (-ε)))
          (range_hemisphere_subset (-ε)) 2).hom
        ((relativeHomology.boundary ℤ univ (ballSphere 3) (subset_univ _) 2).hom z) =
        (ε : ℤ) • (relativeHomology.map ℤ (hemisphere ε) (subset_univ (ballSphere 2))
          (range_hemisphere_subset (-ε)) (mapsTo_hemisphere_univ ε) (mapsTo_hemisphere_circle ε)
          2).hom d := by
  obtain ⟨z, hzb⟩ := relativeHomology.exists_bijective_smul_ball ℤ 3
  have hz : Submodule.span ℤ {z} = ⊤ := (span_singleton_eq_top_iff_bijective_smul hzb z).2 hzb
  set F := fun ε : ℤˣ => (relativeHomology.boundary ℤ univ (ballSphere 3) (subset_univ _) 2 ≫
    relativeHomology.fromAbsolute ℤ (ballSphere 3) (range (hemisphere ε))
      (range_hemisphere_subset ε) 2).hom with hF
  set P := fun ε : ℤˣ => (relativeHomology.map ℤ (hemisphere ε) (subset_univ (ballSphere 2))
    (range_hemisphere_subset (-ε)) (mapsTo_hemisphere_univ ε) (mapsTo_hemisphere_circle ε) 2).hom
    with hP
  obtain ⟨d, hd⟩ := (bijective_map_hemisphere 1 2).2 (F (-1) z)
  have hdb : Submodule.span ℤ {d} = ⊤ :=
    LinearMap.span_singleton_eq_top_of_apply _ (bijective_map_hemisphere 1 2).1 (by
      rw [hd]
      exact LinearMap.span_singleton_apply_eq_top (F (-1)) (bijective_boundaryPart (-1)).2 hz)
  refine ⟨d, z, hdb, hz, fun ε => ?_⟩
  change F (-ε) z = (ε : ℤ) • P ε d
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [Units.val_one, one_smul]
    exact hd.symm
  · -- transport the equation of the upper hemisphere by the reflection
    rw [show (((-1 : ℤˣ) : ℤ)) = -1 from rfl]
    refine Eq.trans ?_ (neg_one_zsmul _).symm
    have hB : MapsTo reflection (range (hemisphere (-1))) (range (hemisphere (- -1))) :=
      mapsTo_reflection_range (-1)
    set G := (relativeHomology.map ℤ reflection (range_hemisphere_subset (-1))
      (range_hemisphere_subset (- -1)) mapsTo_reflection_sphere hB 2).hom with hG
    have hGF : G (F (-1) z) = -F (- -1) z := by
      have e1 := relativeHomology.fromAbsolute_naturality ℤ reflection (range_hemisphere_subset (-1))
        (range_hemisphere_subset (- -1)) mapsTo_reflection_sphere hB 2
      have e2 := relativeHomology.boundary_naturality ℤ reflection (subset_univ (ballSphere 3))
        (subset_univ (ballSphere 3)) (mapsTo_univ _ _) mapsTo_reflection_sphere 2
      have e3 : relativeHomology.boundary ℤ univ (ballSphere 3) (subset_univ _) 2 ≫
          relativeHomology.fromAbsolute ℤ (ballSphere 3) (range (hemisphere (-1)))
            (range_hemisphere_subset (-1)) 2 ≫
          relativeHomology.map ℤ reflection (range_hemisphere_subset (-1))
            (range_hemisphere_subset (- -1)) mapsTo_reflection_sphere hB 2 =
          -(relativeHomology.boundary ℤ univ (ballSphere 3) (subset_univ _) 2 ≫
            relativeHomology.fromAbsolute ℤ (ballSphere 3) (range (hemisphere (- -1)))
              (range_hemisphere_subset (- -1)) 2) := by
        rw [e1, ← Category.assoc, e2, map_reflection, Category.assoc, Preadditive.neg_comp,
          Category.id_comp]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e3) z
    have hGP : G (P 1 d) = P (-1) d := by
      have e4 : relativeHomology.map ℤ (hemisphere 1) (subset_univ (ballSphere 2))
            (range_hemisphere_subset (-1)) (mapsTo_hemisphere_univ 1) (mapsTo_hemisphere_circle 1)
            2 ≫
          relativeHomology.map ℤ reflection (range_hemisphere_subset (-1))
            (range_hemisphere_subset (- -1)) mapsTo_reflection_sphere hB 2 =
          relativeHomology.map ℤ (hemisphere (-1)) (subset_univ (ballSphere 2))
            (range_hemisphere_subset (- -1)) (mapsTo_hemisphere_univ (-1))
            (mapsTo_hemisphere_circle (-1)) 2 := by
        rw [← relativeHomology.map_comp]
        exact relativeHomology.map_congr ℤ (reflection_hemisphere 1) _ _ _ _ _ _ 2
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e4) d
    rw [← hGP, show P 1 d = F (-1) z from hd, hGF]
    exact (neg_neg _).symm

/-- The maps of integral homology induced by maps of contractible spaces are isomorphisms. -/
theorem isIso_singularHomology_hemisphere (ε : ℤˣ) (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (hemisphere ε))) := by
  have : ContractibleSpace D2 :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace D3 :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
  have := quasiIso_singularChainMap_of_contractibleSpace ℤ (hemisphere ε)
  exact (quasiIsoAt_iff_isIso_homologyMap (singularChainMap ℤ (hemisphere ε)) n).1 inferInstance

/-- The condition on the upper hemisphere, on sets equal to the sphere and the circle. -/
theorem orientation_plus_of_eq
    {d : relativeHomology ℤ (univ : Set D2) (ballSphere 2) (subset_univ _) 2}
    {z : relativeHomology ℤ (univ : Set D3) (ballSphere 3) (subset_univ _) 3}
    (h : (relativeHomology.fromAbsolute ℤ (ballSphere 3) (range (hemisphere (-1)))
          (range_hemisphere_subset (-1)) 2).hom
        ((relativeHomology.boundary ℤ univ (ballSphere 3) (subset_univ _) 2).hom z) =
      ((1 : ℤˣ) : ℤ) • (relativeHomology.map ℤ (hemisphere 1) (subset_univ (ballSphere 2))
        (range_hemisphere_subset (-1)) (mapsTo_hemisphere_univ 1) (mapsTo_hemisphere_circle 1)
        2).hom d)
    {C : Set D2} (hC : ballSphere 2 = C) {A : Set D3} (hA : ballSphere 3 = A)
    (hu : MapsTo (hemisphere 1) univ A)
    (hc : MapsTo (hemisphere 1) C (range (hemisphere (-1)))) :
    (relativeHomology.fromAbsolute ℤ A (range (hemisphere (-1)))
        ((range_hemisphere_subset (-1)).trans hA.le) 2).hom
        ((relativeHomology.boundary ℤ univ A (subset_univ _) 2).hom (hA ▸ z :)) =
      (relativeHomology.map ℤ (hemisphere 1) (subset_univ C)
        ((range_hemisphere_subset (-1)).trans hA.le) hu hc 2).hom (hC ▸ d :) := by
  subst hC hA
  exact h.trans (one_zsmul _)

/-- The condition on the lower hemisphere, on sets equal to the sphere and the circle. -/
theorem orientation_minus_of_eq
    {d : relativeHomology ℤ (univ : Set D2) (ballSphere 2) (subset_univ _) 2}
    {z : relativeHomology ℤ (univ : Set D3) (ballSphere 3) (subset_univ _) 3}
    (h : (relativeHomology.fromAbsolute ℤ (ballSphere 3) (range (hemisphere (- -1)))
          (range_hemisphere_subset (- -1)) 2).hom
        ((relativeHomology.boundary ℤ univ (ballSphere 3) (subset_univ _) 2).hom z) =
      ((-1 : ℤˣ) : ℤ) • (relativeHomology.map ℤ (hemisphere (-1)) (subset_univ (ballSphere 2))
        (range_hemisphere_subset (- -1)) (mapsTo_hemisphere_univ (-1))
        (mapsTo_hemisphere_circle (-1)) 2).hom d)
    {C : Set D2} (hC : ballSphere 2 = C) {A : Set D3} (hA : ballSphere 3 = A)
    (hu : MapsTo (hemisphere (-1)) univ A)
    (hc : MapsTo (hemisphere (-1)) C (range (hemisphere 1))) :
    (relativeHomology.fromAbsolute ℤ A (range (hemisphere 1))
        ((range_hemisphere_subset 1).trans hA.le) 2).hom
        ((relativeHomology.boundary ℤ univ A (subset_univ _) 2).hom (hA ▸ z :)) =
      -(relativeHomology.map ℤ (hemisphere (-1)) (subset_univ C)
        ((range_hemisphere_subset 1).trans hA.le) hu hc 2).hom (hC ▸ d :) := by
  subst hC hA
  exact h.trans (neg_one_zsmul _)

end HomologyCylinder.Disc
