/-
The exterior of a topological tube about a knot and that of a smooth tube.
-/
import Canon.Bridge.Proofs.Knot.TubeFamilyExterior
import Canon.Lemmas.Knot.Longitude

/-!
# Topological and smooth tubes about a knot

A topological solid torus about a smooth knot contains a smooth tube of the knot, and the region
between the two is a product.  So its exterior is carried onto the exterior of the smooth tube by a
homeomorphism that moves points of the larger open solid torus only.

## Main results

* `FurtherTheory.IdealExterior.exists_homeomorph_tube_exterior`
-/

noncomputable section

open Set Metric Topology Function Canon
open scoped Manifold

namespace FurtherTheory.IdealExterior

open SolidTorus Smoothing

variable {K : Knot.Link (𝓡 3) SphereThree 1}

/-- **The exterior of a topological tube.**  The exterior of an open solid torus whose core is the
knot is the exterior of a smooth tube of the knot, by a homeomorphism that fixes the points off the
open solid torus of all radii. -/
theorem exists_homeomorph_tube_exterior {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
    (hcore : (range fun z => f (z, 0)) = K.carrier) :
    ∃ (T : Knot.Tube K) (Ψ : ↥(f '' (univ ×ˢ ball 0 1))ᶜ ≃ₜ T.exterior),
      ∀ x : ↥(f '' (univ ×ˢ ball 0 1))ᶜ, (x : SphereThree) ∉ range f → (Ψ x : SphereThree) = x := by
  have hK : ∀ (k : Circle × ℂ → SphereThree), k '' (univ ×ˢ {0}) = range fun z => k (z, 0) :=
    fun k => by
    ext x
    exact ⟨fun ⟨⟨z, w⟩, ⟨_, hw⟩, e⟩ => ⟨z, by rw [mem_singleton_iff] at hw; subst hw; exact e⟩,
      fun ⟨z, e⟩ => ⟨(z, 0), ⟨mem_univ _, rfl⟩, e⟩⟩
  obtain ⟨T, -, -, hT⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K
    (hf.isOpenMap _ (isOpen_univ.prod isOpen_ball)) (show K.carrier ⊆ f '' (univ ×ˢ ball 0 1) by
      rw [← hcore]
      rintro _ ⟨z, rfl⟩
      exact ⟨(z, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, rfl⟩)
  have hsub : T.circleTube 0 '' (univ ×ˢ closedBall 0 1) ⊆ f '' (univ ×ˢ ball 0 1) := by
    refine Subset.trans ?_ hT
    rintro _ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    exact mem_iUnion.2 ⟨0, _, ⟨mem_univ _, hw⟩, rfl⟩
  have hC : f ⁻¹' (T.circleTube 0 '' (univ ×ˢ {0})) = univ ×ˢ {0} := by
    rw [hK, T.range_circleTube_core 0, show range (K 0) = K.carrier from
      (iSup_unique (fun i : Fin 1 => range (K i))).symm, ← hcore, ← hK, hf.injective.preimage_image]
  let ι₀ : C(Torus, {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ (univ : Set Circle) ×ˢ {0}}) :=
    ⟨fun u => ⟨boundaryMap u, fun h => Circle.coe_ne_zero u.2 h.2⟩,
      (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)).subtype_mk _⟩
  obtain ⟨k, hk, hk0, -, hkr⟩ := exists_product_of_bijective_nested handleStraightens hf
    (T.isOpenEmbedding_circleTube 0) hsub hC ι₀ (fun _ => rfl)
    (bijective_map_boundary_compl_core ι₀ fun _ => rfl)
  obtain ⟨Ψ, hΨ, -⟩ := GordonLuecke.exists_homeomorph_knotExterior_of_product hf hk hk0 hkr hsub
  have hTe : knotExterior (fun p : SolidTorus => T.circleTube 0 (p.1, p.2)) = T.exterior := by
    rw [knotExterior_eq, Knot.Tube.exterior, T.openTube_eq_iUnion_circleTube]
    exact congrArg compl (iSup_unique (fun i : Fin 1 => T.circleTube i '' (univ ×ˢ ball 0 1))).symm
  exact ⟨T, (Homeomorph.setCongr (knotExterior_eq f).symm).trans
    (Ψ.trans (Homeomorph.setCongr hTe)), fun x hx => hΨ _ fun h => hx (image_subset_range _ _ h)⟩

end FurtherTheory.IdealExterior

end
