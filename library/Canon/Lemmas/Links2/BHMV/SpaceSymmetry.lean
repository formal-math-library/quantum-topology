import Canon.Lemmas.Links2.BHMV.SkeinAction

/-!
# Diffeomorphisms of space that preserve the standard handlebodies

An orientation-preserving diffeomorphism of `ℝ³` acts trivially on the skein module of `ℝ³`.  So if
it restricts to a diffeomorphism of the standard handlebodies, the map of skein modules induced by
the restriction preserves the radical of the pairing with the links outside.

## Main results

* `Published2.BHMV.map_space_eq_id`: the trivial action on the skein module of space.
* `Published2.BHMV.map_mem_radical`: the radical is preserved.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.BHMV

open Export Skein

variable {genera : List ℕ} (R : Type*) [CommRing R] (A : Rˣ)

/-- An orientation-preserving diffeomorphism of `ℝ³` acts trivially on the skein module of `ℝ³`. -/
theorem map_space_eq_id
    {Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hΦ : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) Φ) :
    SkeinModule.map (Manifold.Orientation.euclidean 3) (Manifold.Orientation.euclidean 3) R A Φ =
      LinearMap.id := by
  refine SkeinModule.hom_ext _ R A fun L => ?_
  rw [SkeinModule.mk_eq_bracket_smul, map_smul, map_smul,
    SkeinModule.map_mk Φ.contMDiff Φ.injective hΦ, FramedLink.map_empty]
  rfl

/-- A diffeomorphism of the standard handlebodies that extends to space preserves the radical of the
pairing with the framed links outside. -/
theorem map_mem_radical
    {Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hΦ : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) Φ)
    {φ : standardHandlebodies genera ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ standardHandlebodies genera}
    (ho : (standardHandlebodiesOrientation genera).Preserves
      (standardHandlebodiesOrientation genera) φ)
    (hφ : ∀ x, (φ x : EuclideanSpace ℝ (Fin 3)) = Φ x)
    {u : SkeinModule (standardHandlebodiesOrientation genera) R A}
    (hu : u ∈ StandardStateSpace.radical genera R A) :
    SkeinModule.map (standardHandlebodiesOrientation genera) (standardHandlebodiesOrientation genera)
      R A φ u ∈ StandardStateSpace.radical genera R A := by
  simp only [StandardStateSpace.radical, Submodule.mem_iInf, LinearMap.mem_ker] at hu ⊢
  intro V hV
  have hΦs := hΦ.diffeomorph_symm
  have hV' := FramedLink.coe_map Φ.symm.contMDiff Φ.symm.injective hΦs V
  have hd : Disjoint (standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3)))
      ((V.map Φ.symm : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [hV', Set.disjoint_right]
    rintro _ ⟨y, hy, rfl⟩ hyH
    refine Set.disjoint_left.1 hV (φ ⟨_, hyH⟩).2 ?_
    rwa [hφ, Φ.apply_symm_apply]
  refine Eq.trans ?_ (hu _ hd)
  refine LinearMap.congr_fun (SkeinModule.hom_ext (standardHandlebodiesOrientation genera) R A
    (g := (StandardStateSpace.pairing genera R A V hV).comp (SkeinModule.map _ _ R A φ))
    (g' := StandardStateSpace.pairing genera R A _ hd) fun L => ?_) u
  rw [LinearMap.comp_apply, SkeinModule.map_mk φ.contMDiff φ.injective ho,
    StandardStateSpace.pairing_mk, StandardStateSpace.pairing_mk]
  refine Eq.symm ((LinearMap.congr_fun (map_space_eq_id R A hΦ) _).symm.trans ?_)
  refine SkeinModule.map_mk_of_coe_eq Φ.contMDiff Φ.injective hΦ ?_
  rw [StandardStateSpace.coe_linkWith rfl, StandardStateSpace.coe_linkWith rfl, hV',
    FramedLink.coe_map φ.contMDiff φ.injective ho]
  simp only [image_union, image_image, hφ, Φ.apply_symm_apply, image_id']

end Published2.BHMV
