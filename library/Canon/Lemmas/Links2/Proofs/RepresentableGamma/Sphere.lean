import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.SphereEvaluation
import Canon.Lemmas.Links2.Proofs.RepresentableGamma.Isomorphisms
import Canon.Lemmas.Links2.Proofs.Spectrum.FreeVertex
import Canon.Published2.RepresentableGamma.Sphere

/-!
# The map from the sphere spectrum to the spectrum of the pointed maps out of `⟨1⟩`

The proofs on invertible field theories map their sphere spectrum to the spectrum of the pointed
maps out of `⟨1⟩`.  Under the isomorphisms of both spectra with the official ones this is the
official canonical map from the wedge of a single sphere spectrum.

## Main results

* `Published2.Links.RepresentableGamma.sphereSpectrumMap_comp_spectrumIso_hom`
-/

open CategoryTheory CobordismProgram HigherCat Limits MonoidalCategory

namespace Published2.Links.RepresentableGamma

/-- The sphere spectrum of the proofs is the official wedge of a single sphere spectrum. -/
noncomputable def sphereIso : FreeSpectrum.obj.{0} 0 ≅ (Published2.FreeSpectrum.free 0).obj
    ((disjointBasepoint SSet.{0}).obj (∐ fun _ : Fin 1 => 𝟙_ SSet)) :=
  Spectrum.objIso 0 ≪≫ (Published2.FreeSpectrum.free 0).mapIso
    ((disjointBasepoint SSet.{0}).mapIso (coproductUniqueIso fun _ : Fin 1 => 𝟙_ SSet).symm)

/-- The vertex of a map out of a single point with a disjoint base point. -/
private theorem sphereHomEquiv_desc {X : SSet.{0}} (y : 𝟙_ SSet ⟶ X)
    (x : Fin 1 → X.obj (Opposite.op (SimplexCategory.mk 0))) :
    Spectrum.sphereHomEquiv (Under.mk y)
      ((disjointBasepoint SSet.{0}).map (Sigma.ι (fun _ : Fin 1 => 𝟙_ SSet) 0) ≫
        Under.homMk (coprod.desc (Sigma.desc fun k => SSet.const (x k)) y) (coprod.inr_desc _ _)) =
          SSet.const (x 0) :=
  (coprod.inl_map_assoc _ _ _).trans ((congrArg _ (coprod.inl_desc _ _)).trans
    (Sigma.ι_desc (fun k => SSet.const (x k)) 0))

/-- The map of the proofs from the sphere spectrum to the spectrum of the pointed maps out of `⟨1⟩`
is the official one, under the isomorphisms of the two sphere spectra and of the two spectra of
pointed maps. -/
theorem sphereSpectrumMap_comp_spectrumIso_hom :
    sphereSpectrumMap ≫ (spectrumIso ((1 : ℕ) : SegalGamma)).hom =
      sphereIso.hom ≫ RepresentableGamma.ofSphere 1 := by
  have h := ((Published2.FreeSpectrum.adjunction 0).homEquiv_naturality_left
    ((disjointBasepoint SSet.{0}).map (Sigma.ι (fun _ : Fin 1 => 𝟙_ SSet) 0))
    (RepresentableGamma.ofSphere 1)).trans (congrArg _ (Equiv.apply_symm_apply _ _))
  refine Spectrum.descEquiv.injective (Eq.trans ?_ ((congrArg Spectrum.descEquiv
    (Category.assoc _ _ _)).trans ((Spectrum.descEquiv_objIso_hom_comp _).trans
      ((congrArg (Spectrum.sphereHomEquiv _) h).trans (sphereHomEquiv_desc _ _)))).symm)
  ext k _
  refine congrArg (fun f => Quot.mk _ (some f)) (ULift.ext _ _ (InducedCategory.hom_ext
    (Pointed.Hom.ext (funext fun i => ?_))))
  match i with
  | 0 => rfl
  | 1 => rfl

end Published2.Links.RepresentableGamma
