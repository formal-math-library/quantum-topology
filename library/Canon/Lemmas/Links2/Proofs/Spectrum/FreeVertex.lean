import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.FreeVertex
import Canon.Lemmas.Links2.Proofs.Spectrum.Free
import Canon.Published2.FreeSpectrumMap

/-!
# The map out of a free spectrum given by a vertex

A vertex of the level `n` of a spectrum gives a map out of the free spectrum at the level `n` in the
proofs, and one out of the free spectrum on a point with a disjoint base point officially.  The two
free spectra are isomorphic, by one isomorphism that carries these maps to each other for every
spectrum and every vertex.

## Main results

* `Published2.Links.Spectrum.pointIso`: the isomorphism of the free spectra.
* `Published2.Links.Spectrum.vertexMap_eq`: the maps of a vertex agree.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

namespace Published2.Links.Spectrum

open CobordismProgram.FreeSpectrum

variable {E : SSet.Spectrum.{u}} {n : ℕ}

/-- A map out of the official free spectrum on the sphere of dimension zero and the map out of the
free spectrum of the proofs that it gives belong to the same vertex. -/
theorem descEquiv_objIso_hom_comp
    (g : (Published2.FreeSpectrum.free n).obj (Published2.FreeSpectrum.sphere 0) ⟶ E) :
    descEquiv ((objIso n).hom ≫ g) =
      sphereHomEquiv _ ((Published2.FreeSpectrum.adjunction n).homEquiv _ _ g) := by
  have h : descEquiv (objIso.{u} n).hom =
      sphereHomEquiv _ ((Published2.FreeSpectrum.adjunction n).homEquiv _ _ (𝟙 _)) :=
    descEquiv.apply_symm_apply _
  have h' := (congrArg _ (Category.id_comp g).symm).trans
    ((Published2.FreeSpectrum.adjunction n).homEquiv_naturality_right (𝟙 _) g)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ SSet.Spectrum.Hom.app g n) h).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (sphereHomEquiv _) h').symm

/-- The free spectrum at the level `n` of the proofs is the official one on a point with a disjoint
base point. -/
def pointIso (n : ℕ) : obj.{u} n ≅
    (Published2.FreeSpectrum.free n).obj ((disjointBasepoint SSet.{u}).obj Δ[0]) :=
  objIso n ≪≫ (Published2.FreeSpectrum.free n).mapIso ((disjointBasepoint SSet.{u}).mapIso
    { hom := SSet.stdSimplex.isTerminalObj₀.from _
      inv := toUnit _
      hom_inv_id := toUnit_unique _ _
      inv_hom_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ })

/-- **The maps given by a vertex agree**: the map out of the free spectrum that the proofs attach to
a vertex `x` of the level `n` of a spectrum is the official map that extends `x`, under the
isomorphism `pointIso` of the free spectra. -/
theorem vertexMap_eq (x : E.X n _⦋0⦌) :
    vertexMap x = (pointIso n).hom ≫ FreeSpectrumMap.ofSimplex n x := by
  refine descEquiv.injective (Eq.trans ?_ ((congrArg descEquiv (Category.assoc _ _ _)).trans
    (descEquiv_objIso_hom_comp _)).symm)
  have h := ((Published2.FreeSpectrum.adjunction n).homEquiv_naturality_left
    ((disjointBasepoint SSet.{u}).map (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})))
    (FreeSpectrumMap.ofSimplex n x)).trans (congrArg _ (Equiv.apply_symm_apply _ _))
  refine Eq.trans ?_ (congrArg (sphereHomEquiv _) h).symm
  have h1 : SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫ SSet.yonedaEquiv.symm x =
    descEquiv (vertexMap x) := by
    ext k y
    exact (iterate_self E _ _ _).symm
  rw [← h1]
  refine Eq.trans ?_ (coprod.inl_map_assoc _ _ _).symm
  exact congrArg _ (coprod.inl_desc _ _).symm

end Published2.Links.Spectrum
