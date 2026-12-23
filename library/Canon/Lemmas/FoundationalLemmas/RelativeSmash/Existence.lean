import Canon.AlgebraicTopology.Spectrum.SModule.RelativeSmash
import Canon.Lemmas.FoundationalLemmas.RelativeSmash.LSpectrumCoequalizers

/-!
# Relative smash products exist

Over the monad of linear isometries, a right and a left module over an S-algebra have a relative
smash product: `𝕃`-spectra have coequalizers, and a coequalizer of S-modules formed among
`𝕃`-spectra is an S-module.

## Main results

* `FoundationalLemmas.RelativeSmash.nonempty_relativeSmash`: existence, with no hypothesis.
-/

universe u

open CategoryTheory Limits CoordinateFree CoordinateFree.LSmashStructure
  CoordinateFree.LSmashStructure.SAlgebra

noncomputable section

namespace FoundationalLemmas.RelativeSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : LinearIsometriesMonad.{u, u} U} {L : LSmashStructure 𝕃.toMonad} {R : L.SAlgebra}

/-- Over the monad of linear isometries, every right and every left module over an S-algebra have
a relative smash product, and its quotient map is a coequalizer of `𝕃`-spectra as well. -/
theorem exists_relativeSmash_isColimit (M : R.RightMod) (N : R.Mod) :
    ∃ P : RelativeSmash M N, ∃ h : (L.smash.map M.ract).app N.obj.carrier ≫ P.π.hom =
        ((L.assoc M.carrier R.carrier.obj N.obj.carrier).hom ≫
          (L.smash.obj M.carrier).map N.obj.act) ≫ P.π.hom,
      Nonempty (IsColimit (Cofork.ofπ P.π.hom h)) := by
  have := hasCoequalizers_lSpectrum 𝕃
  let c := colimit.cocone (parallelPair ((L.smash.map M.ract).app N.obj.carrier)
    ((L.assoc M.carrier R.carrier.obj N.obj.carrier).hom ≫
      (L.smash.obj M.carrier).map N.obj.act))
  have hc : IsColimit c := colimit.isColimit _
  refine ⟨{
    obj := ⟨c.pt, L.isSModule_of_isColimit_cofork c hc
      (L.isSModule_smash (L.isSModule_smash M.isSModule _) _)
      (L.isSModule_smash M.isSModule _)⟩
    π := ObjectProperty.homMk (Cofork.π c)
    condition := ObjectProperty.hom_ext _ (Cofork.condition c)
    isColimit := Cofork.IsColimit.mk' _ fun s =>
      ⟨ObjectProperty.homMk (Cofork.IsColimit.desc hc s.π.hom
          (congrArg (fun φ => φ.hom) s.condition)),
        ObjectProperty.hom_ext _ (Cofork.IsColimit.π_desc' hc _ _), fun {m} hm =>
          ObjectProperty.hom_ext _ (Cofork.IsColimit.hom_ext hc
            ((congrArg (fun φ => φ.hom) hm).trans
              (Cofork.IsColimit.π_desc' hc _ _).symm))⟩ }, Cofork.condition c, ⟨?_⟩⟩
  exact IsColimit.ofIsoColimit hc (Cofork.isoCoforkOfπ c)

/-- Over the monad of linear isometries, every right and every left module over an S-algebra have
a relative smash product. -/
theorem nonempty_relativeSmash (M : R.RightMod) (N : R.Mod) : Nonempty (RelativeSmash M N) :=
  have ⟨P, _⟩ := exists_relativeSmash_isColimit M N
  ⟨P⟩

end FoundationalLemmas.RelativeSmash
