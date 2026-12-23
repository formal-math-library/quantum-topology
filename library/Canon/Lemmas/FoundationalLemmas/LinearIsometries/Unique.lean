import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Action
import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Uniqueness of the linear isometries monad

Any two linear isometries monads on the spectra of `U` are isomorphic, uniquely as far as their
universal maps `ι_g : X → g*𝕃X` are respected. The isomorphism respects the unit and the product,
so the two have the same `𝕃`-spectra, with the same underlying spectrum and the same action of
every isometry.

## Main definitions

* `FoundationalLemmas.LinearIsometries.monadIso`: the isomorphism of two linear isometries monads.
* `FoundationalLemmas.LinearIsometries.lSpectrumEquiv`: the equivalence of their `𝕃`-spectra.

## Main results

* `FoundationalLemmas.LinearIsometries.existsUnique_iso`: the isomorphism on `ℒ(1) ⋉ X` is unique.
* `FoundationalLemmas.LinearIsometries.act_lSpectrumEquiv`: the equivalence keeps the action.
-/

universe u v

open CategoryTheory CoordinateFree

noncomputable section

namespace FoundationalLemmas.LinearIsometries

open SphereLSpectrum (allLevels hom_map_heq monad_hom_ext)
open CoordinateFree.IndexingSet (mapIsometry)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (𝕃 𝕄 : LinearIsometriesMonad.{u, v} U)

/-- The map `𝕃X → 𝕄X` that sends `ι_g x` to `ι_g x`. -/
def comparisonHom (X : Spectrum.{u, v} (allLevels U)) : 𝕃.toMonad.obj X ⟶ 𝕄.toMonad.obj X :=
  (𝕃.universal X (𝕄.toMonad.obj X) (𝕄.ι X)).choose

/-- The comparison map on the universal points. -/
theorem comparisonHom_ι (X : Spectrum.{u, v} (allLevels U)) (g : LinearIsometrySpace U U)
    (V : allLevels U) (x : X.obj.space V) :
    (comparisonHom 𝕃 𝕄 X).hom.map (mapIsometry g.toLinearIsometry V)
        (((𝕃.ι X).hom g).map V x) =
      ((𝕄.ι X).hom g).map V x :=
  DFunLike.congr_fun ((𝕃.universal X (𝕄.toMonad.obj X) (𝕄.ι X)).choose_spec.1 g V) x

/-- Comparing there and back is the identity. -/
theorem comparisonHom_comp_self (X : Spectrum.{u, v} (allLevels U)) :
    comparisonHom 𝕃 𝕄 X ≫ comparisonHom 𝕄 𝕃 X = 𝟙 _ :=
  monad_hom_ext 𝕃 fun g V x =>
    (congrArg ((comparisonHom 𝕄 𝕃 X).hom.map _) (comparisonHom_ι 𝕃 𝕄 X g V x)).trans
      (comparisonHom_ι 𝕄 𝕃 X g V x)

/-- The isomorphism `𝕃X ≅ 𝕄X` that sends `ι_g x` to `ι_g x`. -/
def objIso (X : Spectrum.{u, v} (allLevels U)) : 𝕃.toMonad.obj X ≅ 𝕄.toMonad.obj X where
  hom := comparisonHom 𝕃 𝕄 X
  inv := comparisonHom 𝕄 𝕃 X
  hom_inv_id := comparisonHom_comp_self 𝕃 𝕄 X
  inv_hom_id := comparisonHom_comp_self 𝕄 𝕃 X

/-- For every spectrum exactly one isomorphism `𝕃X ≅ 𝕄X` keeps the universal points. -/
theorem existsUnique_iso (X : Spectrum.{u, v} (allLevels U)) :
    ∃! e : 𝕃.toMonad.obj X ≅ 𝕄.toMonad.obj X, ∀ g V x,
      e.hom.hom.map (mapIsometry g.toLinearIsometry V) (((𝕃.ι X).hom g).map V x) =
        ((𝕄.ι X).hom g).map V x :=
  ⟨objIso 𝕃 𝕄 X, comparisonHom_ι 𝕃 𝕄 X, fun _ he => Iso.ext <| monad_hom_ext 𝕃 fun g V x =>
    (he g V x).trans (comparisonHom_ι 𝕃 𝕄 X g V x).symm⟩

/-- The comparison maps are natural. -/
theorem comparisonHom_naturality {X Y : Spectrum.{u, v} (allLevels U)} (f : X ⟶ Y) :
    𝕃.toMonad.map f ≫ comparisonHom 𝕃 𝕄 Y = comparisonHom 𝕃 𝕄 X ≫ 𝕄.toMonad.map f :=
  monad_hom_ext 𝕃 fun g V x =>
    ((congrArg ((comparisonHom 𝕃 𝕄 Y).hom.map _) (𝕃.map_ι f g V x)).trans
      (comparisonHom_ι 𝕃 𝕄 Y g V _)).trans
        ((congrArg ((𝕄.toMonad.map f).hom.map _) (comparisonHom_ι 𝕃 𝕄 X g V x)).trans
          (𝕄.map_ι f g V x)).symm

/-- The comparison respects the units. -/
theorem η_comparisonHom (X : Spectrum.{u, v} (allLevels U)) :
    𝕃.toMonad.η.app X ≫ comparisonHom 𝕃 𝕄 X = 𝕄.toMonad.η.app X :=
  ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x =>
    eq_of_heq <| ((hom_map_heq (comparisonHom 𝕃 𝕄 X) (Subtype.ext (Submodule.map_id V.1).symm)
      (𝕃.η_eq X V x)).trans (heq_of_eq (comparisonHom_ι 𝕃 𝕄 X ⟨LinearIsometry.id⟩ V x))).trans
        (𝕄.η_eq X V x).symm))

/-- The comparison respects the products. -/
theorem μ_comparisonHom (X : Spectrum.{u, v} (allLevels U)) :
    𝕃.toMonad.μ.app X ≫ comparisonHom 𝕃 𝕄 X =
      (𝕃.toMonad.map (comparisonHom 𝕃 𝕄 X) ≫ comparisonHom 𝕃 𝕄 (𝕄.toMonad.obj X)) ≫
        𝕄.toMonad.μ.app X := by
  refine monad_hom_ext 𝕃 fun g V z => ?_
  let side (F : 𝕃.toMonad.obj (𝕃.toMonad.obj X) ⟶ 𝕄.toMonad.obj X) :
      𝕃.toMonad.obj X ⟶ (Spectrum.pullback g.toLinearIsometry).obj (𝕄.toMonad.obj X) :=
    ObjectProperty.homMk ((𝕃.ι (𝕃.toMonad.obj X)).hom g) ≫
      (Spectrum.pullback g.toLinearIsometry).map F
  suffices side (𝕃.toMonad.μ.app X ≫ comparisonHom 𝕃 𝕄 X) =
      side ((𝕃.toMonad.map (comparisonHom 𝕃 𝕄 X) ≫ comparisonHom 𝕃 𝕄 (𝕄.toMonad.obj X)) ≫
        𝕄.toMonad.μ.app X) from congrArg (fun F => F.hom.map V z) this
  refine monad_hom_ext 𝕃 fun h W y => eq_of_heq ?_
  have hW : mapIsometry g.toLinearIsometry (mapIsometry h.toLinearIsometry W) =
      mapIsometry (g.toLinearIsometry.comp h.toLinearIsometry) W :=
    Subtype.ext (Submodule.map_comp _ _ W.1).symm
  refine ((hom_map_heq (comparisonHom 𝕃 𝕄 X) hW (𝕃.μ_eq X g h W y)).trans
    (heq_of_eq (comparisonHom_ι 𝕃 𝕄 X ⟨_⟩ W y))).trans (HEq.symm ?_)
  refine (heq_of_eq (congrArg ((𝕄.toMonad.μ.app X).hom.map _)
    (((congrArg ((comparisonHom 𝕃 𝕄 (𝕄.toMonad.obj X)).hom.map _)
      (𝕃.map_ι (comparisonHom 𝕃 𝕄 X) g _ _)).trans (comparisonHom_ι 𝕃 𝕄 _ g _ _)).trans
        (congrArg (((𝕄.ι (𝕄.toMonad.obj X)).hom g).map _)
          (comparisonHom_ι 𝕃 𝕄 X h W y))))).trans ?_
  exact 𝕄.μ_eq X g h W y

/-- **Uniqueness of the linear isometries monad**: two are isomorphic as monads, by the maps that
keep the universal points. -/
def monadIso : 𝕃.toMonad ≅ 𝕄.toMonad :=
  MonadIso.mk (NatIso.ofComponents (objIso 𝕃 𝕄) fun f => comparisonHom_naturality 𝕃 𝕄 f)
    (η_comparisonHom 𝕃 𝕄) (μ_comparisonHom 𝕃 𝕄)

/-- The `𝕃`-spectra of two linear isometries monads are the same category. -/
def lSpectrumEquiv : LSpectrum 𝕃 ≌ LSpectrum 𝕄 :=
  Monad.algebraEquivOfIsoMonads (monadIso 𝕃 𝕄)

/-- The equivalence keeps the underlying spectrum. -/
theorem lSpectrumEquiv_A (M : LSpectrum 𝕃) : ((lSpectrumEquiv 𝕃 𝕄).functor.obj M).A = M.A :=
  rfl

/-- The equivalence keeps the action of every isometry. -/
theorem act_lSpectrumEquiv (M : LSpectrum 𝕃) (k : LinearIsometrySpace U U) (V : allLevels U) :
    LSpectrum.act ((lSpectrumEquiv 𝕃 𝕄).functor.obj M) k V = LSpectrum.act M k V :=
  ContinuousMap.ext fun x =>
    congrArg (M.a.hom.map (mapIsometry k.toLinearIsometry V)) (comparisonHom_ι 𝕄 𝕃 M.A k V x)

end FoundationalLemmas.LinearIsometries
