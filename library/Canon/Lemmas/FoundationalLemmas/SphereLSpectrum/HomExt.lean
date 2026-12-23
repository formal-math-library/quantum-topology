import Canon.AlgebraicTopology.Spectrum.LSpectrum.Realization
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Levels

/-!
# Maps out of a free `𝕃`-spectrum

## Main results

* `FoundationalLemmas.SphereLSpectrum.hom_map_heq`: the values of a map of spectra at equal levels.
* `FoundationalLemmas.SphereLSpectrum.monad_hom_ext`: maps out of `𝕃X` agree when they agree on the
  points `ι_g x`, for all linear isometries `g`.
* `FoundationalLemmas.SphereLSpectrum.ofTwisted`: the `𝕃`-spectrum of a map `ℒ(1) ⋉ X → X` that is an
  action of the linear isometries on `X`.
-/

universe u v

open CategoryTheory OnePoint Topology CoordinateFree

noncomputable section

namespace FoundationalLemmas.SphereLSpectrum

open CoordinateFree.IndexingSet (mapIsometry)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Equal arguments at equal levels go to equal values. -/
theorem map_heq {X Y : Prespectrum.{u, v} (allLevels U)} (f : X ⟶ Y) {V V' : allLevels U}
    (hV : V = V')
    {z : X.space V} {z' : X.space V'} (hz : z ≍ z') : f.map V z ≍ f.map V' z' := by
  subst hV
  cases eq_of_heq hz
  rfl

/-- A map of spectra at equal levels. -/
theorem hom_map_heq {X Y : Spectrum.{u, v} (allLevels U)} (f : X ⟶ Y) {V V' : allLevels U}
    (hV : V = V')
    {z : X.obj.space V} {z' : X.obj.space V'} (hz : z ≍ z') :
    f.hom.map V z ≍ f.hom.map V' z' :=
  map_heq f.hom hV hz

variable (𝕃 : LinearIsometriesMonad.{u, v} U)

/-- Maps out of `𝕃X` agree when they agree on all `ι_g x`. -/
theorem monad_hom_ext {X Y : Spectrum.{u, v} (allLevels U)} {f f' : 𝕃.toMonad.obj X ⟶ Y}
    (h : ∀ g V x, f.hom.map (mapIsometry g.toLinearIsometry V) (((𝕃.ι X).hom g).map V x) =
      f'.hom.map (mapIsometry g.toLinearIsometry V) (((𝕃.ι X).hom g).map V x)) : f = f' := by
  let t : TwistedHom (ContinuousMap.id (LinearIsometrySpace U U)) X.obj Y.obj :=
    { hom := fun g => (𝕃.ι X).hom g ≫
        ((Spectrum.pullback g.toLinearIsometry).map f).hom
      continuous_thom := fun K hK V W hKW => by
        refine ((f.hom.map W).continuous.comp ((𝕃.ι X).continuous_thom K hK V W hKW)).congr ?_
        rintro ⟨q, x⟩
        induction q using OnePoint.rec with
        | infty => exact f.hom.map_base W
        | coe p => exact f.hom.map_structureMap _ _ _ _ }
  exact (𝕃.universal X Y t).unique (fun g V => rfl)
    (fun g V => ContinuousMap.ext fun x => (h g V x).symm)

section OfTwisted

variable {X : Spectrum.{u, v} (allLevels U)}
  (τ : TwistedHom (ContinuousMap.id (LinearIsometrySpace U U)) X.obj X.obj)

/-- The structure map `𝕃X → X` of a map `ℒ(1) ⋉ X → X`. -/
def twistedHomStructure : 𝕃.toMonad.obj X ⟶ X := (𝕃.universal X X τ).choose

/-- The structure map on the points `ι_k x`. -/
theorem twistedHomStructure_ι (k : LinearIsometrySpace U U) (V : allLevels U) (x : X.obj.space V) :
    (twistedHomStructure 𝕃 τ).hom.map (mapIsometry k.toLinearIsometry V)
      (((𝕃.ι X).hom k).map V x) = (τ.hom k).map V x :=
  DFunLike.congr_fun ((𝕃.universal X X τ).choose_spec.1 k V) x

/-- A map `ℒ(1) ⋉ X → X` is an action of the isometries: `1 x = x` and `g (h x) = (g h) x`. -/
structure IsAction : Prop where
  id_apply : ∀ V x, (τ.hom ⟨LinearIsometry.id⟩).map V x ≍ x
  comp_apply : ∀ g h V x, (τ.hom g).map _ ((τ.hom h).map V x) ≍
    (τ.hom ⟨g.toLinearIsometry.comp h.toLinearIsometry⟩).map V x

variable {τ}

/-- The `𝕃`-spectrum of an action `ℒ(1) ⋉ X → X` of the linear isometries. -/
def ofTwisted (hτ : IsAction τ) : LSpectrum 𝕃 where
  A := X
  a := twistedHomStructure 𝕃 τ
  unit := by
    refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x =>
      eq_of_heq ?_))
    refine (hom_map_heq (twistedHomStructure 𝕃 τ) (Subtype.ext (Submodule.map_id V.1).symm)
      (𝕃.η_eq X V x)).trans ?_
    exact (heq_of_eq (twistedHomStructure_ι 𝕃 τ ⟨LinearIsometry.id⟩ V x)).trans (hτ.id_apply V x)
  assoc := by
    refine monad_hom_ext 𝕃 fun g V z => ?_
    let L : 𝕃.toMonad.obj X ⟶ (Spectrum.pullback g.toLinearIsometry).obj X :=
      ObjectProperty.homMk ((𝕃.ι (𝕃.toMonad.obj X)).hom g) ≫
        (Spectrum.pullback g.toLinearIsometry).map (𝕃.toMonad.μ.app X ≫ twistedHomStructure 𝕃 τ)
    let R : 𝕃.toMonad.obj X ⟶ (Spectrum.pullback g.toLinearIsometry).obj X :=
      ObjectProperty.homMk ((𝕃.ι (𝕃.toMonad.obj X)).hom g) ≫
        (Spectrum.pullback g.toLinearIsometry).map
          (𝕃.toMonad.map (twistedHomStructure 𝕃 τ) ≫ twistedHomStructure 𝕃 τ)
    suffices L = R from congrArg (fun F => F.hom.map V z) this
    refine monad_hom_ext 𝕃 fun h W x => eq_of_heq ?_
    refine (hom_map_heq (twistedHomStructure 𝕃 τ) (Subtype.ext (Submodule.map_comp _ _ W.1).symm)
      (𝕃.μ_eq X g h W x)).trans ?_
    refine (heq_of_eq (twistedHomStructure_ι 𝕃 τ ⟨_⟩ W x)).trans ?_
    refine (hτ.comp_apply g h W x).symm.trans (heq_of_eq (Eq.symm ((congrArg _ (𝕃.map_ι (twistedHomStructure 𝕃 τ) g
      (mapIsometry h.toLinearIsometry W) _)).trans ((twistedHomStructure_ι 𝕃 τ g _ _).trans ?_))))
    exact congrArg ((τ.hom g).map _) (twistedHomStructure_ι 𝕃 τ h W x)

end OfTwisted

end FoundationalLemmas.SphereLSpectrum
