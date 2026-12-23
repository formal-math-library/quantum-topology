import Canon.AlgebraicTopology.Spectrum.LSpectrum.OperadicSmash
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.HomExt

/-!
# The action of the linear isometries on the sphere spectrum

A linear isometry `k` carries `S^V` to `S^{kV}`, so it gives a map of spectra
`Σ^∞ S⁰ → k*(Σ^∞ S⁰)`. If these maps form a twisted map `ℒ(1) ⋉ Σ^∞ S⁰ → Σ^∞ S⁰`, then they
make `Σ^∞ S⁰` an `𝕃`-spectrum for every linear isometries monad `𝕃`, on which `k` acts by
`(v, x) ↦ (k v, x)`.

## Main results

* `FoundationalLemmas.SphereLSpectrum.isometryMap`: the map of `k`.
* `FoundationalLemmas.SphereLSpectrum.algebraOfTwisted`: the `𝕃`-spectrum.
* `FoundationalLemmas.SphereLSpectrum.act_algebraOfTwisted`: the formula for the action.
-/

universe u v

open CategoryTheory OnePoint Topology CoordinateFree

noncomputable section

namespace FoundationalLemmas.SphereLSpectrum

open CoordinateFree.IndexingSet (mapIsometry)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The homeomorphism `S^V ≅ S^{kV}`. -/
def sphereImage (k : U →ₗᵢ[ℝ] U) (V : allLevels U) :
    OnePoint ↥V.1 ≃ₜ OnePoint ↥(mapIsometry k V).1 :=
  have : FiniteDimensional ℝ V.1 := V.2
  (Submodule.equivMapOfInjective k.toLinearMap k.injective
    V.1).toContinuousLinearEquiv.toHomeomorph.onePointCongr

/-- An isometry moves a vector of a level to its image. -/
theorem sphereImage_some (k : U →ₗᵢ[ℝ] U) (V : allLevels U) (v : V.1) :
    sphereImage k V (OnePoint.some v) =
      OnePoint.some ⟨k v, Submodule.mem_map_of_mem v.2⟩ :=
  congrArg OnePoint.some (Subtype.ext rfl)

variable (E : SuspensionSpectrum.{u, 0, v} (allLevels U) (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))))

/-- Points of the unit at equal levels over the same vector agree. -/
theorem unit_heq {V V' : allLevels U} (hV : V = V') {v : V.1} {v' : V'.1} (hv : (v : U) = v')
    (x : OnePoint (EuclideanSpace ℝ (Fin 0))) :
    E.unit.map V (OnePoint.some v, x) ≍ E.unit.map V' (OnePoint.some v', x) := by
  subst hV
  cases Subtype.ext hv
  rfl

/-- Maps out of `Σ^∞ S⁰` agree when they agree on the finite points of the unit. -/
theorem suspension_hom_ext {Y : Spectrum.{u, v} (allLevels U)} {f f' : E.spectrum ⟶ Y}
    (h : ∀ (V : allLevels U) (v : V.1) x, f.hom.map V (E.unit.map V (OnePoint.some v, x)) =
      f'.hom.map V (E.unit.map V (OnePoint.some v, x))) : f = f' := by
  let g : SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) Y.obj :=
    { map := fun V => (f.hom.map V).comp (E.unit.map V)
      map_infty := fun V x => (congrArg (f.hom.map V) (E.unit.map_infty V x)).trans
          (f.hom.map_base V)
      map_base := fun V v => (congrArg (f.hom.map V) (E.unit.map_base V v)).trans (f.hom.map_base V)
      map_structureMap := fun V W h v a x =>
        (congrArg (f.hom.map W) (E.unit.map_structureMap V W h v a x)).trans
          (f.hom.map_structureMap V W h _) }
  refine (E.universal Y g).unique (fun V => rfl) fun V => ContinuousMap.ext fun p => ?_
  obtain ⟨p, x⟩ := p
  induction p using OnePoint.rec with
  | infty =>
    exact ((congrArg (f'.hom.map V) (E.unit.map_infty V x)).trans (f'.hom.map_base V)).trans
      (g.map_infty V x).symm
  | coe v => exact (h V v x).symm

/-- The values `(v, x) ↦ (k v, x)` of the map of `k`. -/
def isometrySuspensionHom (k : U →ₗᵢ[ℝ] U) :
    SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0)))
      (((Spectrum.pullback k).obj E.spectrum).obj) where
  map V := (E.unit.map (mapIsometry k V)).comp
    ⟨fun p => (sphereImage k V p.1, p.2),
      ((sphereImage k V).continuous.comp continuous_fst).prodMk continuous_snd⟩
  map_infty V x := E.unit.map_infty _ x
  map_base V v := E.unit.map_base _ _
  map_structureMap V W h v a x := by
    have hb : k a.1 ∈ (mapIsometry k W).1 ⊓ (mapIsometry k V).1ᗮ := by
      refine ⟨Submodule.mem_map_of_mem a.2.1, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact (k.inner_map_map y a.1).trans (a.2.2 y hy)
    refine ((congrArg (fun z => E.unit.map (mapIsometry k W) (OnePoint.some z, x))
      (Subtype.ext ?_)).trans (E.unit.map_structureMap (mapIsometry k V) (mapIsometry k W)
        (Submodule.map_mono h) ⟨k v.1, Submodule.mem_map_of_mem v.2⟩ ⟨k a.1, hb⟩ x))
    exact map_add k v.1 a.1

/-- The map `Σ^∞ S⁰ → k*(Σ^∞ S⁰)` of a linear isometry `k`. -/
def isometryMap (k : U →ₗᵢ[ℝ] U) : E.spectrum ⟶ (Spectrum.pullback k).obj E.spectrum :=
  (E.universal _ (isometrySuspensionHom E k)).choose

/-- `k` sends `(v, x)` to `(k v, x)`. -/
theorem isometryMap_unit (k : U →ₗᵢ[ℝ] U) (V : allLevels U) (v : V.1)
    (x : OnePoint (EuclideanSpace ℝ (Fin 0))) :
    (isometryMap E k).hom.map V (E.unit.map V (OnePoint.some v, x)) =
      E.unit.map (mapIsometry k V) (OnePoint.some ⟨k v, Submodule.mem_map_of_mem v.2⟩, x) :=
  DFunLike.congr_fun ((E.universal _ (isometrySuspensionHom E k)).choose_spec.1 V)
    (OnePoint.some v, x)

variable (𝕃 : LinearIsometriesMonad.{u, v} U)
variable {E}
variable (τ : TwistedHom (ContinuousMap.id (LinearIsometrySpace U U)) E.spectrum.obj E.spectrum.obj)
  (hτ : ∀ k (V : allLevels U) (v : V.1) x, (τ.hom k).map V (E.unit.map V (OnePoint.some v, x)) =
    E.unit.map (mapIsometry k.toLinearIsometry V)
      (OnePoint.some ⟨k.toLinearIsometry v, Submodule.mem_map_of_mem v.2⟩, x))

/-- The structure map `𝕃(Σ^∞ S⁰) → Σ^∞ S⁰` of a twisted family. -/
def twistedStructure : 𝕃.toMonad.obj E.spectrum ⟶ E.spectrum :=
  (𝕃.universal E.spectrum E.spectrum τ).choose

/-- The structure map restricts to the twisted map on the inclusions. -/
theorem twistedStructure_ι (g : LinearIsometrySpace U U) (V : allLevels U)
    (y : E.spectrum.obj.space V) :
    (twistedStructure 𝕃 τ).hom.map (mapIsometry g.toLinearIsometry V)
      (((𝕃.ι E.spectrum).hom g).map V y) = (τ.hom g).map V y :=
  DFunLike.congr_fun ((𝕃.universal E.spectrum E.spectrum τ).choose_spec.1 g V) y

include hτ

/-- The unit law of the structure map. -/
theorem twistedStructure_unit :
    𝕃.toMonad.η.app E.spectrum ≫ twistedStructure 𝕃 τ = 𝟙 E.spectrum := by
  refine suspension_hom_ext E fun V v x => eq_of_heq ?_
  have hV : V = mapIsometry (LinearIsometry.id : U →ₗᵢ[ℝ] U) V :=
    Subtype.ext (Submodule.map_id V.1).symm
  refine ((hom_map_heq (twistedStructure 𝕃 τ) hV (𝕃.η_eq E.spectrum V _)).trans
    (heq_of_eq ((twistedStructure_ι 𝕃 τ ⟨LinearIsometry.id⟩ V _).trans (hτ _ V v x)))).trans ?_
  exact unit_heq E hV.symm rfl x

/-- The associativity law of the structure map. -/
theorem twistedStructure_assoc :
    𝕃.toMonad.μ.app E.spectrum ≫ twistedStructure 𝕃 τ =
      𝕃.toMonad.map (twistedStructure 𝕃 τ) ≫
        twistedStructure 𝕃 τ := by
  refine monad_hom_ext 𝕃 fun g V z => ?_
  let L : 𝕃.toMonad.obj E.spectrum ⟶ (Spectrum.pullback g.toLinearIsometry).obj E.spectrum :=
    ObjectProperty.homMk ((𝕃.ι (𝕃.toMonad.obj E.spectrum)).hom g) ≫
      (Spectrum.pullback g.toLinearIsometry).map
        (𝕃.toMonad.μ.app E.spectrum ≫ twistedStructure 𝕃 τ)
  let R : 𝕃.toMonad.obj E.spectrum ⟶ (Spectrum.pullback g.toLinearIsometry).obj E.spectrum :=
    ObjectProperty.homMk ((𝕃.ι (𝕃.toMonad.obj E.spectrum)).hom g) ≫
      (Spectrum.pullback g.toLinearIsometry).map
        (𝕃.toMonad.map (twistedStructure 𝕃 τ) ≫
          twistedStructure 𝕃 τ)
  suffices L = R from congrArg (fun F => F.hom.map V z) this
  refine monad_hom_ext 𝕃 fun h V' y => ?_
  let L' : E.spectrum ⟶ (Spectrum.pullback h.toLinearIsometry).obj
      ((Spectrum.pullback g.toLinearIsometry).obj E.spectrum) :=
    ObjectProperty.homMk ((𝕃.ι E.spectrum).hom h) ≫ (Spectrum.pullback h.toLinearIsometry).map L
  let R' : E.spectrum ⟶ (Spectrum.pullback h.toLinearIsometry).obj
      ((Spectrum.pullback g.toLinearIsometry).obj E.spectrum) :=
    ObjectProperty.homMk ((𝕃.ι E.spectrum).hom h) ≫ (Spectrum.pullback h.toLinearIsometry).map R
  suffices L' = R' from congrArg (fun F => F.hom.map V' y) this
  refine suspension_hom_ext E fun W v x => eq_of_heq ?_
  have hW : mapIsometry g.toLinearIsometry (mapIsometry h.toLinearIsometry W) =
      mapIsometry (g.toLinearIsometry.comp h.toLinearIsometry) W :=
    Subtype.ext (Submodule.map_comp _ _ W.1).symm
  have left : L'.hom.map W (E.unit.map W (OnePoint.some v, x)) ≍
      E.unit.map (mapIsometry (g.toLinearIsometry.comp h.toLinearIsometry) W)
        (OnePoint.some ⟨_, Submodule.mem_map_of_mem v.2⟩, x) :=
    (hom_map_heq (twistedStructure 𝕃 τ) hW (𝕃.μ_eq E.spectrum g h W _)).trans
      (heq_of_eq ((twistedStructure_ι 𝕃 τ ⟨_⟩ W _).trans (hτ _ W v x)))
  refine left.trans (HEq.symm ?_)
  refine (heq_of_eq ((congrArg _ (𝕃.map_ι (twistedStructure 𝕃 τ) g
    (mapIsometry h.toLinearIsometry W) _)).trans (twistedStructure_ι 𝕃 τ g _ _))).trans ?_
  refine (heq_of_eq ((congrArg _ ((twistedStructure_ι 𝕃 τ h W _).trans (hτ h W v x))).trans
    (hτ g _ _ x))).trans ?_
  exact unit_heq E hW rfl x

/-- The `𝕃`-spectrum `Σ^∞ S⁰` of a twisted family with values `(v, x) ↦ (k v, x)`. -/
def algebraOfTwisted : LSpectrum 𝕃 where
  A := E.spectrum
  a := twistedStructure 𝕃 τ
  unit := twistedStructure_unit 𝕃 τ hτ
  assoc := twistedStructure_assoc 𝕃 τ hτ

/-- On the `𝕃`-spectrum `Σ^∞ S⁰`, `k` acts by `(v, x) ↦ (k v, x)`. -/
theorem act_algebraOfTwisted (k : LinearIsometrySpace U U) (V : allLevels U) (v : V.1)
    (x : OnePoint (EuclideanSpace ℝ (Fin 0))) :
    LSpectrum.act (algebraOfTwisted 𝕃 τ hτ) k V (E.unit.map V (OnePoint.some v, x)) =
      E.unit.map (mapIsometry k.toLinearIsometry V)
        (OnePoint.some ⟨k.toLinearIsometry v, Submodule.mem_map_of_mem v.2⟩, x) :=
  (twistedStructure_ι 𝕃 τ k V _).trans (hτ k V v x)

end FoundationalLemmas.SphereLSpectrum
