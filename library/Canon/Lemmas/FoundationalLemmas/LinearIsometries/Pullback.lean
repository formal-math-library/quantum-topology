import Canon.Lemmas.FoundationalLemmas.LinearIsometries.TwistedHalfSmash

/-!
# Iterated pull-back along linear isometries

The levels of the iterated pull-back of a prespectrum along `h` and `g` are equal, but not
definitionally, to those of the pull-back along `g ∘ h`. This file records the comparison maps
and the congruence lemmas that let one compare points at equal levels.
-/

universe u v

open CategoryTheory OnePoint

noncomputable section

namespace FoundationalLemmas.LinearIsometries

open CoordinateFree
open IndexingSet (mapIsometry)

variable {U U' U'' : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] [NormedAddCommGroup U'']
  [InnerProductSpace ℝ U''] {A : IndexingSet U}

/-- The linear isometries of an inner product space to itself, the space `ℒ(1)`. -/
abbrev Isometries (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Type u :=
  LinearIsometrySpace V V

/-- The identification of the spaces of a prespectrum at equal levels. -/
def levelCast (X : Prespectrum.{u, v} A) {V W : A} (h : V = W) : C(X.space V, X.space W) :=
  h ▸ ContinuousMap.id _

/-- Transport along an equality of levels does not move points. -/
theorem levelCast_heq (X : Prespectrum.{u, v} A) {V W : A} (h : V = W) (x : X.space V) :
    levelCast X h x ≍ x := by
  subst h
  rfl

/-- Points at equal levels that agree have images that agree. -/
theorem map_heq {X Y : Prespectrum.{u, v} A} (f : X ⟶ Y) {V V' : A} (hV : V = V')
    {x : X.space V} {x' : X.space V'} (hx : x ≍ x') : f.map V x ≍ f.map V' x' := by
  subst hV
  rw [eq_of_heq hx]

/-- The structure maps respect equality of levels, points and translations. -/
theorem structureMap_heq (X : Prespectrum.{u, v} A) {V V' W W' : A} (hV : V = V') (hW : W = W')
    (h : V.1 ≤ W.1) (h' : V'.1 ≤ W'.1) {x : X.space V} {x' : X.space V'} (hx : x ≍ x')
    {a : ↥(W.1 ⊓ V.1ᗮ)} {a' : ↥(W'.1 ⊓ V'.1ᗮ)} (ha : (a : U) = a') :
    X.structureMap V W h (x, OnePoint.some a) ≍
      X.structureMap V' W' h' (x', OnePoint.some a') := by
  subst hV hW
  rw [eq_of_heq hx, Subtype.ext ha]

/-- The identity isometry fixes every level. -/
theorem mapIsometry_id (V : (IndexingSet.univ : IndexingSet U)) :
    mapIsometry LinearIsometry.id V = V :=
  Subtype.ext (Submodule.map_id V.1)

/-- The image of a level under a composite is the iterated image. -/
theorem mapIsometry_comp (g : U' →ₗᵢ[ℝ] U'') (h : U →ₗᵢ[ℝ] U')
    (V : (IndexingSet.univ : IndexingSet U)) :
    mapIsometry (g.comp h) V = mapIsometry g (mapIsometry h V) :=
  Subtype.ext (Submodule.map_comp h.toLinearMap g.toLinearMap V.1)

/-- The pull-back along the identity maps to the prespectrum itself. -/
def pullbackId (Y : Prespectrum.{u, v} (IndexingSet.univ : IndexingSet U)) :
    Y.pullback LinearIsometry.id ⟶ Y where
  map V := levelCast Y (mapIsometry_id V)
  map_base V := by
    refine eq_of_heq ((levelCast_heq Y _ _).trans ?_)
    change Y.base (mapIsometry LinearIsometry.id V) ≍ Y.base V
    rw [mapIsometry_id]
  map_structureMap V W h p := by
    obtain ⟨x, a⟩ := p
    refine eq_of_heq ((levelCast_heq Y _ _).trans ?_)
    induction a using OnePoint.rec with
    | infty =>
      rw [Prespectrum.structureMap_infty, Prespectrum.structureMap_infty]
      change Y.base (mapIsometry LinearIsometry.id W) ≍ Y.base W
      rw [mapIsometry_id]
    | coe a =>
      exact structureMap_heq Y (mapIsometry_id V) (mapIsometry_id W)
        (Submodule.map_mono h) h (levelCast_heq Y _ x).symm rfl

/-- Pullback along the identity does not move points. -/
theorem pullbackId_heq (Y : Prespectrum.{u, v} (IndexingSet.univ : IndexingSet U))
    (V : (IndexingSet.univ : IndexingSet U)) (y : (Y.pullback LinearIsometry.id).space V) :
    (pullbackId Y).map V y ≍ y :=
  levelCast_heq Y _ y

/-- The pull-back along a composite maps to the iterated pull-back. -/
def pullbackComp (g : U' →ₗᵢ[ℝ] U'') (h : U →ₗᵢ[ℝ] U')
    (Y : Prespectrum.{u, v} (IndexingSet.univ : IndexingSet U'')) :
    Y.pullback (g.comp h) ⟶ (Y.pullback g).pullback h where
  map V := levelCast Y (mapIsometry_comp g h V)
  map_base V := by
    refine eq_of_heq ((levelCast_heq Y _ _).trans ?_)
    change Y.base (mapIsometry (g.comp h) V) ≍ Y.base (mapIsometry g (mapIsometry h V))
    rw [mapIsometry_comp]
  map_structureMap V W hVW p := by
    obtain ⟨x, a⟩ := p
    refine eq_of_heq ((levelCast_heq Y _ _).trans ?_)
    induction a using OnePoint.rec with
    | infty =>
      rw [Prespectrum.structureMap_infty, Prespectrum.structureMap_infty]
      change Y.base (mapIsometry (g.comp h) W) ≍ Y.base (mapIsometry g (mapIsometry h W))
      rw [mapIsometry_comp]
    | coe a =>
      exact structureMap_heq Y (mapIsometry_comp g h V) (mapIsometry_comp g h W)
        (Submodule.map_mono hVW) (Submodule.map_mono (Submodule.map_mono hVW))
        (levelCast_heq Y _ x).symm rfl

/-- Iterated pullback does not move points. -/
theorem pullbackComp_heq (g : U' →ₗᵢ[ℝ] U'') (h : U →ₗᵢ[ℝ] U')
    (Y : Prespectrum.{u, v} (IndexingSet.univ : IndexingSet U''))
    (V : (IndexingSet.univ : IndexingSet U)) (y : (Y.pullback (g.comp h)).space V) :
    (pullbackComp g h Y).map V y ≍ y :=
  levelCast_heq Y _ y

/-- The comparison with the pull-back along the identity, as a map of spectra. -/
def spectrumPullbackId (Y : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)) :
    (Spectrum.pullback LinearIsometry.id).obj Y ⟶ Y :=
  ObjectProperty.homMk (pullbackId Y.obj)

/-- The comparison with the iterated pull-back, as a map of spectra. -/
def spectrumPullbackComp (g : U' →ₗᵢ[ℝ] U'') (h : U →ₗᵢ[ℝ] U')
    (Y : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U'')) :
    (Spectrum.pullback (g.comp h)).obj Y ⟶
      (Spectrum.pullback h).obj ((Spectrum.pullback g).obj Y) :=
  ObjectProperty.homMk (pullbackComp g h Y.obj)

end FoundationalLemmas.LinearIsometries
