import Canon.Lemmas.FoundationalLemmas.LinearIsometries.Pullback
import Canon.Lemmas.FoundationalLemmas.IsometryColimitTopology

/-!
# The functor `X ↦ ℒ(1) ⋉ X` and the action of an isometry on it

The twisted half-smash product with the space of linear isometries `U → U` is a functor on
spectra with a unit, and composition with an isometry `g` gives a map from `ℒ(1) ⋉ X` to its
pull-back along `g`.
-/

universe u

open CategoryTheory OnePoint Topology Filter

noncomputable section

namespace FoundationalLemmas.LinearIsometries

open SphereLSpectrum (allLevels)

open CoordinateFree FoundationalLemmas.SpectrumGenerators
open IndexingSet (mapIsometry)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

attribute [local instance] t2Space_linearIsometrySpace

/-- The twisted half-smash product with all linear isometries `U → U`. -/
def freeSmash (X : Spectrum.{u, u} (allLevels U)) : TwistedHalfSmash
    (ContinuousMap.id (Isometries U)) X :=
  twistedHalfSmash (ContinuousMap.id (Isometries U)) X

/-- The spectrum `ℒ(1) ⋉ X`. -/
def freeObj (X : Spectrum.{u, u} (allLevels U)) : Spectrum.{u, u} (allLevels U) :=
    (freeSmash X).spectrum

/-- The universal map of `X` to the pull-back of `ℒ(1) ⋉ X` along an isometry. -/
def freeIncl (X : Spectrum.{u, u} (allLevels U)) :
    TwistedHom (ContinuousMap.id (Isometries U)) X.obj (freeObj X).obj :=
  (freeSmash X).unit

/-- The map out of `ℒ(1) ⋉ X` of a twisted map. -/
def freeDesc {X Y : Spectrum.{u, u} (allLevels U)}
    (g : TwistedHom (ContinuousMap.id (Isometries U)) X.obj Y.obj) :
    freeObj X ⟶ Y :=
  ((freeSmash X).universal Y g).choose

/-- The descended map restricts to the given twisted map on the inclusions. -/
theorem freeDesc_incl {X Y : Spectrum.{u, u} (allLevels U)}
    (g : TwistedHom (ContinuousMap.id (Isometries U)) X.obj Y.obj) (t : Isometries U)
        (V : allLevels U) (x : X.obj.space V) :
    (freeDesc g).hom.map (mapIsometry t.toLinearIsometry V) (((freeIncl X).hom t).map V x) =
      (g.hom t).map V x :=
  DFunLike.congr_fun (((freeSmash X).universal Y g).choose_spec.1 t V) x

/-- Maps out of `ℒ(1) ⋉ X` agree when they agree on the universal points. -/
theorem freeObj_hom_ext {X Y : Spectrum.{u, u} (allLevels U)} {φ φ' : freeObj X ⟶ Y}
    (h : ∀ (t : Isometries U) (V : allLevels U) (x : X.obj.space V),
      φ.hom.map (mapIsometry t.toLinearIsometry V) (((freeIncl X).hom t).map V x) =
        φ'.hom.map (mapIsometry t.toLinearIsometry V) (((freeIncl X).hom t).map V x)) :
    φ = φ' := by
  have h₁ : φ = freeDesc (twistedOfHom ((homOfTwisted (freeIncl X)).push φ.hom)) :=
    ((freeSmash X).universal Y _).choose_spec.2 φ fun _ _ => rfl
  have h₂ : φ' = freeDesc (twistedOfHom ((homOfTwisted (freeIncl X)).push φ.hom)) :=
    ((freeSmash X).universal Y _).choose_spec.2 φ' fun t V =>
      ContinuousMap.ext fun x => (h t V x).symm
  exact h₁.trans h₂.symm

/-- Precomposition of a twisted map with a map of spectra. -/
def precomp {X Y : Spectrum.{u, u} (allLevels U)} {Z : Prespectrum.{u, u} (allLevels U)}
    (g : TwistedHom (ContinuousMap.id (Isometries U)) Y.obj Z) (f : X ⟶ Y) :
    TwistedHom (ContinuousMap.id (Isometries U)) X.obj Z where
  hom t := f.hom ≫ g.hom t
  continuous_thom K hK V W hKW :=
    (g.continuous_thom K hK V W hKW).comp
      (continuous_fst.prodMk ((f.hom.map V).continuous.comp continuous_snd))

/-- The functor `X ↦ ℒ(1) ⋉ X`. -/
def freeFunctor : Spectrum.{u, u} (allLevels U) ⥤ Spectrum.{u, u} (allLevels U) where
  obj := freeObj
  map {_ Y} f := freeDesc (precomp (freeIncl Y) f)
  map_id X := freeObj_hom_ext fun t V x => freeDesc_incl _ t V x
  map_comp {X Y Z} f f' := freeObj_hom_ext fun t V x => by
    refine (freeDesc_incl _ t V x).trans ?_
    refine (((congrArg ((freeDesc (precomp (freeIncl Z) f')).hom.map _)
      (freeDesc_incl (precomp (freeIncl Y) f) t V x)).trans
        (freeDesc_incl (precomp (freeIncl Z) f') t V (f.hom.map V x))).symm)

/-- The free functor on maps commutes with the inclusions. -/
theorem freeFunctor_map_incl {X Y : Spectrum.{u, u} (allLevels U)} (f : X ⟶ Y) (t : Isometries U)
    (V : allLevels U)
    (x : X.obj.space V) :
    (freeFunctor.map f).hom.map (mapIsometry t.toLinearIsometry V)
        (((freeIncl X).hom t).map V x) = ((freeIncl Y).hom t).map V (f.hom.map V x) :=
  freeDesc_incl (precomp (freeIncl Y) f) t V x

/-- The map `X → ℒ(1) ⋉ X` at the identity isometry. -/
def freeUnit (X : Spectrum.{u, u} (allLevels U)) : X ⟶ freeObj X :=
  ObjectProperty.homMk ((freeIncl X).hom ⟨LinearIsometry.id⟩ ≫ pullbackId (freeObj X).obj)

/-- The unit is the inclusion at the identity isometry. -/
theorem freeUnit_heq (X : Spectrum.{u, u} (allLevels U)) (V : allLevels U) (x : X.obj.space V) :
    (freeUnit X).hom.map V x ≍ ((freeIncl X).hom ⟨LinearIsometry.id⟩).map V x :=
  pullbackId_heq _ V _

/-- Composition with a fixed isometry is continuous on the space of linear isometries. -/
theorem continuous_postcompose (g : Isometries U) :
    Continuous fun h : (Isometries U) =>
        (⟨g.toLinearIsometry.comp h.toLinearIsometry⟩ : Isometries U) := by
  let _ : TopologicalSpace U := colimitTopology U
  refine continuous_induced_rng.2 ?_
  exact (ContinuousMap.continuous_postcomp (X := U) g.toContinuousMap).comp
    (continuous_induced_dom (f := LinearIsometrySpace.toContinuousMap))

/-- The points of a Thom space over a compact set of isometries with linear coordinate in a
compact set form a compact set. -/
theorem isCompact_thom_inter {K : Set (Isometries U)} (hK : IsCompact K) (V W : allLevels U)
    {D : Set W.1}
    (hD : IsCompact D) :
    IsCompact {p : (Isometries U) × W.1 | (p.1 ∈ K ∧ p.2 ∈ D) ∧
      (p.2 : U) ∈ (mapIsometry p.1.toLinearIsometry V).1ᗮ} := by
  have : FiniteDimensional ℝ V.1 := V.2
  refine IsCompact.inter_right (hK.prod hD) ?_
  have e : {p : (Isometries U) × W.1 | (p.2 : U) ∈ (mapIsometry p.1.toLinearIsometry V).1ᗮ} =
      ⋂ v : V.1, {p : (Isometries U) × W.1 | inner ℝ (p.1 (v : U)) (p.2 : U) = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Submodule.mem_orthogonal]
    constructor
    · intro hp v
      exact hp _ (Submodule.mem_map_of_mem v.2)
    · rintro hp _ ⟨v, hv, rfl⟩
      exact hp ⟨v, hv⟩
  show IsClosed {p : (Isometries U) × W.1 | (p.2 : U) ∈ (mapIsometry p.1.toLinearIsometry V).1ᗮ}
  rw [e]
  refine isClosed_iInter fun v => isClosed_eq ?_ continuous_const
  exact Continuous.inner ((continuous_linearIsometrySpace_apply_norm V.1).comp
    (continuous_fst.prodMk continuous_const)) (continuous_subtype_val.comp continuous_snd)

/-- The action of `g` on the universal points, `x ↦ ι_{g ∘ h}(x)`. -/
def composedIncl (g : Isometries U) (X : Spectrum.{u, u} (allLevels U)) :
    TwistedHom (ContinuousMap.id (Isometries U)) X.obj
      ((Spectrum.pullback g.toLinearIsometry).obj (freeObj X)).obj where
  hom h := (freeIncl X).hom ⟨g.toLinearIsometry.comp h.toLinearIsometry⟩ ≫
    pullbackComp g.toLinearIsometry h.toLinearIsometry (freeObj X).obj
  continuous_thom K hK V W hKW := by
    have : FiniteDimensional ℝ W.1 := W.2
    let c : (Isometries U) → (Isometries U) := fun h => ⟨g.toLinearIsometry.comp h.toLinearIsometry⟩
    let gW : (allLevels U) := mapIsometry g.toLinearIsometry W
    have hKW' : ∀ t ∈ c '' K, (mapIsometry t.toLinearIsometry V).1 ≤ gW.1 := by
      rintro _ ⟨h, hh, rfl⟩
      rw [mapIsometry_comp]
      exact Submodule.map_mono (hKW h hh)
    let f : {p : (Isometries U) × W.1 // p.1 ∈ K ∧ (p.2 : U) ∈ (mapIsometry
        p.1.toLinearIsometry V).1ᗮ} →
        {p : (Isometries U) × gW.1 // p.1 ∈ c '' K ∧ (p.2 : U) ∈ (mapIsometry
            p.1.toLinearIsometry V).1ᗮ} :=
      fun p => ⟨(c p.1.1, ⟨g p.1.2, Submodule.mem_map_of_mem p.1.2.2⟩),
        ⟨p.1.1, p.2.1, rfl⟩, by
          rw [Submodule.mem_orthogonal]
          rintro _ ⟨v, hv, rfl⟩
          exact (g.toLinearIsometry.inner_map_map _ _).trans
            ((Submodule.mem_orthogonal _ _).1 p.2.2 _ (Submodule.mem_map_of_mem hv))⟩
    have hlin : Continuous fun w : W.1 => g (w : U) :=
      g.toLinearIsometry.continuous.comp continuous_subtype_val
    have : FiniteDimensional ℝ gW.1 := gW.2
    let e : W.1 ≃ₜ gW.1 := (Submodule.equivMapOfInjective g.toLinearIsometry.toLinearMap
      g.toLinearIsometry.injective W.1).toContinuousLinearEquiv.toHomeomorph
    have hf : Continuous f := by
      refine Continuous.subtype_mk (Continuous.prodMk
        ((continuous_postcompose g).comp (continuous_fst.comp continuous_subtype_val)) ?_) _
      exact (hlin.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    have hproper : Tendsto f (coclosedCompact _) (coclosedCompact _) := by
      refine hasBasis_coclosedCompact.tendsto_iff hasBasis_coclosedCompact |>.2 ?_
      rintro C ⟨hC, hCc⟩
      refine ⟨f ⁻¹' C, ⟨hC.preimage hf, ?_⟩, fun p hp => hp⟩
      let D : Set W.1 := e ⁻¹' ((fun q => q.1.2) '' C)
      have hD : IsCompact D :=
        e.isClosedEmbedding.isCompact_preimage
          (hCc.image (continuous_snd.comp continuous_subtype_val))
      refine IsCompact.of_isClosed_subset ?_ (hC.preimage hf)
        (s := Subtype.val ⁻¹' {p : (Isometries U) × W.1 | (p.1 ∈ K ∧ p.2 ∈ D) ∧
          (p.2 : U) ∈ (mapIsometry p.1.toLinearIsometry V).1ᗮ})
        fun p hp => ⟨⟨p.2.1, f p, hp, Subtype.ext rfl⟩, p.2.2⟩
      exact IsInducing.subtypeVal.isCompact_preimage' (isCompact_thom_inter hK V W hD)
        fun p hp => ⟨⟨p, hp.1.1, hp.2⟩, rfl⟩
    refine (continuous_congr fun q => ?_).1
      (((freeIncl X).continuous_thom (c '' K) (hK.image (continuous_postcompose g)) V gW
        hKW').comp (((OnePoint.continuous_map hf hproper).comp continuous_fst).prodMk
          continuous_snd))
    obtain ⟨z, x⟩ := q
    induction z using OnePoint.rec with
    | infty => rfl
    | coe p =>
      exact eq_of_heq (structureMap_heq (freeObj X).obj
        (mapIsometry_comp g.toLinearIsometry p.1.1.toLinearIsometry V) rfl _ _
        (pullbackComp_heq _ _ _ V _).symm rfl)

/-- The map `ℒ(1) ⋉ X → g*(ℒ(1) ⋉ X)` of composition with `g`. -/
def composeHom (g : Isometries U) (X : Spectrum.{u, u} (allLevels U)) :
    freeObj X ⟶ (Spectrum.pullback g.toLinearIsometry).obj (freeObj X) :=
  freeDesc (composedIncl g X)

/-- Composition with an isometry, on the inclusions. -/
theorem composeHom_incl (g h : Isometries U) (X : Spectrum.{u, u} (allLevels U)) (V : allLevels U)
    (x : X.obj.space V) :
    (composeHom g X).hom.map (mapIsometry h.toLinearIsometry V)
        (((freeIncl X).hom h).map V x) ≍
      ((freeIncl X).hom ⟨g.toLinearIsometry.comp h.toLinearIsometry⟩).map V x :=
  HEq.trans (b := ((composedIncl g X).hom h).map V x)
    (heq_of_eq (freeDesc_incl (composedIncl g X) h V x))
    (pullbackComp_heq g.toLinearIsometry h.toLinearIsometry (freeObj X).obj V _)

/-- Composition with an isometry commutes with the functorial maps. -/
theorem composeHom_naturality {X Y : Spectrum.{u, u} (allLevels U)} (f : X ⟶ Y) (g : Isometries U) :
    freeFunctor.map f ≫ composeHom g Y =
      composeHom g X ≫ (Spectrum.pullback g.toLinearIsometry).map (freeFunctor.map f) :=
  freeObj_hom_ext fun t V x => eq_of_heq <| by
    refine ((heq_of_eq (congrArg ((composeHom g Y).hom.map _)
      (freeFunctor_map_incl f t V x))).trans (composeHom_incl g t Y V (f.hom.map V x))).trans ?_
    refine HEq.trans (heq_of_eq (freeFunctor_map_incl f _ V x).symm) ?_
    exact (map_heq (freeFunctor.map f).hom (mapIsometry_comp g.toLinearIsometry
      t.toLinearIsometry V) (composeHom_incl g t X V x).symm)

/-- Composition with `g` after composition with `h` is composition with `g ∘ h`. -/
theorem composeHom_comp (g h : Isometries U) (X : Spectrum.{u, u} (allLevels U)) :
    composeHom ⟨g.toLinearIsometry.comp h.toLinearIsometry⟩ X ≫
        spectrumPullbackComp g.toLinearIsometry h.toLinearIsometry (freeObj X) =
      composeHom h X ≫ (Spectrum.pullback h.toLinearIsometry).map (composeHom g X) :=
  freeObj_hom_ext fun t V x => eq_of_heq <| by
    refine (pullbackComp_heq g.toLinearIsometry h.toLinearIsometry _ _ _).trans ?_
    refine (composeHom_incl _ t X V x).trans ?_
    exact (composeHom_incl g ⟨h.toLinearIsometry.comp t.toLinearIsometry⟩ X V x).symm.trans
      (map_heq (composeHom g X).hom (mapIsometry_comp h.toLinearIsometry t.toLinearIsometry V)
        (composeHom_incl h t X V x).symm)

/-- Composition with the identity isometry is the identity. -/
theorem composeHom_id (X : Spectrum.{u, u} (allLevels U)) :
    composeHom ⟨LinearIsometry.id⟩ X ≫
      spectrumPullbackId (freeObj X) = 𝟙 (freeObj X) :=
  freeObj_hom_ext fun t V x =>
    eq_of_heq ((pullbackId_heq _ _ _).trans (composeHom_incl ⟨LinearIsometry.id⟩ t X V x))

end FoundationalLemmas.LinearIsometries
