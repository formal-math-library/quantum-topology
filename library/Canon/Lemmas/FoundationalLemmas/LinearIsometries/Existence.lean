import Canon.Lemmas.FoundationalLemmas.LinearIsometries.MonadOfContinuity
import Canon.Lemmas.FoundationalLemmas.LinearIsometries.Composition
import Canon.Lemmas.FoundationalLemmas.ThomSectionSpectrum

/-!
# The linear isometries monad exists

For a compact set `K` of isometries, composition with the members of `K` is a map from
`ℒ(1) ⋉ X` into the spectrum of sections over `K`, as it is one on the generators. So composition
is jointly continuous on Thom spaces, and `X ↦ ℒ(1) ⋉ X` is a linear isometries monad.
-/

universe u

open CategoryTheory OnePoint Topology

noncomputable section

namespace FoundationalLemmas.LinearIsometries

open SphereLSpectrum (allLevels)

open CoordinateFree FoundationalLemmas.ThomBundle FoundationalLemmas.ThomSection
open IndexingSet (mapIsometry)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

attribute [local instance] t2Space_linearIsometrySpace

/-- The inclusion of a set of isometries. -/
def setInclusion (K : Set (Isometries U)) : C(K, (Isometries U)) :=
    ⟨Subtype.val, continuous_subtype_val⟩

/-- The bundle over a set of isometries, as a set of pairs. -/
def bundleHomeomorph (K : Set (Isometries U)) (V W : allLevels U) :
    Bundle (setInclusion K) V W ≃ₜ {p : (Isometries U) × W.1 //
      p.1 ∈ K ∧ (p.2 : U) ∈ (mapIsometry p.1.toLinearIsometry V).1ᗮ} where
  toFun p := ⟨(p.1.1.1, p.1.2), p.1.1.2, p.2⟩
  invFun p := ⟨(⟨p.1.1, p.2.1⟩, p.1.2), p.2.2⟩
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {K : Set (Isometries U)} [CompactSpace K] (X : Spectrum.{u, u} (allLevels U))

/-- A set that is a compact space is compact. -/
theorem isCompact_of_compactSpace : IsCompact K :=
  isCompact_iff_compactSpace.2 inferInstance

/-- The values of composition with the members of `K` at a universal point are continuous on the
Thom space. -/
theorem continuous_composedValues (h : Isometries U) (V : allLevels U) :
    Continuous fun q : OnePoint (Bundle (setInclusion K) (mapIsometry h.toLinearIsometry V)
        (imageSpan (setInclusion K) (mapIsometry h.toLinearIsometry V))) × X.obj.space V =>
      q.1.elim ((freeObj X).obj.base _) fun p =>
        (freeObj X).obj.structureMap _ _
          (map_le_imageSpan (setInclusion K) (mapIsometry h.toLinearIsometry V) p.1.1)
          (((composedIncl p.1.1.1 X).hom h).map V q.2, OnePoint.some ⟨p.1.2, p.1.2.2, p.2⟩) := by
  let hV := mapIsometry h.toLinearIsometry V
  let S := imageSpan (setInclusion K) hV
  let R := {p : (Isometries U) × hV.1 // p.1 ∈ ({h} : Set (Isometries U)) ∧
    (p.2 : U) ∈ (mapIsometry p.1.toLinearIsometry V).1ᗮ}
  let b : R := ⟨(h, 0), rfl, zero_mem _⟩
  have hW : ∀ h' ∈ ({h} : Set (Isometries U)), (mapIsometry h'.toLinearIsometry V).1 ≤ hV.1 := by
    rintro _ rfl
    exact le_rfl
  refine (continuous_congr fun q => ?_).1 ((continuous_compositeThom (freeIncl X)
    (isCompact_of_compactSpace (K := K)) isCompact_singleton V hV S hW
    fun k hk => map_le_imageSpan (setInclusion K) hV ⟨k, hk⟩).comp
      (((((bundleHomeomorph K hV S).onePointCongr).continuous.comp continuous_fst).prodMk
        (continuous_const (y := (OnePoint.some b : OnePoint R)))).prodMk continuous_snd))
  obtain ⟨z, x⟩ := q
  induction z using OnePoint.rec with
  | infty => rfl
  | coe p =>
    refine eq_of_heq (structureMap_heq (freeObj X).obj
      (mapIsometry_comp p.1.1.1.toLinearIsometry h.toLinearIsometry V) rfl _ _
      (pullbackComp_heq _ _ _ V _).symm ?_)
    change p.1.1.1 ((0 : hV.1) : U) + (p.1.2 : U) = (p.1.2 : U)
    rw [ZeroMemClass.coe_zero, map_zero, zero_add]

/-- The section of composition with the members of `K` at a universal point. -/
def composedSection (h : Isometries U) (V : allLevels U) :
    C(X.obj.space V, Level (setInclusion K) (freeObj X) (mapIsometry h.toLinearIsometry V)) :=
  let g : C(X.obj.space V, C(OnePoint (Bundle (setInclusion K) (mapIsometry h.toLinearIsometry V)
      (imageSpan (setInclusion K) (mapIsometry h.toLinearIsometry V))),
      (freeObj X).obj.space _)) :=
    ContinuousMap.curry ⟨_, (continuous_composedValues X h V).comp continuous_swap⟩
  ⟨fun x => ⟨g x, rfl⟩, g.continuous.subtype_mk _⟩

/-- The composed section at a parameter `k` is composition with `k` at the universal point. -/
theorem evalLevel_composedSection (h : Isometries U) (V : allLevels U) (x : X.obj.space V) (k : K) :
    evalLevel (setInclusion K) (freeObj X) (mapIsometry h.toLinearIsometry V) k
        (composedSection X h V x) = ((composedIncl k.1 X).hom h).map V x := by
  refine ((freeObj X).property _ _
    (map_le_imageSpan (setInclusion K) (mapIsometry h.toLinearIsometry V) k)).injective
    (Subtype.ext (ContinuousMap.ext fun w => ?_))
  refine (structureMap_evalLevel (setInclusion K) (freeObj X)
    (mapIsometry h.toLinearIsometry V) k (composedSection X h V x) w).trans ?_
  induction w using OnePoint.rec with
  | infty => exact ((freeObj X).obj.structureMap_infty _ _ _ _).symm
  | coe w => rfl

/-- Composition with the members of `K` on the universal points, as a map into the sections. -/
def composedSectionHom (h : Isometries U) :
    X.obj ⟶ ((sections (setInclusion K) (freeObj X)).obj.pullback h.toLinearIsometry) where
  map V := composedSection X h V
  map_base V := level_ext _ _ fun k =>
    (evalLevel_composedSection X h V _ k).trans
      ((((composedIncl k.1 X).hom h).map_base V).trans
        ((eval (setInclusion K) (freeObj X) k).map_base (mapIsometry h.toLinearIsometry V)).symm)
  map_structureMap V V' hVV' p := level_ext _ _ fun k => by
    refine (evalLevel_composedSection X h V' _ k).trans ?_
    refine (((composedIncl k.1 X).hom h).map_structureMap V V' hVV' p).trans ?_
    refine Eq.trans ?_ ((eval (setInclusion K) (freeObj X) k).map_structureMap
      (mapIsometry h.toLinearIsometry V) (mapIsometry h.toLinearIsometry V')
      (Submodule.map_mono hVV') (composedSection X h V p.1,
        sphereHomeomorph h.toLinearIsometry V V' p.2)).symm
    exact congrArg (fun y => ((freeObj X).obj.pullback k.1.toLinearIsometry).structureMap _ _
      (Submodule.map_mono hVV') (y, sphereHomeomorph h.toLinearIsometry V V' p.2))
      (evalLevel_composedSection X h V p.1 k).symm

/-- Composition with the members of `K` on the universal points is a twisted map into the
sections. -/
def composedSectionTwisted :
    TwistedHom (ContinuousMap.id (Isometries U)) X.obj
        (sections (setInclusion K) (freeObj X)).obj where
  hom := composedSectionHom X
  continuous_thom H hH V W hHW := by
    let Γ := sections (setInclusion K) (freeObj X)
    let S := imageSpan (setInclusion K) W
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    refine (continuous_congr fun r => ?_).1 ((continuous_compositeThom (freeIncl X)
      (isCompact_of_compactSpace (K := K)) hH V W S hHW
      fun k hk => map_le_imageSpan (setInclusion K) W ⟨k, hk⟩).comp
        (((((bundleHomeomorph K W S).onePointCongr).continuous.comp continuous_snd).prodMk
          (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst)))
    obtain ⟨⟨z, x⟩, p⟩ := r
    induction p using OnePoint.rec with
    | infty =>
      induction z using OnePoint.rec with
      | infty => rfl
      | coe z =>
        exact (Γ.obj.structureMap (mapIsometry z.1.1.toLinearIsometry V) W (hHW _ z.2.1)
          (composedSection X z.1.1 V x, OnePoint.some ⟨z.1.2, z.1.2.2, z.2.2⟩)).2.symm
    | coe p =>
      induction z using OnePoint.rec with
      | infty => rfl
      | coe z =>
        let a : ↥(W.1 ⊓ (mapIsometry z.1.1.toLinearIsometry V).1ᗮ) :=
          ⟨z.1.2, z.1.2.2, z.2.2⟩
        symm
        refine (apply_eq_structureMap_evalLevel (setInclusion K) (freeObj X) W
          (Γ.obj.structureMap (mapIsometry z.1.1.toLinearIsometry V) W (hHW _ z.2.1)
            (composedSection X z.1.1 V x, OnePoint.some a)) p).trans ?_
        refine (congrArg (fun y => (freeObj X).obj.structureMap _ _
            (map_le_imageSpan (setInclusion K) W p.1.1)
            (y, OnePoint.some ⟨p.1.2, p.1.2.2, p.2⟩))
          (evalLevel_adjointSections (setInclusion K) (freeObj X) (hHW _ z.2.1) p.1.1
            (composedSection X z.1.1 V x) (OnePoint.some a))).trans ?_
        refine (congrArg (fun y => (freeObj X).obj.structureMap _ _
            (map_le_imageSpan (setInclusion K) W p.1.1)
            (((freeObj X).obj.pullback p.1.1.1.toLinearIsometry).structureMap _ _ (hHW _ z.2.1)
              (y, OnePoint.some a), OnePoint.some ⟨p.1.2, p.1.2.2, p.2⟩))
          (evalLevel_composedSection X z.1.1 V x p.1.1)).trans ?_
        refine ((freeObj X).obj.structureMap_trans _ _ _ _ _ _ _ _).trans ?_
        exact eq_of_heq (structureMap_heq (freeObj X).obj
          (mapIsometry_comp p.1.1.1.toLinearIsometry z.1.1.toLinearIsometry V).symm rfl _ _
          (pullbackComp_heq _ _ _ V _) rfl)

/-- Composition with the members of `K`, a map from `ℒ(1) ⋉ X` into the sections. -/
def composeSections : freeObj X ⟶ sections (setInclusion K) (freeObj X) :=
  freeDesc (composedSectionTwisted X)

/-- At a member of `K` it is composition with it. -/
theorem composeSections_eval (k : K) :
    composeSections X ≫ (ObjectProperty.homMk (eval (setInclusion K) (freeObj X) k) :
        sections (setInclusion K) (freeObj X) ⟶
          (Spectrum.pullback k.1.toLinearIsometry).obj (freeObj X)) = composeHom k.1 X :=
  freeObj_hom_ext fun h V x =>
    ((congrArg (evalLevel (setInclusion K) (freeObj X) (mapIsometry h.toLinearIsometry V) k)
      (freeDesc_incl (composedSectionTwisted X) h V x)).trans
        (evalLevel_composedSection X h V x k)).trans (freeDesc_incl (composedIncl k.1 X) h V x).symm

/-- Composition with isometries is a twisted map from `ℒ(1) ⋉ X` to itself. -/
def compositionAction : CompositionAction X where
  twisted :=
    { hom := fun g => (composeHom g X).hom
      continuous_thom := fun K hK V W hKW => by
        have : CompactSpace K := isCompact_iff_compactSpace.1 hK
        refine (continuous_congr fun q => ?_).1
          ((continuous_thom_of_hom (setInclusion K) (freeObj X) (composeSections X).hom V W
            fun k => hKW k.1 k.2).comp
              (((bundleHomeomorph K V W).symm.onePointCongr.continuous.comp continuous_fst).prodMk
                continuous_snd))
        obtain ⟨z, x⟩ := q
        induction z using OnePoint.rec with
        | infty => rfl
        | coe z =>
          exact congrArg (fun φ : freeObj X ⟶
              (Spectrum.pullback z.1.1.toLinearIsometry).obj (freeObj X) =>
            (freeObj X).obj.structureMap _ W (hKW _ z.2.1)
              (φ.hom.map V x, OnePoint.some ⟨z.1.2, z.1.2.2, z.2.2⟩))
            (composeSections_eval X ⟨z.1.1, z.2.1⟩) }
  twisted_hom _ := rfl

variable (U) in
/-- **The linear isometries monad exists** on the spectra of every inner product space. -/
theorem nonempty_linearIsometriesMonad : Nonempty (LinearIsometriesMonad.{u, u} U) :=
  ⟨linearIsometriesMonad fun X => compositionAction X⟩

end FoundationalLemmas.LinearIsometries
