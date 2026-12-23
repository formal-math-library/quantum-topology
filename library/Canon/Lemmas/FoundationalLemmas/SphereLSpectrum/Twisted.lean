import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Action
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Suspension
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.ThomContinuity
import Canon.Lemmas.FoundationalLemmas.ThomSectionSpectrum

/-!
# The twisted action of the isometries on the sphere spectrum exists

The maps `Σ^∞ S⁰ → k*(Σ^∞ S⁰)`, `(v, x) ↦ (k v, x)`, are jointly continuous on Thom spaces over
compact sets of isometries: over a compact set they come from one map into its spectrum of
sections. So `Σ^∞ S⁰` is an `𝕃`-spectrum for every linear isometries monad `𝕃`, by
`algebraOfTwisted`.

## Main results

* `FoundationalLemmas.SphereLSpectrum.sphereTwisted`: the twisted map.
-/

universe u

open CategoryTheory OnePoint Topology CoordinateFree

noncomputable section

namespace FoundationalLemmas.SphereLSpectrum

open SphereLSpectrum (allLevels)

open CoordinateFree.IndexingSet (mapIsometry)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (E : SuspensionSpectrum.{u, 0, u} (allLevels U) (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))))

/-- The translate by `w` of the point `k p` of the sphere is the point `k p + w`. -/
theorem structureMap_unit_image (k : U →ₗᵢ[ℝ] U) {V W : allLevels U}
    (h : (mapIsometry k V).1 ≤ W.1) (w : ↥(W.1 ⊓ (mapIsometry k V).1ᗮ)) (p : OnePoint ↥V.1)
    (x : OnePoint (EuclideanSpace ℝ (Fin 0))) :
    E.spectrum.obj.structureMap (mapIsometry k V) W h
        (E.unit.map _ (sphereImage k V p, x), OnePoint.some w) =
      E.unit.map W (p.elim ∞ (fun v => OnePoint.some
        ⟨k v.1 + w.1, add_mem (h (Submodule.mem_map_of_mem v.2)) w.2.1⟩), x) := by
  induction p using OnePoint.rec with
  | infty =>
    exact ((congrArg (fun z => E.spectrum.obj.structureMap _ W h (z, OnePoint.some w))
      (E.unit.map_infty _ x)).trans (E.spectrum.obj.structureMap_base _ _ _ _)).trans
        (E.unit.map_infty W x).symm
  | coe v => exact (E.unit.map_structureMap (mapIsometry k V) W h
      ⟨k v.1, Submodule.mem_map_of_mem v.2⟩ w x).symm

variable {K : Set (LinearIsometrySpace U U)}

/-- The Thom space over a set of isometries, read as a bundle over the set as a space. -/
def moveThomHomeomorph (V W : allLevels U) :
    MoveThom K V W ≃ₜ ThomBundle.Bundle (K := ↥K) ⟨Subtype.val, continuous_subtype_val⟩ V W where
  toFun p := ⟨(⟨p.1.1, p.2.1⟩, p.1.2), p.2.2⟩
  invFun q := ⟨(q.1.1.1, q.1.2), q.1.1.2, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp (continuous_fst.comp
    continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- The map `S^V → S_{kV}`, `v ↦ k v`, of the sphere prespectrum into the pull-back. -/
def isometryPreHom (k : U →ₗᵢ[ℝ] U) :
    spherePrespectrum (allLevels U) ⟶ ((Spectrum.pullback k).obj E.spectrum).obj :=
  (spherePrespectrumHomEquiv _).symm (isometrySuspensionHom E k)

/-- The value of the map of prespectra of an isometry. -/
theorem isometryPreHom_map (k : U →ₗᵢ[ℝ] U) (V : allLevels U) (p : OnePoint ↥V.1) :
    (isometryPreHom E k).map V p = E.unit.map _ (sphereImage k V p, OnePoint.some 0) :=
  rfl

variable [CompactSpace ↥K]

/-- A compact set of isometries as a family of isometries. -/
def familyIncl (K : Set (LinearIsometrySpace U U)) : C(↥K, LinearIsometrySpace U U) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The maps of the spheres by a compact family are continuous on Thom spaces. -/
theorem continuous_preFamily (V : allLevels U) :
    Continuous fun q : OnePoint (ThomBundle.Bundle (familyIncl K) V
        (ThomBundle.imageSpan (familyIncl K) V)) × (spherePrespectrum (allLevels U)).space V =>
      q.1.elim (E.spectrum.obj.base (ThomBundle.imageSpan (familyIncl K) V)) fun p =>
        E.spectrum.obj.structureMap _ _ (ThomBundle.map_le_imageSpan (familyIncl K) V p.1.1)
          ((isometryPreHom E (familyIncl K p.1.1).toLinearIsometry).map V q.2,
            OnePoint.some ⟨p.1.2, p.1.2.2, p.2⟩) := by
  have hW : ∀ k ∈ K, (mapIsometry k.toLinearIsometry V).1 ≤
      (ThomBundle.imageSpan (familyIncl K) V).1 :=
    fun k hk => ThomBundle.map_le_imageSpan (familyIncl K) V ⟨k, hk⟩
  refine ((E.unit.map (ThomBundle.imageSpan (familyIncl K) V)).continuous.comp
    (((continuous_moveSphere hW (isCompact_iff_compactSpace.2 inferInstance)).comp
      (((moveThomHomeomorph V _).symm.onePointCongr.continuous.comp continuous_fst).prodMk
        continuous_snd)).prodMk (continuous_const (y := OnePoint.some 0)))).congr fun q => ?_
  obtain ⟨z, p⟩ := q
  induction z using OnePoint.rec with
  | infty => exact E.unit.map_infty _ _
  | coe z =>
    exact (structureMap_unit_image E z.1.1.1.toLinearIsometry
      (ThomBundle.map_le_imageSpan (familyIncl K) V z.1.1) ⟨z.1.2, z.1.2.2, z.2⟩ p _).symm

/-- The sphere prespectrum's map into the sections over a compact set of isometries. -/
def preSections : spherePrespectrum (allLevels U) ⟶
    (ThomSection.sections (familyIncl K) E.spectrum).obj :=
  ThomSection.ofFamily (familyIncl K) E.spectrum
    (fun k => isometryPreHom E (familyIncl K k).toLinearIsometry) (continuous_preFamily E)

/-- The value at `k` of the map of the sphere prespectrum into the sections. -/
theorem eval_preSections (k : ↥K) (W : allLevels U) (p : OnePoint ↥W.1) :
    ThomSection.evalLevel (familyIncl K) E.spectrum W k ((preSections E).map W p) =
      (isometryPreHom E (familyIncl K k).toLinearIsometry).map W p :=
  ThomSection.evalLevel_familyLevel (familyIncl K) E.spectrum
    (fun k => isometryPreHom E (familyIncl K k).toLinearIsometry) (continuous_preFamily E) W p k

/-- Over a compact set of isometries the action is one map into the sections. -/
def sphereSections : E.spectrum ⟶ ThomSection.sections (familyIncl K) E.spectrum :=
  (E.universal _ (spherePrespectrumHomEquiv _ (preSections E))).choose

/-- The value at `k` of the map into the sections is the map of `k`. -/
theorem eval_sphereSections (k : ↥K) (V : allLevels U) (y : E.spectrum.obj.space V) :
    ThomSection.evalLevel (familyIncl K) E.spectrum V k ((sphereSections E).hom.map V y) =
      (isometryMap E k.1.toLinearIsometry).hom.map V y := by
  let r : E.spectrum ⟶ (Spectrum.pullback k.1.toLinearIsometry).obj E.spectrum :=
    sphereSections E ≫ ObjectProperty.homMk (ThomSection.eval (familyIncl K) E.spectrum k)
  suffices r = isometryMap E k.1.toLinearIsometry from
    congrArg (fun F : E.spectrum ⟶ (Spectrum.pullback k.1.toLinearIsometry).obj E.spectrum =>
      F.hom.map V y) this
  refine suspension_hom_ext E fun W v x => ?_
  induction x using OnePoint.rec with
  | infty =>
    exact ((congrArg (r.hom.map W) (E.unit.map_base W _)).trans (r.hom.map_base W)).trans
      ((congrArg ((isometryMap E k.1.toLinearIsometry).hom.map W) (E.unit.map_base W _)).trans
        ((isometryMap E k.1.toLinearIsometry).hom.map_base W)).symm
  | coe x =>
    have h : (sphereSections E).hom.map W (E.unit.map W (OnePoint.some v, OnePoint.some x)) =
        (preSections (K := K) E).map W (OnePoint.some v) :=
      DFunLike.congr_fun ((E.universal _ (spherePrespectrumHomEquiv _
        (preSections (K := K) E))).choose_spec.1 W) (OnePoint.some v, OnePoint.some x)
    refine Eq.trans ?_ (isometryMap_unit E _ W v _).symm
    refine (congrArg (ThomSection.evalLevel (familyIncl K) E.spectrum W k) h).trans ?_
    refine (eval_preSections E k W _).trans ((isometryPreHom_map E _ W _).trans ?_)
    rw [coe_eq_one x]
    exact congrArg (fun z => E.unit.map _ (z, OnePoint.some 0)) (sphereImage_some _ W v)

omit [CompactSpace ↥K]

/-- The twisted map `ℒ(1) ⋉ Σ^∞ S⁰ → Σ^∞ S⁰`, `(k, (v, x)) ↦ (k v, x)`. -/
def sphereTwisted :
    TwistedHom (ContinuousMap.id (LinearIsometrySpace U U)) E.spectrum.obj E.spectrum.obj where
  hom k := (isometryMap E k.toLinearIsometry).hom
  continuous_thom K hK V W hW := by
    have : CompactSpace ↥K := isCompact_iff_compactSpace.1 hK
    refine ((ThomSection.continuous_thom_of_hom (familyIncl K)
      E.spectrum (sphereSections (K := K) E).hom V W (fun k => hW k.1 k.2)).comp
      (((moveThomHomeomorph (K := K) V W).onePointCongr.continuous.comp continuous_fst).prodMk
        continuous_snd)).congr fun q => ?_
    obtain ⟨z, y⟩ := q
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z =>
      exact congrArg (fun r => E.spectrum.obj.structureMap _ W (hW _ z.2.1)
        (r, OnePoint.some ⟨z.1.2, z.1.2.2, z.2.2⟩)) (eval_sphereSections E ⟨z.1.1, z.2.1⟩ V y)

/-- The twisted map has the values `(v, x) ↦ (k v, x)`. -/
theorem sphereTwisted_unit (k : LinearIsometrySpace U U) (V : allLevels U) (v : V.1)
    (x : OnePoint (EuclideanSpace ℝ (Fin 0))) :
    ((sphereTwisted E).hom k).map V (E.unit.map V (OnePoint.some v, x)) =
      E.unit.map (mapIsometry k.toLinearIsometry V)
        (OnePoint.some ⟨k.toLinearIsometry v, Submodule.mem_map_of_mem v.2⟩, x) :=
  isometryMap_unit E k.toLinearIsometry V v x

end FoundationalLemmas.SphereLSpectrum
