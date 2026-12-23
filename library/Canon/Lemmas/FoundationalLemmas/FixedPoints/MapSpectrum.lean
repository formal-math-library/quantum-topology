import Canon.Lemmas.FoundationalLemmas.FixedPoints.Functor
import Canon.Lemmas.FoundationalLemmas.FixedPoints.MapTopology
import Canon.Lemmas.MilnorJoin.ClosedEmbedding
import Canon.Lemmas.MilnorJoin.EquivariantMaps
import Canon.Lemmas.StableHomotopy.EquivariantProducts
import Canon.Lemmas.StableHomotopy.HomotopyRetract
import Canon.Lemmas.StableHomotopy.PathSpectrum

/-!
# The naive `G`-spectrum of maps out of `EG`

For a naive `G`-spectrum `Y` of a locally compact topological group `G`, the maps `EG → Y_n` form
a naive `G`-spectrum `Map(EG, Y)` under conjugation. The constant maps `Y → Map(EG, Y)` are a
Borel weak equivalence since `EG` is contractible, and the equivariant maps, with the trivial
action, include into it. For a Hausdorff `G`, on the homotopy fixed points the two ways of making
a constant family of equivariant maps are homotopic.

## Main definitions and results

* `FoundationalLemmas.FixedPoints.mapSpectrum`: `Y ↦ Map(EG, Y)`.
* `FoundationalLemmas.FixedPoints.borelWeakEquivalences_const`.
* `FoundationalLemmas.FixedPoints.map_const_eq`: the two constant families agree in `ho S`.
-/

universe u

open CategoryTheory SequentialSpectrum
open scoped unitInterval

noncomputable section

namespace FoundationalLemmas.FixedPoints

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The spectrum of all maps `EG → Y_n`, with the structure maps of `Y` applied pointwise. -/
abbrev mapUnderlying (Y : GSpectrum.{u} G) : SequentialSpectrum.{u} where
  space n := C(MilnorJoin G, Y.space n)
  base n := ContinuousMap.const _ (Y.base n)
  structMap n := ⟨fun p => (Y.structMap n).comp ((ContinuousMap.const _ p.1).prodMk p.2),
    (ContinuousMap.continuous_postcomp (Y.structMap n)).comp
      ContinuousMap.continuous_prodMk_const⟩
  structMap_zero n f := ContinuousMap.ext fun e => Y.structMap_zero n (f e)
  structMap_one n f := ContinuousMap.ext fun e => Y.structMap_one n (f e)
  structMap_base n t := ContinuousMap.ext fun _ => Y.structMap_base n t

variable [IsTopologicalGroup G]

/-- The conjugate `e ↦ g • f (g⁻¹ • e)` of a map out of `EG`. -/
def conj (Y : GSpectrum.{u} G) (n : ℕ) (g : G) (f : C(MilnorJoin G, Y.space n)) :
    C(MilnorJoin G, Y.space n) :=
  (⟨fun p => Y.act n p.1 p.2, Y.continuous_act n⟩ : C(G × Y.space n, Y.space n)).comp
    ((ContinuousMap.const _ g).prodMk (f.comp ((⟨fun p : G × MilnorJoin G => p.1⁻¹ • p.2,
      continuous_smul.comp (continuous_fst.inv.prodMk continuous_snd)⟩ :
        C(G × MilnorJoin G, MilnorJoin G)).curry g)))

omit [IsTopologicalGroup G] in
private theorem smul_inv_mul (g h : G) (e : MilnorJoin G) : (g * h)⁻¹ • e = h⁻¹ • g⁻¹ • e := by
  rw [mul_inv_rev, mul_smul]

variable [LocallyCompactSpace G]

/-- Conjugation of maps out of `EG` is jointly continuous for a locally compact group. -/
theorem continuous_conj (Y : GSpectrum.{u} G) (n : ℕ) :
    Continuous fun p : G × C(MilnorJoin G, Y.space n) => conj Y n p.1 p.2 :=
  (ContinuousMap.continuous_postcomp _).comp (ContinuousMap.continuous_prodMk_const.comp
    (continuous_fst.prodMk ((MapTopology.continuous_precompFamily _).comp
      (continuous_snd.prodMk continuous_fst))))

/-- The naive `G`-spectrum `Map(EG, Y)`, acted on by conjugation. -/
abbrev mapObj (Y : GSpectrum.{u} G) : GSpectrum.{u} G where
  toSequentialSpectrum := mapUnderlying Y
  act n g f := conj Y n g f
  act_one n f := ContinuousMap.ext fun e =>
    ((Y.act_one n _).trans (congrArg f (by rw [inv_one, one_smul])) :
      Y.act n 1 (f ((1 : G)⁻¹ • e)) = f e)
  act_mul n g h f := ContinuousMap.ext fun e =>
    ((Y.act_mul n g h _).trans (congrArg (fun y => Y.act n g (Y.act n h (f y)))
      (smul_inv_mul g h e)) :
        Y.act n (g * h) (f ((g * h)⁻¹ • e)) = Y.act n g (Y.act n h (f (h⁻¹ • g⁻¹ • e))))
  continuous_act n := continuous_conj Y n
  act_base n g := ContinuousMap.ext fun _ => Y.act_base n g
  act_structMap n g t f := ContinuousMap.ext fun e => Y.act_structMap n g t (f (g⁻¹ • e))

variable (G) in
/-- The functor `Y ↦ Map(EG, Y)` on naive `G`-spectra. -/
def mapSpectrum : GSpectrum.{u} G ⥤ GSpectrum.{u} G where
  obj := mapObj
  map {X Y} f :=
    { hom :=
        { app := fun n => ⟨(Hom.app f.hom n).comp, ContinuousMap.continuous_postcomp _⟩
          app_base := fun n => ContinuousMap.ext fun _ => f.hom.app_base n
          app_structMap := fun n t a => ContinuousMap.ext fun e => f.hom.app_structMap n t (a e) }
      hom_act := fun n g a => ContinuousMap.ext fun e => f.hom_act n g (a (g⁻¹ • e)) }

variable (G) in
/-- The constant maps `Y → Map(EG, Y)`. -/
def const : 𝟭 (GSpectrum.{u} G) ⟶ mapSpectrum G where
  app _ :=
    { hom :=
        { app := fun _ => ⟨fun y => ContinuousMap.const _ y, ContinuousMap.continuous_const'⟩
          app_base := fun _ => rfl
          app_structMap := fun _ _ _ => rfl }
      hom_act := fun _ _ _ => ContinuousMap.ext fun _ => rfl }
  naturality _ _ _ := rfl

variable (G) in
/-- The equivariant maps, with the trivial action, as maps out of `EG`. -/
def fixedInclusion : fixedPointsFunctor G ⋙ GSpectrum.trivial G ⟶ mapSpectrum G where
  app Y :=
    { hom :=
        { app := fun _ => ⟨fun f => f.1, continuous_subtype_val⟩
          app_base := fun _ => rfl
          app_structMap := fun _ _ _ => rfl }
      hom_act := fun n g f => ContinuousMap.ext fun e =>
        ((congrArg f.1 (smul_inv_smul g e)).symm.trans (f.2 g _) :
          f.1 e = Y.act n g (f.1 (g⁻¹ • e))) }
  naturality _ _ _ := rfl

/-- The constant maps `Y → Map(EG, Y)` are a Borel weak equivalence. -/
theorem borelWeakEquivalences_const (Y : GSpectrum.{u} G) :
    GSpectrum.borelWeakEquivalences G ((const G).app Y) := by
  obtain ⟨y, ⟨F⟩⟩ := (contractible_iff_id_nullhomotopic (MilnorJoin G)).1 inferInstance
  let r : mapUnderlying Y ⟶ Y.toSequentialSpectrum :=
    { app := fun n => ⟨fun f => f y, continuous_eval_const y⟩
      app_base := fun _ => rfl
      app_structMap := fun _ _ _ => rfl }
  refine (weakEquivalences_of_retraction_of_homotopy (f := ((const G).app Y).hom) (g := r) rfl
    (Homotopy.ofLevelwise (fun n => ⟨fun q => q.1.comp (F.toContinuousMap.curry (σ q.2)),
      (MapTopology.continuous_precompFamily F.toContinuousMap).comp
        (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))⟩)
      (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun n (f : C(MilnorJoin G, Y.space n)) => ?_)
      (fun n (f : C(MilnorJoin G, Y.space n)) => ?_))).1
  · refine ContinuousMap.ext fun e => ?_
    show f (F (σ 0, e)) = f y
    rw [unitInterval.symm_zero, F.apply_one]
    rfl
  · refine ContinuousMap.ext fun e => ?_
    show f (F (σ 1, e)) = f e
    rw [unitInterval.symm_one, F.apply_zero]
    rfl

/-- The two constant families of equivariant maps made from a homotopy fixed point, `e ↦ f` and
`e ↦ (e' ↦ f e)`, are equal in `ho S`. -/
theorem map_const_eq [T2Space G] (Y : GSpectrum.{u} G) :
    toHomotopyCategory.map ((constFixed G).app ((fixedPointsFunctor G).obj Y) ≫
        (fixedPointsFunctor G).map ((fixedInclusion G).app Y)) =
      toHomotopyCategory.map ((fixedPointsFunctor G).map ((const G).app Y)) := by
  obtain ⟨h, hc, hh, h0, h1⟩ := MilnorJoin.exists_equivariant_homotopy
    (P := MilnorJoin G × MilnorJoin G) (MonoidHom.id G)
    continuous_snd continuous_fst (fun _ _ => rfl) (fun _ _ => rfl)
  let Φ : C(I × (MilnorJoin G × MilnorJoin G), MilnorJoin G) :=
    ⟨fun p => h (p.2, p.1), hc.comp continuous_swap⟩
  have : T2Space (MilnorJoin G) := MilnorJoin.t2Space_point
  refine (Homotopy.ofLevelwise (A := Y.preHomotopyFixedPoints)
    (Y := (mapObj Y).preHomotopyFixedPoints) (fun n => ⟨fun p => ⟨(p.1.1.comp (Φ.curry p.2)).curry,
      fun g e => ContinuousMap.ext fun e' => ?_⟩, ?_⟩) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun n f => ?_) (fun n f => ?_)).eq_in_ho
  · show p.1.1 (h ((g • e, e'), p.2)) = Y.act n g (p.1.1 (h ((e, g⁻¹ • e'), p.2)))
    refine (congrArg p.1.1 ?_).trans (p.1.2 g _)
    have e₁ : ((g • e, e') : MilnorJoin G × MilnorJoin G) = g • (e, g⁻¹ • e') :=
      Prod.ext rfl (smul_inv_smul g e').symm
    rw [e₁]
    exact hh _ g _
  · exact (MapTopology.continuous_curry_of_t2Space.comp
      ((MapTopology.continuous_precompFamily Φ).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))).subtype_mk _
  · exact Subtype.ext (ContinuousMap.ext fun e => ContinuousMap.ext fun e' =>
      congrArg f.1 (h0 (e, e')))
  · exact Subtype.ext (ContinuousMap.ext fun e => ContinuousMap.ext fun e' =>
      congrArg f.1 (h1 (e, e')))

end FoundationalLemmas.FixedPoints
