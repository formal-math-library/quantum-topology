import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy
import Canon.Lemmas.DerivedGeometry.DGModule.PairEdges
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.LanglandsStatement.Whittaker.PairFrames
import Canon.Lemmas.LanglandsStatement.Whittaker.ReducedClass

/-!
# Crystals with frames on a prestack with contractible spaces of points

A module over the ground ring with a frame at level zero of the forms is isomorphic to the unit.
So, on a prestack with contractible spaces of points, a sheaf that has frames at the dg points is
isomorphic to the structure sheaf; in particular every pullback of an exponential crystal to the
de Rham prestack of a prestack equivalent to the point is.

## Main results

* `LanglandsStatement.IsFrame.exists_quasiIso`: a frame gives a quasi-isomorphism from the unit.
* `LanglandsStatement.nonempty_iso_structureSheaf_of_isFrame`: such sheaves are trivial.
* `LanglandsStatement.IsExponentialDModule.exists_isFrame_pullback`: pullbacks of the exponential
  crystal have frames.
* `LanglandsStatement.IsExponentialDModule.nonempty_iso_structureSheaf`: the pullback of the
  exponential crystal.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open DerivedGeometry CommDGAlgCat InfinityCat

namespace LanglandsStatement

variable {k : Type u} [CommRing k]

/-- A frame of a module at level zero of the forms gives a quasi-isomorphism from the unit. -/
theorem IsFrame.exists_quasiIso {R : CommDGAlgCat.{u} k} {N : SemifreeModule R.obj}
    {v : (DGModule.levelMod N (op ⦋0⦌)).toDGModule.cycles 0}
    (hv : IsFrame (DGModule.levelMod N (op ⦋0⦌)).toDGModule v) :
    ∃ g : (SemifreeModule.unit R.obj).toDGModule ⟶ N.toDGModule,
      DGModule.quasiIsomorphisms R.obj g := by
  let c := ((constIncl R).app (op ⦋0⦌)).hom.toAlgHom
  let t := DGModule.toLevel N (op ⦋0⦌)
  have hc : Function.Bijective c := DGModule.constIncl_zero_bijective
  have ht : Function.Bijective t := DGModule.toLevel_bijective_zero
  have hmem : ∀ {n : ℤ} {x : N.toDGModule.carrier},
      x ∈ N.toDGModule.deg n ↔ t x ∈ (DGModule.levelMod N (op ⦋0⦌)).toDGModule.deg n :=
    ⟨DGModule.toLevel_mem, DGModule.mem_deg_of_toLevel_mem⟩
  have hcmem : ∀ {n : ℤ} {r : R.obj.carrier}, c r ∈ ((tensorForms R).obj (op ⦋0⦌)).obj.deg n →
      r ∈ R.obj.deg n := fun {n r} h => by
    have e : c (DirectSum.decompose R.obj.deg r n : R.obj.deg n).1 = c r :=
      (CommDGAlgCat.map_decompose ((constIncl R).app (op ⦋0⦌)) _ _).trans
        (DirectSum.decompose_of_mem_same _ h)
    rw [← hc.1 e]
    exact Subtype.property _
  have hd0 : ∀ {x : N.toDGModule.carrier},
      N.toDGModule.d x = 0 ↔ (DGModule.levelMod N (op ⦋0⦌)).toDGModule.d (t x) = 0 := fun {x} => by
    rw [← DGModule.toLevel_d]
    exact (map_eq_zero_iff t ht.1).symm
  have hbd : ∀ {n : ℤ} {x : N.toDGModule.carrier}, x ∈ N.toDGModule.boundaries n ↔
      t x ∈ (DGModule.levelMod N (op ⦋0⦌)).toDGModule.boundaries n := fun {n x} => by
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨w, hw, hwx⟩ := AddSubgroup.mem_map.1 h
    · exact AddSubgroup.mem_map.2 ⟨t w, hmem.1 hw,
        (DGModule.toLevel_d w).symm.trans (congrArg t hwx)⟩
    · obtain ⟨w₀, rfl⟩ := ht.2 w
      exact AddSubgroup.mem_map.2 ⟨w₀, hmem.2 hw,
        ht.1 ((DGModule.toLevel_d w₀).trans hwx)⟩
  obtain ⟨z, hz⟩ := ht.2 v.1
  have hz' : z ∈ N.toDGModule.cycles 0 :=
    ⟨hmem.2 (hz ▸ v.2.1), hd0.2 (hz ▸ v.2.2)⟩
  refine ⟨_, (isFrame_iff_quasiIsomorphisms_cycleLift (⟨z, hz'⟩ : N.toDGModule.cycles 0)).1
    fun n => ⟨fun x hx => ?_, fun r hr hdr hb => ?_⟩⟩
  · obtain ⟨r, hr, hdr, hb⟩ := (hv n).1 (t x) ⟨hmem.1 hx.1, hd0.1 hx.2⟩
    obtain ⟨r, rfl⟩ := hc.2 r
    refine ⟨r, hcmem hr, hc.1 ((((constIncl R).app (op ⦋0⦌)).hom.map_d r).trans
      (hdr.trans (map_zero c).symm)), hbd.2 ?_⟩
    rw [map_sub, show t (r • z) = c r • t z from DGModule.toLevel_smul r z, hz]
    exact hb
  · obtain ⟨b, hb', hbr⟩ := (hv n).2 (c r)
      (((constIncl R).app (op ⦋0⦌)).hom.map_mem hr)
      ((((constIncl R).app (op ⦋0⦌)).hom.map_d r).symm.trans ((congrArg c hdr).trans (map_zero c)))
      (by
        rw [← hz, ← show t (r • z) = c r • t z from DGModule.toLevel_smul r z]
        exact hbd.1 hb)
    obtain ⟨b, rfl⟩ := hc.2 b
    exact ⟨b, hcmem hb', hc.1 ((((constIncl R).app (op ⦋0⦌)).hom.map_d b).trans hbr)⟩

variable [Algebra ℚ k]

/-- On a prestack with contractible spaces of points, a sheaf with a frame at every dg point is
isomorphic to the structure sheaf. -/
theorem nonempty_iso_structureSheaf_of_isFrame {Y : Prestack k} (hY : SSet.trivialFibrations Y.proj)
    (x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (hx : ∀ y M (_ : tupleOf ((Prestack.sectionMap Y x).app _ y) = M) (j : Fin M.index.card),
      ∃ v, IsFrame (levelModule M j) v) :
    Nonempty (SSet.hoObj x ≅ SSet.hoObj (Prestack.structureSheaf Y)) := by
  obtain ⟨y, hy, e, he, hcomp⟩ :=
    Prestack.exists_isEquivalence_vect (isCoCartesianFibration_moduleFamilyProj k) Y hY
  let K := groundSemifree k
  have := quasicategory_moduleCategory K
  let e' : (Prestack.QCoh Y : SSet.{u + 1}) ⟶ moduleCategory K := e
  have hev : ∀ z : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌,
      (e'.app _ z).1.1 = (Prestack.evaluation Y y ≫
        (DerivedGeometry.Mod ((Prestack.dgPoints.algebra Y).app _ y)).ι).app _ z.1 := fun z => by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) z
    simp only [NatTrans.comp_app_apply] at h ⊢
    exact h
  have hu : (e'.app _ (Prestack.structureSheaf Y)).1.1 =
      (unitSection k).app _ (algebraVertex K) := by
    rw [hev, Prestack.evaluation_structureSheaf, hy]
  have hO : e'.app _ (Prestack.structureSheaf Y) =
      moduleObject K (SemifreeModule.unit K.1.obj) :=
    Subtype.ext (Subtype.ext (hu.trans (unitSection_algebraVertex K)))
  obtain ⟨N, hN⟩ := exists_eq_moduleObject (e'.app _ x)
  have hT : tupleOf ((Prestack.sectionMap Y x).app _ y) =
      (⟨K, FinPtd.of 1, fun _ => N⟩ : SemifreeTuple k) := by
    refine (congrArg tupleOf (?_ : _ = tupleVertex _)).trans rfl
    exact ((hev x).trans (Prestack.evaluation_eq_section Y y x.1)).symm.trans
      (congrArg (fun z => z.1.1) hN)
  obtain ⟨v, hv⟩ := hx y _ hT (0 : Fin 1)
  obtain ⟨g, hg⟩ := IsFrame.exists_quasiIso (N := N) hv
  have := SemifreePair.isIso_homMk_chainMapEdge_ofHom (R := K) hg
  have := InfinityCat.isEquivalence_hoFunctor_map (F := e') he
  exact ⟨(hoFunctor.map e').toFunctor.preimageIso (eqToIso (congrArg SSet.hoObj hN) ≪≫
    (asIso (Truncated.HomotopyCategory.homMk
      (chainMapEdge (R := K) (DGModule.homCycleOfHom g)).toTruncated)).symm ≪≫
    eqToIso (congrArg SSet.hoObj hO.symm))⟩

/-- A pullback of the exponential crystal has a frame at every dg point. -/
theorem IsExponentialDModule.exists_isFrame_pullback
    {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he : IsExponentialDModule e) {Z : Prestack k}
    (c : Z ⟶ (ClassicalPrestack.affineLine k).deRham) (y M)
    (hM : tupleOf ((Prestack.sectionMap Z ((Prestack.underlyingPullback c).app _ e)).app _ y) = M)
    (j : Fin M.index.card) : ∃ v, IsFrame (levelModule M j) v := by
  obtain ⟨s, hs, -⟩ := he
  let y' := (Prestack.dgPointsMap c).app _ y
  obtain ⟨b, hb⟩ := surjective_reducedClass y' (ClassicalPrestack.affineLine.coord k
    ((y'.1.1.1.1 : ComposableArrows (ClassicalPrestack.affineLine k).obj 0).obj 0))
  obtain ⟨a, rfl⟩ : ∃ a, tupleCycle e y' hM a = b := by
    unfold tupleCycle
    exact (ConcreteCategory.bijective_of_isIso ((degreeZeroCycles (k := k)).map _)).2 b
  exact ⟨_, (hs y' M hM j).1 ⟨a, hb⟩⟩

/-- On a prestack with contractible spaces of points every pullback of the exponential crystal is
isomorphic to the structure sheaf. -/
theorem IsExponentialDModule.nonempty_iso_structureSheaf
    {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he : IsExponentialDModule e) {X : ClassicalPrestack k}
    (hX : SSet.trivialFibrations X.deRham.proj)
    (χ : X.toBasedCategory ⥤ᵇ (ClassicalPrestack.affineLine k).toBasedCategory) :
    Nonempty (SSet.hoObj ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χ)).app _ e) ≅
      SSet.hoObj (Prestack.structureSheaf X.deRham)) :=
  nonempty_iso_structureSheaf_of_isFrame hX _ (he.exists_isFrame_pullback _)

end LanglandsStatement

end
