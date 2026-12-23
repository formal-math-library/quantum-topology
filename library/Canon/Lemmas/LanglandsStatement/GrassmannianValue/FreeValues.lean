import Canon.Lemmas.DerivedGeometry.IndProper.ValueTransport
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.HalfTwistedSimple
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.PerverseStructure
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.EtaleEdge
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PerverseDegree
import Canon.Lemmas.LanglandsStatement.ZeroSatakeFixtures
import Canon.Lemmas.SatakeTheory.DerivedFoundations.Shifts
import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced

/-!
# The homology of a crystal that is free at the free roots

For the trivial group a crystal on the Grassmannian that is free on one generator of degree `l` at
the points with free roots is so wherever the root has a generator of square one, and every point
has one over an étale double cover.  So at the charts it has homology in degree `l` alone, and its
shift to the degree `-(n + 1)` is perverse.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_edge_of_map_eq`: edges over the identity of an algebra.
* `LanglandsStatement.IsFreeAtRoots.valueVanishes`: the homology.
* `LanglandsStatement.IsFreeAtRoots.exists_isShift_isPerverse`: the shift.
* `LanglandsStatement.exists_isFreeAtRoots`: half-twisted sheaves that are free there.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat

noncomputable section

/-- A morphism to the point under a dg point that changes no algebra is carried by an edge that
changes none. -/
theorem DerivedGeometry.ClassicalPrestack.exists_edge_of_map_eq {k : Type u} [Field k]
    {Y : ClassicalPrestack k} {y : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌} {a : Y.obj}
    (f : a ⟶ classicalPointAt y) (h : Y.p.obj a = Y.p.obj (classicalPointAt y))
    (hf : Y.p.map f = eqToHom h) :
    ∃ (z : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge z y),
      classicalPointAt z = a ∧ (Prestack.dgPoints.algebra _).app _ e.edge =
        (DGAlgebra k).σ 0 ((Prestack.dgPoints.algebra _).app _ y) := by
  let v := (Prestack.dgPoints.algebra Y.deRham).app _ y
  have hy : Y.pointsProjection.app (op ⦋0⦌) ((classicalPoints Y).app _ y) =
      (ClosedSupport.dgReducedPiZero k).app _ v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (isPullback_classicalPoints Y).w (op ⦋0⦌)) y
  have hm : Y.pointsProjection.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (ClosedSupport.dgReducedPiZero k).app _ ((DGAlgebra k).σ 0 v) := by
    rw [SSet.σ_naturality_apply, ← hy]
    refine ComposableArrows.ext₁ h rfl (hf.trans ?_)
    refine (Category.comp_id _).symm.trans (congrArg (eqToHom h ≫ ·) ?_)
    let c : ComposableArrows (CommAlgCat.{u} k) 0 :=
      Y.pointsProjection.app (op ⦋0⦌) ((classicalPoints Y).app _ y)
    exact ((Category.comp_id _).trans (c.map_id 0)).symm
  obtain ⟨e, he, he'⟩ := Types.exists_of_isPullback
    ((isPullback_classicalPoints Y).map ((CategoryTheory.evaluation _ _).obj (op ⦋1⦌)))
    (show Y.points _⦋1⦌ from ComposableArrows.mk₁ f) ((DGAlgebra k).σ 0 v) hm
  have hz : (Prestack.dgPoints Y.deRham : SSet.{u + 1}).δ 0 e = y := by
    refine LanglandsTheory.dgPoint_ext ?_ ?_
    · rw [SSet.δ_naturality_apply]
      refine Eq.trans (congrArg (Y.points.δ 0) he) ?_
      exact ComposableArrows.ext₀ rfl
    · rw [SSet.δ_naturality_apply]
      refine Eq.trans (congrArg ((DGAlgebra k).δ 0) he') ?_
      exact SSet.δ_comp_σ_self_apply 0 v
  refine ⟨_, SSet.Edge.mk e rfl hz, ?_, he'⟩
  refine congrArg nerveEquiv ((SSet.δ_naturality_apply (classicalPoints Y) 1 e).trans
    (congrArg (Y.points.δ 1) he))

/-- Along an edge over the identity of an algebra the values of a sheaf are equivalent. -/
theorem SatakeTheory.areEquivalentModules_of_edge {k : Type u} [CommRing k] [Algebra ℚ k]
    {W : Prestack k} (F : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌)
    {z y : (Prestack.dgPoints W : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge z y)
    (h : (Prestack.dgPoints.algebra W).app _ e.edge =
      (DGAlgebra k).σ 0 ((Prestack.dgPoints.algebra W).app _ y)) :
    AreEquivalentModules ((Prestack.sectionMap W F).app _ z)
      ((Prestack.sectionMap W F).app _ y) := by
  let e' := e.map (Prestack.sectionMap W F)
  refine ⟨e'.edge, Prestack.isCoCartesianEdge_sectionMap F e.edge, ?_, e'.src_eq, e'.tgt_eq⟩
  have hp := Prestack.sectionMap_proj F
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hp (op ⦋1⦌)) e.edge
  have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app hp (op ⦋0⦌)) z
  refine h₁.trans (Eq.trans ?_ (congrArg _ h₀.symm))
  exact Prod.ext (h.trans (congrArg ((DGAlgebra k).σ 0)
    ((e.map (Prestack.dgPoints.algebra W)).src_eq.symm.trans
      ((congrArg ((DGAlgebra k).δ 1) h).trans (SSet.δ_comp_σ_succ_apply 0 _))).symm)) rfl

namespace LanglandsStatement

open ClassicalPrestack Prestack TrivialGroupChain LanglandsTheory.RootedPoints

variable {k : Type u} [Field k] [CharZero k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- An edge whose morphism of points is surjective on spectra is so on those of `H₀`. -/
theorem surjective_comap_zeroHomologyMap {Y : ClassicalPrestack k} {φ : R.1 ⟶ S.1}
    {w z : (dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌} (e : Edge w z)
    (hw : (dgPoints.algebra Y.deRham).app _ w = algebraVertex R)
    (hz : (dgPoints.algebra Y.deRham).app _ z = algebraVertex S)
    (he : (dgPoints.algebra Y.deRham).app _ e.edge = (algebraEdge φ).edge)
    [IsReduced R.1.homologyZero]
    (hs : Function.Surjective (PrimeSpectrum.comap (Y.p.map (classicalHom e)).hom.toRingHom)) :
    Function.Surjective (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap φ).toRingHom) := by
  let ρ := (CommDGAlgCat.zeroClassEquiv R.1).trans (toPointAlgebraEquiv hw)
  let σ := (toPointAlgebra hz).comp (CommDGAlgCat.zeroClassEquiv S.1).toRingHom
  have h : σ.comp (CommDGAlgCat.zeroHomologyMap φ).toRingHom =
      (Y.p.map (classicalHom e)).hom.toRingHom.comp ρ.toRingHom := RingHom.ext fun r =>
    (congrArg (toPointAlgebra hz) (CommDGAlgCat.zeroClassEquiv_zeroHomologyMap φ r)).trans
      (map_classicalHom_toPointAlgebra e φ hw hz he _).symm
  refine .of_comp (g := PrimeSpectrum.comap σ) ?_
  rw [← PrimeSpectrum.comap_comp, h, PrimeSpectrum.comap_comp]
  exact (PrimeSpectrum.comapEquiv ρ).symm.surjective.comp hs

namespace IsFreeAtRoots

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ} {l : ℤ}
  {N : (QCoh (grassmannianGerbe k k X n).deRham : SSet.{u + 1}) _⦋0⦌} (hN : IsFreeAtRoots N l)
  {y : (dgPoints (grassmannianGerbe k k X n).deRham : SSet.{u + 1}) _⦋0⦌}
  (hy : (dgPoints.algebra _).app _ y = algebraVertex R)

include hN

/-- The crystal is free wherever the root has a generator of square one. -/
theorem nonempty_iso {e : ∀ D, (classicalPointAt y).obj.point.root D}
    (he : IsGenerator (classicalPointAt y).obj e) :
    Nonempty (hoObj ((pointValue hy).app _ N) ≅ hoObj (SatakeTheory.freeLineModule R l)) := by
  let B := (classicalPointAt y).obj
  let P : (grassmannianGerbe k k X n).obj :=
    ⟨grassmannianPoint (tuple B), hasBaseChanges_grassmannianPoint _⟩
  obtain ⟨f, hf, -⟩ := exists_hom_of_tuple (isGenerator_grassmannianPoint (tuple B)) he (g := 𝟙 _)
    fun i => ((congrArg (· ≫ tuple B i) (PuncturedDiscData.testHom_id _)).trans
      (Category.id_comp _)).symm
  obtain ⟨z, ε, hz, hε⟩ := exists_edge_of_map_eq (a := P) (ObjectProperty.homMk f) rfl hf
  have hza : (dgPoints.algebra _).app _ z = algebraVertex R :=
    (ε.map (dgPoints.algebra _)).src_eq.symm.trans ((congrArg ((DGAlgebra k).δ 1) hε).trans
      ((SSet.δ_comp_σ_succ_apply 0 _).trans hy))
  have h₁ := SatakeTheory.areEquivalentModules_of_edge N ε hε
  have h₂ := hN R z _ hza (congrArg (fun a => a.obj.point) hz)
  rw [← pointValue_eq_sectionMap hza] at h₁ h₂
  rw [← pointValue_eq_sectionMap hy] at h₁
  obtain ⟨i⟩ := SatakeTheory.AreEquivalentModules.nonempty_iso h₁
  obtain ⟨j⟩ := SatakeTheory.AreEquivalentModules.nonempty_iso (y := SatakeTheory.freeLineModule R l) h₂
  exact ⟨i.symm ≪≫ j⟩

include hy in
/-- Where the algebra is discrete with reduced `H₀` the crystal has homology in degree `l` alone. -/
theorem valueVanishes_of_isReduced (hR : ∀ q ≠ 0, Subsingleton (R.1.homologyModule q))
    [IsReduced R.1.homologyZero] {m : ℤ} (hm : m ≠ l) : ValueVanishes _ N y m := by
  let Y := grassmannianGerbe k k X n
  let A := classicalPointAt y
  obtain ⟨Z, φ, eZ, hZ, hφ, hs, -⟩ := exists_rootCover (isUnit_iff_ne_zero.2 (two_ne_zero (α := k)))
    A.obj A.property
  let c : Y.obj := ⟨Z, hasBaseChanges_of_hom A.property φ⟩
  let g : A ⟶ c := ObjectProperty.homMk φ
  have : IsReduced (Y.p.obj A) := isReduced_of_injective (toPointAlgebraEquiv hy).symm
    (toPointAlgebraEquiv hy).symm.injective
  have : IsReduced (Y.p.obj c) := by
    algebraize [(Y.p.map g).hom.toRingHom]
    have : Algebra.Etale (Y.p.obj A) (Y.p.obj c) := hφ
    exact SatakeTheory.isReduced_of_smooth (Y.p.obj A) (Y.p.obj c)
  obtain ⟨S, ψ, z, e, i, hz, he, hc, hψ, hS, hq⟩ := exists_edge_of_etale hy g hφ
  obtain ⟨j⟩ := hN.nonempty_iso hz (isGenerator_image hZ i.hom.hom)
  have hv : ∀ a, ((valueTuple _ N z).obj a).toDGModule.HomologyVanishes m := by
    rw [← tupleOf_sectionMap, ← pointValue_eq_sectionMap hz, moduleOf_vanishes_iff]
    refine MainEquivalence.PerverseExamples.homologyVanishes_of_iso j.symm ?_
    rw [moduleOf_moduleObject]
    refine homologyVanishes_free_of_acyclic _ fun _ a ha hd => ?_
    have := hq (m - l) (hR _ (sub_ne_zero.2 hm))
    exact (CommDGAlgCat.toHomologyModule_eq_zero_iff (A := S.1) ⟨a, ha, hd⟩).1
      (Subsingleton.elim _ _)
  have hsurj := surjective_comap_zeroHomologyMap e hy hz he (by
    rw [← hc, Y.p.map_comp]
    exact hs.comp (PrimeSpectrum.comapEquiv (RingEquiv.ofBijective (Y.p.map i.hom).hom.toRingHom
      (ConcreteCategory.bijective_of_isIso (Y.p.map i.hom)))).symm.surjective)
  obtain ⟨M, hM⟩ := exists_valueTuple_eq N hy
  unfold ValueVanishes
  rw [tupleOf_sectionValue_eq, hM]
  refine fun _ => M.homologyVanishes_of_baseChange (fun _ : Unit => ψ) (fun _ => hψ)
    (fun p => ⟨(), hsurj p⟩) fun _ => ?_
  refine (forall_homologyVanishes_valueTuple_iff N ψ he (e.src_eq.symm ▸ hM) m).1 ?_
  rwa [e.tgt_eq]

variable [IsAlgClosed k]

/-- At a chart the crystal has homology in degree `l` alone. -/
theorem valueVanishes {d : ℕ} (hc : IsSmoothQuasiFiniteChart _ d y) {m : ℤ} (hm : m ≠ l) :
    ValueVanishes _ N y m := by
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra _).app _ y)
  have h := hc.1
  rw [← hR] at h
  have : IsDomain R.1.zeroHomology := h.isDomain
  have : IsReduced R.1.homologyZero := isReduced_of_injective (CommDGAlgCat.zeroClassEquiv R.1).symm
    (CommDGAlgCat.zeroClassEquiv R.1).symm.injective
  exact hN.valueVanishes_of_isReduced hR.symm h.discrete hm

/-- **The shift of the crystal to the degree `-(n + 1)` is perverse.** -/
theorem exists_isShift_isPerverse [SmoothOfRelativeDimension 1 X.hom] {m : ℤ}
    (h : l + m = -(n + 1 : ℤ)) : ∃ N', IsShift _ m N N' ∧ IsPerverse _ N' := by
  obtain ⟨N', hN'⟩ := SatakeTheory.DerivedFoundations.exists_isShift
    (SheafSuspensions.qcoh_stable_colimits (grassmannianGerbe k k X n).deRham).1 m N
  have hs := (hN' N').2 ⟨Iso.refl _⟩
  refine ⟨N', hs, isPerverse_grassmannianGerbe h fun d z hz i hi => ?_⟩
  rw [MainEquivalence.PerverseExamples.valueVanishes_iff_of_isShift hs]
  exact hN.valueVanishes hz (by omega)

end IsFreeAtRoots

/-- **Half-twisted sheaves of rank one**: for the trivial group there is one over every tuple of
colours that is free at the free roots if the tuple is one colour of Hecke kind with one cluster. -/
theorem exists_isFreeAtRoots (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
    (σ : ComposableArrows FactorisationOperad.{u + 1} 0) :
    ∃ M : (automorphicFamily k k X : SSet.{u + 1}) _⦋0⦌, M.1.1 = σ ∧
      ∀ n (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))),
        IsFreeAtRoots (grassmannianRestriction M.1 hM) 0 := by
  by_cases h : ∃ n, σ = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))
  · obtain ⟨n, rfl⟩ := h
    obtain ⟨M, hM, ht, hfree⟩ := exists_isHalfTwisted_restriction X n 0
    refine ⟨⟨M, (vertex_mem_fullSubcomplex_iff _).2 ht⟩, hM, fun m hm => ?_⟩
    obtain rfl : m = n := by
      have e := congrArg (fun z : ComposableArrows FactorisationOperad.{u + 1} 0 =>
        ∀ p, ((z.obj 0).colour p).size = m) (hm.symm.trans hM)
      exact (cast e (fun _ => rfl) (0 : Fin 1)).symm
    exact hfree
  · exact ⟨⟨_, (vertex_mem_fullSubcomplex_iff _).2 (ZeroSatakeFixtures.isHalfTwisted_zero σ)⟩, rfl,
      fun n hn => (h ⟨n, hn⟩).elim⟩

end LanglandsStatement

end
