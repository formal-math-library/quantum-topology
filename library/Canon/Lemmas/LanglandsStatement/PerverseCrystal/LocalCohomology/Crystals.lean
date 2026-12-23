import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.DerivedGeometry.ZeroValues
import Canon.Lemmas.FurtherTheory.SheafColimits.Sheaves
import Canon.Lemmas.InfinityCat.TruncationZero
import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.LocalCohomology.TStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.SectionTStructure
import Canon.Lemmas.SatakeTheory.MainEquivalence.StableEquivalence

/-!
# Local cohomology of crystals

Let `f` be a function on a prestack in groupoids `W`.  At each point of `W_dR` the function lifts to
a cycle of degree zero, unique up to nilpotents, so that the modules torsion at `f` and those on
which `f` is invertible are kept by base change.  They form a t-structure at each point, hence on
crystals, and the truncation of a crystal is its local cohomology with support in the zeros of `f`.

## Main results

* `DerivedGeometry.isTStructure_torsionSections`: the t-structure on crystals, as sections.
* `DerivedGeometry.exists_localCohomology`: local cohomology and its values.
-/

universe u

open CategoryTheory CommDGAlgCat Opposite Simplicial SSet InfinityCat MonoidalCategory

noncomputable section

namespace DerivedGeometry

open DGModule SemifreeModule ClosedSupport

variable {k : Type u} [Field k]

/-- The modules over the algebra of an object with a property. -/
def modulesWith (s : (DGAlgebra k) _⦋0⦌) (p : SemifreeModule (algebraOf s).1.obj → Prop) :
    Set ((InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) _⦋0⦌) :=
  {x | ∃ M, p M ∧ x.1.1 = (moduleObject (algebraOf s) M).1.1}

/-- Over a given algebra the property is that of the module. -/
theorem mem_modulesWith_iff {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {p : SemifreeModule R.1.obj → Prop}
    (x : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌) :
    x ∈ modulesWith (algebraVertex R) p ↔ p (fibreModule x) := by
  obtain ⟨M, hM⟩ := exists_eq_moduleObject ((moduleFibreIso (algebraVertex R)).hom.app _ x)
  have hx : x.1.1 = (moduleObject R M).1.1 := congrArg (fun y => y.1.1) hM
  have hf : fibreModule x = M := (congrArg (moduleOf R) hM).trans (moduleOf_moduleObject M)
  rw [hf]
  refine ⟨fun ⟨N, hN, h⟩ => ?_, fun h => ⟨M, h, hx⟩⟩
  have h' : moduleObject R N = moduleObject R M := Subtype.ext (Subtype.ext (h.symm.trans hx))
  exact (moduleOf_moduleObject (R := R) N).symm.trans ((congrArg (moduleOf R) h').trans
    (moduleOf_moduleObject M)) ▸ hN

variable [CharZero k]

/-- The t-structure of torsion modules on the fibres of the family of modules. -/
theorem isTStructure_modulesWith (s : (DGAlgebra k) _⦋0⦌) (a : zeroCycles (algebraOf s).1) :
    IsTStructure (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1})
      (modulesWith s fun M => M.toDGModule.IsTorsionAt a.1)
      (modulesWith s fun M => M.toDGModule.IsInvertedAt a.1) := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
  have := quasicategory_moduleCategory R
  have := quasicategory_of_iso (moduleFibreIso (algebraVertex R)).symm
  have h := (isTStructure_isTorsionAt (R := R) a).preimage
    (isEquivalence_of_isIso (moduleFibreIso (algebraVertex R)).hom)
  convert h using 1
  · exact Set.ext fun x => mem_modulesWith_iff x
  · exact Set.ext fun x => mem_modulesWith_iff x

omit [CharZero k] in
/-- A property of all modules holds for all objects. -/
theorem mem_modulesWith_of_forall {s : (DGAlgebra k) _⦋0⦌}
    {p : SemifreeModule (algebraOf s).1.obj → Prop} (hp : ∀ M, p M)
    (x : (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) _⦋0⦌) : x ∈ modulesWith s p := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
  exact (mem_modulesWith_iff x).2 (hp _)

/-- Acyclic modules are zero objects. -/
theorem isZeroVertex_iff_mem_modulesWith {s : (DGAlgebra k) _⦋0⦌}
    (x : (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) _⦋0⦌) :
    IsZeroVertex (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) x ↔
      x ∈ modulesWith s fun M => M.toDGModule.IsAcyclic := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
  have hst := FurtherNotions.PerfectModules.isStableCategory_moduleCategory R
  have := hst.quasicategory
  obtain ⟨M, hM⟩ := exists_eq_moduleObject ((moduleFibreIso (algebraVertex R)).hom.app _ x)
  refine Iff.trans ?_ (mem_modulesWith_iff x).symm
  rw [fibreModule, hM, moduleOf_moduleObject]
  refine ⟨fun h n => ?_, fun h => ?_⟩
  · obtain ⟨Z, hZ⟩ := FurtherNotions.PerfectModules.exists_isEmpty_basis R
    let Z' : SemifreeModule R.1.obj := Z
    have : IsEmpty Z'.basis := hZ
    have h₀ (n) : Z'.toDGModule.HomologyVanishes n := fun z _ => by
      obtain rfl : z = 0 := Finsupp.ext fun i : Z'.basis => isEmptyElim i
      exact zero_mem _
    have h₁ := isZeroVertex_app_iso (moduleFibreIso (algebraVertex R)) h
    rw [hM] at h₁
    have e := ((FurtherTheory.isZeroVertex_iff_isZero hst).1 h₁).iso
      (FurtherNotions.PerfectModules.isZero_hoObj_moduleObject h₀)
    have hr := (isHomologyRetract_of_iso e.symm).isAcyclic
    rw [moduleOf_moduleObject, moduleOf_moduleObject] at hr
    exact hr h₀ n
  · have h' := (FurtherTheory.isZeroVertex_iff_isZero hst).2
      (FurtherNotions.PerfectModules.isZero_hoObj_moduleObject h)
    rw [← hM] at h'
    have := isZeroVertex_app_iso (moduleFibreIso (algebraVertex R)).symm h'
    rwa [Iso.symm_hom, Iso.hom_inv_id_app_apply] at this

/-- A transport of modules has the properties that base change gives. -/
theorem transport_mem_modulesWith {s t : (DGAlgebra k) _⦋0⦌} (f : SSet.Edge s t)
    {F : (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) ⟶
      InfinityCat.fibre (moduleOneProj k) t} (hF : IsAssociatedFunctor (moduleOneProj k) f F)
    {p : SemifreeModule (algebraOf s).1.obj → Prop}
    {p' : SemifreeModule (algebraOf t).1.obj → Prop}
    (hp : ∀ M, p M → p' (M.baseChange (edgeAlgebraMap f).hom))
    (hp' : ∀ {x y : (InfinityCat.fibre (moduleOneProj k) t : SSet.{u + 1}) _⦋0⦌},
      Nonempty (hoObj x ≅ hoObj y) → x ∈ modulesWith t p' → y ∈ modulesWith t p')
    {x : (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) _⦋0⦌} (hx : x ∈ modulesWith s p) :
    F.app _ x ∈ modulesWith t p' := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
  obtain ⟨S, rfl⟩ := exists_algebraVertex_eq t
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq f
  obtain rfl : algebraEdge φ = f := SSet.Edge.ext hφ
  obtain ⟨i⟩ := nonempty_hoObj_iso_transport (φ := φ) rfl hF x
  refine hp' ⟨i.symm⟩ ((mem_modulesWith_iff _).2 ?_)
  rw [fibreModule_fibreObject]
  have e : edgeAlgebraMap (algebraEdge φ) = φ :=
    ((Category.id_comp _).trans (Category.comp_id _)).trans (simplexMap_algebraEdge φ)
  have := hp _ ((mem_modulesWith_iff x).1 hx)
  rwa [e] at this

section Values

open Prestack MarkedPair

variable {Y : Prestack k} (c : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)

/-- The values of zero sections are zero. -/
theorem isZeroVertex_sectionsOverValue
    {x : (sectionsOver (moduleOneProj k) (dgPoints.algebra Y)) _⦋0⦌}
    (hx : IsZeroVertex (sectionsOver (moduleOneProj k) (dgPoints.algebra Y)) x) :
    IsZeroVertex _ ((sectionsOverValue (moduleOneProj k) (dgPoints.algebra Y) c).app _ x) := by
  have := quasicategory_dgAlgebra k
  refine (isFibreZero_iff_isZeroVertex _).1 ?_
  have h := (isZeroVertex_sectionsOver_iff
    ((isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj)
    (fun s => ⟨_, isZeroVertex_zeroModuleAt s⟩) isFibreZero_moduleOne_target _ x).1 hx c
  have e : (sectionsOverValue (moduleOneProj k) (dgPoints.algebra Y) c).app (op ⦋0⦌) x =
      (pointsSectionFamily Y).app _ (c, x) :=
    congrArg ((pointsSectionFamily Y).app (op ⦋0⦌)) (Prod.ext (SSet.const_app_vertex c x) rfl)
  exact (congrArg (IsFibreZero (moduleOneProj k)) e).mpr h

/-- The values of sections preserve pushouts. -/
theorem preservesColimitsOfShape_sectionsOverValue :
    PreservesColimitsOfShape (Λ[2, 0] : SSet.{u + 1})
      (sectionsOverValue (moduleOneProj k) (dgPoints.algebra Y) c) := fun h x hx => by
  have := quasicategory_dgAlgebra k
  exact (isColimitCocone_sectionsOver_iff
    ((isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj)
    (fun s => FurtherTheory.SheafColimits.hasColimitsOfShape_moduleFibre (fun _ => inferInstance) s)
    (fun f => FurtherTheory.SheafColimits.exists_transport_preservesColimits
      (fun _ => inferInstance) f) hx.1).1 hx c

/-- The value of a section is that of the sheaf. -/
theorem sectionsOverValue_eq :
    sectionsOverValue (moduleOneProj k) (dgPoints.algebra Y) c =
      (sectionsIso (isCoCartesianFibration_moduleFamilyProj k) Y).hom ≫
        underlyingEvaluation Y c ≫ (moduleFibreIso _).inv := by
  rw [← cancel_mono (InfinityCat.fibre (moduleOneProj k) _).ι,
    sectionsIso_hom_comp_underlyingEvaluation]
  exact Subcomplex.lift_ι _ _

end Values

section Sections

open Prestack LanglandsTheory.Kashiwara MarkedPair ClassicalPrestack

variable {W : ClassicalPrestack k} {f : ∀ w : W.obj, W.p.obj w}
  (hf : ∀ {v w : W.obj} (φ : v ⟶ w), (W.p.map φ).hom (f v) = f w)

include hf

/-- Lifts of the values of a function correspond along edges, up to nilpotents. -/
theorem isNilpotent_lift_sub {c d : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌} (g : SSet.Edge c d)
    {a : zeroCycles (algebraOf ((dgPoints.algebra W.deRham).app _ c)).1}
    {b : zeroCycles (algebraOf ((dgPoints.algebra W.deRham).app _ d)).1}
    (ha : classicalValue c a = f (classicalPointAt c))
    (hb : classicalValue d b = f (classicalPointAt d)) :
    IsNilpotent (CommDGAlgCat.toZeroHomology _
      (b - zeroCyclesMap (edgeAlgebraMap (g.map (dgPoints.algebra W.deRham))) a)) := by
  rw [isNilpotent_toZeroHomology_iff_classicalValue, map_sub, ← classicalValue_naturality g, ha, hb,
    hf, sub_self]

/-- The t-structure of torsion sections. -/
theorem isTStructure_torsionSections
    {a : ∀ c, zeroCycles (algebraOf ((dgPoints.algebra W.deRham).app _ c)).1}
    (ha : ∀ c, classicalValue c (a c) = f (classicalPointAt c)) :
    IsTStructure (sectionsOver (moduleOneProj k) (dgPoints.algebra W.deRham))
      {s | ∀ c, (sectionsOverValue _ _ c).app _ s ∈
        modulesWith _ fun M => M.toDGModule.IsTorsionAt (a c).1}
      {s | ∀ c, (sectionsOverValue _ _ c).app _ s ∈
        modulesWith _ fun M => M.toDGModule.IsInvertedAt (a c).1} := by
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  have := quasicategory_dgPoints W.deRham
  refine SatakeTheory.CoarseFunctor.isTStructure_sectionsOver hq
    (fun c => isTStructure_modulesWith _ (a c)) fun {c d} g => ?_
  obtain ⟨F, hF, hFc⟩ := FurtherTheory.SheafColimits.exists_transport_preservesColimits
    (K := (Λ[2, 0] : SSet.{u + 1})) (fun n => inferInstance) (g.map (dgPoints.algebra W.deRham))
  refine ⟨F, hF, hFc, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨e, h₁, hqe, he⟩ := hq.2 x.1 (g.map (dgPoints.algebra W.deRham)).edge
      ((g.map (dgPoints.algebra W.deRham)).src_eq.trans ((vertex_mem_fibre_iff _ _ _).1 x.2).symm)
    exact (hF.isFibreZero_iff hq x he hqe h₁).1
      (isFibreZero_moduleOne_target e he (h₁ ▸ ⟨_, x, hx, rfl⟩))
  · refine transport_mem_modulesWith _ hF (fun M hM => ?_)
      (isTStructure_modulesWith _ (a d)).connective_of_iso hx
    exact (isTorsionAt_baseChange _ _ hM).congr (isNilpotent_lift_sub hf g (ha c) (ha d))
  · refine transport_mem_modulesWith _ hF (fun M hM => ?_)
      (isTStructure_modulesWith _ (a d)).coconnective_of_iso hx
    exact (hM.baseChange _).congr (isNilpotent_lift_sub hf g (ha c) (ha d))

/-- Local cohomology of sections. -/
theorem exists_torsion_section
    (x : (sectionsOver (moduleOneProj k) (dgPoints.algebra W.deRham)) _⦋0⦌) :
    ∃ N : (sectionsOver (moduleOneProj k) (dgPoints.algebra W.deRham)) _⦋0⦌,
      (Subsingleton (hoObj N ⟶ hoObj x) → IsZeroVertex _ N) ∧
      ∀ c : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌,
        (IsUnit (f (classicalPointAt c)) → IsZeroVertex _ ((sectionsOverValue (moduleOneProj k)
            (dgPoints.algebra W.deRham) c).app _ N)) ∧
        ((f (classicalPointAt c) = 0 ∨ IsZeroVertex _ ((sectionsOverValue (moduleOneProj k)
            (dgPoints.algebra W.deRham) c).app _ x)) →
          Nonempty (hoObj ((sectionsOverValue _ _ c).app _ N) ≅
            hoObj ((sectionsOverValue _ _ c).app _ x))) := by
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  choose a ha using fun c => surjective_classicalValue (W := W) c (f (classicalPointAt c))
  have hT := isTStructure_torsionSections hf ha
  obtain ⟨F, ⟨h₀, hpo⟩, hx, hN, y, hy, hs⟩ := hT.exists_triangle x
  refine ⟨squareCorner _ F 0 0, fun h => AdditionalLemmas.isZeroVertex_corner_of_subsingleton hT
    ⟨h₀, hpo⟩ hN hy hs (hx ▸ h), fun c => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · refine (isZeroVertex_iff_mem_modulesWith _).2 ?_
    obtain ⟨M, hM, e⟩ := hN c
    refine ⟨M, isAcyclic_of_span_eq_top (f := fun _ : Unit => a c) ?_ fun _ => hM, e⟩
    have h := (span_toZeroHomology_eq_top_iff_classicalValue c {a c}).2
    rw [Set.image_singleton, Set.image_singleton, ha, Ideal.span_singleton_eq_top] at h
    rw [Set.range_const]
    exact h hc
  · have ht := isTStructure_modulesWith _ (a c)
    have := ht.isStableCategory.quasicategory
    have := hT.isStableCategory.quasicategory
    let E := sectionsOverValue (moduleOneProj k) (dgPoints.algebra W.deRham) c
    have hE := preservesColimitsOfShape_sectionsOverValue c
    have hE₀ : ∀ v, IsZeroVertex _ v → IsZeroVertex _ (E.app _ v) :=
      fun v => isZeroVertex_sectionsOverValue c
    let z := homOfVertex F ≫ E
    have hz : IsPushoutSquare ((unitSquareTriangle 0 1).map z)
        ((unitSquareTriangle 1 0).map z) := by
      rw [isPushoutSquare_iff_isColimitCocone] at hpo ⊢
      have := hE _ _ hpo
      rwa [Category.assoc] at this
    have hz₀ : IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)) := hE₀ _ h₀
    have hL : z.app _ (unitSquareVertex 1 1) ∈
        modulesWith _ fun M => M.toDGModule.IsTorsionAt (a c).1 := by
      rcases hc with hc | hc
      · refine mem_modulesWith_of_forall (fun M => isTorsionAt_of_isNilpotent ?_) _
        rw [isNilpotent_toZeroHomology_iff_classicalValue, ha, hc]
      · refine ht.connective_suspension (isSuspension_of_square z hz₀ ?_ hz) (hN c)
        exact (congrArg (fun w => IsZeroVertex _ (E.app _ w)) hx).mpr hc
    have hsub : Subsingleton (hoObj (z.app _ (unitSquareVertex 1 1)) ⟶
        hoObj (z.app _ (unitSquareVertex 1 1))) :=
      ht.hom_subsingleton hL (hy c) (isSuspension_map hE hE₀ hs)
    obtain ⟨T, hT, e₁, e₂, e₃⟩ := SatakeTheory.StableHomotopy.exists_distTriang
      (hC := ht.isStableCategory) z hz₀
      ((isPullbackSquare_iff_isPushoutSquare ht.isStableCategory z hz₀).2 hz)
    have h₃ : Limits.IsZero T.obj₃ := by
      rw [Limits.IsZero.iff_id_eq_zero, e₃]
      exact hsub.elim _ _
    have := (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1 h₃
    have i := asIso T.mor₁
    rw [e₁, e₂] at i
    exact ⟨i ≪≫ eqToIso (congrArg (fun w => hoObj (E.app _ w)) hx)⟩

/-- **Local cohomology of crystals**: for a function `f` on a prestack in groupoids and a crystal
`M` there is a crystal that vanishes where `f` is a unit or `M` vanishes and has the values of `M`
where `f` is zero.  If it has only the zero map to `M`, it is zero. -/
theorem exists_localCohomology (M : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ N : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌,
      (Subsingleton (hoObj N ⟶ hoObj M) → IsZeroVertex _ N) ∧
      ∀ c : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌,
        (IsUnit (f (classicalPointAt c)) →
          IsZeroVertex _ ((underlyingEvaluation W.deRham c).app _ N)) ∧
        ((f (classicalPointAt c) = 0 ∨
            IsZeroVertex _ ((underlyingEvaluation W.deRham c).app _ M)) →
          Nonempty (hoObj ((underlyingEvaluation W.deRham c).app _ N) ≅
            hoObj ((underlyingEvaluation W.deRham c).app _ M))) := by
  let e := sectionsIso (isCoCartesianFibration_moduleFamilyProj k) W.deRham
  obtain ⟨N, h₀, hN⟩ := exists_torsion_section hf (e.inv.app _ M)
  have hM : e.hom.app _ (e.inv.app _ M) = M := Iso.inv_hom_id_app_apply e (op ⦋0⦌) M
  refine ⟨e.hom.app _ N, fun h => isZeroVertex_app_iso e (h₀ ?_), fun c => ?_⟩
  · let E := (hoFunctor.map e.hom).toFunctor
    have : E.Faithful := (Cat.equivOfIso (hoFunctor.mapIso e)).faithful_functor
    refine ⟨fun g g' => E.map_injective ?_⟩
    rw [← hM] at h
    exact h.elim _ _
  let j := moduleFibreIso ((dgPoints.algebra W.deRham).app _ c)
  have hv (P : (sectionsOver (moduleOneProj k) (dgPoints.algebra W.deRham)) _⦋0⦌) :
      j.hom.app _ ((sectionsOverValue (moduleOneProj k) (dgPoints.algebra W.deRham) c).app _ P) =
        (underlyingEvaluation W.deRham c).app _ (e.hom.app _ P) := by
    rw [sectionsOverValue_eq]
    exact Iso.inv_hom_id_app_apply j (op ⦋0⦌) _
  obtain ⟨h₁, h₂⟩ := hN c
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [← hv]
    exact isZeroVertex_app_iso j (h₁ hc)
  · have hc' := hc.imp_right fun h => by
      have h' := isZeroVertex_app_iso j.symm h
      rw [← hM, ← hv] at h'
      rwa [Iso.symm_hom, Iso.hom_inv_id_app_apply] at h'
    obtain ⟨i⟩ := h₂ hc'
    exact ⟨eqToIso (congrArg hoObj (hv N)).symm ≪≫ (hoFunctor.map j.hom).toFunctor.mapIso i ≪≫
      eqToIso (congrArg hoObj ((hv _).trans (congrArg _ hM)))⟩

end Sections

end DerivedGeometry
