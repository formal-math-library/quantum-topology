import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictSpan
import Canon.Lemmas.DerivedGeometry.DGModule.CellPushout
import Canon.Lemmas.DerivedGeometry.DGModule.CylinderFactor
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationHomotopy
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationModules
import Canon.Lemmas.InfinityCat.CoherentInverse
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Cocomplete

/-!
# Colimits of modules over a semifree algebra

Let `k` be any commutative `ℚ`-algebra.  The modules over a semifree dg algebra over `k` have a
pushout of every span: one leg factors as an inclusion of cells followed by a quasi-isomorphism, and
the pushout along an inclusion of cells is strict.  With the direct sums this gives all small
colimits.  No freeness over the base is used: a quasi-isomorphism of semifree modules has an inverse
up to chain homotopy over every ring.

## Main results

* `FurtherNotions.PerfectStack.invertsEdge_moduleHom`: quasi-isomorphisms are invertible.
* `FurtherNotions.PerfectStack.exists_isStronglyInitial_moduleCategory_span`: pushouts.
* `FurtherNotions.PerfectStack.moduleCategory_exists_isColimitCocone`: small colimits.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory Limits SSet InfinityCat
open HomotopicalAlgebra SSet.modelCategoryQuillen
open DerivedGeometry DerivedGeometry.DGModule

namespace FurtherNotions.PerfectStack

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Quasi-isomorphisms become invertible in the coherent nerve. -/
theorem invertsEdge_moduleHom {M N : (semifreeModules R).Obj}
    {h : SemifreeModule.toDGModule (M : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (N : SemifreeModule R.1.obj)}
    (hf : DGModule.quasiIsomorphisms R.1.obj h) :
    InvertsEdge (CoherentNerve.ofNerve (semifreeModules R).Obj)
      (ComposableArrows.mk₁ (moduleHom h)) := by
  obtain ⟨g, ⟨H₁, a₁, b₁⟩, H₂, a₂, b₂⟩ := exists_interval_inverse hf
  obtain ⟨s, hs⟩ := mapAdjoint_bijective.2 H₁
  obtain ⟨t, ht⟩ := mapAdjoint_bijective.2 H₂
  have face : ∀ {P : (semifreeModules R).Obj} (r : (sHom P P) _⦋1⦌) (i : Fin 2)
      (p : SemifreeModule.toDGModule (P : SemifreeModule R.1.obj) ⟶
        SemifreeModule.toDGModule (P : SemifreeModule R.1.obj)),
      mapAdjoint r ≫ levelModuleMap (P : SemifreeModule R.1.obj) (SimplexCategory.δ i).op =
        p ≫ constantsMap _ (op ⦋0⦌) →
      (sHom P P).δ i r = homEquiv' P P (moduleHom p) := fun r i p hp =>
    mapAdjoint_bijective.1 ((mapAdjoint_map _ r).trans (hp.trans (mapAdjoint_homEquiv' p).symm))
  obtain ⟨e, he, ⟨I⟩⟩ := CoherentNerve.exists_invStruct_of_homotopies
    (moduleHom h) (moduleHom g)
    s ((face s 1 (𝟙 _) (by rw [hs, a₁, Category.id_comp])).trans
      (congrArg _ (moduleHom_id M)))
    ((face s 0 (h ≫ g) (by rw [hs, b₁])).trans (congrArg _ (moduleHom_comp h g)))
    t ((face t 1 (𝟙 _) (by rw [ht, a₂, Category.id_comp])).trans
      (congrArg _ (moduleHom_id N)))
    ((face t 0 (g ≫ h) (by rw [ht, b₂])).trans (congrArg _ (moduleHom_comp g h)))
  exact InfinityCat.isInvertibleEdge_of_edge_eq he
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

section Square

variable {L K M : (semifreeModules R).Obj}
  (h : SemifreeModule.basis (L : SemifreeModule R.1.obj) →
    SemifreeModule.basis (K : SemifreeModule R.1.obj))
  (hinj : Function.Injective h)
  (hdeg : ∀ i, SemifreeModule.degree (K : SemifreeModule R.1.obj) (h i) =
    SemifreeModule.degree (L : SemifreeModule R.1.obj) i)
  (hδ : ∀ i, SemifreeModule.differential (K : SemifreeModule R.1.obj) (h i) =
    Finsupp.mapDomain h (SemifreeModule.differential (L : SemifreeModule R.1.obj) i))
  (f : SemifreeModule.toDGModule (L : SemifreeModule R.1.obj) ⟶
    SemifreeModule.toDGModule (M : SemifreeModule R.1.obj))

/-- The pushout along an inclusion of cells, as a module. -/
noncomputable abbrev cellPushoutObj : (semifreeModules R).Obj :=
  SemifreeModule.cellPushout h hinj hdeg hδ f

/-- Precomposition with a strict map, on simplices of maps. -/
theorem toMapSimplex_eHomWhiskerRight {A B : (semifreeModules R).Obj}
    (g : SemifreeModule.toDGModule (A : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (B : SemifreeModule R.1.obj)) (T : (semifreeModules R).Obj)
    {d : SimplexCategoryᵒᵖ} (F : (sHom B T).obj d) :
    toMapSimplex ((eHomWhiskerRight SSet (moduleHom g) T).app d F) =
      DGModule.levelHom g d ≫ toMapSimplex F := by
  have e : (eHomWhiskerRight SSet (moduleHom g) T).app d F =
      CoherentNerve.sComp (CoherentNerve.constSimplex (moduleHom g) d) F :=
    congrArg (fun y => (sHomComp A B T).app d (y, F))
      (NatTrans.naturality_apply (eHomEquiv SSet (moduleHom g)) (d.unop.const ⦋0⦌ 0).op PUnit.unit)
  rw [e]
  exact (toMapSimplex_sComp _ _).trans
    (congrArg (· ≫ toMapSimplex F) (toMapSimplex_constSimplex_moduleHom g))

/-- A square of strict maps that every level turns into a pullback gives a pullback of mapping
objects. -/
theorem isPullback_eHomWhiskerRight {A B C D : (semifreeModules R).Obj}
    {a : SemifreeModule.toDGModule (A : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (B : SemifreeModule R.1.obj)}
    {b : SemifreeModule.toDGModule (A : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (C : SemifreeModule R.1.obj)}
    {p : SemifreeModule.toDGModule (B : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (D : SemifreeModule R.1.obj)}
    {q : SemifreeModule.toDGModule (C : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (D : SemifreeModule R.1.obj)}
    (w : b ≫ q = a ≫ p) (T : (semifreeModules R).Obj)
    (huniv : ∀ (d : SimplexCategoryᵒᵖ) (x : DGModule.LevelHom C T d) (y : DGModule.LevelHom B T d),
      DGModule.levelHom b d ≫ x = DGModule.levelHom a d ≫ y →
        ∃! z : DGModule.LevelHom D T d,
          DGModule.levelHom q d ≫ z = x ∧ DGModule.levelHom p d ≫ z = y) :
    IsPullback (eHomWhiskerRight SSet (moduleHom p) T) (eHomWhiskerRight SSet (moduleHom q) T)
      (eHomWhiskerRight SSet (moduleHom a) T) (eHomWhiskerRight SSet (moduleHom b) T) := by
  have hw : ∀ (d : SimplexCategoryᵒᵖ) (z : DGModule.LevelHom D T d),
      DGModule.levelHom b d ≫ DGModule.levelHom q d ≫ z =
        DGModule.levelHom a d ≫ DGModule.levelHom p d ≫ z := fun d z =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z) ((DGModule.levelHom_comp b q).symm.trans
      ((congrArg (fun t => DGModule.levelHom t d) w).trans (DGModule.levelHom_comp a p)))).trans
        (Category.assoc _ _ _))
  refine IsPullback.of_forall_isPullback_app fun d =>
    (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun x y hxy => ?_, fun y x hyx => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun F => ?_
    apply toMapSimplex_injective
    show toMapSimplex ((eHomWhiskerRight SSet (moduleHom a) T).app d
        ((eHomWhiskerRight SSet (moduleHom p) T).app d F)) =
      toMapSimplex ((eHomWhiskerRight SSet (moduleHom b) T).app d
        ((eHomWhiskerRight SSet (moduleHom q) T).app d F))
    simp only [toMapSimplex_eHomWhiskerRight]
    exact (hw d _).symm
  · obtain ⟨z, -, huniq⟩ := huniv d _ _ (hw d (toMapSimplex x))
    refine toMapSimplex_injective ((huniq _ ⟨rfl, rfl⟩).trans (huniq _ ⟨?_, ?_⟩).symm)
    · have e := congrArg toMapSimplex hxy.2
      exact ((toMapSimplex_eHomWhiskerRight q T y).symm.trans e.symm).trans
        (toMapSimplex_eHomWhiskerRight q T x)
    · have e := congrArg toMapSimplex hxy.1
      exact ((toMapSimplex_eHomWhiskerRight p T y).symm.trans e.symm).trans
        (toMapSimplex_eHomWhiskerRight p T x)
  · have e := ((toMapSimplex_eHomWhiskerRight a T y).symm.trans (congrArg toMapSimplex hyx)).trans
      (toMapSimplex_eHomWhiskerRight b T x)
    obtain ⟨z, ⟨hq, hp⟩, -⟩ := huniv d (toMapSimplex x) (toMapSimplex y) e.symm
    obtain ⟨F, rfl⟩ := toMapSimplex_surjective z
    exact ⟨F, toMapSimplex_injective ((toMapSimplex_eHomWhiskerRight p T F).trans hp),
      toMapSimplex_injective ((toMapSimplex_eHomWhiskerRight q T F).trans hq)⟩

/-- The maps out of a cell pushout form a pullback of mapping objects. -/
theorem isPullback_eHomWhiskerRight_cellPushout (T : (semifreeModules R).Obj) :
    IsPullback
      (eHomWhiskerRight SSet (moduleHom (M := K) (N := cellPushoutObj h hinj hdeg hδ f)
        (SemifreeModule.cellPushoutInr h hinj hdeg hδ f)) T)
      (eHomWhiskerRight SSet (moduleHom (M := M) (N := cellPushoutObj h hinj hdeg hδ f)
        (SemifreeModule.cellPushoutInl h hinj hdeg hδ f)) T)
      (eHomWhiskerRight SSet (moduleHom (M := L) (N := K)
        (SemifreeModule.mapBasis h hdeg hδ)) T)
      (eHomWhiskerRight SSet (moduleHom (M := L) (N := M) f) T) :=
  isPullback_eHomWhiskerRight (D := cellPushoutObj h hinj hdeg hδ f)
    (SemifreeModule.cellPushout_w h hinj hdeg hδ f) T
    fun _ x y e => DGModule.existsUnique_levelHom_cellPushout h hinj hdeg hδ f x y e

include hinj in
/-- Restriction along an inclusion of cells is a Kan fibration of mapping objects. -/
theorem fibration_eHomWhiskerRight_mapBasis [Algebra ℚ k] (T : (semifreeModules R).Obj) :
    Fibration (eHomWhiskerRight SSet (moduleHom (M := L) (N := K)
      (SemifreeModule.mapBasis h hdeg hδ)) T) := by
  have hF := DGModule.fibration_precompMap_mapBasis (N := T) h hdeg hδ hinj
  rw [fibration_iff] at hF ⊢
  refine ((HomotopicalAlgebra.fibrations SSet.{u}).arrow_mk_iso_iff
    (Arrow.isoMk (mapSpaceIso K T) (mapSpaceIso L T) ?_)).2 hF
  ext d F
  exact (toMapSimplex_eHomWhiskerRight _ T F).symm

end Square

/-- Every edge of the coherent nerve is the edge of a morphism. -/
theorem exists_eq_edgeMap {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    (e : (Δ[1] : SSet.{u + 1}) ⟶ SimplicialNerve C) :
    ∃ (x y : C) (g : x ⟶ y), e = CoherentNerve.edgeMap g := by
  obtain ⟨S, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  exact ⟨_, _, _, congrArg SSet.yonedaEquiv.symm (CoherentNerve.eq_ofOrderFunctor_mk₁ S)⟩

variable [Algebra ℚ k]

/-- The pushout of a span of modules is a pushout along an inclusion of cells, so its vertex has
every property of modules that passes to those of spans with the property. -/
theorem exists_isStronglyInitial_moduleCategory_span_of
    (σ : pushout intervalZero.{u + 1} intervalZero.{u + 1} ⟶ moduleCategory R)
    (P : SemifreeModule R.1.obj → Prop)
    (hP : ∀ {L K M N : (semifreeModules R).Obj}
      (h : SemifreeModule.basis (L : SemifreeModule R.1.obj) →
        SemifreeModule.basis (K : SemifreeModule R.1.obj))
      (hinj : Function.Injective h)
      (hdeg : ∀ i, SemifreeModule.degree (K : SemifreeModule R.1.obj) (h i) =
        SemifreeModule.degree (L : SemifreeModule R.1.obj) i)
      (hδ : ∀ i, SemifreeModule.differential (K : SemifreeModule R.1.obj) (h i) =
        Finsupp.mapDomain h (SemifreeModule.differential (L : SemifreeModule R.1.obj) i))
      (f : SemifreeModule.toDGModule (L : SemifreeModule R.1.obj) ⟶
        SemifreeModule.toDGModule (M : SemifreeModule R.1.obj))
      (r : SemifreeModule.toDGModule (K : SemifreeModule R.1.obj) ⟶
        SemifreeModule.toDGModule (N : SemifreeModule R.1.obj)),
      DGModule.quasiIsomorphisms R.1.obj r → P L → P M → P N →
        P (cellPushoutObj (K := K) h hinj hdeg hδ f))
    (hσ : ∀ v : (pushout intervalZero.{u + 1} intervalZero.{u + 1} : SSet.{u + 1}) _⦋0⦌,
      P (((moduleNerveIso R).inv.app _ (σ.app _ v)).obj ⟨⟨0⟩⟩)) :
    ∃ c : (altSlice σ) _⦋0⦌, IsStronglyInitial c ∧
      P (((moduleNerveIso R).inv.app _ ((altSlice.forget σ).app _ c)).obj ⟨⟨0⟩⟩) := by
  let σ' := σ ≫ (moduleNerveIso R).inv
  obtain ⟨L, N, g, hg⟩ := exists_eq_edgeMap (pushout.inl _ _ ≫ σ')
  obtain ⟨L', M, f, hf⟩ := exists_eq_edgeMap (pushout.inr _ _ ≫ σ')
  obtain rfl : L = L' := by
    have e := congrArg (intervalZero.{u + 1} ≫ ·) hg
    rw [← Category.assoc, pushout.condition, Category.assoc, hf] at e
    simp only [CoherentNerve.intervalZero_edgeMap] at e
    have e' := congrArg SSet.yonedaEquiv e
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e'
    exact (congrArg (fun v : (SimplicialNerve (semifreeModules R).Obj) _⦋0⦌ => v.obj ⟨⟨0⟩⟩) e').symm
  obtain ⟨g, rfl⟩ := (moduleHom_bijective _ _).2 g
  obtain ⟨f, rfl⟩ := (moduleHom_bijective _ _).2 f
  obtain ⟨K, h, hinj, hdeg, hδ, r, hgr, hr⟩ := SemifreeModule.exists_cylinder g
  let K' : (semifreeModules R).Obj := K
  have := quasicategory_moduleCategory R
  obtain ⟨c, hc, hcd⟩ := CoherentNerve.exists_isStronglyInitial_forget_span
    (b := K') (d := cellPushoutObj (K := K') h hinj hdeg hδ f)
    (i := moduleHom (M := L) (N := K') (SemifreeModule.mapBasis h hdeg hδ)) (f := moduleHom f)
    (p := moduleHom (M := K') (SemifreeModule.cellPushoutInr h hinj hdeg hδ f))
    (q := moduleHom (M := M) (SemifreeModule.cellPushoutInl h hinj hdeg hδ f))
    ((moduleHom_comp _ _).symm.trans ((congrArg moduleHom
      (SemifreeModule.cellPushout_w h hinj hdeg hδ f).symm).trans (moduleHom_comp _ _)))
    (isPullback_eHomWhiskerRight_cellPushout h hinj hdeg hδ f)
    (fibration_eHomWhiskerRight_mapBasis h hinj hdeg hδ)
    (r := moduleHom (M := K') (N := N) r)
    (invertsEdge_moduleHom hr) σ'
    (hg.trans (congrArg CoherentNerve.edgeMap
      ((congrArg moduleHom hgr.symm).trans (moduleHom_comp _ _)))) hf
  have hT := altSlice.trivialFibrations_postcomp (F := (moduleNerveIso R).hom)
    (fun _ _ _ _ => inferInstance) (by simp [σ'] : σ' ≫ (moduleNerveIso R).hom = σ)
  refine ⟨_, (isStronglyInitial_app_iff_of_trivialFibration hT c).2 hc, ?_⟩
  rw [show (altSlice.forget σ).app _ ((altSlice.postcomp (moduleNerveIso R).hom (by simp [σ'] :
        σ' ≫ (moduleNerveIso R).hom = σ)).app _ c) =
      (moduleNerveIso R).hom.app _ ((altSlice.forget σ').app _ c) from
    congrArg (fun φ => φ.app (op ⦋0⦌) c) (altSlice.postcomp_forget (moduleNerveIso R).hom
      (by simp [σ'] : σ' ≫ (moduleNerveIso R).hom = σ)), hcd,
    Iso.hom_inv_id_app_apply]
  have hobj : ∀ {x y : (semifreeModules R).Obj} (a : x ⟶ y)
      (i : (Δ[1] : SSet.{u + 1}) ⟶ pushout intervalZero.{u + 1} intervalZero.{u + 1}),
      i ≫ σ' = CoherentNerve.edgeMap a → P x ∧ P y := by
    intro x y a i hi
    have e₀ := congrArg (fun φ => SSet.yonedaEquiv (intervalZero ≫ φ)) hi
    have e₁ := congrArg (fun φ => SSet.yonedaEquiv (intervalOne ≫ φ)) hi
    simp only [CoherentNerve.intervalZero_edgeMap, CoherentNerve.intervalOne_edgeMap,
      yonedaEquiv_const] at e₀ e₁
    constructor
    · have := hσ (SSet.yonedaEquiv (intervalZero ≫ i))
      rwa [show (moduleNerveIso R).inv.app _ (σ.app _ (SSet.yonedaEquiv (intervalZero ≫ i))) =
        CoherentNerve.objectVertex x from e₀] at this
    · have := hσ (SSet.yonedaEquiv (intervalOne ≫ i))
      rwa [show (moduleNerveIso R).inv.app _ (σ.app _ (SSet.yonedaEquiv (intervalOne ≫ i))) =
        CoherentNerve.objectVertex y from e₁] at this
  exact hP h hinj hdeg hδ f r hr (hobj _ _ hg).1 (hobj _ _ hf).2 (hobj _ _ hg).2

/-- The modules over a semifree algebra have pushouts. -/
theorem exists_isStronglyInitial_moduleCategory_span
    (σ : pushout intervalZero.{u + 1} intervalZero.{u + 1} ⟶ moduleCategory R) :
    ∃ c : (altSlice σ) _⦋0⦌, IsStronglyInitial c :=
  let ⟨c, hc, _⟩ := exists_isStronglyInitial_moduleCategory_span_of σ (fun _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) fun _ => trivial
  ⟨c, hc⟩

variable (R) in
/-- The modules over a semifree algebra have all small colimits. -/
theorem moduleCategory_exists_isColimitCocone (K : SSet.{u + 1})
    (hK : ∀ n, Small.{u} (K.obj n)) (p : K ⟶ moduleCategory R) :
    ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c :=
  have := quasicategory_moduleCategory R
  exists_isColimitCocone_of_small
    (fun J _ q => exists_isStronglyInitial_moduleCategory_discrete R J q)
    (fun σ => exists_isStronglyInitial_moduleCategory_span σ) K hK p

end FurtherNotions.PerfectStack
