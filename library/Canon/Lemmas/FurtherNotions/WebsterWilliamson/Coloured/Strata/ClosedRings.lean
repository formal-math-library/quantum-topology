import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedFunctions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.Transfer
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AffineAcyclic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.CoordinateClass

/-!
# The cohomology of a closed substack from the functions on charts

The torsion elements of a resolution of the units of the functions on the closed subschemes of
charts are acyclic sheaves. So they compute the cohomology of the locally constant functions on a
closed substack. If the functions on the closed subschemes of the fibre products of a smooth map
have the same cohomology as those on the closed subschemes of the charts of the target, the map does
not change the cohomology of the closed substacks.

## Main definitions

* `WebsterWilliamson.QuotientStack.Equations.fibreHom`: the functions on the closed subschemes of
  the charts, as functions on the closed subschemes of the fibre products.

## Main results

* `WebsterWilliamson.QuotientStack.Equations.ext_directImage_torsionSheaf_eq_zero`
* `WebsterWilliamson.QuotientStack.Equations.isIso_homEquiv`
* `WebsterWilliamson.QuotientStack.Equations.isPushAcyclic_of_isOpenQuotient`
* `WebsterWilliamson.QuotientStack.Equations.bijective_mapExactFunctor_comp`
-/

universe w w'

open CategoryTheory Limits Opposite Abelian StatementNotions.EtaleCohomology
  StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

/-- The functions on a chart, as functions on its closed subscheme without equations. -/
def Chart.emptyEquiv {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
    (p : Chart S F) : p.ring ≃ₐ[k] p.locusRing ∅ :=
  .ofBijective (Ideal.Quotient.mkₐ k _) ⟨(injective_iff_map_eq_zero _).2 fun _ ha ↦
    (locusIdeal_empty p).le (Ideal.Quotient.eq_zero_iff_mem.1 ha), Ideal.Quotient.mk_surjective⟩

theorem ChartAlgHom.isTorsionEquiv_locusAlgHom {k : Type} [Field k] [Fintype k]
    {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
    {D : Type*} [Category* D] {v : D ⥤ Chart S F} {w : D ⥤ Chart T F} (φ : ChartAlgHom v w)
    {J : FlasqueComplex.{0, 0} k} {N : ℕ} {p : D} (h : J.IsTorsionEquiv N (φ.algHom p)) :
    J.IsTorsionEquiv N (φ.locusAlgHom p) := by
  have e : φ.locusAlgHom p = ((w.obj p).emptyEquiv : _ →ₐ[k] _).comp
      ((φ.algHom p).comp ((v.obj p).emptyEquiv.symm : _ →ₐ[k] _)) := by
    refine AlgHom.ext fun a ↦ ?_
    obtain ⟨a, rfl⟩ := (v.obj p).emptyEquiv.surjective a
    exact congrArg (fun b ↦ (w.obj p).emptyEquiv (φ.algHom p b))
      ((v.obj p).emptyEquiv.symm_apply_apply a).symm
  rw [e]
  exact (FlasqueComplex.isTorsionEquiv_algEquiv _).comp
    (h.comp (FlasqueComplex.isTorsionEquiv_algEquiv _))

/-- A homomorphism that induces isomorphisms of the cohomology of torsion elements is bijective on
the torsion cocycles of degree zero. -/
theorem ChartAlgHom.bijective_cyclesMap {k : Type} [Field k] [Fintype k] {S T : QuotientStack k}
    {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {D : Type*} [Category* D]
    {v : D ⥤ Chart S F} {w : D ⥤ Chart T F} (φ : ChartAlgHom v w) {ℓ : ℕ} [Fact ℓ.Prime]
    (u : ℤ_[ℓ]ˣ) {J : FlasqueComplex.{0, 0} k} {p : D}
    (h : J.IsTorsionEquiv (ℓ ^ (v.obj p).level) (φ.algHom p)) :
    Function.Bijective ((φ.cyclesMap J 0 u).app (op p)) := by
  have hφ := φ.isTorsionEquiv_locusAlgHom h
  have hv (x : PowerTorsion ℓ (v.obj p).level (J.obj 0 ((v.obj p).locusRing ∅))) :
      (φ.torsionApp J 0 p x).val = J.map 0 (φ.locusAlgHom p) x.val := by
    rw [torsionApp, PowerTorsion.val_map, φ.level_eq, Nat.sub_self, pow_zero, one_smul]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext (PowerTorsion.ext ?_), fun y ↦ ?_⟩
  · refine hφ.injective 0 x.1.val x.1.pow_smul_val
      ((PowerTorsion.val_map_rfl _ _).symm.trans (congrArg PowerTorsion.val x.2)) ?_
    exact (hv _).symm.trans (congrArg (fun x ↦ x.1.val) hx)
  · obtain ⟨x, hNx, hx, hy⟩ := hφ.surjective 0 y.1.val (φ.level_eq p ▸ y.1.pow_smul_val)
      ((PowerTorsion.val_map_rfl _ _).symm.trans (congrArg PowerTorsion.val y.2))
    exact ⟨⟨.mk x hNx, PowerTorsion.ext ((PowerTorsion.val_map_rfl _ _).trans hx)⟩,
      Subtype.ext (PowerTorsion.ext ((hv _).trans (sub_eq_zero.1 hy).symm))⟩

namespace Equations

open Chart Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ)

/-- The torsion elements on the closed subschemes of charts have no higher cohomology. -/
theorem ext_directImage_torsionSheaf_eq_zero (E : Equations S)
    [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] {p : Chart S F}
    {J : FlasqueComplex.{0, 0} k} {n i : ℕ} {u : ℤ_[ℓ]ˣ}
    (x : Ext (Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]))
      ((E.directImage F ℤ_[ℓ]).obj (torsionSheaf E.closedStack F ∅ J n u)) (i + 1)) : x = 0 :=
  ext_freeYoneda_eq_zero (enoughCovers_etaleCovers _)
    ((E.isEtaleFunctor_closedChart F).hasRetractions_comp
      (hasRetractions_torsionSheaf _ _ ∅ u J n)) x

variable {φ : Map S T} {hφ : φ.IsSmooth} {v : Chart T F ⥤ Chart S F} (adj : chartMap hφ ⊣ v)
  {E : Equations T} {E' : Equations S}
  (h : ∀ {A : Type} [CommRing A] [Algebra k A] (x : S.Points A),
    E.ideal (φ.onPoints x) ≤ E'.ideal x)
  (hp : ∀ q, (adj.counit.app q).power = 0) (hl : ∀ q, (v.obj q).level = q.level)

/-- The functions on the closed subschemes of charts, as functions on the closed subschemes of the
fibre products. -/
def fibreHom : ChartAlgHom (E.closedChart F) (v ⋙ E'.closedChart F) where
  algHom q := Ideal.quotientMapₐ _ (adj.counit.app q).algHom (Ideal.map_le_iff_le_comap.1
    ((E.map_ideal_point (adj.counit.app q)).le.trans (h (v.obj q).point)))
  level_eq := hl
  power_eq {p q} f := by
    have h : (v.map f).power + (adj.counit.app q).power = (adj.counit.app p).power + f.power :=
      congrArg Hom.power (adj.counit.naturality f)
    rw [hp, hp, add_zero, zero_add] at h
    exact h
  algHom_comp {p q} f := Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun a ↦
    congrArg (Ideal.Quotient.mk (E'.ideal (v.obj p).point))
      congr(($(adj.counit.naturality f)).algHom a).symm

variable {adj h hp hl} {J : UnitsResolution.{0, 0} k}

/-- The direct image of the torsion sheaves of a closed substack is exact, if the closed subschemes
of the fibre products have the same cohomology as those of the charts. -/
theorem exact_adjointSections [NeZero (ℓ : k)]
    (hJ : ∀ q : Chart T F, J.IsTorsionEquiv (ℓ ^ q.level) ((fibreHom adj h hp hl).algHom q))
    (n : ℕ) : (((ShortComplex.mk _ _ ((torsionResolution E'.closedStack F ∅ u J).d_d n)).map
      (E'.directImage F ℤ_[ℓ])).map (adjointSections ℤ_[ℓ] adj)).Exact := by
  let Φ := fibreHom adj h hp hl
  let I := J.toFlasqueComplex
  let a (n : ℕ) : (E.directImage F ℤ_[ℓ]).obj (torsionSheaf E.closedStack F ∅ I n u) ⟶
      (adjointSections ℤ_[ℓ] adj).obj
        ((E'.directImage F ℤ_[ℓ]).obj (torsionSheaf E'.closedStack F ∅ I n u)) :=
    ⟨Φ.torsionMap I n u⟩
  have hd : (E.directImage F ℤ_[ℓ]).map (torsionDifferential _ F ∅ u I n) ≫ a (n + 1) =
      a n ≫ (adjointSections ℤ_[ℓ] adj).map ((E'.directImage F ℤ_[ℓ]).map
        (torsionDifferential _ F ∅ u I n)) :=
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ ModuleCat.hom_ext
      (LinearMap.ext fun x ↦ (Φ.d_torsionApp I n q.unop x).symm)))
  refine exact_of_isLocalBoundary hd _ fun q x hx ↦ ?_
  let p := (E'.closedChart F).obj (v.obj q)
  let x' : PowerTorsion ℓ p.level (J.obj (n + 1) (p.locusRing ∅)) := x
  have hx' : J.d (n + 1) _ x'.val = 0 :=
    (PowerTorsion.val_map_rfl _ x').symm.trans (congr_arg PowerTorsion.val hx)
  have hpl : p.level = q.level := hl q
  obtain ⟨y, hNy, hy, z, hNz, hz⟩ := (Φ.isTorsionEquiv_locusAlgHom (hJ q)).surjective (n + 1) x'.val
    (hpl ▸ x'.pow_smul_val) hx'
  let y' : PowerTorsion ℓ q.level (J.obj (n + 1) (((E.closedChart F).obj q).locusRing ∅)) :=
    .mk y hNy
  let z' : PowerTorsion ℓ p.level (J.obj n (p.locusRing ∅)) := .mk z (hpl.symm ▸ hNz)
  have hy' : (Φ.torsionApp I (n + 1) q y').val =
      J.map (n + 1) (Φ.locusAlgHom q) y := by
    refine (PowerTorsion.val_map (Φ.level_eq q).le _ y').trans ?_
    rw [Φ.level_eq, Nat.sub_self, pow_zero, one_smul]
    rfl
  refine ⟨y', z', PowerTorsion.ext ((map_add _ _ _).trans
    ((congr($hy' + $(PowerTorsion.val_map_rfl _ z'))).trans (sub_eq_iff_eq_add'.1 hz.symm).symm)),
      fun P ↦ ?_⟩
  obtain ⟨q', f, hf, hP, h⟩ := exists_isEtale_app_eq_of_exact
    (((torsionResolution E.closedStack F ∅ u J).exact_d n).map (E.directImage F ℤ_[ℓ])) (x := y')
      (PowerTorsion.ext ((PowerTorsion.val_map_rfl _ y').trans hy)) P
  exact ⟨q', f, h, hf, hP⟩

variable [NeZero (ℓ : k)] [IsAlgClosed F] (b : ℤ)

/-- The constant sheaf on a closed substack has no higher direct images, if the closed subschemes of
the fibre products have the same cohomology as those of the charts. -/
theorem isPushAcyclic_directImage [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    (hJ : ∀ q : Chart T F, J.IsTorsionEquiv (ℓ ^ q.level) ((fibreHom adj h hp hl).algHom q)) :
    IsPushAcyclic (inverseImage hφ ℤ_[ℓ]) (ObjectProperty.ofObj fun p : Chart T F ↦
      Sheaf.freeYoneda (etaleTopology T F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) 0
        ((E'.directImage F ℤ_[ℓ]).obj (constantSheaf F ℓ ∅ b)) := by
  let u := (isUnit_natCard k ℓ).unit ^ (1 - b)
  let K := (torsionResolution E'.closedStack F ∅ u J).map (E'.directImage F ℤ_[ℓ])
  have h := isPushAcyclic_of_exact (d := 0) (adjointSectionsAdjunction ℤ_[ℓ] adj)
    liftsLocally_freeYoneda K
      (by
        rintro _ ⟨q⟩ m n x
        let i := inverseImageFreeIso ℤ_[ℓ] adj q
        simpa using (congrArg ((Ext.mk₀ i.inv).comp · (zero_add _))
          (E'.ext_directImage_torsionSheaf_eq_zero
            ((Ext.mk₀ i.hom).comp x (zero_add _)))).trans (Ext.comp_zero ..))
      fun n ↦ exact_adjointSections u hJ (n + 0)
  exact h.of_iso ((E'.directImage F ℤ_[ℓ]).mapIso (asIso (cocycleFunction F ℓ ∅ J b)))

/-- The map from the locally constant functions on a closed substack of the target to those on a
closed substack. -/
def functionMap {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)
    (Φ : ChartAlgHom (E.closedChart F) (v ⋙ E'.closedChart F)) :
    (E.directImage F R).obj (locallyConstantSheaf F M θ ∅) ⟶
      (adjointSections R adj).obj ((E'.directImage F R).obj (locallyConstantSheaf F M θ ∅)) :=
  ⟨Φ.functionMap M θ⟩

omit [Fact ℓ.Prime] [NeZero (ℓ : k)] [IsAlgClosed F] in
theorem fibreHom_algebraMap (q : Chart T F) (c : F) :
    (fibreHom adj h hp hl).algHom q (algebraMap F _ c) = algebraMap F _ c := by
  have hc := (adj.counit.app q).algHom_frobenius c
  rw [hp] at hc
  exact congrArg (Ideal.Quotient.mk (E'.ideal (v.obj q).point)) hc

theorem isIso_functionMap
    (hJ : ∀ q : Chart T F, J.IsTorsionEquiv (ℓ ^ q.level) ((fibreHom adj h hp hl).algHom q)) :
    IsIso (functionMap (adj := adj) (localCohomology.ringModIdeals
      (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : ℤ_[ℓ])})))
        (scalarAut _ ((isUnit_natCard k ℓ).unit ^ (-b))) (fibreHom adj h hp hl)) := by
  let Φ := fibreHom adj h hp hl
  have h₁ : IsIso (Φ.cyclesMap J.toFlasqueComplex 0 ((isUnit_natCard k ℓ).unit ^ (1 - b))) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun q ↦
      (ConcreteCategory.isIso_iff_bijective _).2 (Φ.bijective_cyclesMap _ (hJ q.unop))
  have h₂ {S : QuotientStack k} (w : Chart T F ⥤ Chart S F) :
      IsIso (w.op.whiskerLeft (cocycleFunction F ℓ ∅ J b).hom) :=
    have : IsIso (cocycleFunction (S := S) F ℓ ∅ J b).hom :=
      inferInstanceAs (IsIso ((sheafToPresheaf _ _).map (cocycleFunction F ℓ ∅ J b)))
    inferInstance
  have h₃ := Φ.cyclesMap_comp_cocycleFunction (ℓ := ℓ) J fibreHom_algebraMap b
  have := @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ (h₂ (E.closedChart F))
    (@IsIso.comp_isIso _ _ _ _ _ _ _ h₁ (h₂ (v ⋙ E'.closedChart F))) h₃.symm
  exact (isIso_iff_of_reflects_iso _ (sheafToPresheaf _ _)).1 this

omit [Fact ℓ.Prime] [NeZero (ℓ : k)] [IsAlgClosed F] in
/-- The map of functions on closed substacks is induced by the inverse image of functions. -/
theorem restriction_comp_functionMap {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R)
    (θ : Aut M) : E.restriction F M θ ≫ functionMap M θ (fibreHom adj h hp hl) =
      (adjointSectionsAdjunction R adj).homEquiv _ _
        (locallyConstantPullback hφ (Z := ∅) (Z' := ∅) (fun _ h ↦ h.elim) M θ ≫
          E'.restriction F M θ) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ ModuleCat.hom_ext (LinearMap.ext
    fun (t : LocallyConstant (q.unop.locus ∅) (M.obj (op q.unop.level))) ↦ ?_)))
  have hv : valueMap M θ (adj.counit.app q.unop) = M.map (homOfLE (hl q.unop).le).op := by
    rw [valueMap, hp]
    exact Category.comp_id _
  rw [Adjunction.homEquiv_unit]
  refine LocallyConstant.ext fun P ↦ ?_
  let m := t ((E.closedHom F).spectrumMap _ ((fibreHom adj h hp hl).spectrumMap _ P))
  refine ((ConcreteCategory.congr_hom (M.map_comp _ _) m).symm.trans ?_)
  refine Eq.trans ?_ (congrArg (M.map (𝟙 _)) (ConcreteCategory.congr_hom hv m)).symm
  exact ConcreteCategory.congr_hom (M.map_comp _ (𝟙 _)) m

section Quotient

variable {Y : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} {s : constantSheaf F ℓ ∅ b ⟶ Y}
  (hs : IsOpenQuotient (openSubstack_of_hom F E.openPart) s)
  {Y' : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} {s' : constantSheaf F ℓ ∅ b ⟶ Y'}
  (hs' : IsOpenQuotient (openSubstack_of_hom F E'.openPart) s')
  {r : (inverseImage hφ ℤ_[ℓ]).obj Y ⟶ Y'}
  (hr : (inverseImage hφ ℤ_[ℓ]).map s ≫ r =
    locallyConstantPullback hφ (Z := ∅) (Z' := ∅) (fun _ h ↦ h.elim) _ _ ≫ s')

include hs hs' hr in
/-- The restriction of the constant sheaf to the closed substack of the target is the direct image
of that to the closed substack. -/
theorem isIso_homEquiv
    (hJ : ∀ q : Chart T F, J.IsTorsionEquiv (ℓ ^ q.level) ((fibreHom adj h hp hl).algHom q)) :
    IsIso ((adjointSectionsAdjunction ℤ_[ℓ] adj).homEquiv _ _ r) := by
  let a := adjointSectionsAdjunction ℤ_[ℓ] adj
  obtain ⟨e, he⟩ := hs.exists_iso (E.isOpenQuotient_restriction _ _)
  obtain ⟨e', he'⟩ := hs'.exists_iso (E'.isOpenQuotient_restriction _ _)
  have := hs.epi
  have key : a.homEquiv _ _ r ≫ (adjointSections ℤ_[ℓ] adj).map e'.hom =
      e.hom ≫ functionMap _ _ (fibreHom adj h hp hl) := by
    rw [← cancel_epi s, reassoc_of% he]
    refine Eq.trans ?_ (restriction_comp_functionMap _ _).symm
    rw [← he', ← a.homEquiv_naturality_right, ← a.homEquiv_naturality_left, reassoc_of% hr]
    exact congrArg _ (Category.assoc ..)
  have := isIso_functionMap b hJ
  exact IsIso.of_isIso_fac_right key

include hs' in
/-- The restriction of the constant sheaf to a closed substack has no higher direct images. -/
theorem isPushAcyclic_of_isOpenQuotient
    [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    (hJ : ∀ q : Chart T F, J.IsTorsionEquiv (ℓ ^ q.level) ((fibreHom adj h hp hl).algHom q)) :
    IsPushAcyclic (inverseImage hφ ℤ_[ℓ]) (ObjectProperty.ofObj fun p : Chart T F ↦
      Sheaf.freeYoneda (etaleTopology T F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) 0 Y' :=
  (isPushAcyclic_directImage b hJ).of_iso
    (hs'.exists_iso (E'.isOpenQuotient_restriction _ _)).choose.symm

include hs hs' hr in
/-- The inverse image for a smooth map preserves the cohomology of closed substacks, if the closed
subschemes of the fibre products have the same cohomology as those of the charts. -/
theorem bijective_mapExactFunctor_comp
    [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    [HasExt.{w'} (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))]
    (hJ : ∀ q : Chart T F, J.IsTorsionEquiv (ℓ ^ q.level) ((fibreHom adj h hp hl).algHom q))
    (X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (n : ℕ) :
    Function.Bijective fun x : Ext X Y n ↦
      (x.mapExactFunctor (inverseImage hφ ℤ_[ℓ])).comp (Ext.mk₀ r) (add_zero n) :=
  Edge.bijective_mapExactFunctor_comp (adjointSectionsAdjunction ℤ_[ℓ] adj) isSeparating_freeYoneda
    (isIso_homEquiv b hs hs' hr hJ) (isPushAcyclic_of_isOpenQuotient b hs' hJ) X n

end Quotient

end Equations

end WebsterWilliamson.QuotientStack
