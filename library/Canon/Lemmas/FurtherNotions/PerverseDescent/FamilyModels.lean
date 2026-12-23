/-
The vanishing cycles of families of charts of a pair of complex Lagrangians, as models of a sheaf.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ChartPart
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ComposePullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.DerivedShift
import Canon.Lemmas.FurtherTheory.LagrangianFloer.InverseImageIso
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OpenVanishingPullback
import Canon.Lemmas.FurtherNotions.PerverseDescent.Descent
import Canon.Lemmas.FurtherNotions.PerverseDescent.FamilyMaps
import Canon.Lemmas.FurtherNotions.PerverseFamilies.SpaceComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImageCoherence

/-!
# The vanishing cycles of families of `L₀`-charts

The twisted vanishing cycles of the functions of families of `L₀`-charts are models of a sheaf on
the intersection of the two Lagrangians.
-/

noncomputable section

namespace FurtherNotions.PerverseDescent

/-!
### The vanishing cycles of families of `L₀`-charts as models

The critical points of the families of `L₀`-charts are spaces over the intersection of the two
Lagrangians. With the twisted vanishing cycles and their pull backs along admissible maps they form
a category of models.
-/

section FamilyModels

open CategoryTheory TopologicalSpace Topology Set
open FurtherTheory.LagrangianFloer StatementNotions.WebsterWilliamson TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

section Complexes

variable {k : Type} [Ring k] {S S' S'' X : TopCat.{0}}

/-- Derived inverse images along a composite. -/
def derivedOver (c : S' ⟶ S) (x : S ⟶ X) {x' : S' ⟶ X} (h : c ≫ x = x') :
    derivedPullback k x ⋙ derivedPullback k c ≅ derivedPullback k x' :=
  derivedCompIso (sheafPullbackComp k c x ≪≫ eqToIso (congrArg _ h))

/-- Derived inverse images along composites are associative. -/
theorem derivedOver_assoc (c' : S'' ⟶ S') (c : S' ⟶ S) (x : S ⟶ X) {e : S'' ⟶ S} {x' : S' ⟶ X}
    {x'' : S'' ⟶ X} (he : c' ≫ c = e) (h : c ≫ x = x') (h' : c' ≫ x' = x'') (h'' : e ≫ x = x'')
    (K : SheafDerived k X) :
    (derivedOver c' c he).hom.app ((derivedPullback k x).obj K) ≫ (derivedOver e x h'').hom.app K =
      (derivedPullback k c').map ((derivedOver c x h).hom.app K) ≫
        (derivedOver c' x' h').hom.app K := by
  subst he h h'
  refine (derivedCompIso_assoc _ _ _ _ (fun F ↦ ?_) K).symm
  have := sheafPullbackComp_assoc k c' c x F
  simpa using this

variable {V : CochainComplex (S.Sheaf (ModuleCat.{0} k)) ℤ}
  {V' : CochainComplex (S'.Sheaf (ModuleCat.{0} k)) ℤ}
  {V'' : CochainComplex (S''.Sheaf (ModuleCat.{0} k)) ℤ}

/-- A map out of the inverse image of a complex, in the derived category. -/
def derivedPull {c : S' ⟶ S} (p : inverseImage k c V ⟶ V') :
    (derivedPullback k c).obj (DerivedCategory.Q.obj V) ⟶ DerivedCategory.Q.obj V' :=
  (TopCat.Sheaf.pullback (ModuleCat.{0} k) c).mapDerivedCategoryFactors.hom.app V ≫
    DerivedCategory.Q.map p

/-- Maps out of inverse images along composites. -/
theorem derivedOver_comp_pull {c : S' ⟶ S} {c' : S'' ⟶ S'} {p : inverseImage k c V ⟶ V'}
    {p' : inverseImage k c' V' ⟶ V''} {r : inverseImage k (c' ≫ c) V ⟶ V''}
    (e : DerivedCategory.Q.map (((TopCat.Sheaf.pullback (ModuleCat.{0} k) c').mapHomologicalComplex
        (ComplexShape.up ℤ)).map p) ≫ DerivedCategory.Q.map p' =
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (sheafPullbackComp k c' c).hom
        (ComplexShape.up ℤ)).app V) ≫ DerivedCategory.Q.map r) :
    (derivedOver c' c rfl).hom.app (DerivedCategory.Q.obj V) ≫ derivedPull r =
      (derivedPullback k c').map (derivedPull p) ≫ derivedPull p' := by
  have h := derivedCompIso_hom_app (sheafPullbackComp k c' c ≪≫ eqToIso (congrArg _ rfl)) V
  have hn := (TopCat.Sheaf.pullback (ModuleCat.{0} k) c').mapDerivedCategoryFactors.hom.naturality p
  rw [derivedOver, h, derivedPull, derivedPull, derivedPull, Functor.map_comp]
  have hm : (Functor.mapHomologicalComplexCompIso (sheafPullbackComp k c' c ≪≫
      eqToIso (congrArg _ rfl)) (ComplexShape.up ℤ)).hom.app V =
        (NatTrans.mapHomologicalComplex (sheafPullbackComp k c' c).hom
          (ComplexShape.up ℤ)).app V :=
    HomologicalComplex.Hom.ext (funext fun n ↦ Category.comp_id _)
  have aux {C : Type _} [Category C] {X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : C} {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃}
      {m : X₃ ⟶ X₄} (i : X₅ ≅ X₄) {r : X₄ ⟶ X₆} {d : X₂ ⟶ X₇} {g : X₇ ⟶ X₈} {q : X₃ ⟶ X₈}
      {p : X₈ ⟶ X₆} (h₁ : d ≫ g = b ≫ q) (h₂ : q ≫ p = m ≫ r) :
      (a ≫ b ≫ m ≫ i.inv) ≫ i.hom ≫ r = (a ≫ d) ≫ g ≫ p := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h₁, h₂]
  exact aux ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (c' ≫ c)).mapDerivedCategoryFactors.app V) hn
    (e.trans (congrArg (fun m ↦ DerivedCategory.Q.map m ≫ _) hm.symm))

end Complexes

variable {n : ℕ} {L : LagrangianPair n}

namespace FamilyMap

variable {d d' d'' : ℕ} {F'' : LZeroChartFamily L d''} {F' : LZeroChartFamily L d'}
  {F : LZeroChartFamily L d} (g : FamilyMap F' F) (g' : FamilyMap F'' F') (k : Type) [CommRing k]

/-- The map of the critical points. -/
def criticalMap : TopCat.of F'.critical ⟶ TopCat.of F.critical :=
  restrictMap g.baseMap g.mapsTo_critical

/-- The map of the critical points is a map over the intersection of the two Lagrangians. -/
theorem criticalMap_toIntersection {X : TopCat.{0}} {j : X → L.ambient} (hj : IsIntersection L j) :
    g.criticalMap ≫ F.toIntersection hj = F'.toIntersection hj := by
  ext z : 1
  refine hj.isEmbedding.injective ?_
  rw [F'.apply_toIntersection hj z]
  exact (F.apply_toIntersection hj (g.criticalMap z)).trans (g.isAdmissibleAt z.1 z.2).zeroPt_eq

/-- Pull back of the vanishing cycles along an admissible map. -/
def vanishingCyclesPullback :
    inverseImage k g.criticalMap (F.vanishingCycles k) ⟶ F'.vanishingCycles k :=
  inverseImageShift (FurtherTheory.LagrangianFloer.vanishingCyclesPullback k g.baseMap g.cover
    (fun z ↦ g.potential_eq z.1 z.2) g.mapsTo_critical g.cover_fst' g.cover_injective) ((n : ℤ) - 1)

/-- Pull back of the vanishing cycles along a composite. -/
theorem Q_map_vanishingCyclesPullback_comp :
    DerivedCategory.Q.map ((inverseImageFunctor k g'.criticalMap).map
        (g.vanishingCyclesPullback k)) ≫ DerivedCategory.Q.map (g'.vanishingCyclesPullback k) =
      DerivedCategory.Q.map ((inverseImageComp g'.criticalMap g.criticalMap).hom.app _) ≫
        DerivedCategory.Q.map ((g.comp g').vanishingCyclesPullback k) :=
  Q_map_inverseImageShift_comp (FurtherTheory.LagrangianFloer.Q_map_vanishingCyclesPullback_comp
    (k := k) (hp := F.isDoubleCovering) (hp' := F'.isDoubleCovering) (hp'' := F''.isDoubleCovering)
    (hX := F.potentialMap_eq_zero) (hX' := F'.potentialMap_eq_zero)
    (hX'' := F''.potentialMap_eq_zero) (G := g.baseMap) (m := g.cover) (G' := g'.baseMap)
    (m' := g'.cover) (hf := fun z ↦ g.potential_eq z.1 z.2)
    (hG := g.mapsTo_critical) (hm := g.cover_fst') (hm' := g.cover_injective)
    (hf' := fun z ↦ g'.potential_eq z.1 z.2) (hG' := g'.mapsTo_critical)
    (hn := g'.cover_fst') (hn' := g'.cover_injective)
    (fun z ↦ (g.comp g').potential_eq z.1 z.2) (g.comp g').mapsTo_critical
    (g.comp g').cover_fst' (g.comp g').cover_injective) ((n : ℤ) - 1)

end FamilyMap

/-- The critical points of the families of `L₀`-charts, with the vanishing cycles. -/
def familyModels (k : Type) [CommRing k] {X : TopCat.{0}} {j : X → L.ambient}
    (hj : IsIntersection L j) : Models k X (ChartFamily L) where
  space F := TopCat.of F.family.critical
  map F := F.family.toIntersection hj
  obj F := DerivedCategory.Q.obj (F.family.vanishingCycles k)
  hom g := FamilyMap.criticalMap g
  hom_map g := FamilyMap.criticalMap_toIntersection g hj
  hom_comp _ _ := rfl
  iso g := derivedOver _ _ (FamilyMap.criticalMap_toIntersection g hj)
  comp f g := derivedOver (FamilyMap.criticalMap f) (FamilyMap.criticalMap g) rfl
  comp_iso _ _ K := derivedOver_assoc _ _ _ _ _ _ _ K
  pull g := derivedPull (FamilyMap.vanishingCyclesPullback g k)
  comp_pull f g := derivedOver_comp_pull (FamilyMap.Q_map_vanishingCyclesPullback_comp g f k)

end FamilyModels

/-!
### The functions of families of `L₀`-charts

The function of a family of `L₀`-charts is a function on a space, with a double cover and a subset,
and admissible maps of families are maps of such functions. Admissible maps restrict morphisms
equally if they induce the same map of vanishing cycles.

#### Main definitions

* `FurtherNotions.PerverseDescent.familyPotential`: the function of a family.
* `FurtherNotions.PerverseDescent.FamilyMap.potentialHom`: the map of functions.

#### Main results

* `FurtherNotions.PerverseDescent.restrict_eq_of_cyclesMap_eq`: maps that restrict morphisms equally.
-/

section FamilyPotential

open CategoryTheory
open FurtherTheory.LagrangianFloer FurtherNotions.PerverseFamilies TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {n : ℕ} {L : LagrangianPair n} {d d' d'' : ℕ}

/-- The function of a family of `L₀`-charts, with its double cover and its critical points. -/
def familyPotential (F : LZeroChartFamily L d) : Potential where
  carrier := F.base
  function := F.potentialMap
  isDoubleCovering := F.isDoubleCovering
  zeros := F.critical

/-- The map of functions of an admissible map of families. -/
def FamilyMap.potentialHom {F' : LZeroChartFamily L d'} {F : LZeroChartFamily L d}
    (g : FamilyMap F' F) : familyPotential F ⟶ familyPotential F' :=
  ⟨g.baseMap, g.cover, fun u ↦ g.potential_eq u.1 u.2, g.mapsTo_critical, g.cover_fst',
    g.cover_injective⟩

/-- Maps out of inverse images depend only on the morphism of the derived category, after a
shift. -/
theorem derivedPull_inverseImageShift_congr {k : Type} [CommRing k] {S S' X : TopCat.{0}}
    {x : S ⟶ X} {x' : S' ⟶ X} {V : CochainComplex (S.Sheaf (ModuleCat.{0} k)) ℤ}
    {V' : CochainComplex (S'.Sheaf (ModuleCat.{0} k)) ℤ} {c c' : S' ⟶ S} (hc : c ≫ x = x')
    (hc' : c' ≫ x = x') {p : inverseImage k c V ⟶ V'} {p' : inverseImage k c' V ⟶ V'}
    (h : c = c') (e : HEq (DerivedCategory.Q.map p) (DerivedCategory.Q.map p')) (a : ℤ)
    {K : SheafDerived k X} (α : (derivedPullback k x).obj K ⟶ DerivedCategory.Q.obj (V⟦a⟧)) :
    (derivedOver c x hc).inv.app K ≫ (derivedPullback k c).map α ≫
        derivedPull (inverseImageShift p a) =
      (derivedOver c' x hc').inv.app K ≫ (derivedPullback k c').map α ≫
        derivedPull (inverseImageShift p' a) := by
  subst h
  let σ : inverseImage k c (V⟦a⟧) ⟶ (inverseImage k c V)⟦a⟧ := (((TopCat.Sheaf.pullback
    (ModuleCat.{0} k) c).mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso a).hom.app V
  have h (p : inverseImage k c V ⟶ V') : DerivedCategory.Q.map (inverseImageShift p a) =
      DerivedCategory.Q.map σ ≫ derivedShift (DerivedCategory.Q.map p) a := by
    rw [derivedShift_map, ← DerivedCategory.Q.map_comp]
    rfl
  have h' : derivedPull (inverseImageShift p a) = derivedPull (inverseImageShift p' a) :=
    congrArg ((TopCat.Sheaf.pullback (ModuleCat.{0} k) c).mapDerivedCategoryFactors.hom.app _ ≫ ·)
      ((h p).trans ((congrArg (DerivedCategory.Q.map σ ≫ derivedShift · a) (eq_of_heq e)).trans
        (h p').symm))
  rw [h']

/-- **Admissible maps restrict morphisms equally** if they induce the same map of vanishing
cycles. -/
theorem restrict_eq_of_cyclesMap_eq (k : Type) [CommRing k] {X : TopCat.{0}} {j : X → L.ambient}
    (hj : IsIntersection L j) {F' F : ChartFamily L} {g g' : F' ⟶ F}
    (h : Potential.cyclesMap k (FamilyMap.potentialHom g) =
      Potential.cyclesMap k (FamilyMap.potentialHom g')) {K : SheafDerived k X}
    (α : (familyModels k hj).Maps K F) :
    (familyModels k hj).restrict g α = (familyModels k hj).restrict g' α :=
  derivedPull_inverseImageShift_congr (FamilyMap.criticalMap_toIntersection g hj)
    (FamilyMap.criticalMap_toIntersection g' hj) (congrArg SpaceComplex.Hom.base h)
    (SpaceComplex.Hom.ext_iff.1 h).2 _ α

end FamilyPotential

/-!
### Restrictions of families of `L₀`-charts

A family of `L₀`-charts can be restricted to an open set of parameters and coordinates. The
inclusions of these restrictions are open immersions of models, and admissible maps can be lifted to
them.
-/

section FamilyRestrict

open CategoryTheory Bundle TopologicalSpace Topology Set Filter
open FurtherTheory.LagrangianFloer
open scoped Manifold ContDiff

variable {n : ℕ} {L : LagrangianPair n} {d d' : ℕ}

/-- The part of a chart over an open set of coordinates. -/
def restrictChart (c : LZeroChart L) (N : Opens (Coord n)) : LZeroChart L where
  iso := (c.iso.symm.restrOpen {a | a.1 ∈ N} (N.isOpen.preimage continuous_fst)).symm
  potential := c.potential
  iso_mem_maximalAtlas := by
    set e := (c.iso.symm.restrOpen {a | a.1 ∈ N} (N.isOpen.preimage continuous_fst)).symm
    have h : e.source = (c.iso.restr e.source).source := by
      rw [c.iso.restr_source' _ e.open_source]
      exact (Set.inter_eq_right.2 fun _ hx => hx.1).symm
    have h' : e ≈ c.iso.restr e.source := ⟨h, fun _ _ => rfl⟩
    exact StructureGroupoid.mem_maximalAtlas_of_eqOnSource h'
      (restr_mem_maximalAtlas _ c.iso_mem_maximalAtlas e.open_source)
  iso_form_eq x hx := c.iso_form_eq x hx.1
  iso_zero_mem a ha := ⟨c.iso_zero_mem a ha.1, ha.2⟩
  iso_analyticOn q hq := c.iso_analyticOn q hq.1
  iso_graph_mem q hq := ⟨c.iso_graph_mem q hq.1, hq.2⟩
  iso_mem_fst_iff x hx := c.iso_mem_fst_iff x hx.1
  iso_mem_snd_iff x hx := c.iso_mem_snd_iff x hx.1

/-- The target of a part of a chart consists of the points of the target of the chart whose first
coordinates lie in the open set. -/
theorem mem_target_restrictChart {c : LZeroChart L} {N : Opens (Coord n)} {a : Coord n × Coord n} :
    a ∈ (restrictChart c N).toChart.target ↔ a ∈ c.toChart.target ∧ a.1 ∈ N :=
  and_right_comm

/-- The source of a part of a chart consists of the points of the source of the chart whose first
coordinates lie in the open set. -/
theorem mem_source_restrictChart {c : LZeroChart L} {N : Opens (Coord n)} {x : L.ambient} :
    x ∈ (restrictChart c N).toChart.source ↔ x ∈ c.toChart.source ∧ (c.toChart x).1 ∈ N :=
  and_right_comm

/-- A part of a chart is a restriction of it. -/
theorem isRestriction_restrictChart (c : LZeroChart L) (N : Opens (Coord n)) :
    (restrictChart c N).IsRestriction c :=
  ⟨fun _ hx ↦ (mem_source_restrictChart.1 hx).1, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The part of a family over an open set of parameters and coordinates. -/
def restrictFamily (F : LZeroChartFamily L d) (N : Opens (Coord d × Coord n)) :
    LZeroChartFamily L d :=
  ⟨fun t ↦ restrictChart (F.chart t) ⟨{q | (t, q) ∈ N}, N.isOpen.preimage (by fun_prop)⟩, by
    have h : {x : Coord d × Coord n × Coord n | x.2 ∈ (restrictChart (F.chart x.1)
        ⟨{q | (x.1, q) ∈ N}, N.isOpen.preimage (by fun_prop)⟩).toChart.target} =
          {x | x.2 ∈ (F.chart x.1).toChart.target} ∩ {x | (x.1, x.2.1) ∈ N} :=
      Set.ext fun x ↦ mem_target_restrictChart
    refine ⟨h ▸ F.isOpen_target.inter (N.isOpen.preimage (by fun_prop)),
      F.contMDiffOn_symm.mono (h ▸ inter_subset_left), F.analyticOn_potential.mono fun z hz ↦ ?_⟩
    exact (mem_target_restrictChart.1 hz).1⟩

section Restrict

variable {F' : LZeroChartFamily L d'} {F : LZeroChartFamily L d} {N : Opens (Coord d × Coord n)}

/-- The base of a part of a family is the intersection of the base with the open set. -/
theorem mem_base_restrictFamily {u : Coord d × Coord n} :
    u ∈ (restrictFamily F N).base ↔ u ∈ F.base ∧ u ∈ N :=
  mem_target_restrictChart

variable (F N) in
/-- The inclusion of a restriction. -/
def restrictHom : (restrictFamily F N).Hom F :=
  ⟨id, fun _ _ ↦ analyticAt_id, fun _ ↦ isRestriction_restrictChart _ _⟩

/-- The determinants of two families agree along a change of parameters. -/
theorem zeroDet_baseMap (g : F'.Hom F) (z : F'.base) : zeroDet F (g.baseMap z) = zeroDet F' z := by
  refine congrArg ContinuousLinearMap.det (pointDeriv_eq rfl ?_)
  have ho : {q : Coord n | (z.1.1, q) ∈ F'.base} ∈ 𝓝 z.1.2 :=
    (F'.base.isOpen.preimage (by fun_prop)).mem_nhds z.2
  filter_upwards [ho] with q hq
  exact (F.extend_apply F.zeroPoint (g.baseMap z) (g.baseMap ⟨_, hq⟩)).trans
    ((g.zeroPoint_baseMap ⟨_, hq⟩).trans (F'.extend_apply F'.zeroPoint z ⟨_, hq⟩).symm)

/-- Over its source a part of a chart has the roots of the chart. -/
theorem isRoot_restrictChart {c : LZeroChart L} {N : Opens (Coord n)}
    {ϑ : TotalSpace (ℂ →L[ℂ] ℂ) (spinHom L)}
    (h₀ : ϑ.proj.1.1 ∈ (restrictChart c N).toChart.source)
    (h₁ : ϑ.proj.2.1 ∈ (restrictChart c N).toChart.source) (h : c.IsRoot ϑ) :
    (restrictChart c N).IsRoot ϑ := fun s v w hvw ↦ h s v w fun i ↦ by
  have hr := isRestriction_restrictChart c N
  rw [← hr.projectionDeriv_eq h₀, ← hr.projectionDeriv_eq h₁, hvw]

/-- A point of the double cover over the base of a part of a family lies over the two points of the
part and is a root for it. -/
theorem mem_rootCover_restrictFamily {p : F.rootCover}
    (hp : (p.1.1 : Coord d × Coord n) ∈ (restrictFamily F N).base) :
    p.1.2.proj = ((restrictFamily F N).zeroPoint ⟨_, hp⟩, (restrictFamily F N).graphPoint ⟨_, hp⟩) ∧
      ((restrictFamily F N).chart p.1.1.1.1).IsRoot p.1.2 := by
  have h := p.2.1.trans (congrArg₂ Prod.mk ((restrictHom F N).zeroPoint_baseMap ⟨_, hp⟩)
    ((restrictHom F N).graphPoint_baseMap ⟨_, hp⟩))
  refine ⟨h, isRoot_restrictChart ?_ ?_ p.2.2⟩
  · rw [h]
    exact ((restrictFamily F N).chart _).toChart.map_target hp
  · rw [h]
    exact ((restrictFamily F N).chart _).toChart.map_target
      (((restrictFamily F N).chart _).graph_mem _ hp)

variable (F N) in
/-- The double cover of a restriction is the restriction of the double cover. -/
def liftRoot : C({p : F.rootCover // (p.1.1 : Coord d × Coord n) ∈ N},
    (restrictFamily F N).rootCover) where
  toFun p :=
    ⟨(⟨p.1.1.1, mem_base_restrictFamily.2 ⟨p.1.1.1.2, p.2⟩⟩, p.1.1.2),
      mem_rootCover_restrictFamily _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _ <;> fun_prop

/-- A map of families with values over an open set is a map to the restriction. -/
def FamilyMap.lift (g : FamilyMap F' F) (h : MapsTo g.fn F'.base N) :
    FamilyMap F' (restrictFamily F N) where
  fn := g.fn
  cover := (liftRoot F N).comp ⟨fun p ↦ ⟨g.cover p, g.cover_fst p ▸ h p.1.1.2⟩,
    g.cover.continuous.subtype_mk _⟩
  continuousOn := g.continuousOn
  mapsTo u hu := mem_base_restrictFamily.2 ⟨g.mapsTo hu, h hu⟩
  potential_eq := g.potential_eq
  cover_fst := g.cover_fst
  cover_injective p q hpq e := g.cover_injective p q hpq
    (congrArg (restrictHom F N).rootMap e)
  isAdmissibleAt z hz :=
    have h := g.isAdmissibleAt z hz
    ⟨h.exists_param, h.analyticAt, h.isUnit, h.zeroPt_eq, h.isMultiple⟩
  cover_snd p hp := by
    refine (g.cover_snd p hp).trans ?_
    rw [← zeroDet_baseMap (restrictHom F N)]
    rfl

end Restrict

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

/-- A quasi-isomorphism out of an inverse image is invertible in the derived category. -/
theorem isIso_derivedPull {k : Type} [Ring k] {S S' : TopCat.{0}} {c : S' ⟶ S}
    {V : CochainComplex (S.Sheaf (ModuleCat.{0} k)) ℤ}
    {V' : CochainComplex (S'.Sheaf (ModuleCat.{0} k)) ℤ} (p : inverseImage k c V ⟶ V')
    [QuasiIso p] : IsIso (derivedPull p) :=
  .comp_isIso' inferInstance ((DerivedCategory.isIso_Q_map_iff_quasiIso _ p).2 inferInstance)

namespace ChartFamily

/-- The part of a family over an open set of parameters and coordinates. -/
def restrict (m : ChartFamily L) (N : Opens (Coord m.dim × Coord n)) : ChartFamily L :=
  ⟨m.dim, restrictFamily m.family N⟩

/-- The inclusion of a part of a family. -/
def inclusion (m : ChartFamily L) (N : Opens (Coord m.dim × Coord n)) : m.restrict N ⟶ m :=
  FamilyMap.ofHom (restrictHom m.family N)

/-- The inclusions of the parts of families over open subsets. -/
inductive IsInclusion : MorphismProperty (ChartFamily L)
  | mk (m : ChartFamily L) (N : Opens (Coord m.dim × Coord n)) : IsInclusion (m.inclusion N)

variable {l m : ChartFamily L} {N : Opens (Coord m.dim × Coord n)}

/-- The inclusion of a part of a family is an open embedding of the bases. -/
theorem isOpenEmbedding_baseMap (m : ChartFamily L) (N : Opens (Coord m.dim × Coord n)) :
    IsOpenEmbedding (FamilyMap.baseMap (m.inclusion N)) :=
  .of_comp _ m.family.base.isOpenEmbedding' (m.restrict N).family.base.isOpenEmbedding'

/-- The critical points of a part of a family are the critical points in the open set. -/
theorem mem_range_criticalMap {s : m.family.critical} :
    s ∈ range (FamilyMap.criticalMap (m.inclusion N)) ↔ s.1.1 ∈ N := by
  refine ⟨?_, fun h ↦ ⟨⟨⟨s.1.1, mem_base_restrictFamily.2 ⟨s.1.2, h⟩⟩, s.2⟩, rfl⟩⟩
  rintro ⟨z, rfl⟩
  exact (mem_base_restrictFamily.1 z.1.2).2

/-- The inclusion of a part of a family is an open embedding of the critical points. -/
theorem isOpenEmbedding_criticalMap :
    IsOpenEmbedding (FamilyMap.criticalMap (m.inclusion N)) where
  toIsEmbedding := .of_comp (FamilyMap.criticalMap _).hom.continuous continuous_subtype_val
    ((isOpenEmbedding_baseMap m N).isEmbedding.comp .subtypeVal)
  isOpen_range := by
    have h : range (FamilyMap.criticalMap (m.inclusion N)) = {s | s.1.1 ∈ N} :=
      Set.ext fun _ ↦ mem_range_criticalMap
    exact h ▸ N.isOpen.preimage (continuous_subtype_val.comp continuous_subtype_val)

/-- Maps can be lifted to parts of families. -/
theorem exists_lift {o : ChartFamily L} {a : o ⟶ m} (g : l ⟶ m) {s : l.family.critical}
    (ha : IsInclusion a)
    (hs : FamilyMap.criticalMap g s ∈ range (FamilyMap.criticalMap a)) :
    ∃ (N : Opens (Coord l.dim × Coord n)) (g' : l.restrict N ⟶ o), s.1.1 ∈ N ∧
      l.inclusion N ≫ g = g' ≫ a := by
  obtain ⟨m, N⟩ := ha
  let N' : Opens (Coord l.dim × Coord n) :=
    ⟨l.family.base ∩ FamilyMap.fn g ⁻¹' N,
      (FamilyMap.continuousOn g).isOpen_inter_preimage l.family.base.isOpen N.isOpen⟩
  exact ⟨N', FamilyMap.lift (l.inclusion N' ≫ g) fun u hu ↦
    (mem_base_restrictFamily.1 hu).2.2, ⟨s.1.2, mem_range_criticalMap.1 hs⟩, rfl⟩

variable (k : Type) [CommRing k] {X : TopCat.{0}} {j : X → L.ambient} (hj : IsIntersection L j)

/-- The inclusions of the parts of families are open immersions. -/
theorem isOpenImmersion_inclusion :
    (familyModels k hj).IsOpenImmersion (m.inclusion N) where
  isOpenEmbedding := isOpenEmbedding_criticalMap
  isIso_pull := by
    have := quasiIso_vanishingCyclesPullback (k := k) (hp := m.family.isDoubleCovering)
      (hp' := (m.restrict N).family.isDoubleCovering) (hX := m.family.potentialMap_eq_zero)
      (hX' := (m.restrict N).family.potentialMap_eq_zero) (FamilyMap.baseMap (m.inclusion N))
      (FamilyMap.cover (m.inclusion N)) (fun z ↦ FamilyMap.potential_eq (m.inclusion N) z.1 z.2)
      (FamilyMap.mapsTo_critical (m.inclusion N)) (FamilyMap.cover_fst' (m.inclusion N))
      (FamilyMap.cover_injective (m.inclusion N)) (isOpenEmbedding_baseMap m N)
    have : QuasiIso (FamilyMap.vanishingCyclesPullback (m.inclusion N) k) :=
      quasiIso_inverseImageShift _ _
    exact isIso_derivedPull _

end ChartFamily

end FamilyRestrict

end FurtherNotions.PerverseDescent

end
