/-
The perverse sheaf of a pair of complex Lagrangians exists and is unique.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ExistsChart
import Canon.Lemmas.FurtherTheory.LagrangianFloer.PerverseInvariance
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SingleChart
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.FurtherNotions.ChartMonodromy.GradientComparison
import Canon.Lemmas.FurtherNotions.PerverseDescent.ChartGerms
import Canon.Lemmas.FurtherNotions.PerverseDescent.Descent
import Canon.Lemmas.FurtherNotions.PerverseDescent.FamilyModels
import Canon.Lemmas.FurtherNotions.PerverseDescent.GermCover
import Canon.Lemmas.FurtherNotions.PerverseFamilies.Homotopy
import Canon.Lemmas.FurtherNotions.PerverseFamilies.Uniqueness
import Canon.Lemmas.FurtherNotions.VanishingExt.Charts

/-!
# The perverse sheaf of a pair of complex Lagrangians

The vanishing cycles of the functions of `L₀`-charts, twisted by their double covers, are glued by
descent to an object of the derived category of sheaves on the intersection of two complex
Lagrangians.  This object is the perverse sheaf of the pair, and every perverse sheaf of the pair is
isomorphic to it.

## Main results

* `FurtherNotions.PerverseDescent.exists_isPerverseSheafOfPair`: the glued sheaf.
* `FurtherNotions.PerverseDescent.nonempty_iso`: any two perverse sheaves of a pair are isomorphic.
* `FurtherNotions.PerverseDescent.exists_isCompatible_familyMap`: naturality for admissible maps.
* `FurtherNotions.PerverseDescent.exists_forall_isPerverseSheafOfPair_iff`: a complex is the perverse
  sheaf of the pair exactly if it is isomorphic to the glued sheaf.
-/

noncomputable section

namespace FurtherNotions.PerverseDescent

/-!
### Admissible maps to a chart

An admissible map from a family of `L₀`-charts to a single chart is a submersion near the critical
points. So the vanishing cycles of the family are the inverse images of those of the chart.

#### Main results

* `FurtherNotions.PerverseDescent.isIso_pull`: the pull back to a family is an isomorphism.
-/

section FamilySubmersion

open CategoryTheory TopologicalSpace Topology
open FurtherTheory.LagrangianFloer FurtherNotions.PerverseFamilies
open scoped Manifold ContDiff

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {n d : ℕ} {L : LagrangianPair n}

/-- An admissible map to a single chart is a submersion. -/
theorem IsAdmissibleAt.range_fderiv {F' : LZeroChartFamily L d} {F : LZeroChartFamily L 0}
    {fn : Coord d × Coord n → Coord 0 × Coord n} {z : Coord d × Coord n}
    (h : IsAdmissibleAt F' F fn z) : (fderiv ℂ fn z).range = ⊤ := by
  refine LinearMap.range_eq_top.2 fun w ↦ ?_
  obtain ⟨u, hu⟩ := h.isUnit
  refine ⟨(0, (↑u⁻¹ : Coord n →L[ℂ] Coord n) w.2), Prod.ext (Subsingleton.elim _ _) ?_⟩
  have e : fibreDeriv (fun u ↦ (fn u).2) z ((↑u⁻¹ : Coord n →L[ℂ] Coord n) w.2) = w.2 := by
    rw [← hu, ← mul_apply_eq_comp, u.mul_inv, one_apply_eq_self]
  rw [fibreDeriv, h.analyticAt_fn.differentiableAt.hasFDerivAt.snd.fderiv] at e
  exact e

/-- The vanishing cycles of a family are the inverse images of those of a chart to which it has an
admissible map. -/
theorem quasiIso_vanishingCyclesPullback (k : Type) [CommRing k] {F' : LZeroChartFamily L d}
    {F : LZeroChartFamily L 0} (g : FamilyMap F' F) : QuasiIso (g.vanishingCyclesPullback k) :=
  have h : SpaceComplex.IsCartesian (Potential.cyclesMap k g.potentialHom) :=
    Potential.isCartesian_of_hasStrictFDerivAt k F.base.isOpen.isOpenEmbedding_subtypeVal
      F'.base.isOpen.isOpenEmbedding_subtypeVal F.potentialMap.contMDiff.continuous g.potentialHom
      fun x hx ↦ ⟨g.fn, _, (g.isAdmissibleAt x hx).analyticAt_fn.hasStrictFDerivAt,
        (g.isAdmissibleAt x hx).range_fderiv, Filter.Eventually.of_forall fun _ ↦ rfl⟩
  have : QuasiIso (FurtherTheory.LagrangianFloer.vanishingCyclesPullback k
      (hX := F.potentialMap_eq_zero) (hX' := F'.potentialMap_eq_zero) (hp := F.isDoubleCovering)
      (hp' := F'.isDoubleCovering) g.baseMap g.cover (fun z ↦ g.potential_eq z.1 z.2)
      g.mapsTo_critical g.cover_fst' g.cover_injective) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 h
  quasiIso_inverseImageShift _ _

/-- **Admissible maps to a chart** induce isomorphisms from the inverse images of its vanishing
cycles. -/
theorem isIso_pull (k : Type) [CommRing k] {X : TopCat.{0}} {j : X → L.ambient}
    (hj : IsIntersection L j) {F : ChartFamily L} {c : LZeroChart L} (g : F ⟶ ⟨0, c.toFamily⟩) :
    IsIso ((familyModels k hj).pull g) :=
  have h := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (quasiIso_vanishingCyclesPullback k g)
  ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (FamilyMap.criticalMap g)).mapDerivedCategoryFactors.app
    _ ≪≫ @asIso _ _ _ _ _ h).isIso_hom

end FamilySubmersion

/-!
### Admissible maps to a chart agree near the critical points

Two admissible maps from a family of `L₀`-charts to one chart induce the same map of vanishing
cycles near each critical point: they differ along the gradient of the function, and their maps of
double covers differ by the quotient of their determinants.

#### Main results

* `FurtherNotions.PerverseDescent.exists_cyclesMap_eq`: the maps of vanishing cycles agree.
* `FurtherNotions.PerverseDescent.exists_restrict_eq`: the restrictions of morphisms agree.
-/

section FamilyAgreement

open Bundle CategoryTheory TopologicalSpace Topology Set Filter Matrix
open FurtherTheory.LagrangianFloer FurtherNotions.PerverseFamilies TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {n d : ℕ} {L : LagrangianPair n} {F : LZeroChartFamily L d} {c : LZeroChart L}

/-- The homomorphisms in the double cover of a family are not zero. -/
theorem snd_ne_zero (p : F.rootCover) : p.1.2.snd ≠ 0 := by
  obtain ⟨⟨z, x, ϑ⟩, hx, hϑ⟩ := p
  obtain rfl : x = (F.zeroPoint z, F.graphPoint z) := hx
  obtain ⟨W, s₀, s₁, -, hz, h⟩ := F.exists_isFrame z
  rintro (h0 : ϑ = 0)
  subst h0
  have h₁ := h.rootAt_apply (p := ⟨(z, ⟨_, 0⟩), rfl, hϑ⟩) hz
  have h₂ := h.rootCoord_sq (p := ⟨(z, ⟨_, 0⟩), rfl, hϑ⟩) hz
  rw [(smul_eq_zero.1 h₁.symm).resolve_right (h.ne_zero₁ z hz)] at h₂
  exact h.squareRatio_ne_zero hz (h₂.symm.trans (zero_pow two_ne_zero))

/-- Two admissible maps to a chart differ by an analytic multiple of the derivative. -/
theorem isMultiple_snd_sub (g₀ g₁ : FamilyMap F c.toFamily) {z : F.base} (hz : z ∈ F.critical) :
    IsMultiple (fun u ↦ (g₁.fn u).2 - (g₀.fn u).2) (fibreDeriv F.potential) z.1 := by
  let χ := chartAt (Coord n × Coord n) (zeroPt F z)
  let κ : Coord n × Coord n → Coord n := fun a ↦ (c.toChart (χ.symm a)).1
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Coord n × Coord n) ω L.ambient :=
    IsManifold.chart_mem_maximalAtlas _
  have hs : zeroPt F z ∈ χ.source := mem_chart_source _ _
  have hP (g : FamilyMap F c.toFamily) : AnalyticAt ℂ (fun u ↦ χ (zeroPt c.toFamily (g.fn u))) z ∧
      ∀ᶠ u in 𝓝 z.1, κ (χ (zeroPt c.toFamily (g.fn u))) = (g.fn u).2 := by
    have h := g.isAdmissibleAt z hz
    have hw : zeroPt c.toFamily (g.baseMap z) = zeroPt F z := h.zeroPt_eq
    refine ⟨(analyticAt_chartAt_zeroPt hw).comp (f := g.fn) h.analyticAt_fn, ?_⟩
    have h₁ : ContinuousAt (fun u ↦ zeroPt c.toFamily (g.fn u)) z.1 :=
      (contMDiffAt_zeroPt (g.baseMap z)).continuousAt.comp (f := g.fn) h.analyticAt_fn.continuousAt
    filter_upwards [F.base.isOpen.mem_nhds z.2,
      h₁.preimage_mem_nhds (χ.open_source.mem_nhds (hw.symm ▸ hs))] with u hu hu'
    exact (congrArg (fun y ↦ (c.toChart y).1) (χ.left_inv hu')).trans
      (congrArg Prod.fst (c.toChart.right_inv (g.mapsTo hu)))
  have hκ : AnalyticAt ℂ κ (χ (zeroPt F z)) := by
    have h₁ : χ.symm (χ (zeroPt F z)) ∈ c.toChart.source := by
      rw [χ.left_inv hs, ← (g₀.isAdmissibleAt z hz).zeroPt_eq]
      exact c.toChart.map_target (g₀.mapsTo z.2)
    exact analyticAt_fst.comp (((contMDiffAt_of_mem_maximalAtlas c.mem_maximalAtlas h₁).comp _
      (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hs))).contDiffAt.analyticAt)
  have h₀ := g₀.isAdmissibleAt z hz
  have h₁ := g₁.isAdmissibleAt z hz
  obtain ⟨A₀, hA₀, e₀⟩ := h₀.isMultiple
  obtain ⟨A₁, hA₁, e₁⟩ := h₁.isMultiple
  refine (IsMultiple.comp_sub (κ := κ) ⟨A₁ - A₀, hA₁.sub hA₀, ?_⟩ (h₀.zeroPt_eq.symm ▸ hκ)
    (hP g₀).1 (hP g₁).1 (congrArg χ (h₁.zeroPt_eq.trans h₀.zeroPt_eq.symm))).congr ?_ .rfl
  · filter_upwards [e₀, e₁] with u h₂ h₃
    rw [Pi.sub_apply, _root_.sub_apply, ← h₂, ← h₃, sub_sub_sub_cancel_right]
  · filter_upwards [(hP g₀).2, (hP g₁).2] with u h₂ h₃
    rw [h₂, h₃]

/-- The derivative in the direction of the coordinates, for a fixed parameter. -/
theorem fderiv_slice {ψ : Coord d × Coord n → Coord n} {u : Coord d × Coord n}
    (hψ : AnalyticAt ℂ ψ u) : fderiv ℂ (fun q ↦ ψ (u.1, q)) u.2 = fibreDeriv ψ u :=
  (hψ.differentiableAt.hasFDerivAt.comp u.2 (hasFDerivAt_prodMk_right u.1 u.2)).fderiv

variable (g₀ g₁ : FamilyMap F c.toFamily) {z : F.base} (hz : z ∈ F.critical)
include hz

/-- Admissible maps to a chart agree at the critical points. -/
theorem fn_eq : g₁.fn z = g₀.fn z := by
  refine Prod.ext (Subsingleton.elim _ _) (congrArg Prod.fst (c.toChart.symm.injOn
    (g₁.mapsTo z.2) (g₀.mapsTo z.2) ?_))
  exact (g₁.isAdmissibleAt z hz).zeroPt_eq.trans (g₀.isAdmissibleAt z hz).zeroPt_eq.symm

/-- The maps of double covers of admissible maps to a chart agree over a critical point if their
determinants do, and differ by the exchange of the sheets otherwise. -/
theorem cover_eq {p : F.rootCover} (hp : p.1.1 = z) : g₁.cover p =
    if (fibreDeriv (fun u ↦ (g₁.fn u).2) z.1).det = (fibreDeriv (fun u ↦ (g₀.fn u).2) z.1).det
      then g₀.cover p else c.toFamily.isDoubleCovering.sheetSwap (g₀.cover p) := by
  subst hp
  have hb : (g₁.cover p).1.1 = (g₀.cover p).1.1 :=
    Subtype.ext ((g₁.cover_fst p).trans ((fn_eq g₀ g₁ hz).trans (g₀.cover_fst p).symm))
  have h₀ := g₀.cover_snd p hz
  have h₁ := g₁.cover_snd p hz
  rw [hb] at h₁
  split_ifs with h
  · rw [h, ← h₀] at h₁
    exact Subtype.ext (Prod.ext hb h₁)
  · refine Set.eq_of_ne_of_ncard_preimage_eq_two c.toFamily.isDoubleCovering.2 (y := g₀.cover p)
      (fun e ↦ h ?_) hb (c.toFamily.isDoubleCovering.otherPoint_ne _)
      (c.toFamily.isDoubleCovering.apply_otherPoint _)
    rw [e, h₀] at h₁
    exact (mul_left_cancel₀ (zeroDet_ne_zero _ _) ((div_left_inj' (zeroDet_ne_zero F _)).1
      (smul_left_injective ℂ (snd_ne_zero p) (TotalSpace.mk_inj.1 h₁)))).symm

/-- **Admissible maps to a chart** induce the same map of vanishing cycles near each critical
point. -/
theorem exists_cyclesMap_eq (k : Type) [CommRing k] : ∃ O ∈ 𝓝 z, ∀ (C : Potential)
    (r : familyPotential F ⟶ C), (∀ u, r.map u ∈ O) → Potential.cyclesMap k (g₀.potentialHom ≫ r) =
      Potential.cyclesMap k (g₁.potentialHom ≫ r) := by
  have h₀ := g₀.isAdmissibleAt z hz
  have h₁ := g₁.isAdmissibleAt z hz
  obtain ⟨C, hC, h⟩ := (isMultiple_snd_sub g₀ g₁ hz).exists_mulVec
  let e : OpenPartialHomeomorph F.base (Coord d × Coord n) :=
    F.base.openPartialHomeomorphSubtypeCoe ⟨z⟩
  let e' : OpenPartialHomeomorph c.toFamily.base (Coord n) :=
    (c.toFamily.base.openPartialHomeomorphSubtypeCoe ⟨g₀.baseMap z⟩).transHomeomorph
      (Homeomorph.uniqueProd (Coord 0) (Coord n))
  refine ChartMonodromy.exists_cyclesMap_eq_of_gradient k (A := familyPotential c.toFamily)
    (B := familyPotential F) (x := z) hz (e := e) (c := e') (mem_univ z) (F := F.potential)
    (f := c.potential) (.of_forall fun u ↦ rfl) (.of_forall fun u hu ↦
      ⟨F.potentialMap_eq_zero u hu, (PerverseFamilies.gradient_potential u.2).trans hu⟩)
    (mem_univ _) (mem_univ _)
    (c.analyticOn_potential _ (g₀.mapsTo z.2)) (.of_forall fun u ↦ rfl)
    (ψ₀ := fun u ↦ (g₀.fn u).2) (ψ₁ := fun u ↦ (g₁.fn u).2) h₀.analyticAt ?_
    (.of_forall fun u ↦ rfl) (.of_forall fun u ↦ rfl) hC (h.mono fun u hu ↦ ?_) fun p hp ↦ ?_
  · have h₂ : fderiv ℂ (fun q ↦ (g₀.fn (z.1.1, q)).2) z.1.2 = _ := fderiv_slice h₀.analyticAt
    exact h₂ ▸ ((LinearMap.isUnit_iff_isUnit_det _).1
      (h₀.isUnit.map ContinuousLinearMap.toLinearMapRingHom)).ne_zero
  · exact eq_add_of_sub_eq' hu
  · have h₂ := cover_eq g₀ g₁ hz hp
    rw [← fderiv_slice h₁.analyticAt, ← fderiv_slice h₀.analyticAt] at h₂
    exact h₂

omit hz in
/-- **Admissible maps to a chart** restrict morphisms equally near each critical point. -/
theorem exists_restrict_eq (k : Type) [CommRing k] {X : TopCat.{0}} {j : X → L.ambient}
    (hj : IsIntersection L j) {m : ChartFamily L} (g g' : m ⟶ ⟨0, c.toFamily⟩)
    (s : m.family.critical) : ∃ (l : ChartFamily L) (a : l ⟶ m), ChartFamily.IsInclusion a ∧
      s ∈ range ((familyModels k hj).hom a) ∧ ∀ (K : SheafDerived k X)
        (α : (familyModels k hj).Maps K ⟨0, c.toFamily⟩),
          (familyModels k hj).restrict (a ≫ g) α = (familyModels k hj).restrict (a ≫ g') α := by
  obtain ⟨O, hO, h⟩ := exists_cyclesMap_eq g g' s.2 k
  obtain ⟨V, hVO, hV, hsV⟩ := mem_nhds_iff.1 hO
  let N : Opens (Coord m.dim × Coord n) :=
    ⟨Subtype.val '' V, m.family.base.isOpen.isOpenMap_subtype_val V hV⟩
  refine ⟨_, m.inclusion N, .mk m N, ChartFamily.mem_range_criticalMap.2 ⟨_, hsV, rfl⟩,
    fun K α ↦ restrict_eq_of_cyclesMap_eq k hj (h _ (FamilyMap.potentialHom (m.inclusion N))
      fun u ↦ ?_) α⟩
  obtain ⟨v, hv, e⟩ := (mem_base_restrictFamily.1 u.2).2
  have e' : v = FamilyMap.baseMap (m.inclusion N) u := Subtype.ext e
  exact hVO (e' ▸ hv)

end FamilyAgreement

/-!
### The intersection of two complex Lagrangians is covered by charts

The vanishing cycles of families of `L₀`-charts are models of a sheaf on the intersection, which is
covered by the models of single charts.
-/

section ChartCover

open TopologicalSpace Topology Set
open FurtherTheory.LagrangianFloer FurtherNotions.PerverseFamilies

attribute [local instance] HasDerivedCategory.standard

variable {n : ℕ} {L : LagrangianPair n} (k : Type) [CommRing k] {X : TopCat.{0}}
  {j : X → L.ambient} (hj : IsIntersection L j)

/-- **The charts cover the intersection** of two complex Lagrangians, as models of a sheaf. -/
theorem isCovered_familyModels :
    (familyModels k hj).IsCovered ChartFamily.IsInclusion
      fun c : LZeroChart L ↦ ⟨0, c.toFamily⟩ where
  isOpenEmbedding c := isOpenEmbedding_toIntersection hj c
  exists_mem x := by
    obtain ⟨h₀, h₁⟩ : j x ∈ L.fst.carrier ∩ L.snd.carrier := hj.range_eq ▸ mem_range_self x
    obtain ⟨c, hc⟩ := exists_LZeroChart L h₀ h₁
    exact ⟨c, c.exists_toIntersection_eq hj hc⟩
  isIso_pull g := isIso_pull k hj g
  isOpenImmersion a ha := by
    obtain ⟨m, N⟩ := ha
    exact ChartFamily.isOpenImmersion_inclusion k hj
  exists_lift g s ha hs := by
    obtain ⟨N, g', hN, e⟩ := ChartFamily.exists_lift g ha hs
    exact ⟨_, _, g', .mk _ N, ChartFamily.mem_range_criticalMap.2 hN, e⟩
  exists_hom {m c s} hs := by
    have hc : zeroPt m.family s.1 ∈ c.toChart.source :=
      (m.family.apply_toIntersection hj s).subst (motive := (· ∈ c.toChart.source))
        ((range_toIntersection hj c).subset hs)
    obtain ⟨ψ, A, hψ, hA, -, h⟩ := exists_germ s.2 hc
    obtain ⟨N, hN, ⟨g⟩⟩ := exists_familyMap_of_germ hc s.2 hψ hA (h.mono fun _ h ↦ h.1)
      (h.mono fun _ h ↦ h.2)
    exact ⟨_, m.inclusion N, .mk m N, ChartFamily.mem_range_criticalMap.2 hN, ⟨g⟩⟩
  exists_restrict_eq g g' s := exists_restrict_eq k hj g g' s

end ChartCover

/-!
### Existence of the perverse sheaf of a pair

The vanishing cycles of all families of `L₀`-charts descend to one complex on the intersection of
the two Lagrangians.
-/

section Existence

open CategoryTheory Limits Pretriangulated TopologicalSpace Topology Set
open FurtherTheory.LagrangianFloer StatementNotions.WebsterWilliamson TopCat.Sheaf.Microlocal
open FurtherNotions.VanishingExt
open scoped Manifold ContDiff

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

/-- An object is cohomologically bounded below by a number if its stalks are. -/
theorem isGE_of_derivedStalk {R : Type} [Ring R] {X : TopCat.{0}} {K : SheafDerived R X} {a : ℤ}
    (h : ∀ x, ((derivedStalk R x).obj K).IsGE a) : K.IsGE a :=
  (DerivedCategory.isGE_iff _ a).2 fun i hi ↦ by
    let G := (DerivedCategory.homologyFunctor (TopCat.Sheaf (ModuleCat.{0} R) X) i).obj K
    have (x : X) : Epi ((moduleStalk R x).map (0 : G ⟶ G)) :=
      IsZero.epi ((DerivedCategory.isZero_of_isGE _ a i hi).of_iso
        (((moduleStalk R x).mapDerivedHomologyIso i).app K).symm) _
    have := epi_of_stalk_epi (0 : G ⟶ G)
    exact IsZero.of_epi_zero G G

/-- Stalks are bounded below where the object is. -/
theorem isGE_derivedStalk {R : Type} [Ring R] {X : TopCat.{0}} (K : SheafDerived R X) (a : ℤ)
    [K.IsGE a] (x : X) : ((derivedStalk R x).obj K).IsGE a :=
  (DerivedCategory.isGE_iff _ a).2 fun i hi ↦
    ((moduleStalk R x).map_isZero (K.isZero_of_isGE a i hi)).of_iso
      (((moduleStalk R x).mapDerivedHomologyIso i).app K)

variable {k : Type} [CommRing k]

/-- Vanishing cycles have no cohomology below the degree `-1`. -/
theorem isGE_vanishingCycleFunctor {U P : TopCat.{0}} (f : U → ℂ) (i : P ⟶ U)
    (C : SheafComplex k U) [C.IsStrictlyGE 0] :
    (DerivedCategory.Q.obj ((vanishingCycleFunctor k f i).obj C)).IsGE (-1) := by
  let D := (inverseImageFunctor k (expProjection f)).obj C
  have hD : CochainComplex.IsStrictlyGE D 0 := inferInstance
  obtain ⟨I, r, hr, hI, hI'⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective D 0
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I 0
  obtain ⟨a, b, h⟩ := exists_vanishing_triangle f i r
  let A := (inverseImageFunctor k i).obj C
  let B := (inverseImageFunctor k i).obj ((directImageFunctor k (expProjection f)).obj I)
  have hA : CochainComplex.IsStrictlyGE A 0 := inferInstance
  have hB : CochainComplex.IsStrictlyGE B 0 := inferInstance
  exact DerivedCategory.TStructure.t.isGE₂ _ (rot_of_distTriang _ h) (-1)
    (DerivedCategory.TStructure.t.isGE_of_ge (DerivedCategory.Q.obj B) (-1) 0 (by lia))
    (DerivedCategory.TStructure.t.isGE_shift (DerivedCategory.Q.obj A) 0 1 (-1) (by lia))

/-- The vanishing cycles of a family of charts are bounded below. -/
theorem isGE_vanishingCycles {n d : ℕ} {L : LagrangianPair n} (F : LZeroChartFamily L d) :
    (DerivedCategory.Q.obj (F.vanishingCycles k)).IsGE (-n) := by
  let V := vanishingCycles k F.potentialMap F.isDoubleCovering F.potentialMap_eq_zero
  have hV : (DerivedCategory.Q.obj V).IsGE (-1) := isGE_vanishingCycleFunctor _ _ _
  have := DerivedCategory.TStructure.t.isGE_shift (DerivedCategory.Q.obj V) (-1) (n - 1) (-n)
    (by lia)
  let e : (DerivedCategory.Q.obj V)⟦(n : ℤ) - 1⟧ ≅ DerivedCategory.Q.obj (V⟦(n : ℤ) - 1⟧) :=
    ((DerivedCategory.Q.commShiftIso ((n : ℤ) - 1)).app V).symm
  exact DerivedCategory.TStructure.t.isGE_of_iso e (-n)

section InverseImage

variable {S S' X : TopCat.{0}} {x : S ⟶ X} {x' : S' ⟶ X}
  {K : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ}
  {V : CochainComplex (S.Sheaf (ModuleCat.{0} k)) ℤ}
  {V' : CochainComplex (S'.Sheaf (ModuleCat.{0} k)) ℤ}

/-- An isomorphism from the derived inverse image of a complex is one from its inverse image. -/
def inverseImageIso (θ : (derivedPullback k x).obj (DerivedCategory.Q.obj K) ⟶
    DerivedCategory.Q.obj V) [IsIso θ] : InverseImageIso k x K V :=
  ((TopCat.Sheaf.pullback (ModuleCat.{0} k) x).mapDerivedCategoryFactors.app K).symm ≪≫ asIso θ

/-- Compatibility of isomorphisms from the derived inverse images of a complex. -/
theorem isCompatible_inverseImageIso {c : S' ⟶ S} (hc : c ≫ x = x') {p : inverseImage k c V ⟶ V'}
    {θ : (derivedPullback k x).obj (DerivedCategory.Q.obj K) ⟶ DerivedCategory.Q.obj V} [IsIso θ]
    {θ' : (derivedPullback k x').obj (DerivedCategory.Q.obj K) ⟶ DerivedCategory.Q.obj V'}
    [IsIso θ'] (h : (derivedOver c x hc).hom.app (DerivedCategory.Q.obj K) ≫ θ' =
      (derivedPullback k c).map θ ≫ derivedPull p) :
    (inverseImageIso θ).IsCompatible (inverseImageIso θ') c hc p := by
  have hk := derivedCompIso_hom_app (sheafPullbackComp k c x ≪≫ eqToIso (congrArg _ hc)) K
  have aux {C : Type _} [Category C] {X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : C} (a : X₁ ≅ X₂) (b : X₂ ≅ X₃)
      {m : X₃ ⟶ X₄} {i : X₄ ⟶ X₅} {q : X₅ ⟶ X₆} {t : X₁ ⟶ X₇} {f : X₇ ⟶ X₈} {r : X₈ ⟶ X₆}
      (h : (a.hom ≫ b.hom ≫ m ≫ i) ≫ q = t ≫ f ≫ r) :
      m ≫ i ≫ q = (b.inv ≫ (a.inv ≫ t) ≫ f) ≫ r := by
    simp only [Category.assoc] at h ⊢
    rw [← h, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  refine InverseImageIso.isCompatible_iff_derivedMap.2
    ((aux ((derivedPullback k c).mapIso
      ((TopCat.Sheaf.pullback (ModuleCat.{0} k) x).mapDerivedCategoryFactors.app K))
      ((TopCat.Sheaf.pullback (ModuleCat.{0} k) c).mapDerivedCategoryFactors.app
        (inverseImage k x K)) ((congrArg (· ≫ θ') hk).symm.trans h)).trans ?_)
  exact congrArg (fun z ↦ (_ ≫ z ≫ _) ≫ DerivedCategory.Q.map p) (Functor.map_comp _ _ _).symm

end InverseImage

variable {n : ℕ} {L : LagrangianPair n} {X : TopCat.{0}} {j : X → L.ambient}
  {hj : IsIntersection L j}

/-- The vanishing cycles of the families descend if their models are covered by the charts, and the
isomorphisms are natural for all admissible maps. -/
theorem exists_isPerverseSheafOfPair_of_isCovered [SecondCountableTopology X]
    (hB : ∀ (m : ChartFamily L) W, HasNoHomBelow 0
      ((derivedCut k W).obj ((familyModels k hj).obj m)) ((familyModels k hj).obj m))
    (hA : (familyModels k hj).IsCovered ChartFamily.IsInclusion
      fun c : LZeroChart L ↦ ⟨0, c.toFamily⟩) :
    ∃ K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k)), IsPerverseSheafOfPair k hj K ∧
      ∃ θ : ∀ {d : ℕ} (F : LZeroChartFamily L d),
          InverseImageIso k (F.toIntersection hj) K.obj (F.vanishingCycles k),
        ∀ {d' d : ℕ} {F' : LZeroChartFamily L d'} {F : LZeroChartFamily L d} (g : FamilyMap F' F),
          (θ F).IsCompatible (θ F') g.criticalMap (g.criticalMap_toIntersection hj)
            (g.vanishingCyclesPullback k) := by
  have (m : ChartFamily L) : SecondCountableTopology ((familyModels k hj).space m) :=
    inferInstanceAs (SecondCountableTopology m.family.critical)
  obtain ⟨K, θ, hθ, h⟩ := Models.exists_descent hB hA
  have hK : K.IsGE (-n) := isGE_of_derivedStalk fun x ↦ by
    obtain ⟨c, s, rfl⟩ := hA.exists_mem x
    have := hθ ⟨0, c.toFamily⟩
    let V := (familyModels k hj).obj ⟨0, c.toFamily⟩
    have hV : V.IsGE (-n) := isGE_vanishingCycles c.toFamily
    have := isGE_derivedStalk V (-n) s
    exact DerivedCategory.TStructure.t.isGE_of_iso ((derivedStalk k s).mapIso
      (asIso (θ ⟨0, c.toFamily⟩)).symm ≪≫ (derivedPullbackStalkIso _ s).app K) (-n)
  obtain ⟨C, hC, ⟨e⟩⟩ := K.exists_iso_Q_obj_of_isGE (-n)
  let η {d : ℕ} (F : LZeroChartFamily L d) : (derivedPullback k (F.toIntersection hj)).obj
      (DerivedCategory.Q.obj C) ⟶ DerivedCategory.Q.obj (F.vanishingCycles k) :=
    (derivedPullback k (F.toIntersection hj)).map e.inv ≫ θ ⟨d, F⟩
  have hη {d : ℕ} (F : LZeroChartFamily L d) : IsIso (η F) := .comp_isIso' inferInstance (hθ _)
  have key {d' d : ℕ} {F' : LZeroChartFamily L d'} {F : LZeroChartFamily L d} (g : FamilyMap F' F) :
      (inverseImageIso (η F)).IsCompatible (inverseImageIso (η F')) g.criticalMap
        (g.criticalMap_toIntersection hj) (g.vanishingCyclesPullback k) := by
    let g' : (⟨d', F'⟩ : ChartFamily L) ⟶ ⟨d, F⟩ := g
    have hg : (familyModels k hj).restrict g' (η F) = η F' :=
      ((familyModels k hj).restrict_map_comp g' e.inv (θ ⟨d, F⟩)).trans
        (congrArg ((derivedPullback k (F'.toIntersection hj)).map e.inv ≫ ·) (h g'))
    refine isCompatible_inverseImageIso _ ?_
    exact (congrArg (((familyModels k hj).iso g').hom.app (DerivedCategory.Q.obj C) ≫ ·)
      hg.symm).trans ((familyModels k hj).iso_restrict g' (η F))
  refine ⟨⟨C, -n, hC⟩, ⟨fun x ↦ ?_, fun F ↦ inverseImageIso (η F), fun g ↦ key (.ofHom g)⟩,
    fun F ↦ inverseImageIso (η F), key⟩
  obtain ⟨c, hc⟩ := hA.exists_mem x
  exact ⟨c, (PerverseFamilies.range_toIntersection hj c).le hc⟩

end Existence

/-!
### The perverse sheaf of a pair of complex Lagrangians

The vanishing cycles of the functions of `L₀`-charts, twisted by their double covers, are glued by
descent to an object of the derived category of sheaves on the intersection of two complex
Lagrangians. This object is the perverse sheaf of the pair, and every perverse sheaf of the pair is
isomorphic to it.

#### Main results

* `FurtherNotions.PerverseDescent.exists_isPerverseSheafOfPair`: the glued sheaf.
* `FurtherNotions.PerverseDescent.nonempty_iso`: any two perverse sheaves of a pair are isomorphic.
* `FurtherNotions.PerverseDescent.exists_isCompatible_familyMap`: naturality for admissible maps.
* `FurtherNotions.PerverseDescent.exists_forall_isPerverseSheafOfPair_iff`: a complex is the perverse
  sheaf of the pair exactly if it is isomorphic to the glued sheaf.
-/

section PerverseSheaf

open CategoryTheory TopologicalSpace TopCat.Sheaf.Microlocal
open FurtherTheory.LagrangianFloer FurtherNotions.PerverseFamilies FurtherNotions.VanishingExt

attribute [local instance] HasDerivedCategory.standard

variable {n : ℕ} {L : LagrangianPair n} (k : Type) [CommRing k] {X : TopCat.{0}}
  [SecondCountableTopology X] {j : X → L.ambient} (hj : IsIntersection L j)

/-- **The perverse sheaf of a pair of complex Lagrangians exists**: the twisted vanishing cycles of
the charts descend to the intersection. -/
theorem exists_isPerverseSheafOfPair : ∃ K, IsPerverseSheafOfPair k hj K :=
  (exists_isPerverseSheafOfPair_of_isCovered (fun m W ↦ hasNoHomBelow_vanishingCycles k m.family W)
    (isCovered_familyModels k hj)).imp fun _ h ↦ h.1

variable {k hj} {K K' : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))}

/-- **The perverse sheaf of a pair of complex Lagrangians is unique** up to isomorphism in the
derived category. -/
theorem nonempty_iso (h : IsPerverseSheafOfPair k hj K) (h' : IsPerverseSheafOfPair k hj K') :
    Nonempty (DerivedCategory.Q.obj K.obj ≅ DerivedCategory.Q.obj K'.obj) :=
  nonempty_iso_of_hasNoHomBelow hj h h' fun c W ↦ hasNoHomBelow_vanishingCycles k c.toFamily W

/-- **Naturality for admissible maps**: the isomorphisms of a perverse sheaf of a pair with the
vanishing cycles of families of charts can be chosen natural for all admissible maps, for example
for the maps between any two charts near a common point. -/
theorem exists_isCompatible_familyMap (h : IsPerverseSheafOfPair k hj K) :
    ∃ θ : ∀ {d : ℕ} (F : LZeroChartFamily L d),
        InverseImageIso k (F.toIntersection hj) K.obj (F.vanishingCycles k),
      ∀ {d' d : ℕ} {F' : LZeroChartFamily L d'} {F : LZeroChartFamily L d} (g : FamilyMap F' F),
        (θ F).IsCompatible (θ F') g.criticalMap (g.criticalMap_toIntersection hj)
          (g.vanishingCyclesPullback k) := by
  obtain ⟨K', h', θ, hθ⟩ := exists_isPerverseSheafOfPair_of_isCovered
    (fun m W ↦ hasNoHomBelow_vanishingCycles k m.family W) (isCovered_familyModels k hj)
  obtain ⟨e⟩ := nonempty_iso h' h
  exact ⟨fun F ↦ (θ F).of e, fun g ↦ (hθ g).of e⟩

variable (k hj)

/-- A complex is the perverse sheaf of a pair of complex Lagrangians exactly if it is isomorphic, in
the derived category, to the sheaf glued from the vanishing cycles of the charts. -/
theorem exists_forall_isPerverseSheafOfPair_iff :
    ∃ P : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k)), ∀ K, IsPerverseSheafOfPair k hj K ↔
      Nonempty (DerivedCategory.Q.obj K.obj ≅ DerivedCategory.Q.obj P.obj) :=
  (exists_isPerverseSheafOfPair k hj).imp fun _ hP _ ↦
    ⟨fun h ↦ nonempty_iso h hP, fun ⟨e⟩ ↦ hP.of_iso e.symm⟩

end PerverseSheaf

end FurtherNotions.PerverseDescent

end
