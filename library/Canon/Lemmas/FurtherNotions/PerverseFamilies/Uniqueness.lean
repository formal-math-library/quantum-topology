/-
Perverse sheaves of a pair of complex Lagrangians are locally isomorphic in one way only.
-/
import Canon.FurtherTheory.LagrangianFloer.LagrangianChart
import Canon.Lemmas.FurtherTheory.LagrangianFloer.PerverseInvariance
import Canon.Lemmas.FurtherNotions.ChartChains.Chain
import Canon.Lemmas.FurtherNotions.PerverseDescent.Restriction
import Canon.Lemmas.FurtherNotions.VanishingExt.HomBelow
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# The uniqueness of the perverse sheaf of a pair

The critical points of the function of a chart form an open part of the intersection of two complex
Lagrangians, and a path in a family of charts gives critical points which depend continuously on the
time.  So the isomorphisms between two perverse sheaves of a pair over the charts agree where the
charts meet.
-/

noncomputable section

namespace FurtherNotions.PerverseFamilies

/-!
### The domains of a family of charts

For a family of charts whose inverses are continuous in the parameter and the point together, the
domains form an open set, on which the charts are continuous in both together.

#### Main results

* `FurtherNotions.PerverseFamilies.eventually_mem_source`: this statement for manifolds.
* `FurtherNotions.PerverseFamilies.isOpen_source`
* `FurtherNotions.PerverseFamilies.continuousOn_toChart`
-/

section ChartSource

open Topology Set Filter FurtherTheory.LagrangianFloer
open scoped Manifold ContDiff

section Manifold

variable {P M E : Type*} [TopologicalSpace P] [TopologicalSpace M] [T2Space M]
  [LocallyConnectedSpace M] [TopologicalSpace E] [LocallyCompactSpace E]
  {e : P → OpenPartialHomeomorph M E}

/-- **The inverse of a continuous family of charts is continuous.** If the inverses of the charts
`e t` are continuous in the parameter and the point together, then the points near a point of the
domain of `e t` lie in the domains of the charts for parameters near `t`, and these take them to
points near its image. -/
theorem eventually_mem_source (ho : IsOpen {x : P × E | x.2 ∈ (e x.1).target})
    (hc : ContinuousOn (fun x : P × E ↦ (e x.1).symm x.2) {x | x.2 ∈ (e x.1).target})
    {x : P × M} (hx : x.2 ∈ (e x.1).source) {N : Set E} (hN : N ∈ 𝓝 (e x.1 x.2)) :
    ∀ᶠ y in 𝓝 x, y.2 ∈ (e y.1).source ∧ e y.1 y.2 ∈ N := by
  obtain ⟨t₀, p₀⟩ := x
  dsimp only at hx hN
  have ha := (e t₀).map_source hx
  obtain ⟨K, hK, hKs, hKc⟩ :=
    local_compact_nhds (inter_mem hN ((e t₀).open_target.mem_nhds ha))
  have hD : IsCompact (K \ interior K) := hKc.diff isOpen_interior
  have h₁ : ∀ᶠ t in 𝓝 t₀, ∀ a ∈ K, a ∈ (e t).target :=
    hKc.eventually_forall_of_forall_eventually fun a ha ↦
      ho.mem_nhds (x := (t₀, a)) (hKs ha).2
  have hc₀ {a : E} (h : a ∈ (e t₀).target) {V : Set M} (hV : IsOpen V) (haV : (e t₀).symm a ∈ V) :
      ∀ᶠ y : P × E in 𝓝 (t₀, a), (e y.1).symm y.2 ∈ V :=
    (hc.continuousAt (ho.mem_nhds (x := (t₀, a)) h)).eventually (hV.mem_nhds haV)
  obtain ⟨U, V', hU, hV', hpU, hDV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := p₀)) (hD.image_of_continuousOn ((e t₀).continuousOn_symm.mono
      fun a ha ↦ (hKs ha.1).2)) (disjoint_singleton_left.2 (by
        rintro ⟨a, hb, rfl⟩
        refine hb.2 (mem_interior_iff_mem_nhds.2 ?_)
        rwa [(e t₀).right_inv (hKs hb.1).2] at hK))
  obtain ⟨V, ⟨hV, hpV, hVc⟩, hVU⟩ := (LocallyConnectedSpace.open_connected_basis p₀).mem_iff.1
    (hU.mem_nhds (hpU rfl))
  have h₂ : ∀ᶠ t in 𝓝 t₀, ∀ a ∈ K \ interior K, (e t).symm a ∈ V' :=
    hD.eventually_forall_of_forall_eventually fun a ha ↦
      hc₀ (hKs ha.1).2 hV' (hDV (mem_image_of_mem _ ha))
  have h₃ : ∀ᶠ t in 𝓝 t₀, (e t).symm (e t₀ p₀) ∈ V :=
    (Continuous.tendsto (by fun_prop : Continuous fun t : P ↦ (t, e t₀ p₀)) t₀).eventually
      (hc₀ ha hV (by rwa [(e t₀).left_inv hx]))
  filter_upwards [(h₁.and (h₂.and h₃)).prod_nhds (hV.mem_nhds hpV)]
  rintro ⟨t, p⟩ ⟨⟨h₁, h₂, h₃⟩, hp⟩
  have key := hVc.isPreconnected.subset_of_closure_inter_subset
    ((e t).symm.isOpen_image_of_subset_source (isOpen_interior (s := K))
      fun a ha ↦ h₁ a (interior_subset ha))
    ⟨_, h₃, mem_image_of_mem _ (mem_interior_iff_mem_nhds.2 hK)⟩ (by
      rintro y ⟨hy, hyV⟩
      obtain ⟨a, ha, rfl⟩ := closure_minimal (image_mono interior_subset)
        (hKc.image_of_continuousOn ((e t).continuousOn_symm.mono h₁)).isClosed hy
      by_contra h
      exact hUV.le_bot ⟨hVU hyV, h₂ a ⟨ha, fun h' ↦ h (mem_image_of_mem _ h')⟩⟩)
  obtain ⟨a, ha, rfl⟩ := key hp
  have ha' := interior_subset ha
  refine ⟨(e t).map_target (h₁ a ha'), ?_⟩
  show (e t) ((e t).symm a) ∈ N
  rw [(e t).right_inv (h₁ a ha')]
  exact (hKs ha').1

end Manifold

variable {n d : ℕ} {L : LagrangianPair n} (F : LZeroChartFamily L d)

/-- Points near `p` lie in the domains of the charts for all parameters near `t`, and their
coordinates are near those of `p`. -/
theorem eventually_mem_chart_source {t : Coord d} {p : L.ambient}
    (hp : p ∈ (F.chart t).toChart.source) {N : Set (Coord n × Coord n)}
    (hN : N ∈ 𝓝 ((F.chart t).toChart p)) :
    ∀ᶠ y : Coord d × L.ambient in 𝓝 (t, p),
      y.2 ∈ (F.chart y.1).toChart.source ∧ (F.chart y.1).toChart y.2 ∈ N :=
  have := ChartedSpace.locallyConnectedSpace (Coord n × Coord n) L.ambient
  eventually_mem_source (e := fun t ↦ (F.chart t).toChart) F.isOpen_target
    F.contMDiffOn_symm.continuousOn (x := (t, p)) hp hN

/-- The domains of a family of charts form an open set. -/
theorem isOpen_source :
    IsOpen {y : Coord d × L.ambient | y.2 ∈ (F.chart y.1).toChart.source} :=
  isOpen_iff_mem_nhds.2 fun _ hy ↦ (eventually_mem_chart_source F hy univ_mem).mono fun _ h ↦ h.1

/-- The charts of a family are continuous in the parameter and the point together. -/
theorem continuousOn_toChart :
    ContinuousOn (fun y : Coord d × L.ambient ↦ (F.chart y.1).toChart y.2)
      {y | y.2 ∈ (F.chart y.1).toChart.source} :=
  fun _ hy ↦ ContinuousAt.continuousWithinAt fun _ hN ↦
    (eventually_mem_chart_source F hy hN).mono fun _ h ↦ h.2

end ChartSource

/-!
### Critical points of families of charts over the intersection

The critical points of the function of a chart form an open part of the intersection. For a path in
a family of charts, the points of the intersection that lie in all its charts give critical points
of the family that depend continuously on the time and the point.

#### Main results

* `FurtherNotions.PerverseFamilies.isOpenEmbedding_toIntersection`
* `FurtherNotions.PerverseFamilies.exists_pathSection`
-/

section ChartSections

open CategoryTheory TopologicalSpace Topology Set
open FurtherTheory.LagrangianFloer FurtherNotions.PerverseDescent
open scoped Manifold ContDiff

variable {n : ℕ} {L : LagrangianPair n} {X : TopCat.{0}} {j : X → L.ambient}
  (hj : IsIntersection L j)

section Chart

variable (c : LZeroChart L)

include hj in
/-- The points of the intersection lie on the zero section. -/
theorem mk_toChart_zero {x : X} (hx : j x ∈ c.toChart.source) :
    ((c.toChart (j x)).1, (0 : Coord n)) = c.toChart (j x) :=
  Prod.ext rfl ((c.mem_fst_iff _ hx).1 (hj.range_eq ▸ mem_range_self (f := j) x).1).symm

include hj in
/-- The points of the intersection are critical. -/
theorem differential_toChart {x : X} (hx : j x ∈ c.toChart.source) :
    differential c.potential (c.toChart (j x)).1 = 0 :=
  ((c.mem_snd_iff _ hx).1 (hj.range_eq ▸ mem_range_self (f := j) x).2).symm.trans
    (congrArg Prod.snd (mk_toChart_zero hj c hx)).symm

/-- The critical points of a chart are the points of the intersection in its domain. -/
theorem range_toIntersection :
    range (c.toFamily.toIntersection hj) = j ⁻¹' c.toChart.source := by
  refine Subset.antisymm ?_ fun x hx ↦ c.exists_toIntersection_eq hj hx
  rintro _ ⟨z, rfl⟩
  rw [mem_preimage, c.toFamily.apply_toIntersection hj z]
  exact c.toChart.map_target z.1.2

/-- The critical points of a chart form an open part of the intersection. -/
theorem isOpenEmbedding_toIntersection : IsOpenEmbedding (c.toFamily.toIntersection hj) := by
  refine ⟨IsEmbedding.of_comp (c.toFamily.toIntersection hj).hom.continuous
    hj.isEmbedding.continuous ?_, ?_⟩
  · have h : j ∘ c.toFamily.toIntersection hj = c.toChart.target.domRestrict c.toChart.symm ∘
        fun z ↦ ⟨(z.1.1.2, 0), z.1.2⟩ := funext (c.toFamily.apply_toIntersection hj)
    have h' : IsEmbedding fun z : Coord 0 × Coord n ↦ (z.2, (0 : Coord n)) :=
      Function.LeftInverse.isEmbedding (f := fun a ↦ (0, a.1))
        (fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl) (by fun_prop) (by fun_prop)
    have h'' : IsEmbedding fun z : c.toFamily.critical ↦ (z.1.1.2, (0 : Coord n)) :=
      h'.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
    rw [h]
    exact c.toChart.symm.isOpenEmbedding_restrict.isEmbedding.comp
      (h''.codRestrict c.toChart.target fun z ↦ z.1.2)
  · rw [range_toIntersection hj c]
    exact c.toChart.open_source.preimage hj.isEmbedding.continuous

/-- A restriction of a chart, as a map of families. -/
def restrictionHom {c' c : LZeroChart L} (h : c'.IsRestriction c) :
    c'.toFamily.Hom c.toFamily :=
  ⟨id, fun _ _ ↦ analyticAt_id, fun _ ↦ h⟩

end Chart

section Family

variable {d : ℕ} (F : LZeroChartFamily L d)

/-- The inclusion of a member of a family. -/
def memberHom (t : Coord d) : (F.chart t).toFamily.Hom F :=
  ⟨fun _ ↦ t, fun _ _ ↦ analyticAt_const, fun _ ↦ ⟨subset_rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

/-- A critical point is determined by its parameter and its point of the intersection. -/
theorem critical_ext {z z' : F.critical} (h : z.1.1.1 = z'.1.1.1)
    (h' : F.toIntersection hj z = F.toIntersection hj z') : z = z' := by
  obtain ⟨⟨⟨t, q⟩, hz⟩, hz'⟩ := z
  obtain ⟨⟨⟨t', q'⟩, hw⟩, hw'⟩ := z'
  obtain rfl : t = t' := h
  have e := congrArg j h'
  rw [F.apply_toIntersection hj, F.apply_toIntersection hj] at e
  obtain rfl : q = q' := congrArg Prod.fst ((F.chart t).toChart.symm.injOn hz hw e)
  rfl

/-- The critical points over the points of the intersection that lie in the charts of a path in a
family. -/
theorem exists_pathSection (γ : C(unitInterval, Coord d)) {W : TopCat.{0}} (w : W ⟶ X)
    (hw : ∀ s y, j (w y) ∈ (F.chart (γ s)).toChart.source) :
    ∃ H : TopCat.of (unitInterval × W) ⟶ TopCat.of F.critical,
      H ≫ F.toIntersection hj = cylinderProj W ≫ w ∧ ∀ s y, (H (s, y)).1.1.1 = γ s := by
  have hc : Continuous fun y : unitInterval × W ↦ (F.chart (γ y.1)).toChart (j (w y.2)) :=
    (continuousOn_toChart F).comp_continuous (f := fun y : unitInterval × W ↦ (γ y.1, j (w y.2)))
      ((γ.continuous.comp continuous_fst).prodMk (hj.isEmbedding.continuous.comp
        (w.hom.continuous.comp continuous_snd))) fun y ↦ hw y.1 y.2
  have h (y : unitInterval × W) : (γ y.1, ((F.chart (γ y.1)).toChart (j (w y.2))).1) ∈ F.base := by
    show (((F.chart (γ y.1)).toChart (j (w y.2))).1, (0 : Coord n)) ∈
      (F.chart (γ y.1)).toChart.target
    rw [mk_toChart_zero hj (F.chart (γ y.1)) (hw y.1 y.2)]
    exact (F.chart (γ y.1)).toChart.map_source (hw y.1 y.2)
  refine ⟨TopCat.ofHom ⟨fun y ↦ ⟨⟨_, h y⟩,
    differential_toChart hj (F.chart (γ y.1)) (hw y.1 y.2)⟩, Continuous.subtype_mk
      (Continuous.subtype_mk ((γ.continuous.comp continuous_fst).prodMk (continuous_fst.comp hc)) _)
      _⟩, ?_, fun _ _ ↦ rfl⟩
  ext y
  refine hj.isEmbedding.injective ((F.apply_toIntersection hj _).trans ?_)
  exact (congrArg (F.chart (γ y.1)).toChart.symm
    (mk_toChart_zero hj (F.chart (γ y.1)) (hw y.1 y.2))).trans
      ((F.chart (γ y.1)).toChart.left_inv (hw y.1 y.2))

end Family

end ChartSections

/-!
### Uniqueness of the perverse sheaf of a pair

Two perverse sheaves of a pair of complex Lagrangians are compared over every family of charts, and
these comparisons restrict to each other. Any two charts around a point are joined by restrictions
and by paths in families, so the comparisons over them agree near the point. Therefore they come
from an isomorphism in the derived category, if the vanishing cycles of charts have no morphisms of
negative degree.

#### Main results

* `FurtherNotions.PerverseFamilies.agreeAt_of_isStep`
* `FurtherNotions.PerverseFamilies.nonempty_iso_of_hasNoHomBelow`
-/

section Uniqueness

open CategoryTheory Limits TopologicalSpace Topology Set
open TopCat.Sheaf.Microlocal
open FurtherTheory.LagrangianFloer FurtherNotions.ChartChains FurtherNotions.PerverseDescent
open FurtherNotions.VanishingExt

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {n : ℕ} {L : LagrangianPair n} {X : TopCat.{0}} {j : X → L.ambient}
  (hj : IsIntersection L j) {k : Type} [CommRing k]
  {K K' : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ}
  {α : ∀ {d : ℕ} (F : LZeroChartFamily L d),
    DerivedCategory.Q.obj (inverseImage k (F.toIntersection hj) K) ⟶
      DerivedCategory.Q.obj (inverseImage k (F.toIntersection hj) K')}
  (hα : ∀ {d' d : ℕ} {F' : LZeroChartFamily L d'} {F : LZeroChartFamily L d} (g : F'.Hom F),
    restrictOver g.criticalMap (g.criticalMap_toIntersection hj) (α F) = α F')
include hα

/-- Morphisms over all families of charts that restrict to each other agree near a point over the
charts that are one step from each other there. -/
theorem agreeAt_of_isStep (a b : ℤ) [K.IsStrictlyGE a] [K'.IsStrictlyGE b] {p : X}
    {c c' : LZeroChart L} (h : IsStep (j p) c c') :
    AgreeAt (x := fun c : LZeroChart L ↦ c.toFamily.toIntersection hj) (fun c ↦ α c.toFamily) p
      c c' := by
  cases h with
  | restriction h hp =>
    refine ⟨⊤, trivial, fun W w l l' e e' _ _ ↦ ?_⟩
    have e₁ : (l ≫ (restrictionHom h).criticalMap) ≫ c'.toFamily.toIntersection hj = w := by
      rw [Category.assoc, (restrictionHom h).criticalMap_toIntersection hj, e]
    refine (congrArg (restrictOver l e) (hα (restrictionHom h)).symm).trans
      ((restrictOver_restrictOver _ _ l e e₁ _).trans (restrictOver_congr ?_ _ _ _))
    ext y : 1
    exact (isOpenEmbedding_toIntersection hj c').injective
      ((ConcreteCategory.congr_hom e₁ y).trans (ConcreteCategory.congr_hom e' y).symm)
  | family F γ h =>
    have hU : ∀ᶠ q in 𝓝 p, ∀ s ∈ (univ : Set unitInterval), j q ∈ (F.chart (γ s)).toChart.source :=
      isCompact_univ.eventually_forall_of_forall_eventually fun s _ ↦
        ((isOpen_source F).preimage (f := fun y : X × unitInterval ↦ (γ y.2, j y.1))
          ((γ.continuous.comp continuous_snd).prodMk (hj.isEmbedding.continuous.comp
            continuous_fst))).mem_nhds (h s)
    obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.1 hU
    refine ⟨⟨U, hUo⟩, hpU, fun W w l l' e e' hw hWU ↦ ?_⟩
    have : T2Space X := hj.isEmbedding.t2Space
    have : T2Space W := hw.isEmbedding.t2Space
    obtain ⟨H, hH, hHγ⟩ := exists_pathSection hj F γ w fun s y ↦ hU (hWU ⟨y, rfl⟩) s trivial
    have key (s : unitInterval) (l : W ⟶ TopCat.of (F.chart (γ s)).toFamily.critical)
        (e : l ≫ (F.chart (γ s)).toFamily.toIntersection hj = w) :
        ∃ h : (cylinderSlice W s ≫ H) ≫ F.toIntersection hj = w,
          restrictOver l e (α (F.chart (γ s)).toFamily) =
            restrictOver (cylinderSlice W s ≫ H) h (α F) := by
      have e₁ : (l ≫ (memberHom F (γ s)).criticalMap) ≫ F.toIntersection hj = w := by
        rw [Category.assoc, (memberHom F (γ s)).criticalMap_toIntersection hj, e]
      have e₂ : l ≫ (memberHom F (γ s)).criticalMap = cylinderSlice W s ≫ H := by
        ext y : 1
        refine critical_ext hj F (hHγ s y).symm ?_
        exact (ConcreteCategory.congr_hom e₁ y).trans (ConcreteCategory.congr_hom hH (s, y)).symm
      refine ⟨e₂ ▸ e₁, (congrArg (restrictOver l e) (hα (memberHom F (γ s))).symm).trans
        ((restrictOver_restrictOver _ _ l e e₁ _).trans (restrictOver_congr e₂ _ _ _))⟩
    obtain ⟨h₀, e₀⟩ := key 0 l e
    obtain ⟨h₁, e₁⟩ := key 1 l' e'
    exact e₀.trans ((restrictOver_slice_eq a b H hH (α F) 0 1 h₀ h₁).trans e₁.symm)

/-- Morphisms over all families of charts that restrict to each other agree near a point over the
charts that are joined by steps there. -/
theorem agreeAt_of_eqvGen (a b : ℤ) [K.IsStrictlyGE a] [K'.IsStrictlyGE b] {p : X}
    {c c' : LZeroChart L} (h : Relation.EqvGen (IsStep (j p)) c c')
    (hc : j p ∈ c.toChart.source) :
    AgreeAt (x := fun c : LZeroChart L ↦ c.toFamily.toIntersection hj) (fun c ↦ α c.toFamily) p
      c c' := by
  have key : (j p ∈ c.toChart.source ↔ j p ∈ c'.toChart.source) ∧
      (j p ∈ c.toChart.source → AgreeAt (x := fun c : LZeroChart L ↦ c.toFamily.toIntersection hj)
        (fun c ↦ α c.toFamily) p c c') := by
    clear hc
    induction h with
    | rel c c' h =>
      refine ⟨?_, fun _ ↦ agreeAt_of_isStep hj hα a b h⟩
      cases h with
      | restriction h hx => exact iff_of_true hx (h.source_subset hx)
      | family _ _ h => exact iff_of_true (h 0) (h 1)
    | refl c => exact ⟨Iff.rfl, fun _ ↦ .refl (isOpenEmbedding_toIntersection hj c).isEmbedding⟩
    | symm c c' _ ih => exact ⟨ih.1.symm, fun h ↦ (ih.2 (ih.1.2 h)).symm⟩
    | trans c c' c'' _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun h ↦ (ih.2 h).trans (isOpenEmbedding_toIntersection hj c') ?_
        (ih'.2 (ih.1.1 h))⟩
      exact (range_toIntersection hj c').superset (ih.1.1 h)
  exact key.2 hc

omit hα

/-- **Uniqueness of the perverse sheaf of a pair**, if the vanishing cycles of charts have no
morphisms of negative degree. -/
theorem nonempty_iso_of_hasNoHomBelow [SecondCountableTopology X]
    {K K' : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))} (h : IsPerverseSheafOfPair k hj K)
    (h' : IsPerverseSheafOfPair k hj K')
    (hneg : ∀ (c : LZeroChart L) (W : Opens (TopCat.of c.toFamily.critical)), HasNoHomBelow 0
      ((derivedCut k W).obj (DerivedCategory.Q.obj (c.toFamily.vanishingCycles k)))
      (DerivedCategory.Q.obj (c.toFamily.vanishingCycles k))) :
    Nonempty (DerivedCategory.Q.obj K.obj ≅ DerivedCategory.Q.obj K'.obj) := by
  obtain ⟨hcov, θ, hθ⟩ := h
  obtain ⟨-, θ', hθ'⟩ := h'
  obtain ⟨a, ha⟩ := K.property
  obtain ⟨b, hb⟩ := K'.property
  have hx (c : LZeroChart L) := isOpenEmbedding_toIntersection hj c
  have hcov' (p : X) : ∃ c : LZeroChart L, p ∈ range (c.toFamily.toIntersection hj) := by
    obtain ⟨c, hc⟩ := hcov p
    exact ⟨c, c.exists_toIntersection_eq hj hc⟩
  let α {d : ℕ} (F : LZeroChartFamily L d) :
      DerivedCategory.Q.obj (inverseImage k (F.toIntersection hj) K.obj) ≅
        DerivedCategory.Q.obj (inverseImage k (F.toIntersection hj) K'.obj) :=
    Iso.trans (θ F) (Iso.symm (θ' F))
  obtain ⟨φ, -⟩ := exists_iso_of_agreeAt hx hcov' (eq_zero_of_inverseImage_iso hx hcov'
    (fun c ↦ θ c.toFamily) (fun c ↦ θ' c.toFamily) hneg) (fun c ↦ α c.toFamily)
    fun p c c' hp hp' ↦ by
      have hpL : j p ∈ L.fst.carrier ∩ L.snd.carrier := hj.range_eq ▸ mem_range_self p
      have hc := (range_toIntersection hj c).subset hp
      exact agreeAt_of_eqvGen hj (α := fun F ↦ (α F).hom)
        (fun g ↦ restrictOver_of_isCompatible (hθ g) (hθ' g)) a b
        (exists_chain hpL.1 hpL.2 hc ((range_toIntersection hj c').subset hp')) hc
  exact ⟨φ⟩

end Uniqueness

end FurtherNotions.PerverseFamilies

end
