/-
The perverse sheaf of two Lagrangians in a point.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ComposePullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ExistsChart
import Canon.Lemmas.FurtherTheory.LagrangianFloer.InverseImageIso
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemPullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SingleChart
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ZeroFunction

/-!
# The perverse sheaf of two Lagrangians in a point

A complex symplectic manifold of dimension zero which is a point has one chart, of which all charts
are restrictions.  The vanishing cycles of this chart are a perverse sheaf of the pair, with
coefficients in any commutative ring.

## Main results

* `FurtherTheory.LagrangianFloer.exists_isPerverseSheafOfPair_of_subsingleton`
-/

open CategoryTheory TopologicalSpace Topology Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {L : LagrangianPair 0}

/-- In dimension zero the functions of charts vanish. -/
theorem LZeroChart.potential_eq_zero_of_dim_zero (c : LZeroChart L) {q : Coord 0}
    (hq : (q, 0) ∈ c.toChart.target) : c.potential q = 0 :=
  c.potential_eq_zero q hq (Subsingleton.elim _ _)

theorem LZeroChartFamily.potentialMap_eq_zero_of_dim_zero {d : ℕ} (F : LZeroChartFamily L d)
    (z : F.base) : F.potentialMap z = 0 :=
  (F.chart z.1.1).potential_eq_zero_of_dim_zero z.2

/-- In dimension zero pull back of vanishing cycles is an isomorphism. -/
theorem LZeroChartFamily.Hom.isIso_Q_map_of_dim_zero {d d' : ℕ} {F' : LZeroChartFamily L d'}
    {F : LZeroChartFamily L d} (g : F'.Hom F) (k : Type) [CommRing k] :
    IsIso (DerivedCategory.Q.map (g.vanishingCyclesPullback k)) := by
  have hm' (y z : F'.rootCover) (h : y.1.1 = z.1.1) (h' : g.rootMap y = g.rootMap z) : y = z :=
    Subtype.ext (Prod.ext h (congrArg (fun p : F.rootCover => p.1.2) h'))
  have h := isIso_adjunct_localSystemMap (k := k) (hp := F.isDoubleCovering) F'.isDoubleCovering
    g.baseMap g.rootMap (fun _ => rfl) hm'
  have : QuasiIso (LagrangianFloer.vanishingCyclesPullback k (hp := F.isDoubleCovering)
      (hp' := F'.isDoubleCovering) (hX := F.potentialMap_eq_zero) (hX' := F'.potentialMap_eq_zero)
      g.baseMap g.rootMap (fun z => (g.isRestriction _).potential_eqOn z.2) g.mapsTo_critical
      (fun _ => rfl) hm') :=
    quasiIso_vanishingCyclesMap_of_eq_zero F.potentialMap_eq_zero_of_dim_zero _ _ _ inferInstance
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (quasiIso_inverseImageShift _ _)

namespace LZeroChartFamily.Hom

variable {n : ℕ} {L : LagrangianPair n} {d d' d'' : ℕ} {F'' : LZeroChartFamily L d''}
  {F' : LZeroChartFamily L d'} {F : LZeroChartFamily L d} (g' : F''.Hom F') (g : F'.Hom F)

/-- The composite of maps of families of charts. -/
def comp : F''.Hom F :=
  ⟨g.param ∘ g'.param, fun t ht => (g.analyticAt_param _
    (ht.mono (g'.isRestriction t).source_subset)).comp (g'.analyticAt_param t ht), fun t =>
      ⟨(g'.isRestriction t).source_subset.trans (g.isRestriction _).source_subset,
        fun _ hx => ((g'.isRestriction t).eqOn hx).trans
          ((g.isRestriction _).eqOn ((g'.isRestriction t).source_subset hx)),
        fun _ hq => ((g'.isRestriction t).potential_eqOn hq).trans
          ((g.isRestriction _).potential_eqOn ((g'.isRestriction t).mem_target hq))⟩⟩

/-- **Pull back of vanishing cycles along a composite** of maps of families. -/
theorem Q_map_vanishingCyclesPullback_comp (k : Type) [CommRing k] :
    DerivedCategory.Q.map ((inverseImageFunctor k g'.criticalMap).map
        (g.vanishingCyclesPullback k)) ≫ DerivedCategory.Q.map (g'.vanishingCyclesPullback k) =
      DerivedCategory.Q.map ((inverseImageComp g'.criticalMap g.criticalMap).hom.app _) ≫
        DerivedCategory.Q.map ((g'.comp g).vanishingCyclesPullback k) := by
  have hm {d d' : ℕ} {F' : LZeroChartFamily L d'} {F : LZeroChartFamily L d} (g : F'.Hom F)
      (y z : F'.rootCover) (h : y.1.1 = z.1.1) (h' : g.rootMap y = g.rootMap z) : y = z :=
    Subtype.ext (Prod.ext h (congrArg (fun p : F.rootCover => p.1.2) h'))
  exact Q_map_inverseImageShift_comp (LagrangianFloer.Q_map_vanishingCyclesPullback_comp (k := k)
    (hp := F.isDoubleCovering) (hp' := F'.isDoubleCovering) (hp'' := F''.isDoubleCovering)
    (hX := F.potentialMap_eq_zero) (hX' := F'.potentialMap_eq_zero)
    (hX'' := F''.potentialMap_eq_zero) (G := g.baseMap) (m := g.rootMap) (G' := g'.baseMap)
    (m' := g'.rootMap) (hf := fun z => (g.isRestriction _).potential_eqOn z.2)
    (hG := g.mapsTo_critical) (hm := fun _ => rfl) (hm' := hm g)
    (hf' := fun z => (g'.isRestriction _).potential_eqOn z.2) (hG' := g'.mapsTo_critical)
    (hn := fun _ => rfl) (hn' := hm g')
    (fun z => ((g'.comp g).isRestriction _).potential_eqOn z.2) (g'.comp g).mapsTo_critical
    (fun _ => rfl) (hm (g'.comp g))) ((n : ℤ) - 1)

end LZeroChartFamily.Hom

variable [Subsingleton L.ambient]

/-- All families of charts of a point map to the family of one chart. -/
def toPointFamily {c : LZeroChart L} {x : L.ambient} (hx : x ∈ c.toChart.source) {d : ℕ}
    (F : LZeroChartFamily L d) : F.Hom c.toFamily :=
  ⟨fun _ => 0, fun _ _ => analyticAt_const, fun t =>
    ⟨fun y _ => Subsingleton.elim x y ▸ hx, fun _ _ => Subsingleton.elim _ _, fun q hq =>
      ((F.chart t).potential_eq_zero_of_dim_zero hq).trans (c.potential_eq_zero_of_dim_zero
        (Subsingleton.elim (c.toChart x) (q, 0) ▸ c.toChart.map_source hx)).symm⟩⟩

/-- **The perverse sheaf of two Lagrangians in a point** exists, with coefficients in every
commutative ring. -/
theorem exists_isPerverseSheafOfPair_of_subsingleton (k : Type) [CommRing k] {X : TopCat.{0}}
    {j : X → L.ambient} (hj : IsIntersection L j) [Nonempty X] :
    ∃ K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k)), IsPerverseSheafOfPair k hj K := by
  have hc (x : X) : ∃ c : LZeroChart L, j x ∈ c.toChart.source :=
    have hx : j x ∈ L.fst.carrier ∩ L.snd.carrier := hj.range_eq ▸ mem_range_self x
    exists_LZeroChart L hx.1 hx.2
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨c, hx₀⟩ := hc x₀
  let t := c.toFamily.toIntersection hj
  have : Subsingleton X := hj.isEmbedding.injective.subsingleton
  have ht : IsIso t :=
    have hmem : ((0, 0) : Coord 0 × Coord 0) ∈ c.toChart.target :=
      Subsingleton.elim (c.toChart (j x₀)) (0, 0) ▸ c.toChart.map_source hx₀
    let z₀ : c.toFamily.critical := ⟨⟨(0, 0), hmem⟩, Subsingleton.elim _ _⟩
    ⟨TopCat.ofHom (ContinuousMap.const X z₀), by ext z : 1; exact Subsingleton.elim _ _,
      by ext z : 1; exact Subsingleton.elim _ _⟩
  let V := c.toFamily.vanishingCycles k
  have hV : V.IsStrictlyGE 0 := by
    have : (localSystem k c.toFamily.isDoubleCovering).IsStrictlyGE 0 :=
      (CochainComplex.isStrictlyGE_iff _ _).2 fun n hn =>
        HomologicalComplex.isZero_single_obj_X _ _ _ _ hn.ne
    have : (LagrangianFloer.vanishingCycles k c.toFamily.potentialMap c.toFamily.isDoubleCovering
        c.toFamily.potentialMap_eq_zero).IsStrictlyGE (0 - 1) :=
      isStrictlyGE_vanishingCycleFunctor_of_eq_zero
        c.toFamily.potentialMap_eq_zero_of_dim_zero _ _ 0
    exact CochainComplex.isStrictlyGE_shift _ (0 - 1) _ 0 (by norm_num)
  let K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k)) := ⟨inverseImage k (inv t) V, 0,
    (CochainComplex.isStrictlyGE_iff _ _).2 fun n hn => (TopCat.Sheaf.pullback _ (inv t)).map_isZero
      (V.isZero_of_isStrictlyGE 0 n hn)⟩
  obtain ⟨θ₀⟩ : Nonempty (InverseImageIso k t K.obj V) := by
    have h : Nonempty (InverseImageIso k (inv (inv t)) K.obj V) :=
      ⟨DerivedCategory.Q.mapIso (inverseImageInvIso (inv t) V)⟩
    rwa [IsIso.inv_inv] at h
  have H {d : ℕ} (F : LZeroChartFamily L d) := by
    have := (toPointFamily hx₀ F).isIso_Q_map_of_dim_zero k
    exact θ₀.exists_isCompatible _ ((toPointFamily hx₀ F).criticalMap_toIntersection hj)
      ((toPointFamily hx₀ F).vanishingCyclesPullback k)
  refine ⟨K, hc, fun F => (H F).choose, fun {d' d F' F} g => ?_⟩
  exact (InverseImageIso.IsCompatible.comp_iff (H F).choose_spec
    (hc' := g.criticalMap_toIntersection hj) (p' := g.vanishingCyclesPullback k)
    (hr := (g.comp (toPointFamily hx₀ F)).criticalMap_toIntersection hj)
    (r := (g.comp (toPointFamily hx₀ F)).vanishingCyclesPullback k)
    (g.Q_map_vanishingCyclesPullback_comp (toPointFamily hx₀ F) k)).2 (H F').choose_spec

end FurtherTheory.LagrangianFloer

end
