/-
Maps between the Lagrangians of two pairs.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ComposePullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.InverseImageIso
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OpenVanishingPullback

/-!
# Maps between the Lagrangians of two pairs

Maps between the Lagrangians of two pairs, and between the lines of their spin structures, carry
charts of one pair to charts of the other one and pull back vanishing cycles.

## Main definitions

* `FurtherTheory.LagrangianFloer.SpinMap P' P`: the maps of Lagrangians and of homomorphisms between
  the lines.

## Main results

* `FurtherTheory.LagrangianFloer.SpinMap.isPerverseSheafOfPair`: if the charts of a pair are carried
  to charts of another one, then both have the same perverse sheaf.
-/

open CategoryTheory TopologicalSpace Topology Set Bundle
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {n : ℕ}

/-- Maps of the Lagrangians of a pair to those of another one, with a map of the homomorphisms
between the lines of their spin structures. -/
structure SpinMap (P' P : LagrangianPair n) where
  /-- The map of the first Lagrangian. -/
  fst : C(P'.fst.carrier, P.fst.carrier)
  /-- The map of the second Lagrangian. -/
  snd : C(P'.snd.carrier, P.snd.carrier)
  /-- The map of homomorphisms. -/
  hom : C(TotalSpace (ℂ →L[ℂ] ℂ) (spinHom P'), TotalSpace (ℂ →L[ℂ] ℂ) (spinHom P))
  proj_hom : ∀ ϑ, (hom ϑ).proj = (fst ϑ.proj.1, snd ϑ.proj.2)
  injective : ∀ ϑ ϑ', ϑ.proj = ϑ'.proj → hom ϑ = hom ϑ' → ϑ = ϑ'

variable {P' P : LagrangianPair n} (e : SpinMap P' P)

namespace SpinMap

/-- The chart `c` is given by the chart `c'` on the images of the points of the two Lagrangians. -/
structure Carries (c' : LZeroChart P') (c : LZeroChart P) : Prop where
  fst : ∀ x : P'.fst.carrier, x.1 ∈ c'.toChart.source →
    (e.fst x).1 ∈ c.toChart.source ∧ c.toChart (e.fst x) = c'.toChart x
  snd : ∀ x : P'.snd.carrier, x.1 ∈ c'.toChart.source →
    (e.snd x).1 ∈ c.toChart.source ∧ c.toChart (e.snd x) = c'.toChart x
  potential : EqOn c'.potential c.potential c'.base
  isRoot : ∀ ϑ : TotalSpace (ℂ →L[ℂ] ℂ) (spinHom P'), ϑ.proj.1.1 ∈ c'.toChart.source →
    ϑ.proj.2.1 ∈ c'.toChart.source → c'.IsRoot ϑ → c.IsRoot (e.hom ϑ)

namespace Carries

variable {e} {d : ℕ} {F' : LZeroChartFamily P' d} {F : LZeroChartFamily P d}
  (h : ∀ t, e.Carries (F'.chart t) (F.chart t))

include h

theorem differential_eq {t : Coord d} {q : Coord n} (hq : q ∈ (F'.chart t).base) :
    differential (F'.chart t).potential q = differential (F.chart t).potential q := by
  have e : (F'.chart t).potential =ᶠ[𝓝 q] (F.chart t).potential :=
    Filter.eventually_of_mem ((F'.chart t).isOpen_base.mem_nhds hq) (h t).potential
  funext i
  rw [differential, differential, e.fderiv_eq]

theorem fst_zeroPoint (z : F'.base) : (e.fst (F'.zeroPoint z)).1 ∈ (F.chart z.1.1).toChart.source ∧
    (F.chart z.1.1).toChart (e.fst (F'.zeroPoint z)) = (z.1.2, 0) :=
  have h' := (h z.1.1).fst (F'.zeroPoint z) ((F'.chart z.1.1).toChart.map_target z.2)
  ⟨h'.1, h'.2.trans ((F'.chart z.1.1).toChart.right_inv z.2)⟩

theorem mem_base (z : F'.base) : z.1 ∈ F.base := by
  have := (F.chart z.1.1).toChart.map_source (fst_zeroPoint h z).1
  rwa [(fst_zeroPoint h z).2] at this

/-- The map of bases. -/
def baseMap : C(F'.base, F.base) :=
  ⟨fun z => ⟨z.1, mem_base h z⟩, by fun_prop⟩

theorem isOpenEmbedding_baseMap : IsOpenEmbedding (baseMap h) :=
  .of_comp _ F.base.isOpen.isOpenEmbedding_subtypeVal F'.base.isOpen.isOpenEmbedding_subtypeVal

theorem zeroPoint_baseMap (z : F'.base) : F.zeroPoint (baseMap h z) = e.fst (F'.zeroPoint z) := by
  have := (F.chart z.1.1).toChart.left_inv (fst_zeroPoint h z).1
  rw [(fst_zeroPoint h z).2] at this
  exact Subtype.ext this

theorem graphPoint_baseMap (z : F'.base) :
    F.graphPoint (baseMap h z) = e.snd (F'.graphPoint z) := by
  have hz := (F'.chart z.1.1).graph_mem _ z.2
  have h' := (h z.1.1).snd (F'.graphPoint z) ((F'.chart z.1.1).toChart.map_target hz)
  have := (F.chart z.1.1).toChart.left_inv h'.1
  rw [h'.2, show (F'.chart z.1.1).toChart (F'.graphPoint z) = _ from
    (F'.chart z.1.1).toChart.right_inv hz, differential_eq h z.2] at this
  exact Subtype.ext this

theorem mapsTo_critical : MapsTo (baseMap h) F'.critical F.critical := fun z hz =>
  (differential_eq h z.2).symm.trans hz

/-- The map of critical sets. -/
def criticalMap : TopCat.of F'.critical ⟶ TopCat.of F.critical :=
  restrictMap (baseMap h) (mapsTo_critical h)

/-- The map of double covers. -/
def rootMap : C(F'.rootCover, F.rootCover) where
  toFun p := ⟨(baseMap h p.1.1, e.hom p.1.2), by
    rw [zeroPoint_baseMap, graphPoint_baseMap, e.proj_hom, p.2.1],
    (h _).isRoot _ (by
      rw [p.2.1]
      exact (F'.chart p.1.1.1.1).toChart.map_target p.1.1.2) (by
      rw [p.2.1]
      exact (F'.chart p.1.1.1.1).toChart.map_target ((F'.chart _).graph_mem _ p.1.1.2)) p.2.2⟩
  continuous_toFun := (((baseMap h).continuous.comp (continuous_fst.comp
    continuous_subtype_val)).prodMk (e.hom.continuous.comp
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _

theorem eq_of_rootMap_eq (y z : F'.rootCover) (hp : y.1.1 = z.1.1)
    (hm : rootMap h y = rootMap h z) : y = z :=
  Subtype.ext (Prod.ext hp (e.injective _ _ (by rw [y.2.1, z.2.1, hp])
    (congrArg (fun p : F.rootCover => p.1.2) hm)))

/-- The map of vanishing cycles. -/
def vanishingCyclesPullback (k : Type) [CommRing k] :
    inverseImage k (criticalMap h) (F.vanishingCycles k) ⟶ F'.vanishingCycles k :=
  inverseImageShift (LagrangianFloer.vanishingCyclesPullback k (baseMap h) (rootMap h)
    (fun z => (h _).potential z.2) (mapsTo_critical h) (fun _ => rfl) (eq_of_rootMap_eq h))
      ((n : ℤ) - 1)

theorem isIso_Q_map_vanishingCyclesPullback (k : Type) [CommRing k] :
    IsIso (DerivedCategory.Q.map (vanishingCyclesPullback h k)) := by
  have := quasiIso_vanishingCyclesPullback (k := k) (hp := F.isDoubleCovering)
    (hp' := F'.isDoubleCovering) (hX := F.potentialMap_eq_zero) (hX' := F'.potentialMap_eq_zero)
    (baseMap h) (rootMap h) (fun z => (h _).potential z.2) (mapsTo_critical h) (fun _ => rfl)
    (eq_of_rootMap_eq h) (isOpenEmbedding_baseMap h)
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (quasiIso_inverseImageShift _ _)

variable {X : TopCat.{0}} {j : X → P.ambient} {j' : X → P'.ambient} (hj : IsIntersection P j)
  (hj' : IsIntersection P' j') (hjj' : ∀ x hx, (e.fst ⟨j' x, hx⟩).1 = j x)

include hjj' in
theorem criticalMap_toIntersection :
    criticalMap h ≫ F.toIntersection hj = F'.toIntersection hj' := by
  ext z : 1
  refine hj.isEmbedding.injective ((F.apply_toIntersection hj (criticalMap h z)).trans ?_)
  refine (congrArg Subtype.val (zeroPoint_baseMap h z.1)).trans ?_
  rw [← hjj' _ (F'.apply_toIntersection hj' z ▸ (F'.symm_mem_inter z).1)]
  exact congrArg (fun x => (e.fst x).1) (Subtype.ext (F'.apply_toIntersection hj' z).symm)

end Carries

/-- **Perverse sheaves and maps of Lagrangians.** -/
theorem isPerverseSheafOfPair {k : Type} [CommRing k] {X : TopCat.{0}} {j : X → P.ambient}
    {j' : X → P'.ambient} {hj : IsIntersection P j} {hj' : IsIntersection P' j'}
    (hjj' : ∀ x hx, (e.fst ⟨j' x, hx⟩).1 = j x)
    {τ : ∀ {d}, LZeroChartFamily P' d → LZeroChartFamily P d}
    (hτ : ∀ {d} (F : LZeroChartFamily P' d) t, e.Carries (F.chart t) ((τ F).chart t))
    (hg : ∀ {d' d} {F' : LZeroChartFamily P' d'} {F : LZeroChartFamily P' d} (g : F'.Hom F),
      (∀ t, ((τ F').chart t).toChart.source.Nonempty → AnalyticAt ℂ g.param t) ∧
        ∀ t, ((τ F').chart t).IsRestriction ((τ F).chart (g.param t)))
    {K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))} (hK : IsPerverseSheafOfPair k hj K)
    (hX : ∀ x : X, ∃ c : LZeroChart P', j' x ∈ c.toChart.source) :
    IsPerverseSheafOfPair k hj' K := by
  obtain ⟨-, θ, hθ⟩ := hK
  have H {d : ℕ} (F : LZeroChartFamily P' d) := by
    have := Carries.isIso_Q_map_vanishingCyclesPullback (hτ F) k
    exact (θ (τ F)).exists_isCompatible _ (Carries.criticalMap_toIntersection (hτ F) hj hj' hjj')
      (Carries.vanishingCyclesPullback (hτ F) k)
  refine ⟨hX, fun F => (H F).choose, fun {d' d F' F} g => ?_⟩
  let g' : (τ F').Hom (τ F) := ⟨g.param, hg g⟩
  have hr (y) : (g'.rootMap (Carries.rootMap (hτ F') y)).1.1 =
    g'.baseMap (Carries.baseMap (hτ F') y.1.1) := rfl
  have hr' (y z : F'.rootCover) (hp : y.1.1 = z.1.1) (hm : g'.rootMap (Carries.rootMap (hτ F') y) =
      g'.rootMap (Carries.rootMap (hτ F') z)) : y = z :=
    Carries.eq_of_rootMap_eq (hτ F') y z hp (Subtype.ext (Prod.ext (Subtype.ext
      (congrArg (fun p : F'.base => p.1) hp)) (congrArg (fun p : (τ F).rootCover => p.1.2) hm)))
  have hf (u : F'.base) : F'.potentialMap u =
      (τ F).potentialMap (g'.baseMap (Carries.baseMap (hτ F') u)) :=
    ((hτ F' _).potential u.2).trans
      ((g'.isRestriction _).potential_eqOn (Carries.mem_base (hτ F') u))
  have hG : MapsTo (g'.baseMap.comp (Carries.baseMap (hτ F'))) F'.critical (τ F).critical :=
    g'.mapsTo_critical.comp (Carries.mapsTo_critical (hτ F'))
  have h₁ := Q_map_inverseImageShift_comp (Q_map_vanishingCyclesPullback_comp (k := k)
    (hp := (τ F).isDoubleCovering) (hp' := (τ F').isDoubleCovering) (hp'' := F'.isDoubleCovering)
    (hX := (τ F).potentialMap_eq_zero) (hX' := (τ F').potentialMap_eq_zero)
    (hX'' := F'.potentialMap_eq_zero) (G := g'.baseMap) (m := g'.rootMap)
    (G' := Carries.baseMap (hτ F')) (m' := Carries.rootMap (hτ F'))
    (hf := fun z => (g'.isRestriction _).potential_eqOn z.2) (hG := g'.mapsTo_critical)
    (hm := fun _ => rfl) (hm' := fun _ _ h h' => Subtype.ext (Prod.ext h
      (congrArg (fun p : (τ F).rootCover => p.1.2) h'))) (hf' := fun z => (hτ F' _).potential z.2)
    (hG' := Carries.mapsTo_critical (hτ F')) (hn := fun _ => rfl)
    (hn' := Carries.eq_of_rootMap_eq (hτ F')) hf hG hr hr') ((n : ℤ) - 1)
  have h₂ := Q_map_inverseImageShift_comp (Q_map_vanishingCyclesPullback_comp (k := k)
    (hp := (τ F).isDoubleCovering) (hp' := F.isDoubleCovering) (hp'' := F'.isDoubleCovering)
    (hX := (τ F).potentialMap_eq_zero) (hX' := F.potentialMap_eq_zero)
    (hX'' := F'.potentialMap_eq_zero)
    (G := Carries.baseMap (hτ F)) (m := Carries.rootMap (hτ F)) (G' := g.baseMap) (m' := g.rootMap)
    (hf := fun z => (hτ F _).potential z.2) (hG := Carries.mapsTo_critical (hτ F))
    (hm := fun _ => rfl) (hm' := Carries.eq_of_rootMap_eq (hτ F))
    (hf' := fun z => (g.isRestriction _).potential_eqOn z.2) (hG' := g.mapsTo_critical)
    (hn := fun _ => rfl) (hn' := fun _ _ h h' => Subtype.ext (Prod.ext h
      (congrArg (fun p : F.rootCover => p.1.2) h'))) hf hG hr hr') ((n : ℤ) - 1)
  have hc := Carries.criticalMap_toIntersection (hτ F') hj hj' hjj'
  have hr := (Category.assoc _ _ _).trans ((congrArg (CategoryStruct.comp _)
    (g'.criticalMap_toIntersection hj)).trans hc)
  exact ((H F).choose_spec.comp_iff h₂).2
    (((hθ g').comp_iff (hc' := hc) (hr := hr) h₁).1 (H F').choose_spec)

end SpinMap

end FurtherTheory.LagrangianFloer

end
