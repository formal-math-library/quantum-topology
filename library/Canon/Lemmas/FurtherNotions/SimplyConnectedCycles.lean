/-
Vanishing cycles of the zero function on a simply connected space.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ConstantSheaf
import Canon.Lemmas.FurtherTheory.LagrangianFloer.Cotangent
import Canon.Lemmas.FurtherTheory.LagrangianFloer.DerivedMap
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SingleChart
import Canon.Lemmas.FurtherTheory.LagrangianFloer.VanishingTriangle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Vanishing cycles of the zero function on a simply connected space

A double cover of a simply connected space is trivial, so its local system is constant, and the
vanishing cycles of the zero function with coefficients in it are the constant sheaf in one degree.
Every point of the zero section of a cotangent bundle, in the part of the zero function, has an
`L₀`-chart with a simply connected base.

## Main results

* `FurtherNotions.SimplyConnectedCycles.nonempty_inverseImage_iso_of_section`,
  `FurtherNotions.SimplyConnectedCycles.nonempty_inverseImage_iso`: the vanishing cycles.
* `FurtherNotions.SimplyConnectedCycles.exists_chart`: the charts.
-/

open CategoryTheory TopologicalSpace FurtherTheory.LagrangianFloer Cotangent
open FarTopology.SkeinFloer (rankOneSheaf)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SimplyConnectedCycles

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard graphChartedSpace graph_isManifold

/-- The inverse image of a constant sheaf in one degree. -/
theorem nonempty_inverseImage_single_iso (k : Type) [CommRing k] {X Y : TopCat.{0}} (y : X ⟶ Y)
    (b : ℤ) : Nonempty (inverseImage k y
      ((CochainComplex.singleFunctor _ b).obj (rankOneSheaf k Y)) ≅
        (CochainComplex.singleFunctor _ b).obj (rankOneSheaf k X)) :=
  ⟨(HomologicalComplex.singleMapHomologicalComplex _ (ComplexShape.up ℤ) b).app _ ≪≫
    (CochainComplex.singleFunctor _ b).mapIso
      (@asIso _ _ _ _ _ (isIso_adjunct_unitSheafMap (k := k) y))⟩

section ZeroFunction

variable {k : Type} [CommRing k] {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}
  (hp : IsDoubleCovering p) {F : Type*} [FunLike F U ℂ] [ContinuousMapClass F U ℂ] {f : F}
  (hf : ∀ u, f u = 0) {X : Set U} (hX : X ⊆ f ⁻¹' {0}) {Y : TopCat.{0}} (y : TopCat.of X ⟶ Y)
  {a b : ℤ} (h : b = -1 - a) {K : CochainComplex (Y.Sheaf (ModuleCat.{0} k)) ℤ}
  (e : DerivedCategory.Q.obj K ≅ (DerivedCategory.singleFunctor _ b).obj (rankOneSheaf k Y))
include hf h e

/-- **The vanishing cycles of the zero function**, with coefficients in the local system of a double
cover with a section, are the inverse image of a complex with one constant cohomology sheaf. -/
theorem nonempty_inverseImage_iso_of_section {s : C(U, Q)} (hs : ∀ x, p (s x) = x) :
    Nonempty (DerivedCategory.Q.obj (inverseImage k y K) ≅
      DerivedCategory.Q.obj ((vanishingCycles k f hp hX)⟦a⟧)) := by
  let i : TopCat.of X ⟶ TopCat.of U := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let t := trivialLocalSystemIso k hp hs
  obtain ⟨c⟩ := nonempty_vanishingIso_of_eq_zero f i hf (localSystem k hp)
  obtain ⟨c₀⟩ := nonempty_inverseImage_single_iso k i 0
  obtain ⟨c₁⟩ := nonempty_inverseImage_single_iso k y b
  let Φ := DerivedCategory.singleFunctors ((TopCat.of X).Sheaf (ModuleCat.{0} k))
  let R := rankOneSheaf k (TopCat.of X)
  have e₀ : DerivedCategory.Q.obj ((inverseImageFunctor k i).obj (localSystem k hp)) ≅
      (Φ.functor 0).obj R :=
    DerivedCategory.Q.mapIso ((inverseImageFunctor k i).mapIso t.symm ≪≫ c₀)
  have e₁ : DerivedCategory.Q.obj (inverseImage k y K) ≅ (Φ.functor b).obj R :=
    derivedIso _ e ≪≫ DerivedCategory.Q.mapIso c₁
  exact ⟨e₁ ≪≫ (((Φ.shiftIso a b (-1) (by lia)).app R).symm ≪≫
    (shiftFunctor _ a).mapIso (((Φ.shiftIso 1 (-1) 0 (by lia)).app R).symm ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso e₀.symm ≪≫ c.symm)) ≪≫
    ((DerivedCategory.Q.commShiftIso a).app _).symm⟩

/-- **The vanishing cycles of the zero function on a simply connected space** are the inverse image
of a complex with one constant cohomology sheaf. -/
theorem nonempty_inverseImage_iso [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] :
    Nonempty (DerivedCategory.Q.obj (inverseImage k y K) ≅
      DerivedCategory.Q.obj ((vanishingCycles k f hp hX)⟦a⟧)) := by
  obtain ⟨u⟩ : Nonempty U := inferInstance
  obtain ⟨q, hq⟩ : (p ⁻¹' {u}).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hp.2]; simp)
  obtain ⟨s, ⟨-, hs⟩, -⟩ :=
    hp.1.existsUnique_continuousMap_lifts (ContinuousMap.id U) u q hq
  exact nonempty_inverseImage_iso_of_section hp hf hX y h e (congrFun hs)

end ZeroFunction

variable {n : ℕ} {U : Opens (Coord n)} [Nonempty U]

/-- **Charts with simply connected bases** for the zero function. -/
theorem exists_chart (S₀ S₁ : CanonicalRoot n (graph (zeroOn U))) {x : Coord n × Coord n}
    (hx : x ∈ graph (zeroOn U)) : ∃ c : LZeroChart (pair (zeroOn U) S₀ S₁),
      x ∈ c.toChart.source ∧ c.potential = 0 ∧ SimplyConnectedSpace c.toFamily.base ∧
        LocallyPathConnectedSpace c.toFamily.base := by
  obtain ⟨r, hr, hU⟩ := Metric.isOpen_iff.1 U.isOpen x.1 hx.1
  let V : Set (Coord n × Coord n) := Prod.fst ⁻¹' Metric.ball x.1 r
  let e := OpenPartialHomeomorph.ofSet V (Metric.isOpen_ball.preimage continuous_fst)
  let c : LZeroChart (pair (zeroOn U) S₀ S₁) :=
    { iso := e
      potential := 0
      iso_mem_maximalAtlas := (contDiffGroupoid ω
        𝓘(ℂ, Coord n × Coord n)).mem_maximalAtlas_of_mem_groupoid (ofSet_mem_contDiffGroupoid _)
      iso_form_eq := fun x _ v w => by
        rw [show ⇑e = id from rfl, mfderiv_id]
        rfl
      iso_zero_mem := fun a ha => ha
      iso_analyticOn := fun _ _ => analyticAt_const
      iso_graph_mem := fun q hq => hq
      iso_mem_fst_iff := fun x hx => mem_graph_zeroOn.trans (and_iff_right (hU hx))
      iso_mem_snd_iff := fun x hx => and_iff_right (hU hx) }
  have hc : c.toChart = e := c.toChart_eq_iso fun _ _ _ => rfl
  have hb (z : Coord 0 × Coord n) : z ∈ c.toFamily.base ↔ z.2 ∈ Metric.ball x.1 r := by
    show (z.2, 0) ∈ c.toChart.target ↔ _
    rw [hc]
    exact Iff.rfl
  have hconv : Convex ℝ (c.toFamily.base : Set (Coord 0 × Coord n)) := by
    rw [show (c.toFamily.base : Set (Coord 0 × Coord n)) = Prod.snd ⁻¹' Metric.ball x.1 r from
      Set.ext hb]
    exact (convex_ball x.1 r).linear_preimage (LinearMap.snd ℝ _ _)
  have : ContractibleSpace c.toFamily.base :=
    hconv.contractibleSpace ⟨(0, x.1), (hb _).2 (Metric.mem_ball_self hr)⟩
  refine ⟨c, ?_, rfl, inferInstance, c.toFamily.base.isOpen.locallyPathConnectedSpace⟩
  rw [hc]
  exact Metric.mem_ball_self (x := x.1) hr

end FurtherNotions.SimplyConnectedCycles

end
