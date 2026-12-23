/-
The product cylinder without perturbation induces the identity.
-/
import Canon.Lemmas.GaugeAnalysis.WebChainMapValues
import Canon.Lemmas.GaugeAnalysis.WebCriticalClass
import Canon.Lemmas.GaugeAnalysis.WebTemporalGauge.Instanton
import Canon.Lemmas.Supplements.InstantonWeb.GoodOver
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ConstantPath

/-!
# The product cylinder induces the identity

Over a compact bifold whose data are good without perturbation the instantons of index zero on the
product cylinder are, up to isomorphism, the critical points, constant in time.  So each generator
goes to itself, and the map on homology is the identity.

## Main definition

* `GaugeAnalysis.WebTemporalGauge.productCylinder`: the product cylinder of data.

## Main results

* `GaugeAnalysis.WebTemporalGauge.chainMap_productCylinder`: the map of chains.
* `GaugeAnalysis.WebTemporalGauge.inducesMap_productCylinder_iff`: the map on homology.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis.BifoldConnection
open FurtherProofs.Orbifold.Official (hasIndex_const_nil)

noncomputable section

namespace GaugeAnalysis.WebTemporalGauge

open WebProductCylinder

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M}

/-- The product cylinder of the data of a bifold. -/
abbrev productCylinder (a : FloerData I S U w) :
    CylinderCobordism a.metric a.perturbation a.metric a.perturbation
      (univ ×ˢ S) (univ ×ˢ U : Set (ℝ × M)) (univ ×ˢ w) :=
  cobordism a.isOriented a.convex_domain a.metric a.perturbation

end Definition

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {S U w : Set M} {a : FloerData I S U w} (hπ : a.perturbation = [])

include hπ in
/-- Data that are good without perturbation give a good product cylinder. -/
theorem isGoodUpTo_productCylinder : (productCylinder a).IsGoodUpTo 1 := by
  obtain ⟨A, hA, hc, g, π, hg⟩ := a
  obtain rfl : π = noPerturbation A U w := hπ
  exact isGoodUpTo_cobordism (isGoodUpTo_mono (by norm_num) hg)

variable (hc : ∀ i, Convex ℝ (a.atlas.domain i))
include hπ hc

/-- **The map of chains of the product cylinder is the identity.** -/
theorem chainMap_productCylinder : (productCylinder a).chainMap = LinearMap.id := by
  obtain ⟨A, hA, hc, g, π, hg⟩ := a
  obtain rfl : π = noPerturbation A U w := hπ
  let a : FloerData I S U w := ⟨A, hA, hc, g, noPerturbation A U w, hg⟩
  have hg0 : IsGoodUpTo g (noPerturbation A U w) 0 := isGoodUpTo_mono (by norm_num) hg
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  induction x using Quot.ind with
  | mk c =>
    have hV : ∀ i, ∀ x ∈ A.domain i, ∀ μ,
        (noPerturbation A U w).gradient g c.1.spin c.1.form i x μ = 0 := fun i x _ μ => by
      rw [FlatModel.gradient_nil_eq]
      rfl
    refine (productCylinder a).chainMap_single_eq_single
      ⟨(marked c.1, c.1, c.1), isInstanton_marked_of_critical hA c.2 hV,
        (hasIndex_marked_iff hA c.2 0).2
          (hasIndex_const_nil g hA hc c.1.isConnection (Supplements.isGoodOver hg c.1 c.2).1),
        rfl, rfl⟩
      (fun T T' => ?_) fun z hz => ?_
    · obtain ⟨T, hT, hi, e, -⟩ := T
      obtain ⟨T', hT', hi', e', -⟩ := T'
      obtain ⟨-, τ, hτ⟩ := isIso_of_hasIndex_zero (hA := hA) hg0 hT hi
      obtain ⟨-, τ', hτ'⟩ := isIso_of_hasIndex_zero (hA := hA) hg0 hT' hi'
      obtain ⟨σ, hσ⟩ := (criticalClass_eq_iff a _ _).1 (e.trans e'.symm)
      exact ⟨_, isIso_trans (isIso_trans (isIso_symm hτ) (isIso_marked hσ)) hτ'⟩
    · refine ⟨fun T => hz ?_⟩
      obtain ⟨T, hT, hi, e, e'⟩ := T
      obtain ⟨⟨τ, hτ⟩, -⟩ := isIso_of_hasIndex_zero (hA := hA) hg0 hT hi
      exact e'.symm.trans (((criticalClass_eq_iff a _ _).2 ⟨τ, hτ⟩).symm.trans e)

/-- **The product cylinder induces the identity on homology** and no other map. -/
theorem inducesMap_productCylinder_iff (f : a.homology →ₗ[ZMod 2] a.homology) :
    (productCylinder a).InducesMap f ↔ f = LinearMap.id := by
  have h := chainMap_productCylinder hπ hc
  have h' : (productCylinder a).chainMap ∘ₗ a.differential =
      a.differential ∘ₗ (productCylinder a).chainMap := by rw [h]; rfl
  constructor
  · refine fun hf => hf.eq_id h' fun z _ => ?_
    rw [h, LinearMap.id_apply, sub_self]
    exact zero_mem _
  · rintro rfl
    refine (CylinderCobordism.inducesMap_iff_of_comm (isGoodUpTo_productCylinder hπ) h').2
      fun z y hy => ?_
    rw [h] at hy
    exact congrArg Submodule.Quotient.mk (Subtype.ext hy)

end GaugeAnalysis.WebTemporalGauge

end
