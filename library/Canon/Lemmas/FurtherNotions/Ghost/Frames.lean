/-
The preferred frames of the ghost vacua of a pointed curve.
-/
import Canon.Lemmas.FurtherNotions.Ghost.Evaluation
import Canon.Lemmas.FurtherNotions.Ghost.FormFamilies

/-!
# Preferred frames exist

On a pointed curve the locally constant functions, the one-forms with unit periods on a Lagrangian
subgroup and polar parts dual to them satisfy what the existence of ghost vacua needs.

## Main results

* `FurtherNotions.Ghost.exists_componentPoints`: one point for each component.
* `FurtherNotions.Ghost.HasUnitPeriods.isCurveData`: the data of a pointed curve.
* `FurtherNotions.Ghost.HasUnitPeriods.exists_isPreferredFrame`: the preferred frame.
-/

noncomputable section

open AlgebraicTopology BordismB FarTopology.ConformalBlocks HahnSeries
open FarTopology.ConformalBlocks.Connection (monomialAt residueSum)
open CFT.InsertionData (powerTuples monomialTuples)

namespace FurtherNotions.Ghost

/-- The tuples of polar parts are their own polar parts. -/
theorem polarPart_of_mem_monomialTuples {ι : Type*} [DecidableEq ι] {f : ι → LaurentSeries ℂ}
    (hf : f ∈ monomialTuples ι) : polarPart f = f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hx
    funext j
    ext k
    rw [coeff_polarPart, CFT.InsertionData.polarMonomial]
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same, coeff_single]
      by_cases hk : k = -((n : ℤ) + 1)
      · rw [if_pos hk, if_pos (by omega)]
      · rw [if_neg hk, ite_self]
    · simp [hj]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, hx]

variable {S : MarkedSurface} {m : ℕ} {c : PointedCurve S m}
  {L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}

/-- **One point for each component** of a pointed curve. -/
theorem exists_componentPoints (c : PointedCurve S m) :
    ∃ (h : ℕ) (q : Fin h → PointIndex S m),
      ∀ x, ∃! k, c.point (q k) ∈ connectedComponent x := by
  classical
  have := S.surface.finite_connectedComponents
  have : Fintype (ConnectedComponents S.surface.carrier) := Fintype.ofFinite _
  have h1 : ∀ K : ConnectedComponents S.surface.carrier,
      ∃ i, ConnectedComponents.mk (c.point i) = K := fun K => by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe K
    obtain ⟨i, hi⟩ := c.exists_point_mem y
    exact ⟨i, ConnectedComponents.coe_eq_coe'.2 hi⟩
  choose i hi using h1
  let e := (Fintype.equivFin (ConnectedComponents S.surface.carrier)).symm
  refine ⟨_, i ∘ e, fun x => ⟨e.symm (ConnectedComponents.mk x), ?_, fun k hk => ?_⟩⟩
  · refine ConnectedComponents.coe_eq_coe'.1 ?_
    rw [Function.comp_apply, e.apply_symm_apply, hi]
  · rw [← ConnectedComponents.coe_eq_coe'.2 hk, Function.comp_apply, hi, e.symm_apply_apply]

variable {g h : ℕ} {θ : Fin g → CovectorField S.surface.carrier}
  {w p : Fin g → PointIndex S m → LaurentSeries ℂ} {q : Fin h → PointIndex S m}

open scoped Classical in
/-- **The data of a pointed curve** which the existence of ghost vacua uses. -/
theorem HasUnitPeriods.isCurveData (hθ : HasUnitPeriods c L θ) (hL : S.surface.IsCupLagrangian L)
    (hw : ∀ j i, IsFormExpansion (θ j) (c.insertion.coord i) (w j i))
    (hp : ∀ i, polarPart (p i) = p i)
    (hpw : ∀ i j, residueSum (p i) (w j) = if i = j then 1 else 0)
    (hq : ∀ x, ∃! k, c.point (q k) ∈ connectedComponent x) :
    IsCurveData c.insertion.expansions p w
      (fun k j => single 0 (if c.point j ∈ connectedComponent (c.point (q k)) then 1 else 0))
      q := by
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  let P : CFT.InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  have hC := c.complexStructure.hasRegularCharts
  refine ⟨hp, fun j i => ?_, fun j f hf => ?_, hpw, fun y => ?_, fun k => ⟨?_, fun j n hn => ?_⟩,
    fun f hf => ?_, fun k j => ?_⟩
  · obtain ⟨d, hd0, hd⟩ := exists_isFormExpansion_of_isHolomorphicFormOn P (i := i) (hθ.1 j)
      isOpen_univ (Set.mem_univ _)
    rw [(hw j i).unique hC (P.2 i).1 (zero_mem_coord_target P i) hd]
    exact hd0
  · exact residueSum_eq_zero_of_mem_expansions P hC (isHolomorphicFormOn_of_mem (hθ.1 j) _) (hw j)
      hf
  · obtain ⟨f, hf, hr⟩ := hθ.exists_sub_add_mem hL hw hpw y
    rw [show y - ∑ i, residueSum y (w i) • p i = f - (f - y + ∑ i, residueSum y (w i) • p i) by
      abel]
    exact sub_mem (Submodule.mem_sup_left hf) (Submodule.mem_sup_right hr)
  · exact indicator_mem_expansions P (c.point (q k))
  · exact coeff_single_of_ne hn.ne
  · obtain ⟨F, hF, hfF⟩ := exists_eq_single_of_mem_powerTuples P hf.1 hf.2
    have hsum : f = ∑ k, F (c.point (q k)) • fun j => (single (0 : ℤ)
        (if c.point j ∈ connectedComponent (c.point (q k)) then (1 : ℂ) else 0) :
          LaurentSeries ℂ) := funext fun j => by
      obtain ⟨k₀, hk₀, huniq⟩ := hq (c.point j)
      have hFj : F (P.point j) = F (c.point (q k₀)) := hF.apply_eq_of_isPreconnected
        isPreconnected_connectedComponent (mem_connectedComponent (x := c.point j)) hk₀
      rw [Finset.sum_apply, Finset.sum_eq_single k₀ (fun k _ hk => ?_) (by simp), Pi.smul_apply,
        if_pos (connectedComponent_eq hk₀ ▸ mem_connectedComponent), hfF]
      · ext n
        rw [HahnSeries.coeff_smul, coeff_single, coeff_single, hFj]
        split_ifs <;> simp
      · rw [Pi.smul_apply, if_neg fun hj => hk (huniq k ?_)]
        · simp
        · exact connectedComponent_eq hj ▸ mem_connectedComponent
    rw [hsum]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [coeff_single_same]
    refine if_congr ⟨fun hj => ?_, ?_⟩ rfl rfl
    · exact (hq (c.point (q k))).unique mem_connectedComponent hj
    · rintro rfl
      exact mem_connectedComponent

/-- **The preferred frame**, which vanishes at the vectors of another charge. -/
theorem HasUnitPeriods.exists_isPreferredFrame (hθ : HasUnitPeriods c L θ)
    (hL : S.surface.IsCupLagrangian L)
    (hw : ∀ j i, IsFormExpansion (θ j) (c.insertion.coord i) (w j i))
    (hq : ∀ x, ∃! k, c.point (q k) ∈ connectedComponent x) :
    ∃ e : Module.Dual ℂ (Fock (PointIndex S m)), IsPreferredFrame c L e ∧
      (∀ f : Fin g → PointIndex S m → LaurentSeries ℂ,
        e (zeroModes f q) = Matrix.det fun i j => residueSum (f i) (w j)) ∧
        ∀ v, chargePart ((h : ℤ) - g) v = 0 → e v = 0 := by
  classical
  obtain ⟨p, hp, hpw⟩ := hθ.exists_dual_tuples hw
  obtain ⟨e, hE, hE', hdet, hcharge⟩ := (hθ.isCurveData hL hw
    (fun i => polarPart_of_mem_monomialTuples (hp i)) hpw hq).exists_frame
  refine ⟨e, ⟨⟨hE, fun η u hη hu => hE' u fun f hf => ?_⟩, g, h, θ, w, q, hθ, hw, hq, hdet⟩, hdet,
    hcharge⟩
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  let P : CFT.InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  exact residueSum_eq_zero_of_mem_expansions P c.complexStructure.hasRegularCharts hη hu hf

end FurtherNotions.Ghost
