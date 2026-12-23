import Canon.Lemmas.FurtherNotions.EllipticCurve.Points
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Projective Weierstrass curves are proper

We check the valuative criterion with homogeneous coordinates.

## Main results

* `FurtherNotions.WeierstrassScheme.isProper_structureMap`: Weierstrass curves are proper.
* `FurtherNotions.WeierstrassScheme.of_chart`: local properties can be checked on the charts.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective

universe u

noncomputable section

namespace FurtherNotions.WeierstrassScheme

/-- Finitely many elements of the fraction field of a valuation ring, not all zero, can be rescaled
to elements of the ring one of which is one. -/
theorem exists_primitive_multiple (O : Type*) {K : Type*} [CommRing O] [IsDomain O]
    [ValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] {ι : Type*} [Finite ι]
    (P : ι → K) (hP : P ≠ 0) :
    ∃ (c : K) (Q : ι → O) (i : ι), c ≠ 0 ∧ Q i = 1 ∧ c • P = algebraMap O K ∘ Q := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hP (Subsingleton.elim _ _)
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ValuationRing.valuation O K (P i)
  have h0 : P i ≠ 0 := by
    intro h
    refine hP (funext fun j => ?_)
    have := hi j
    rw [h, map_zero] at this
    exact (Valuation.zero_iff _).1 (le_zero_iff.1 this)
  have hQ (j : ι) : ∃ a : O, algebraMap O K a = (P i)⁻¹ * P j := by
    rw [← ValuationRing.mem_integer_iff, Valuation.mem_integer_iff, map_mul, map_inv₀,
      inv_mul_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0))]
    exact hi j
  choose Q hQ using hQ
  refine ⟨(P i)⁻¹, Q, i, inv_ne_zero h0, FaithfulSMul.algebraMap_injective O K ?_,
    funext fun j => (hQ j).symm⟩
  rw [hQ, inv_mul_cancel₀ h0, map_one]

variable {R : Type u} [CommRing R] {W : Projective R}

theorem exists_isUnit_of_equation {O : Type*} [CommRing O] [IsLocalRing O] [Algebra R O]
    {Q : Fin 3 → O} (hQ : (W⁄O).Equation Q) {j : Fin 3} (hj : IsUnit (Q j)) :
    ∃ i : Fin 2, IsUnit (Q i.succ) := by
  by_contra! h
  have h1 := (IsLocalRing.mem_maximalIdeal _).2 (h 0)
  have h2 := (IsLocalRing.mem_maximalIdeal _).2 (h 1)
  have h0 : Q 0 ∈ IsLocalRing.maximalIdeal O := by
    rw [equation_algebra_iff] at hQ
    refine Ideal.IsPrime.mem_of_pow_mem inferInstance 3 ?_
    rw [show Q 0 ^ 3 = (Q 1 ^ 2 + algebraMap R O W.a₁ * Q 0 * Q 1 +
      algebraMap R O W.a₃ * Q 1 * Q 2 - algebraMap R O W.a₂ * Q 0 ^ 2 -
        algebraMap R O W.a₄ * Q 0 * Q 2 - algebraMap R O W.a₆ * Q 2 ^ 2) * Q 2 by
      linear_combination -hQ]
    exact Ideal.mul_mem_left _ _ h2
  have : Q j ∈ IsLocalRing.maximalIdeal O := match j with
    | 0 => h0
    | 1 => h1
    | 2 => h2
  exact (IsLocalRing.mem_maximalIdeal _).1 this hj

section Valuative

variable {O K : Type u} [CommRing O] [IsDomain O] [ValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] [Algebra R O] [Algebra R K] [IsScalarTower R O K]

/-- Points with values in the fraction field of a valuation ring extend to the valuation ring. -/
theorem exists_extension (p : Spec (.of K) ⟶ scheme W)
    (hp : p ≫ structureMap W = Spec.map (CommRingCat.ofHom (algebraMap R K))) :
    ∃ l : Spec (.of O) ⟶ scheme W, Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ l = p ∧
      l ≫ structureMap W = Spec.map (CommRingCat.ofHom (algebraMap R O)) := by
  obtain ⟨i, P, hi, hP⟩ := exists_hasCoord_of_isLocalRing hp
  have h0 : P ≠ 0 := fun h => zero_ne_one ((congrFun h i.succ).symm.trans hi)
  obtain ⟨c, Q, j, hc, hj, hQ⟩ := exists_primitive_multiple O P h0
  have hcP := hP.smul hc.isUnit
  rw [hQ] at hcP
  have hQe : (W⁄O).Equation Q :=
    (Projective.baseChange_equation (f := IsScalarTower.toAlgHom R O K) W
      (FaithfulSMul.algebraMap_injective O K) Q).1 hcP.equation
  obtain ⟨i, hi⟩ := exists_isUnit_of_equation hQe (j := j) (hj ▸ isUnit_one)
  obtain ⟨l, hl⟩ := exists_hasCoord hQe hi
  exact ⟨l, (hl.map (IsScalarTower.toAlgHom R O K)).unique hcP, hl.comp_structureMap⟩

/-- Points with values in a valuation ring are determined by their restriction to the fraction
field. -/
theorem extension_unique {l l' : Spec (.of O) ⟶ scheme W}
    (hl : l ≫ structureMap W = Spec.map (CommRingCat.ofHom (algebraMap R O)))
    (hl' : l' ≫ structureMap W = Spec.map (CommRingCat.ofHom (algebraMap R O)))
    (h : Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ l =
      Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ l') : l = l' := by
  obtain ⟨i, P, hi, hP⟩ := exists_hasCoord_of_isLocalRing hl
  obtain ⟨j, Q, hj, hQ⟩ := exists_hasCoord_of_isLocalRing hl'
  obtain ⟨b, -, hb⟩ := (hP.map (IsScalarTower.toAlgHom R O K)).exists_smul
    ((show _ = _ from h) ▸ hQ.map (IsScalarTower.toAlgHom R O K))
  have hbi : algebraMap O K (Q i.succ) = b := by
    simpa [hi] using congrFun hb i.succ
  have hQP : Q = Q i.succ • P := funext fun k => FaithfulSMul.algebraMap_injective O K (by
    have := congrFun hb k
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, IsScalarTower.coe_toAlgHom'] at this
    rw [this, Pi.smul_apply, smul_eq_mul, map_mul, hbi])
  have hu : IsUnit (Q i.succ) := .of_mul_eq_one (P j.succ) ((congrFun hQP j.succ).symm.trans hj)
  exact (hP.smul hu).unique (hQP ▸ hQ)

end Valuative

variable (W)

/-- The cover of a projective Weierstrass curve by the charts `Y ≠ 0` and `Z ≠ 0`. -/
def chartCover : (scheme W).OpenCover where
  I₀ := Fin 2
  X i := Spec (.of (ChartRing W i.succ))
  f := chart W
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨exists_chart_eq W, inferInstance⟩

instance : CompactSpace ↥(scheme W) :=
  have (i : (chartCover W).I₀) : CompactSpace ((chartCover W).X i) :=
    inferInstanceAs (CompactSpace (Spec _))
  have : Finite (chartCover W).I₀ := inferInstanceAs (Finite (Fin 2))
  (chartCover W).compactSpace

variable {W} in
/-- Morphism properties that are local at the source can be checked on the charts. -/
theorem of_chart (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource P] {Y : Scheme.{u}}
    {f : scheme W ⟶ Y} (h : ∀ i, P (chart W i ≫ f)) : P f :=
  (IsZariskiLocalAtSource.iff_of_openCover (chartCover W)).2 h

theorem range_chart_inter (i j : Fin 2) :
    IsCompact (Set.range (chart W i) ∩ Set.range (chart W j)) := by
  have h (i : Fin 2) : IsCompact (Set.range (chart W i)) := isCompact_range (chart W i).continuous
  have h01 : Set.range (chart W 0) ∩ Set.range (chart W 1) =
      Set.range (overlapInl W ≫ chart W 1) := by
    ext x
    constructor
    · rintro ⟨⟨y, rfl⟩, z, hz⟩
      obtain ⟨w, rfl, -⟩ := (inl_eq_inr_iff _ _).1 hz
      exact ⟨w, hz⟩
    · rintro ⟨w, rfl⟩
      exact ⟨⟨overlapInr W w, congrArg (fun f => f w)
        (pushout.condition (f := overlapInl W) (g := overlapInr W)).symm⟩, ⟨overlapInl W w, rfl⟩⟩
  have h' : IsCompact (Set.range (chart W 0) ∩ Set.range (chart W 1)) := by
    rw [h01]
    exact isCompact_range (overlapInl W ≫ chart W 1).continuous
  match i, j with
  | 0, 0 => rw [Set.inter_self]; exact h 0
  | 1, 1 => rw [Set.inter_self]; exact h 1
  | 0, 1 => exact h'
  | 1, 0 => rw [Set.inter_comm]; exact h'

instance : QuasiSeparatedSpace ↥(scheme W) :=
  Scheme.quasiSeparatedSpace_of_isOpenCover (fun i => (chart W i).opensRange)
    (chartCover W).isOpenCover_opensRange (fun _ => isAffineOpen_opensRange _) (range_chart_inter W)

instance : LocallyOfFiniteType (structureMap W) := by
  have : IsZariskiLocalAtSource @LocallyOfFiniteType :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine of_chart (P := @LocallyOfFiniteType) fun i => ?_
  rw [chart_structureMap, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance

instance isProper_structureMap : IsProper (structureMap W) := by
  refine .of_valuativeCriterion _ ?_
  rintro ⟨O, K, i₁, i₂, ⟨w⟩⟩
  obtain ⟨φ, rfl⟩ := Spec.map_surjective i₂
  let := φ.hom.toAlgebra
  let := ((algebraMap O K).comp (algebraMap R O)).toAlgebra
  have : IsScalarTower R O K := .of_algebraMap_eq fun _ => rfl
  have hp : i₁ ≫ structureMap W = Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    rw [w, ← Spec.map_comp]
    rfl
  obtain ⟨l, hl, hl'⟩ := exists_extension (O := O) i₁ hp
  refine ⟨⟨⟨l, hl, hl'⟩⟩, fun l' => ?_⟩
  ext1
  exact extension_unique (K := K) l'.fac_right hl' (l'.fac_left.trans hl.symm)

end FurtherNotions.WeierstrassScheme
