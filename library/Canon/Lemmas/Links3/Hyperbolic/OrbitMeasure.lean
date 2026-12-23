/-
Haar measure of `SL(2, ℂ)` and the hyperbolic volume.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Hyperbolic.FrameFlow.Haar
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Haar measure of `SL(2, ℂ)` and the hyperbolic volume

The group `SL(2, ℂ)` acts on hyperbolic 3-space by isometries, and any two points can be exchanged
by one of them.  Hence a Haar measure of the matrices that take a given point to a set is
proportional to the hyperbolic volume of the set.

## Main results

* `Hyperbolic.UpperHalfSpace.continuous_sl_smul`: the action is continuous in both variables.
* `Hyperbolic.UpperHalfSpace.isCompact_setOf_smul_mem`: the matrices that take the point `(0, 1)` to
  a closed ball form a compact set.
* `Hyperbolic.UpperHalfSpace.haar_mul_volume`: the proportionality.
-/

noncomputable section

open MeasureTheory Matrix Complex Metric
open scoped MatrixGroups ENNReal ComplexConjugate

namespace Hyperbolic.UpperHalfSpace

/-- The action of `SL(2, ℂ)` on hyperbolic 3-space is continuous in both variables. -/
theorem continuous_sl_smul : Continuous fun x : SL(2, ℂ) × UpperHalfSpace => x.1 • x.2 := by
  have hg : ∀ i j : Fin 2, Continuous fun x : SL(2, ℂ) × UpperHalfSpace => x.1 i j := fun i j =>
    (continuous_id.matrix_elem i j).comp (continuous_subtype_val.comp continuous_fst)
  have hz : Continuous fun x : SL(2, ℂ) × UpperHalfSpace => x.2.z :=
    (continuous_fst.comp continuous_subtype_val).comp continuous_snd
  have ht : Continuous fun x : SL(2, ℂ) × UpperHalfSpace => x.2.t :=
    (continuous_snd.comp continuous_subtype_val).comp continuous_snd
  have hd : Continuous fun x : SL(2, ℂ) × UpperHalfSpace => denom x.1 x.2 :=
    (continuous_normSq.comp (((hg 1 0).mul hz).add (hg 1 1))).add
      ((continuous_normSq.comp (hg 1 0)).mul (ht.pow 2))
  have hd0 : ∀ x : SL(2, ℂ) × UpperHalfSpace, denom x.1 x.2 ≠ 0 := fun x => (denom_pos x.1 x.2).ne'
  refine continuous_induced_rng.2 (Continuous.prodMk ?_ (ht.div hd hd0))
  exact ((((hg 0 0).mul hz).add (hg 0 1)).mul (continuous_conj.comp (((hg 1 0).mul hz).add (hg 1
    1)))
    |>.add (((hg 0 0).mul (continuous_conj.comp (hg 1 0))).mul ((continuous_ofReal.comp ht).pow
      2))).div
    (continuous_ofReal.comp hd) fun x => ofReal_ne_zero.2 (hd0 x)

/-- The image of a point depends continuously on the matrix. -/
theorem continuous_sl_orbit (p : UpperHalfSpace) : Continuous fun g : SL(2, ℂ) => g • p := by
  have h : Continuous fun g : SL(2, ℂ) => (g, p) := Continuous.prodMk_left p
  have h' := @Continuous.comp _ _ _ _ _ _ _ _ continuous_sl_smul h
  simpa only [Function.comp_def] using h'

/-- The matrices that take the point `(0, 1)` to a closed ball about it form a compact set. -/
theorem isCompact_setOf_smul_mem (r : ℝ) :
    IsCompact {g : SL(2, ℂ) | g • basePoint ∈ closedBall basePoint r} := by
  refine (isCompact_setOf_normSq_entries_le (2 * Real.cosh r)).of_isClosed_subset
    (isClosed_closedBall.preimage (continuous_sl_orbit _)) fun g hg => ?_
  have h1 : dist basePoint (g • basePoint) ≤ r := by
    rw [dist_comm]
    exact hg
  exact (normSq_entries_eq g).trans_le (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.2 (by
    rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg (dist_nonneg.trans h1)])) zero_le_two)

/-- Any two points are exchanged by a matrix of `SL(2, ℂ)`. -/
theorem exists_sl_swap (p q : UpperHalfSpace) : ∃ s : SL(2, ℂ), s • p = q ∧ s • q = p := by
  obtain ⟨g, ⟨a, ha, hp⟩, ⟨b, hb, hq⟩⟩ := Geodesic.exists_image_axis_mem_mem p q
  replace ha : a.z = 0 := ha
  replace hb : b.z = 0 := hb
  replace hp : g • a = p := hp
  replace hq : g • b = q := hq
  have hab : 0 < a.t * b.t := mul_pos a.t_pos b.t_pos
  set w : SL(2, ℂ) := affineMatrix ((Real.log (a.t * b.t) : ℝ) : ℂ) 0 * inversionMatrix
  have hw : ∀ x y : UpperHalfSpace, x.z = 0 → y.z = 0 → x.t * y.t = a.t * b.t → w • x = y := by
    intro x y hx hy hxy
    have hx0 := x.t_pos
    refine UpperHalfSpace.ext ?_ ?_
    · rw [mul_smul, affineMatrix_smul_z, inversionMatrix_smul_z, hx, hy]
      simp
    · rw [mul_smul, affineMatrix_smul_t, inversionMatrix_smul_t, ofReal_re, Real.exp_log hab, hx,
      map_zero,
        zero_add, ← hxy]
      field_simp
  refine ⟨g * w * g⁻¹, ?_, ?_⟩
  · rw [mul_smul, mul_smul, ← hp, inv_smul_smul, hw a b ha hb rfl, hq]
  · rw [mul_smul, mul_smul, ← hq, inv_smul_smul, hw b a hb ha (mul_comm _ _), hp]

variable [MeasurableSpace SL(2, ℂ)] [BorelSpace SL(2, ℂ)] (μ : Measure SL(2, ℂ)) [μ.IsHaarMeasure]

/-- **Haar measure and volume.** The Haar measure of the matrices that take a point to a set is
proportional to the hyperbolic volume of the set. -/
theorem haar_mul_volume (p : UpperHalfSpace) {A B : Set UpperHalfSpace} (hA : MeasurableSet A)
    (hB : MeasurableSet B) : μ {g | g • p ∈ A} * volume B = μ {g | g • p ∈ B} * volume A := by
  have := FrameFlow.secondCountableTopology_G
  have := FrameFlow.locallyCompactSpace_G
  have := FrameFlow.isMulRightInvariant_of_isHaarMeasure μ
  have ho := continuous_sl_orbit p
  have key : ∀ A B : Set UpperHalfSpace, MeasurableSet A → MeasurableSet B →
      μ {g | g • p ∈ A} * volume B = ∫⁻ y, μ {g | g • p ∈ A ∧ g • y ∈ B} := by
    intro A B hA hB
    set S : Set (SL(2, ℂ) × UpperHalfSpace) := {x | x.1 • p ∈ A ∧ x.1 • x.2 ∈ B}
    have hS : MeasurableSet S :=
      ((ho.comp continuous_fst).measurable hA).inter (continuous_sl_smul.measurable hB)
    have h1 := Measure.prod_apply (μ := μ) (ν := (volume : Measure UpperHalfSpace)) hS
    rw [Measure.prod_apply_symm hS] at h1
    refine Eq.trans ?_ h1.symm
    rw [mul_comm, ← lintegral_indicator_const (s := {g : SL(2, ℂ) | g • p ∈ A}) (ho.measurable hA)]
    refine lintegral_congr fun g => ?_
    by_cases hg : g • p ∈ A
    · rw [Set.indicator_of_mem (show g ∈ {g | g • p ∈ A} from hg)]
      rw [← (measurePreserving_isometryEquiv (moebius g)).measure_preimage hB.nullMeasurableSet]
      congr 1
      ext y
      exact (and_iff_right hg).symm
    · rw [Set.indicator_of_notMem (show g ∉ {g | g • p ∈ A} from hg)]
      simp [S, hg]
  rw [key A B hA hB, key B A hB hA]
  refine lintegral_congr fun y => ?_
  obtain ⟨s, hs, hs'⟩ := exists_sl_swap p y
  rw [← measure_preimage_mul_right μ s {g | g • p ∈ B ∧ g • y ∈ A}]
  congr 1
  ext g
  simp [mul_smul, hs, hs', and_comm]

/-- The matrices that take a point to a null set form a null set. -/
theorem quasiMeasurePreserving_sl_orbit (p : UpperHalfSpace) :
    Measure.QuasiMeasurePreserving (fun g : SL(2, ℂ) => g • p) μ volume := by
  refine ⟨(continuous_sl_orbit p).measurable, Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
  rw [Measure.map_apply (continuous_sl_orbit p).measurable hN]
  have h := haar_mul_volume μ p hN (measurableSet_ball (x := basePoint) (ε := 1))
  rw [h0, mul_zero] at h
  exact (mul_eq_zero.1 h).resolve_right
    (isOpen_ball.measure_pos volume (nonempty_ball.2 one_pos)).ne'

/-- **Change of the fundamental domain.** Let `Γ` be a countable group of orientation-preserving
isometries and `A` a set of matrices that is invariant under `Γ` from the left.  The matrices in `A`
that take a point to a fundamental domain of `Γ` have a Haar measure that depends neither on the
point nor on the domain. -/
theorem haar_inter_fundamentalDomain {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} [Countable Γ]
    (hΓ : Γ ≤ orientationPreserving) {D D' : Set UpperHalfSpace} (hD : IsFundamentalDomain Γ D)
    (hD' : IsFundamentalDomain Γ D') {A : Set SL(2, ℂ)} (hA : MeasurableSet A)
    (hinv : ∀ a, moebius a ∈ Γ → ∀ g, a * g ∈ A ↔ g ∈ A) (p q : UpperHalfSpace) :
    μ ({g | g • p ∈ D} ∩ A) = μ ({g | g • q ∈ D'} ∩ A) := by
  have hf : Measurable fun g : SL(2, ℂ) => (g • p, g • q) :=
    (continuous_sl_orbit p).measurable.prodMk (continuous_sl_orbit q).measurable
  set ν : Measure (UpperHalfSpace × UpperHalfSpace) := (μ.restrict A).map fun g => (g • p, g • q)
  have hm : MeasurableConstSMul Γ (UpperHalfSpace × UpperHalfSpace) := ⟨fun γ =>
    (γ.1.continuous.measurable.comp measurable_fst).prodMk (γ.1.continuous.measurable.comp
      measurable_snd)⟩
  have hν : SMulInvariantMeasure Γ (UpperHalfSpace × UpperHalfSpace) ν := by
    refine ⟨fun γ s hs => ?_⟩
    obtain ⟨a, ha⟩ := hΓ γ.2
    have hγ : ∀ x : UpperHalfSpace, γ • x = a • x := fun x => (DFunLike.congr_fun ha x).symm
    rw [Measure.map_apply hf (measurable_const_smul γ hs), Measure.map_apply hf hs,
      Measure.restrict_apply' hA, Measure.restrict_apply' hA]
    refine Eq.trans ?_ (measure_preimage_mul μ a _)
    congr 1
    ext g
    simp [hγ, mul_smul, hinv a (ha ▸ γ.2)]
  have hq : ∀ {f : UpperHalfSpace × UpperHalfSpace → UpperHalfSpace} {r : UpperHalfSpace},
    Measurable f →
      (∀ g : SL(2, ℂ), f (g • p, g • q) = g • r) → Measure.QuasiMeasurePreserving f ν volume := fun
        hfm hr => by
    refine ⟨hfm, ?_⟩
    rw [Measure.map_map hfm hf, show _ ∘ _ = _ from funext hr]
    exact (Measure.restrict_le_self.absolutelyContinuous.map (continuous_sl_orbit
      _).measurable).trans
      (quasiMeasurePreserving_sl_orbit μ _).absolutelyContinuous
  have h1 := hD.preimage_of_equiv (hq measurable_fst fun _ => rfl) Function.bijective_id fun _ _ =>
    rfl
  have h2 := hD'.preimage_of_equiv (hq measurable_snd fun _ => rfl) Function.bijective_id fun _ _ =>
    rfl
  have h := h1.measure_eq h2
  rwa [Measure.map_apply₀ hf.aemeasurable h1.nullMeasurableSet,
    Measure.map_apply₀ hf.aemeasurable h2.nullMeasurableSet, Measure.restrict_apply' hA,
    Measure.restrict_apply' hA] at h

end Hyperbolic.UpperHalfSpace
