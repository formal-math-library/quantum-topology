/-
The values of terms that vanish near the limits, over an orbifold with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Asymptotic
import Canon.Lemmas.FurtherProofs.Orbifold.Good.TermValues
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.LineTerm

/-!
# The values of terms at a solution with ends

Let a term of the equation of anti-self-duality over a four-orbifold with cylindrical ends vanish
where a connection is near a critical connection of the slices.  Then its value at a solution
vanishes far out, so it is a section of class `L²_1`.  Its norm is bounded in terms of the bounds of
the term and of the distance from the critical connections up to which it vanishes.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.VanishesWithin W R ρ r`: the term vanishes there.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_forall_represents`: the values.
-/

open scoped NNReal
open Set MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (Represents norm_tailForm_le toForm toForm_imaginaryPart)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

/-- Exponential functions are small at late times. -/
private theorem mul_exp_le {C δ ρ s : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (h : C / δ / ρ ≤ s) :
    C * Real.exp (-δ * s) ≤ ρ := by
  rw [div_le_iff₀ hρ, div_le_iff₀ hδ] at h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h1 := Real.add_one_le_exp (δ * s)
  nlinarith

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {A : M → FormSpace}

variable (W) in
/-- At the times after `r` the term `R` vanishes where the connection is up to `ρ` a critical
connection of the slice. -/
def VanishesWithin (R : Perturbation F) (ρ : ℝ≥0) (r : ℝ) : Prop :=
  ∀ k A t X, F.IsConnection A → r < ε k * t → (N k).term.IsCritical X →
    (∀ y, ‖(W.toEnd k).slice A t y - X y‖ ≤ ρ) → ∀ y, R.toFun A ((W.endAt k).map (t, y)) = 0

variable [Finite κ]

omit [T2Space M] in
/-- The volume up to a time. -/
private theorem exists_volume_le (W : F.Ends N ε) : ∃ V : ℝ≥0, ∀ r : ℝ≥0,
    T.volume {x | W.time x ≤ r} ≤ (V * (1 + r) : ℝ≥0) := by
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_volume_Icc_le
  have h0 : T.volume {x | W.time x ≤ 0} ≠ ⊤ := (W.isEndSystem.isCompact_le 0).measure_lt_top.ne
  refine ⟨(T.volume {x | W.time x ≤ 0}).toNNReal + C, fun r => ?_⟩
  have h1 : {x | W.time x ≤ r} ⊆
      {x | W.time x ≤ 0} ∪ {x | 0 < W.time x ∧ W.time x ∈ Icc 0 (r : ℝ)} :=
    fun x hx => (le_or_gt (W.time x) 0).imp id fun h => ⟨h, h.le, hx⟩
  refine (measure_mono h1).trans ((measure_union_le _ _).trans
    ((add_le_add le_rfl (hC 0 r)).trans ?_))
  rw [sub_zero, ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_toNNReal h0]
  norm_cast
  rw [add_mul, mul_add, mul_add]
  exact add_le_add (le_trans (le_of_eq (mul_one _).symm) le_self_add) le_add_self

variable [∀ k, ConnectedSpace (N k).Slice] {x : ∀ k, (N k).CriticalClass}
  (hN : ∀ k, (N k).term.IsRegular) (hA : F.IsConnection A) (hx : A ∈ W.withLimits x)
  (h : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R)
include hN hA hx h

/-- **The values of terms at a solution** as sections of class `L²_1`. -/
theorem exists_forall_represents (r₀ : ℝ) : ∃ g ∈ F.gaugeGroup,
    (∃ k : ℝ≥0, ∀ x, F.forms.orderSize 1 (F.gaugeTransform g A) x ≤ k) ∧
      ∃ K : ℝ≥0, ∀ (R : Perturbation F) (ρ : ℝ≥0), 0 < ρ → W.VanishesWithin R ρ r₀ →
        ∃ r : F.imaginaryValues.jets,
          Represents (F.imaginaryValues.jetValue r) (R.toFun (F.gaugeTransform g A)) ∧
            ‖r‖₊ ≤ K * ((1 + ρ⁻¹) * (R.bound + R.majorant.bound)) := by
  obtain ⟨g, hg, B, A₁, hA₁, hA₁B, -, δ, hδ, hd⟩ := exists_orderSize_sub_le_exp hN hA hx h
  have hB := hA.gaugeTransform hg
  obtain ⟨C₁, hC₁⟩ := hd 1
  obtain ⟨k, hk⟩ := exists_orderSize_le_of_sub_le hB hA₁ hA₁B hδ hC₁
  obtain ⟨C, hC⟩ := hd 0
  obtain ⟨V, hV⟩ := exists_volume_le W
  refine ⟨g, hg, ⟨k, hk⟩, ?_⟩
  set D : ℝ≥0 := C / δ.toNNReal
  set r₁ : ℝ≥0 := (max r₀ 1).toNNReal
  refine ⟨2 * ((1 + V * (1 + r₁ + D)) * (2 + k)), fun R ρ hρ hR => ?_⟩
  -- the term vanishes far out
  have h0 (z : M) (hz : z ∉ {z | W.time z ≤ (r₁ + D / ρ : ℝ≥0)}) :
      R.toFun (F.gaugeTransform g A) z = 0 := by
    obtain ⟨l, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq ((NNReal.coe_nonneg _).trans_lt
      (not_le.1 hz))
    have h1 (y : (N l).Slice) : W.time ((W.endAt l).map (p.1, y)) = ε l * p.1 :=
      W.isEndSystem.apply_map l (p.1, y) (((W.endAt l).mem_source_map _).2
        (((W.endAt l).mem_source_map p).1 hp))
    have h2 : (r₁ + D / ρ : ℝ≥0) < ε l * p.1 := (not_le.1 hz).trans_eq (h1 p.2)
    have h3 : max r₀ 1 < ε l * p.1 := ((Real.le_coe_toNNReal _).trans
      (NNReal.coe_le_coe.2 le_self_add)).trans_lt h2
    refine hR l _ p.1 (B l).1 hB ((le_max_left _ _).trans_lt h3) (B l).2 (fun y => ?_) p.2
    have h4 : (W.toEnd l).slice (F.gaugeTransform g A) p.1 y - (B l).1 y = WithLp.toLp 2 fun i =>
        (F.gaugeTransform g A ((W.endAt l).map (p.1, y)) -
          A₁ ((W.endAt l).map (p.1, y))) i.succ := by
      rw [hA₁B l p.1 y ((le_max_right _ _).trans_lt h3)]
      rfl
    rw [h4]
    refine (norm_tailForm_le _).trans (le_trans ?_ (mul_exp_le (C := C) hδ (NNReal.coe_pos.2 hρ)
      (s := W.time ((W.endAt l).map (p.1, y))) ?_))
    · have h5 := hC ((W.endAt l).map (p.1, y))
      rwa [MetricBundle.orderSize_zero, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
    · refine le_trans (le_of_eq ?_) ((NNReal.coe_le_coe.2 le_add_self).trans
        (h2.le.trans_eq (h1 y).symm))
      rw [NNReal.coe_div, NNReal.coe_div, Real.coe_toNNReal _ hδ.le]
  obtain ⟨r, hr, hr'⟩ := R.exists_isJet_toFun hB hk (W.isEndSystem.isCompact_le _) h0 (hV _)
  refine ⟨r, hr.fst_ae_eq.mono fun p hp => (congrArg toForm hp).trans
    (toForm_imaginaryPart fun i => R.re_eq_zero p i hB), ?_⟩
  have h1 : ‖r‖₊ ≤ 2 * ((1 + V * (1 + (r₁ + D / ρ))) * (2 * R.bound + R.majorant.bound * k)) := by
    exact_mod_cast hr'
  refine h1.trans ?_
  have h2 : 1 + V * (1 + (r₁ + D / ρ)) ≤ (1 + V * (1 + r₁ + D)) * (1 + ρ⁻¹) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [div_eq_mul_inv]
    have h3 : (0 : ℝ) ≤ (ρ : ℝ)⁻¹ := by positivity
    nlinarith [mul_nonneg V.coe_nonneg D.coe_nonneg,
      mul_nonneg (mul_nonneg V.coe_nonneg r₁.coe_nonneg) h3, mul_nonneg V.coe_nonneg h3]
  have h3 : 2 * R.bound + R.majorant.bound * k ≤ (2 + k) * (R.bound + R.majorant.bound) := by
    rw [add_mul, mul_add, mul_add]
    exact add_le_add le_self_add (le_of_eq_of_le (mul_comm _ _) le_add_self)
  calc _ ≤ 2 * ((1 + V * (1 + r₁ + D)) * (1 + ρ⁻¹) * ((2 + k) *
        (R.bound + R.majorant.bound))) := by gcongr
    _ = _ := by ring

end FurtherProofs.Orbifold.QuaternionBundle.Ends
