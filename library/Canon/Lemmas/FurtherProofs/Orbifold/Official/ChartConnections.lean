/-
Connections on bifold bundles from connections in some charts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameChange
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TurnedForms

/-!
# Connections from connections in some charts

A connection on a bifold bundle in some charts has one reading in each other chart, over the points
of these charts.  Connections in several families of charts have a mean.

## Main definition

* `FurtherProofs.Orbifold.Official.IsConnectionIn`: connections in some charts.

## Main result

* `FurtherProofs.Orbifold.Official.exists_isConnection_of_charts`: the mean.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)
open GaugeAnalysis.BifoldConnection (contDiff_star)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- The forms `B i` with `i` in `K` are a connection on the bundle `P` in these charts. -/
structure IsConnectionIn (P : BifoldBundle A) (K : Set A.Index) (B : FrameOneForm A) : Prop where
  contDiffOn {i : A.Index} (hi : i ∈ K) (μ : Fin n) :
    ContDiffOn ℝ ∞ (fun x => B i x μ) (A.domain i)
  star_eq {i : A.Index} (hi : i ∈ K) (x : Coord n) (μ : Fin n) : star (B i x μ) = -B i x μ
  mul_transition {i j : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n} {r : Coord n}
    (hi : i ∈ K) (hj : j ∈ K) (hψ : A.IsLift i j U ψ) (hr : r ∈ U) (hf : IsFree (A.axes i) r)
    (μ : Fin n) : (∑ ν, jacobian ψ r ν μ • B j (ψ r) ν) * P.transition i j r (ψ r) =
      P.transition i j r (ψ r) * B i r μ - pderiv μ (fun t => P.transition i j t (ψ t)) r

/-- The change of frames from a chart to itself. -/
theorem IsFrameChange.refl (P : BifoldBundle A) (i : A.Index) :
    IsFrameChange P i i (A.domain i) id fun _ => 1 where
  isLift := ⟨A.isOpen_domain i, Subset.rfl, mapsTo_id _, contDiffOn_id, fun _ _ => rfl⟩
  contDiffOn := contDiffOn_const
  apply_eq hr hf := (P.transition_self i _ ⟨hr, hf⟩).symm

/-- Connections in charts which have no points in common. -/
theorem IsConnectionIn.union {P : BifoldBundle A} {K K' : Set A.Index} {B : FrameOneForm A}
    (h : IsConnectionIn P K B) (h' : IsConnectionIn P K' B) (hd : ∀ i ∈ K, ∀ j ∈ K',
      ∀ x ∈ A.domain i, ∀ y ∈ A.domain j, A.chart i x ≠ A.chart j y) :
    IsConnectionIn P (K ∪ K') B where
  contDiffOn hi μ := hi.elim (fun hi => h.contDiffOn hi μ) fun hi => h'.contDiffOn hi μ
  star_eq hi x μ := hi.elim (fun hi => h.star_eq hi x μ) fun hi => h'.star_eq hi x μ
  mul_transition {i j U ψ r} hi hj hψ hr hf μ := by
    have h1 := hψ.2.2.2.2 r hr
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact h.mul_transition hi hj hψ hr hf μ
    · exact absurd h1.symm (hd i hi j hj r (hψ.2.1 hr) _ (hψ.2.2.1 hr))
    · exact absurd h1 (hd j hj i hi _ (hψ.2.2.1 hr) r (hψ.2.1 hr))
    · exact h'.mul_transition hi hj hψ hr hf μ

variable {P : BifoldBundle A} {K : Set A.Index} {B : FrameOneForm A} {i j l : A.Index}
  {U V : Set (Coord n)} {ψ φ : Coord n → Coord n} {s t : Coord n → End3} {x y z : Coord n}

/-- The form in the chart `j`, read along the change of charts `ψ` and of frames `t`. -/
private def reading (B : FrameOneForm A) (j : A.Index) (ψ : Coord n → Coord n)
    (t : Coord n → End3) (z : Coord n) : Coord n →L[ℝ] End3 :=
  turnForm (fun y => star (t y)) z ((formPotential B j (ψ z)).comp (fderiv ℝ ψ z))

namespace IsConnectionIn

variable (hB : IsConnectionIn P K B)
include hB

private theorem contDiffAt_reading (hj : j ∈ K) (h : IsFrameChange P i j U ψ t) (hz : z ∈ U) :
    ContDiffAt ℝ ∞ (reading B j ψ t) z := by
  have h1 := h.isLift.1.mem_nhds hz
  have h2 := (contDiffOn_formPotential (B := fun _ => B) (f := id)
    (hB.contDiffOn hj)).contDiffAt ((A.isOpen_domain j).mem_nhds (h.isLift.2.2.1 hz))
  exact contDiffAt_turnForm (contDiff_star.contDiffAt.comp z (h.contDiffOn.contDiffAt h1))
    ((h2.comp z (h.contDiffAt hz)).clm_comp ((h.contDiffAt hz).fderiv_right (by simp)))

/-- The law of a connection in the charts of the family. -/
private theorem turnForm_eq (hi : i ∈ K) (hj : j ∈ K) (h : IsFrameChange P i j U ψ t)
    (hz : z ∈ U) (hf : IsFree (A.axes i) z) : turnForm t z (formPotential B i z) =
      (formPotential B j (ψ z)).comp (fderiv ℝ ψ z) := by
  refine (turnForm_eq_iff (h.isRotation hz)).2 fun μ => ?_
  have h1 : t =ᶠ[𝓝 z] fun y => P.transition i j y (ψ y) := by
    filter_upwards [h.isLift.1.mem_nhds hz, (isOpen_setOf_isFree (A.axes i)).mem_nhds hf]
      with y hy hy' using h.apply_eq hy hy'
  rw [h.apply_eq hz hf, hB.mul_transition hi hj h.isLift hz hf, pderiv, pderiv, h1.fderiv_eq]

/-- A connection in some charts has one reading in each other chart. -/
private theorem reading_eq (hj : j ∈ K) (hl : l ∈ K) (h : IsFrameChange P i j U ψ t)
    (h' : IsFrameChange P i l V φ s) (hz : z ∈ U) (hz' : z ∈ V) :
    reading B j ψ t z = reading B l φ s z := by
  refine eqOn_of_isFree (T := A.axes i) (h.isLift.1.inter h'.isLift.1)
    (fun y hy => (hB.contDiffAt_reading hj h hy.1).continuousAt.continuousWithinAt)
    (fun y hy => (hB.contDiffAt_reading hl h' hy.2).continuousAt.continuousWithinAt)
    (fun r hr hf => ?_) ⟨hz, hz'⟩
  obtain ⟨W, χ, g, hg, hW, hχ⟩ := exists_isFrameChange_point P (h.isLift.2.2.1 hr.1)
    (h'.isLift.2.2.1 hr.2) ((h.isLift.2.2.2.2 r hr.1).trans (h'.isLift.2.2.2.2 r hr.2).symm)
  have h1 := h.trans hg
  have h2 : r ∈ U ∩ ψ ⁻¹' W := ⟨hr.1, hW⟩
  have h3 := eventuallyEq_of_isFree h'.isLift h1.isLift hr.2 h2 hf hχ.symm
  have h4 : (fun y => star (s y) * g (ψ y)) =ᶠ[𝓝 r] fun y => star (t y) := by
    filter_upwards [h3.eventuallyEq_nhds, h1.isLift.1.mem_nhds h2, h'.isLift.1.mem_nhds hr.2]
      with y h4 h5 h6
    rw [h'.eq_of_eventuallyEq h1 h6 h5 h4, star_mul, mul_assoc, (hg.isRotation h5.2).1, mul_one]
  have h5 := (h.contDiffAt hr.1).differentiableAt (by simp)
  have h6 := (hg.contDiffOn.contDiffAt (hg.isLift.1.mem_nhds hW)).differentiableAt (by simp)
  have h7 := (h'.contDiffOn.contDiffAt (h'.isLift.1.mem_nhds hr.2)).differentiableAt (by simp)
  rw [reading, reading, h3.fderiv_eq, fderiv_comp r ((hg.contDiffAt hW).differentiableAt (by simp))
    h5, ← ContinuousLinearMap.comp_assoc, ← hχ, ← hB.turnForm_eq hj hl hg hW
      ((isFree_iff_of_isLift h.isLift hr.1).2 hf), ← turnForm_comp h5 h6, ← turnForm_mul
        (a := fun y => g (ψ y)) (b := fun y => star (s y)) (h6.comp r h5) h7.star
          (mul_star_of_isRotation (hg.isRotation hW)), turnForm_congr h4]

/-- All readings of a connection in some charts. -/
private theorem exists_reading : ∃ X : A.Index → Coord n → Coord n →L[ℝ] End3,
    ∀ i z j U ψ t, j ∈ K → IsFrameChange P i j U ψ t → z ∈ U → X i z = reading B j ψ t z := by
  have h1 (i z) : ∃ X, ∀ j U ψ t, j ∈ K → IsFrameChange P i j U ψ t → z ∈ U →
      X = reading B j ψ t z := by
    by_cases h : ∃ j U ψ t, j ∈ K ∧ IsFrameChange P i j U ψ t ∧ z ∈ U
    · obtain ⟨j, U, ψ, t, hj, h, hz⟩ := h
      exact ⟨_, fun l V φ s hl h' hz' => hB.reading_eq hj hl h h' hz hz'⟩
    · exact ⟨0, fun j U ψ t hj h' hz => (h ⟨j, U, ψ, t, hj, h', hz⟩).elim⟩
  choose X hX using h1
  exact ⟨X, hX⟩

end IsConnectionIn

/-- The law of a connection for the readings. -/
private theorem turnForm_reading (h : IsFrameChange P i j U ψ t) (h' : IsFrameChange P j l V φ s)
    (hz : z ∈ U) (hz' : ψ z ∈ V) :
    turnForm t z (reading B l (φ ∘ ψ) (fun r => s (ψ r) * t r) z) =
      (reading B l φ s (ψ z)).comp (fderiv ℝ ψ z) := by
  have h1 := (h.contDiffAt hz).differentiableAt (by simp)
  have h2 := (h'.contDiffAt hz').differentiableAt (by simp)
  have h3 := (h.contDiffOn.contDiffAt (h.isLift.1.mem_nhds hz)).differentiableAt (by simp)
  have h4 := (h'.contDiffOn.contDiffAt (h'.isLift.1.mem_nhds hz')).differentiableAt (by simp)
  have h5 := (h.trans h').isRotation ⟨hz, hz'⟩
  have h6 : (fun y => t y * star (s (ψ y) * t y)) =ᶠ[𝓝 z] fun y => star (s (ψ y)) := by
    filter_upwards [h.isLift.1.mem_nhds hz] with y hy
    rw [star_mul, ← mul_assoc, mul_star_of_isRotation (h.isRotation hy), one_mul]
  rw [reading, reading, ← turnForm_mul (a := fun y => star (s (ψ y) * t y))
    ((h4.comp z h1).mul h3).star h3 (by rw [star_star]; exact h5.1), turnForm_congr h6,
    fderiv_comp z h2 h1, ← ContinuousLinearMap.comp_assoc, ← turnForm_comp h1 h4.star]
  rfl

/-- **The mean of connections in several families of charts.**  Where only one of them counts it is
this one. -/
theorem exists_isConnection_of_charts {κ : Type*} [Fintype κ] {K : κ → Set A.Index}
    {B : κ → FrameOneForm A} (hB : ∀ c, IsConnectionIn P (K c) (B c)) {ρ : κ → M → ℝ}
    (hρ : ∀ c i, ContDiffOn ℝ ∞ (fun x => ρ c (A.chart i x)) (A.domain i))
    (h1 : ∀ m, ∑ c, ρ c m = 1)
    (hK : ∀ c, ∀ m ∈ tsupport (ρ c), ∃ i ∈ K c, ∃ x ∈ A.domain i, A.chart i x = m) :
    ∃ B', P.IsConnection B' ∧ ∀ c, ∀ i ∈ K c, ∀ x ∈ A.domain i,
      (∀ d, d ≠ c → ρ d (A.chart i x) = 0) → B' i x = B c i x := by
  classical
  choose X hX using fun c => (hB c).exists_reading
  let Y (i : A.Index) (x : Coord n) : Coord n →L[ℝ] End3 := ∑ c, ρ c (A.chart i x) • X c i x
  let B' : FrameOneForm A := fun i x μ =>
    if x ∈ A.domain i then Y i x (EuclideanSpace.single μ 1) else 0
  have h2 {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) : formPotential B' i x = Y i x :=
    ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun μ => by
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact (formPotential_single _ _ _ _).trans (if_pos hx))
  -- the readings near a point
  have h3 {c : κ} {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i)
      (hm : A.chart i x ∈ tsupport (ρ c)) :
      ∃ j ∈ K c, ∃ U ψ t, IsFrameChange P i j U ψ t ∧ x ∈ U := by
    obtain ⟨j, hj, y, hy, e⟩ := hK c _ hm
    obtain ⟨U, ψ, t, h, hxU, -⟩ := exists_isFrameChange_point P hx hy e.symm
    exact ⟨j, hj, U, ψ, t, h, hxU⟩
  refine ⟨B', ⟨fun i μ => ?_, fun i x hx => funext fun μ => if_neg hx, fun i x μ => ?_,
    fun i j U ψ hl r hr hf => ?_⟩, fun c i hi x hx h0 => funext fun μ => ?_⟩
  · refine ContDiffOn.congr (f := fun x => Y i x (EuclideanSpace.single μ 1)) (fun x hx => ?_)
      fun x hx => if_pos hx
    refine ((ContDiffAt.sum fun c _ => ?_).clm_apply contDiffAt_const).contDiffWithinAt
    have hd := (A.isOpen_domain i).mem_nhds hx
    by_cases hm : A.chart i x ∈ tsupport (ρ c)
    · obtain ⟨j, hj, U, ψ, t, h, hxU⟩ := h3 hx hm
      exact ((hρ c i).contDiffAt hd).smul
        (((hB c).contDiffAt_reading hj h hxU).congr_of_eventuallyEq
          (eventually_of_mem (h.isLift.1.mem_nhds hxU) fun y hy => hX c i y j U ψ t hj h hy))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [((A.continuousOn_chart i).continuousAt hd).eventually
        (notMem_tsupport_iff_eventuallyEq.1 hm)] with y hy
      exact (congrArg (· • X c i y) hy).trans (zero_smul ℝ _)
  · show star (ite _ _ _) = -ite _ _ _
    split_ifs with hx
    · simp only [Y, sum_apply, smul_apply, star_sum, star_smul, star_trivial]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hm : ρ c (A.chart i x) = 0
      · rw [hm, zero_smul, zero_smul, neg_zero]
      obtain ⟨j, hj, U, ψ, t, h, hxU⟩ := h3 hx (subset_tsupport _ hm)
      have h4 := h.isLift.1.mem_nhds hxU
      rw [hX c i x j U ψ t hj h hxU, reading, star_turnForm
        ((h.contDiffOn.contDiffAt h4).differentiableAt (by simp)).star (by
          filter_upwards [h4] with y hy
          rw [star_star, (h.isRotation hy).1]) fun v => ?_, smul_neg]
      simp only [ContinuousLinearMap.comp_apply, formPotential_apply, star_sum, star_smul,
        star_trivial, (hB c).star_eq hj, smul_neg, Finset.sum_neg_distrib]
    · exact (star_zero End3).trans neg_zero.symm
  · obtain ⟨t, h⟩ := exists_isFrameChange P hl
    have h4 : t =ᶠ[𝓝 r] fun y => P.transition i j y (ψ y) := by
      filter_upwards [hl.1.mem_nhds hr, (isOpen_setOf_isFree (A.axes i)).mem_nhds hf] with y hy hyf
        using h.apply_eq hy hyf
    refine (turnForm_eq_iff (h := fun y => P.transition i j y (ψ y))
      (h.apply_eq hr hf ▸ h.isRotation hr)).1 ?_
    rw [h2 (hl.2.1 hr), h2 (hl.2.2.1 hr), ← turnForm_congr h4, turnForm_sum (h1 _)]
    dsimp only [Y]
    rw [hl.2.2.2.2 r hr, ContinuousLinearMap.finsetSum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hm : ρ c (A.chart i r) = 0
    · rw [hm, zero_smul, zero_smul, ContinuousLinearMap.zero_comp]
    obtain ⟨l, hl', V, φ, s, h', hrV⟩ := h3 (hl.2.2.1 hr)
      (hl.2.2.2.2 r hr ▸ subset_tsupport _ hm)
    rw [hX c i r l _ _ _ hl' (h.trans h') ⟨hr, hrV⟩, turnForm_reading h h' hr hrV,
      hX c j _ l _ _ _ hl' h' hrV, ContinuousLinearMap.smul_comp]
  · have h4 : ρ c (A.chart i x) = 1 :=
      (Finset.sum_eq_single c (fun d _ hd => h0 d hd) fun h =>
        (h (Finset.mem_univ c)).elim).symm.trans (h1 _)
    have h5 : Y i x = X c i x := (Finset.sum_eq_single c (fun d _ hd => by
      rw [h0 d hd, zero_smul]) fun h => (h (Finset.mem_univ c)).elim).trans (by rw [h4, one_smul])
    refine (if_pos hx).trans ?_
    rw [h5, hX c i x i _ _ _ hi (.refl P i) hx, reading, turnForm_apply, star_one, one_mul,
      star_one, mul_one, fderiv_fun_const, fderiv_id]
    simpa using formPotential_single (B c) i x μ

end FurtherProofs.Orbifold.Official
