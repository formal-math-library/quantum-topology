/-
Automorphisms of a bifold bundle near one extend to every lift.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.GaugeLimitLift
import Canon.Lemmas.GaugeAnalysis.CritFinite.RotationRetraction
import Canon.Lemmas.GaugeAnalysis.WebFrameAlgebra

/-!
# Automorphisms near one

A rotation at distance less than one from one has one unit quaternion over it with positive real
part, which depends continuously on it and is natural under conjugation.  Hence an automorphism of
a bundle that is everywhere that near one extends to every lift.

## Main definitions

* `GaugeAnalysis.positiveLift`: that quaternion.

## Main results

* `GaugeAnalysis.isCompatible_of_near_one`: the extension.
* `GaugeAnalysis.norm_sub_one_eq`: the distance from one does not depend on the frame.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonWeb InstantonWeb.FlatModel FarTopology.Excision

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

/-- The quaternion with positive real part over a rotation near one. -/
def positiveLift (h : End3) : ℍ[ℝ] :=
  ‖quaternionPart h‖⁻¹ • quaternionPart h

/-- A quaternion with positive real part over a rotation is the positive lift. -/
theorem positiveLift_eq {q : ℍ[ℝ]} {h : End3} (hq : LiftsRotation q h) (hre : 0 < q.re) :
    positiveLift h = q := by
  rw [positiveLift, quaternionPart_eq hq, norm_smul, hq.1, mul_one, Real.norm_of_nonneg hre.le,
    smul_smul, inv_mul_cancel₀ hre.ne', one_smul]

/-- Near one the positive lift lies over the rotation and has positive real part. -/
theorem positiveLift_spec {h : End3} (hh : IsRotation h) (hn : ‖h - 1‖ < 1) :
    LiftsRotation (positiveLift h) h ∧ 0 < (positiveLift h).re := by
  obtain ⟨q, hq⟩ := ParallelFrame.exists_lifts hh
  have hre := one_sub_re_sq_le_of_lifts liftsRotation_one hq
  rw [star_one, mul_one] at hre
  rcases lt_trichotomy q.re 0 with hlt | h0 | hgt
  · have hq' : LiftsRotation (-q) h := by
      simpa using ParallelFrame.lifts_mul liftsRotation_neg_one hq
    have hpos : 0 < (-q).re := by simpa using hlt
    rw [positiveLift_eq hq' hpos]
    exact ⟨hq', hpos⟩
  · rw [h0] at hre
    linarith
  · rw [positiveLift_eq hq hgt]
    exact ⟨hq, hgt⟩

/-- The positive lift is continuous near one. -/
theorem continuousAt_positiveLift {h : End3} (hh : IsRotation h) (hn : ‖h - 1‖ < 1) :
    ContinuousAt positiveLift h := by
  obtain ⟨hl, hre⟩ := positiveLift_spec hh hn
  have hc : Continuous quaternionPart := by
    have hc' : ∀ k l, Continuous fun S : End3 => S (EuclideanSpace.single k 1) l := fun k l =>
      ((EuclideanSpace.proj (𝕜 := ℝ) l).comp
        (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single k (1 : ℝ)))).continuous
    unfold quaternionPart
    fun_prop (disch := exact hc' _ _)
  have hne : quaternionPart h ≠ 0 := by
    rw [quaternionPart_eq hl]
    exact smul_ne_zero hre.ne' fun h0 => by simpa [h0] using hl.1
  exact (hc.continuousAt.norm.inv₀ (norm_ne_zero_iff.2 hne)).smul hc.continuousAt

/-- Endomorphisms conjugate under a rotation have equal norms. -/
theorem norm_eq_of_conj {T a b : End3} (hT : IsRotation T) (h : T * a = b * T) : ‖a‖ = ‖b‖ := by
  have hu := mem_unitary_of_isRotation hT
  rw [← CStarRing.norm_mem_unitary_mul a hu, h, CStarRing.norm_mul_mem_unitary b hu]

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}
  {R : Set M} {τ : FrameZeroForm A}

/-- The distance of an automorphism from one does not depend on the frame. -/
theorem norm_sub_one_eq (hτ : P.IsBundleIso P τ) {i j : A.Index} {x y : Coord n}
    (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y) (h : A.chart i x = A.chart j y) :
    ‖τ i x - 1‖ = ‖τ j y - 1‖ :=
  norm_eq_of_conj (P.isRotation i j x y hx hy h)
    (by rw [mul_sub, sub_mul, mul_one, one_mul, hτ.2.2 i j x y hx hy h])

/-- **An automorphism near one extends to every lift.** -/
theorem isCompatible_of_near_one (hτ : P.IsBundleIso P τ)
    (hn : ∀ i x, A.IsRegularPoint i x → ‖τ i x - 1‖ < 1) (L : SpinLift P R) (T : Set M) :
    L.IsCompatible L T τ := by
  have hspec : ∀ p ∈ L.pieces, ∀ x ∈ p.2,
      LiftsRotation (positiveLift (τ p.1 x)) (τ p.1 x) ∧ 0 < (positiveLift (τ p.1 x)).re :=
    fun p hp x hx => positiveLift_spec (hτ.2.1 _ x ((L.isOpen_piece p hp).2 x hx).1.1)
      (hn _ x ((L.isOpen_piece p hp).2 x hx).1)
  refine ⟨fun p q x y => L.lift p q x y * positiveLift (τ p.1 x),
    fun p hp q hq x hx y hy e _ =>
      ParallelFrame.lifts_mul (L.liftsRotation p hp q hq x hx y hy e) (hspec p hp x hx).1,
    fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e₁ e₂ _ => ?_,
    fun p hp q hq V ψ hψ r hr => ?_⟩
  · set l := L.lift p p' x x' with hl
    have hlT : LiftsRotation l (P.transition p.1 p'.1 x x') :=
      L.liftsRotation p hp p' hp' x hx x' hx' e
    obtain ⟨hls, hll⟩ := ParallelFrame.lifts_star hlT
    obtain ⟨hu1, hu2⟩ := ParallelFrame.unit_mul_star hlT.1
    obtain ⟨hq1, hq2⟩ := hspec p hp x hx
    have hlift : LiftsRotation (l * positiveLift (τ p.1 x) * star l) (τ p'.1 x') := by
      have h := ParallelFrame.lifts_mul (ParallelFrame.lifts_mul hlT hq1) hls
      rwa [hτ.2.2 p.1 p'.1 x x' ((L.isOpen_piece p hp).2 x hx).1
        ((L.isOpen_piece p' hp').2 x' hx').1 e, mul_assoc (τ p'.1 x'), hll, mul_one] at h
    have hre : (l * positiveLift (τ p.1 x) * star l).re = (positiveLift (τ p.1 x)).re := by
      have h1 : Quaternion.normSq l = 1 := by
        rw [Quaternion.normSq_eq_norm_mul_self, hlT.1, one_mul]
      rw [Quaternion.normSq_def'] at h1
      simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      linear_combination (positiveLift (τ p.1 x)).re * h1
    beta_reduce
    rw [positiveLift_eq hlift (hre.symm ▸ hq2), mul_assoc,
      show l * positiveLift (τ p.1 x) * star l * l = l * positiveLift (τ p.1 x) by
        rw [mul_assoc, hu2, mul_one],
      ← mul_assoc, hl, L.lift_comp p hp p' hp' q' hq' x hx x' hx' y' hy' e (e.symm.trans e₂),
      ← L.lift_comp p hp q hq q' hq' x hx y hy y' hy' e₁ (e₁.symm.trans e₂), mul_assoc]
  · have hd := ((L.isOpen_piece p hp).2 r hr.1.2).1
    exact (((L.continuousOn_lift p hp q hq V ψ hψ).mono fun z hz =>
      ⟨hz.1, hz.2.1⟩).continuousWithinAt hr).mul
      (((continuousAt_positiveLift (hτ.2.1 _ r hd.1) (hn _ r hd)).comp
        ((hτ.1 p.1).continuousOn.continuousAt
          ((A.isOpen_domain p.1).mem_nhds hd.1))).continuousWithinAt)

end GaugeAnalysis

end
