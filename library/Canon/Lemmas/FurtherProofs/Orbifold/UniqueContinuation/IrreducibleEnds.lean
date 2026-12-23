/-
Solutions with an irreducible limit at an end are irreducible on the slices of the end, over an
orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Symmetries
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.EndIntegral
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.ClosedGap
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Symmetries

/-!
# Irreducible limits over orbifolds

Let `A` be a solution of the perturbed equation of anti-self-duality on an orbifold with a
cylindrical end.  If the limit of `A` at the end is irreducible, so is the restriction of `A` to
every slice.  For a parallel section on one slice comes with parallel sections of the same length on
all later slices, and these contradict the gap of the limit, because the distance of `A` from the
limit is square integrable.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsSolution.eq_zero_of_covForm_slice`: the slices
  of a solution are irreducible.
-/

open Set Manifold MeasureTheory
open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open FurtherProofs.InstantonKnot (eLpNorm_two_sq)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {e : F.End J} {A₀ A : M → FormSpace} {P : (M → FormSpace) → M → FormSpace}
  {x : e.term.CriticalClass} {q : ℝ → e.toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {R₀ R t : ℝ}
  {φ : e.toEnd.Slice → ℍ[ℝ]}

/-- **Solutions with an irreducible limit at an end** are irreducible on the slices of the end. -/
theorem QuaternionBundle.IsSolution.eq_zero_of_covForm_slice (hA : F.IsSolution P A)
    (hn : F.InClass A₀ A) (hx : e.IsConstantAfter A₀ x R₀)
    (h0 : ∀ B, ⟦B⟧ = x → ∀ ψ, e.bundle.IsTest ψ → e.bundle.covForm B.1 ψ = 0 → ψ = 0)
    (hR : 0 ≤ R) (hq : ∀ t, R < e.toEnd.sign * t → ∃ C, ∀ᶠ r in 𝓝 t,
      e.bundle.HasSymmetries (e.slice A r) (q r) C)
    (hP : ∀ t, R < e.toEnd.sign * t → ∀ y, ∀ i : Fin 3, P A (e.toEnd.map (t, y)) i.succ = q t y i)
    (ht : R < e.toEnd.sign * t) (hφ : e.bundle.IsTest φ)
    (hφ0 : e.bundle.covForm (e.slice A t) φ = 0) : φ = 0 := by
  obtain ⟨u, hu, hn⟩ := hn
  obtain ⟨B, hB, hBc⟩ := hx
  obtain ⟨C, hC⟩ := B.2.1.exists_hasGap (h0 B hB)
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, ∀ y, ‖φ y‖ ≤ m := by
    obtain ⟨m, hm⟩ := (isCompact_range hφ.isSmooth.continuous_norm).bddAbove
    exact ⟨m.toNNReal, fun y => (hm ⟨y, rfl⟩).trans (Real.le_coe_toNNReal _)⟩
  have key (s : ℝ) (hs : max R R₀ < e.toEnd.sign * s) : eLpNorm φ 2 e.toEnd.frame.volume ^ 2 ≤
      (C * (2 * m) : ℝ≥0) ^ 2 * ∫⁻ y, ‖F.gaugeTransform u A (e.toEnd.map (s, y)) -
        A₀ (e.toEnd.map (s, y))‖ₑ ^ 2 ∂e.toEnd.frame.volume := by
    have hsR := (le_max_left _ _).trans_lt hs
    obtain ⟨ψ, hψ, hψφ, hψ0⟩ := hA.exists_covForm_timeSlice e.isIdentification
      (O := {t | R < e.toEnd.sign * t}) (O' := {t | 0 < e.toEnd.sign * t})
      (Set.ext fun p => (e.toEnd.mem_source_map p).trans (by simp))
      (isOpen_lt continuous_const (continuous_const.mul continuous_id))
      (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul e.toEnd.sign) R).ordConnected
      (fun s hs => hR.trans_lt hs) hq hP ht hsR hφ hφ0
    have hus := e.slice_mem_gaugeGroup hu (hR.trans_lt hsR)
    set χ : e.toEnd.Slice → ℍ[ℝ] := fun y => (u (e.toEnd.map (s, y)))⁻¹ * ψ y *
      u (e.toEnd.map (s, y))
    have h1 (y : e.toEnd.Slice) : ‖χ y‖ = ‖φ y‖ := by
      rw [norm_mul, norm_mul, norm_inv, hu.2, inv_one, one_mul, mul_one, hψφ]
    have h2 : e.bundle.covForm (e.slice (F.gaugeTransform u A) s) χ = 0 := by
      refine funext fun y => PiLp.ext fun i => ?_
      rw [e.slice_gaugeTransform hu.1 A (hR.trans_lt hsR), QuaternionBundle.covForm_gaugeTransform
        (hus.1.isSmoothAt y) (QuaternionBundle.ne_zero_of_mem_gaugeGroup hus y)
          (hψ.isSmooth.isDiffAt y), show e.bundle.covForm (e.slice A s) ψ = 0 from hψ0]
      simp
    have h3 (y : e.toEnd.Slice) : ‖B.1 y - e.slice (F.gaugeTransform u A) s y‖ ≤
        ‖F.gaugeTransform u A (e.toEnd.map (s, y)) - A₀ (e.toEnd.map (s, y))‖ := by
      rw [hBc s y ((le_max_right _ _).trans_lt hs), norm_sub_rev]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have h4 := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (p := 2) (c := 2 * m)
      (μ := e.toEnd.frame.volume) (f := e.bundle.covForm B.1 χ)
      (g := fun y => F.gaugeTransform u A (e.toEnd.map (s, y)) - A₀ (e.toEnd.map (s, y)))
      (ae_of_all _ fun y => ?_)
    · have h5 := hC χ (hψ.conj hus)
      rw [eLpNorm_congr_norm_ae (ae_of_all _ h1)] at h5
      refine (pow_le_pow_left' (h5.trans (mul_le_mul' le_rfl h4)) 2).trans_eq ?_
      rw [← eLpNorm_two_sq, ← mul_pow, ENNReal.coe_mul C, mul_assoc]
      rfl
    · have h5 := QuaternionBundle.norm_covForm_sub_le (F := e.bundle)
        (e.slice (F.gaugeTransform u A) s) B.1 χ y
      rw [h2, Pi.zero_apply, sub_zero, h1] at h5
      refine NNReal.coe_le_coe.1 (h5.trans ?_)
      push_cast
      rw [mul_assoc, mul_comm (m : ℝ)]
      gcongr
      exacts [h3 y, hm y]
  have h1 : eLpNorm φ 2 e.toEnd.frame.volume ^ 2 = 0 := by
    refine e.toEnd.eq_zero_of_le_lintegral (hR.trans (le_max_left _ _))
      (f := fun x => (C * (2 * m) : ℝ≥0) ^ 2 * ‖F.gaugeTransform u A x - A₀ x‖ₑ ^ 2)
      ((hn.memLp_two.1.enorm.pow_const 2).const_mul _) ?_ fun s hs =>
        (key s hs).trans_eq (lintegral_const_mul' _ _ (by finiteness)).symm
    rw [lintegral_const_mul' _ _ (by finiteness), ← eLpNorm_two_sq]
    exact ENNReal.mul_lt_top (by finiteness) (ENNReal.pow_lt_top hn.memLp_two.2)
  have h2 := (pow_eq_zero_iff two_ne_zero).1 h1
  rw [eLpNorm_eq_zero_iff hφ.isSmooth.stronglyMeasurable.aestronglyMeasurable two_ne_zero] at h2
  exact funext fun y => norm_eq_zero.1 (congrFun ((hφ.isSmooth.continuous_norm.ae_eq_iff_eq
    e.toEnd.frame.volume continuous_const).1 (h2.mono fun y hy => by simp [hy])) y)

end FurtherProofs.Orbifold
