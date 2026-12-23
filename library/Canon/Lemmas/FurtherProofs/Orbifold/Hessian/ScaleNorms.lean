/-
The norms of the derivatives of smooth pairs over a closed orbifold and the perturbed Hessian.
-/
import Canon.Lemmas.FurtherProofs.DiracFamilies.LowerOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Solvable

/-!
# The Hessian in the norms of the derivatives

Over a closed orbifold the norms of the scale of an operator of Dirac type are equivalent to those
of the covariant derivatives.  In these norms the Hessian of the perturbed Chern-Simons function
loses one order, and if it has no kernel it gains this order back.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_lintegral_orderSize_le_enorm`: the norms.
* `FurtherProofs.Orbifold.SliceTerm.exists_lintegral_orderSize_hessian_le`: the Hessian.
-/

open Filter Module MeasureTheory Set
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- A bound on the unit ball of a homogeneous function. -/
private theorem le_mul_of_forall_le_one {S : Type*} [AddCommGroup S] [Module ℝ S] {p q : S → ℝ≥0∞}
    (hp : ∀ (c : ℝ) u, p (c • u) = ‖c‖ₑ ^ 2 * p u) (hq : ∀ (c : ℝ) u, q (c • u) = ‖c‖ₑ ^ 2 * q u)
    {C : ℝ≥0} (h : ∀ u, p u ≤ 1 → q u ≤ C) (u : S) (hu : p u ≠ ⊤) : q u ≤ C * p u := by
  lift p u to ℝ≥0 using hu with a ha
  have h1 (b : ℝ≥0) (hb : a < b) : q u ≤ C * b := by
    have hb0 : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_le.trans_lt hb).ne'
    have hc : ‖(√b : ℝ)⁻¹‖ₑ ^ 2 = (b : ℝ≥0∞)⁻¹ := by
      rw [← enorm_pow, inv_pow, Real.sq_sqrt b.coe_nonneg, enorm_inv (by exact_mod_cast hb0),
        Real.enorm_of_nonneg b.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    have h2 := h ((√b : ℝ)⁻¹ • u) (by
      rw [hp, hc, ← ha, ENNReal.inv_mul_le_iff hb0 ENNReal.coe_ne_top, mul_one]
      exact_mod_cast hb.le)
    rwa [hq, hc, ENNReal.inv_mul_le_iff hb0 ENNReal.coe_ne_top, mul_comm] at h2
  have h2 : Tendsto (fun b : ℝ≥0 => (C * b : ℝ≥0∞)) (𝓝[>] a) (𝓝 (C * a)) := ((
    ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp ENNReal.continuous_coe).continuousWithinAt
  exact ge_of_tendsto h2 (eventually_nhdsWithin_of_forall h1)

/-- A solvable operator with a term of order zero loses one order, and if it has no kernel it gains
this order back. -/
private theorem exists_norm_pow_le {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {D K : End ℝ S} (hD : SolvableOperator D) (hK : ∀ m, hD.IsScaleBounded m m K)
    (hS : ∀ (m : ℕ) (x : UniformSpace.Completion S), (∀ n, x ∈ (hD.inclusion ^ n).range) →
      ∃ p, hD.embed m p = x) (m : ℕ) :
    (∃ C : ℝ, ∀ u, ‖(hD.shiftEquiv ^ m) ((D + K) u)‖ ≤ C * ‖(hD.shiftEquiv ^ (m + 1)) u‖) ∧
      ((∀ u, (D + K) u = 0 → u = 0) → ∃ C : ℝ, ∀ u,
        ‖(hD.shiftEquiv ^ (m + 1)) u‖ ≤ C * ‖(hD.shiftEquiv ^ m) ((D + K) u)‖) := by
  refine ⟨InstantonKnot.isScaleBounded_add (hD.isScaleBounded_self m)
    ((hK m).comp (hD.isScaleBounded_id m.le_succ)), fun hker => ?_⟩
  obtain ⟨G, -, hG, hG'⟩ := hD.exists_inverse_of_lowerOrder (r := 0) (L := D + K)
    (B := hD.shiftConst • LinearMap.id + K) (fun u => by simp [SolvableOperator.shiftEquiv_apply,
      ← add_assoc]) (fun m => InstantonKnot.isScaleBounded_add
        (InstantonKnot.isScaleBounded_smul (hD.isScaleBounded_id le_rfl) _) (hK m)) hS hker
  refine (hG' m).imp fun C hC u => ?_
  have h := hC ((D + K) u)
  rwa [hG] at h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

/-- **The norms of the scale** of an operator of Dirac type are those of the derivatives. -/
theorem MetricBundle.exists_lintegral_orderSize_le_enorm {n : ℕ} {T : MetricFrame I X n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : MetricBundle T V} {D : End ℝ (SmoothSection F)}
    {a : T.chartIndex → Fin (finrank ℝ E) → E → V →L[ℝ] V} {b : T.chartIndex → E → V →L[ℝ] V}
    (h : F.readings.IsDirac (finBasis ℝ E) D a b) (m : ℕ) : ∃ C : ℝ≥0, ∀ u : SmoothSection F,
      ∫⁻ x, F.orderSize m u x ^ 2 ∂T.volume ≤
          C * ‖(h.solvableOperator.shiftEquiv ^ m) u‖ₑ ^ 2 ∧
        ‖(h.solvableOperator.shiftEquiv ^ m) u‖ₑ ^ 2 ≤
          C * ∫⁻ x, F.orderSize m u x ^ 2 ∂T.volume := by
  let p (u : SmoothSection F) : ℝ≥0∞ := ∫⁻ x, F.orderSize m u x ^ 2 ∂T.volume
  let q (u : SmoothSection F) : ℝ≥0∞ := ‖(h.solvableOperator.shiftEquiv ^ m) u‖ₑ ^ 2
  have hp (c : ℝ) (u) : p (c • u) = ‖c‖ₑ ^ 2 * p u := by
    refine (lintegral_congr fun x => ?_).trans (lintegral_const_mul' _ _ (by finiteness))
    rw [← mul_pow]
    exact congrArg (· ^ 2) (orderSize_const_smul m u.isSmooth c x)
  have hq (c : ℝ) (u) : q (c • u) = ‖c‖ₑ ^ 2 * q u := by
    simp only [q, map_smul, enorm_smul, mul_pow]
  have hpe (u : SmoothSection F) : eLpNorm (F.orderSize m u) 2 T.volume ^ 2 = p u := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (μ := T.volume) (f := F.orderSize m u) (p := 2)
      two_ne_zero
  obtain ⟨C, hC⟩ := isBddSobolev_read_iff.1 (h.isBddSobolev_unitBall m)
  obtain ⟨C', hC'⟩ := h.exists_norm_pow_le_of_read ((isBddSobolev_read_iff (F := F) (m := m)
    (p := fun u : {u : SmoothSection F // eLpNorm (F.orderSize m u) 2 T.volume ≤ 1} => u.1)).2
      ⟨1, fun u => u.2⟩)
  have h1 (u) : p u ≤ (C ^ 2 : ℝ≥0) * q u := le_mul_of_forall_le_one hq hp (fun u hu => by
    rw [← hpe, ENNReal.coe_pow]
    refine pow_le_pow_left' (hC ⟨u, ENNReal.ofReal_le_one.1 ?_⟩) 2
    rw [ofReal_norm]
    exact (pow_le_one_iff two_ne_zero).1 hu) u (by finiteness)
  have h2 (u) : q u ≤ (C'.toNNReal ^ 2 : ℝ≥0) * p u := le_mul_of_forall_le_one hp hq (fun u hu => by
    rw [← hpe] at hu
    rw [ENNReal.coe_pow]
    refine pow_le_pow_left' ?_ 2
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC' ⟨u, (pow_le_one_iff two_ne_zero).1 hu⟩)) u
      (ne_top_of_le_ne_top (by finiteness) (h1 u))
  exact ⟨C ^ 2 + C'.toNNReal ^ 2, fun u => ⟨(h1 u).trans (mul_le_mul_left (by simp) _),
    (h2 u).trans (mul_le_mul_left (by simp) _)⟩⟩

namespace SliceTerm

variable {T : MetricFrame I X 3} {F : QuaternionBundle T} {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {S : SliceTerm F} (hA : F.IsConnection A)

/-- The term of a perturbation is bounded in all orders of the scale. -/
private theorem isScaleBounded_hessianTerm
    {a : T.chartIndex → Fin (finrank ℝ E) → E → _ →L[ℝ] _} {b : T.chartIndex → E → _ →L[ℝ] _}
    (h : F.imaginaryPairs.readings.IsDirac (finBasis ℝ E) (F.hessian hA.1) a b) (m : ℕ) :
    h.solvableOperator.IsScaleBounded m m (S.hessianTerm hA) := by
  have h1 := F.isInvariant_imaginary.prod F.isInvariant_imaginary.forms
  obtain ⟨C, hC⟩ := S.exists_eLpNorm_orderSize_deriv_le hA m
  refine MetricBundle.isScaleBounded_of_orderSize h (C := C) fun u =>
    le_trans (eLpNorm_mono_enorm fun x => ?_) ((hC _ (isConnection_snd u)).trans
      (mul_le_mul_right (eLpNorm_mono_enorm fun x => ?_) _))
  · exact (MetricBundle.orderSize_restrict m x h1 (S.hessianTerm hA u).isSmooth).trans_le
      (MetricBundle.orderSize_inr_le m x (isConnection_deriv (S := S) hA (isConnection_snd u)).1)
  · exact (MetricBundle.orderSize_snd_le m x ((MetricBundle.isSmooth_restrict h1).1
      u.isSmooth)).trans_eq (MetricBundle.orderSize_restrict m x h1 u.isSmooth).symm

/-- A bound for the squares. -/
private theorem exists_enorm_sq_le {α S' : Type*} [NormedAddCommGroup S'] {p q : α → S'}
    (h : ∃ C : ℝ, ∀ u, ‖p u‖ ≤ C * ‖q u‖) : ∃ C : ℝ≥0, ∀ u, ‖p u‖ₑ ^ 2 ≤ C * ‖q u‖ₑ ^ 2 := by
  obtain ⟨C, h⟩ := h
  refine ⟨C.toNNReal ^ 2, fun u => ?_⟩
  have h1 := ENNReal.ofReal_le_ofReal (h u)
  rw [ENNReal.ofReal_mul' (norm_nonneg _), ofReal_norm, ofReal_norm] at h1
  rw [ENNReal.coe_pow, ← mul_pow]
  exact pow_le_pow_left' h1 2

/-- **The perturbed Hessian in the norms of the derivatives**: it loses one order, and if it has no
kernel it gains this order back. -/
theorem exists_lintegral_orderSize_hessian_le (m : ℕ) : (∃ C : ℝ≥0, ∀ u : SmoothSection _,
      ∫⁻ x, F.imaginaryPairs.orderSize m (S.hessian hA u) x ^ 2 ∂T.volume ≤
        C * ∫⁻ x, F.imaginaryPairs.orderSize (m + 1) u x ^ 2 ∂T.volume) ∧
    ((∀ u, S.hessian hA u = 0 → u = 0) → ∃ C : ℝ≥0, ∀ u : SmoothSection _,
      ∫⁻ x, F.imaginaryPairs.orderSize (m + 1) u x ^ 2 ∂T.volume ≤
        C * ∫⁻ x, F.imaginaryPairs.orderSize m (S.hessian hA u) x ^ 2 ∂T.volume) := by
  obtain ⟨a, b, h⟩ := QuaternionBundle.exists_isDirac_hessian hA.1
  obtain ⟨C, h0⟩ := MetricBundle.exists_lintegral_orderSize_le_enorm h m
  obtain ⟨C', h1⟩ := MetricBundle.exists_lintegral_orderSize_le_enorm h (m + 1)
  have hK := isScaleBounded_hessianTerm (S := S) hA h
  have hmul {x y z w : ℝ≥0∞} {a b c : ℝ≥0} (hx : x ≤ a * y) (hy : y ≤ b * z) (hz : z ≤ c * w) :
      x ≤ (a * b * c : ℝ≥0) * w := by
    rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
    exact hx.trans (mul_le_mul_right (hy.trans (mul_le_mul_right hz _)) _)
  have h2 := exists_norm_pow_le h.solvableOperator hK
    (fun m x hx => h.exists_embed_eq_of_mem_range m hx) m
  refine ⟨?_, fun hker => ?_⟩
  · obtain ⟨D, hD⟩ := exists_enorm_sq_le h2.1
    exact ⟨C * D * C', fun u => hmul (h0 _).1 (hD u) (h1 u).2⟩
  · obtain ⟨D, hD⟩ := exists_enorm_sq_le (h2.2 hker)
    exact ⟨C' * D * C, fun u => hmul (h1 u).1 (hD u) (h0 _).2⟩

end SliceTerm

end FurtherProofs.Orbifold
