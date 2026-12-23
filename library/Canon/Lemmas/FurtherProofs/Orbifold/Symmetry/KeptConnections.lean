/-
The connection which a splitting of a bundle over an orbifold keeps.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.HalfTurn
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Composites
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Splitting

/-!
# The connection which a splitting keeps

Two commuting automorphisms of order two of a bundle of quaternion algebras keep no imaginary
quaternion together, so they keep at most one connection.  The mean of the four images of any
connection is one.  It is critical for all perturbations of the Chern-Simons function which commute
with both automorphisms.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsSplitting.exists_carry_eq`: the connection.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplitting.eq_of_carry_eq`: it is unique.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplitting.isCritical`: **it is critical**.
-/

open scoped Manifold Quaternion
open FurtherProofs.InstantonKnot (formMap formMap_formMap formMap_one_apply)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

/-- An automorphism of order two of the quaternions which keeps an imaginary quaternion is the
conjugation by it. -/
private theorem apply_eq_of_involution {R : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hR : ∀ p q, R (p * q) = R p * R q)
    (hRR : R * R = 1) (h1 : R ≠ 1) {q : ℍ[ℝ]} (hq : q.re = 0) (h0 : q ≠ 0) (hRq : R q = q)
    (v : ℍ[ℝ]) : R v = q⁻¹ * v * q := by
  obtain ⟨e, he, hRe⟩ := InstantonKnot.exists_isUnitPair_of_involution hR
    (fun q => DFunLike.congr_fun hRR q) (by
      by_contra! h
      exact h1 (LinearIsometryEquiv.ext h))
  have he0 : e 0 ≠ 0 := fun h => by simpa [h] using he.1 0
  have h2 : star (e 0) = -e 0 := Quaternion.star_eq_neg.2 (he.re_eq_zero 0)
  have h3 : e 0 * q = q * e 0 := by
    rw [← mul_inv_eq_iff_eq_mul₀ he0, ← hRe, hRq]
  have h4 : e 0 * q = ((e 0 * q).re : ℍ[ℝ]) := Quaternion.star_eq_self.1 (by
    rw [star_mul, h2, Quaternion.star_eq_neg.2 hq, neg_mul_neg, h3])
  have h5 : e 0 = ((e 0 * q).re : ℍ[ℝ]) * q⁻¹ := by
    rw [← h4, mul_inv_cancel_right₀ h0]
  have h6 : ((e 0 * q).re : ℍ[ℝ]) ≠ 0 := h4 ▸ mul_ne_zero he0 h0
  calc R v = ((e 0 * q).re : ℍ[ℝ]) * (q⁻¹ * v * q) * ((e 0 * q).re : ℍ[ℝ])⁻¹ := by
        rw [hRe]
        nth_rw 1 2 [h5]
        rw [mul_inv_rev, inv_inv]
        simp only [mul_assoc]
    _ = q⁻¹ * v * q := by
        rw [(Quaternion.coe_commute _ _).eq, mul_inv_cancel_right₀ h6]

/-- No imaginary quaternion is kept by two different automorphisms of order two. -/
private theorem eq_zero_of_involutions {R S : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hR : ∀ p q, R (p * q) = R p * R q)
    (hS : ∀ p q, S (p * q) = S p * S q) (hRR : R * R = 1) (hSS : S * S = 1) (hR1 : R ≠ 1)
    (hS1 : S ≠ 1) (h : R ≠ S) {q : ℍ[ℝ]} (hq : q.re = 0) (hRq : R q = q) (hSq : S q = q) :
    q = 0 := by
  by_contra h0
  exact h (LinearIsometryEquiv.ext fun v => (apply_eq_of_involution hR hRR hR1 hq h0 hRq v).trans
    (apply_eq_of_involution hS hSS hS1 hq h0 hSq v).symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]

section Connections

variable {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {U V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

omit [I.Boundaryless] [T2Space M] in
/-- **Composites** of automorphisms carry connections one after the other. -/
private theorem exists_isTurn_mul (hU : F.IsTurn F U b) (hV : F.IsTurn F V c) :
    ∃ (d : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (h : F.IsTurn F (U * V) d),
      ∀ A, h.carry A = hV.carry (hU.carry A) := by
  have h1 := hV.isBundleMap.trans hU.isBundleMap
  simp only [OpenPartialHomeomorph.refl_trans, mul_one] at h1
  obtain ⟨C, hC⟩ := hU.exists_norm_le
  obtain ⟨D, hD⟩ := hV.exists_norm_le
  refine ⟨_, ⟨h1, D + C, fun x => (norm_add_le _ _).trans (add_le_add (hD x)
    ((InstantonKnot.norm_formMap_one _ _).trans_le (hC x)))⟩, fun A => funext fun x => ?_⟩
  rw [IsTurn.carry_apply, IsTurn.carry_apply, IsTurn.carry_apply, map_add, formMap_formMap,
    mul_one, add_assoc, add_comm (c x)]
  rfl

/-- An automorphism of order two carries connections back. -/
private theorem carry_carry (h : F.IsTurn F U b) (hU : U * U = 1) (hA : F.IsConnection A) :
    h.carry (h.carry A) = A := by
  obtain ⟨d, h', h1⟩ := exists_isTurn_mul h h
  rw [← h1, ← h'.gaugeTransform_eq_carry (one_mem _) (fun x q => ?_) hA, gaugeTransform_one]
  rw [hU]
  simp [LinearIsometryEquiv.symm_apply_eq]

/-- Automorphisms which commute. -/
private theorem carry_comm (hU : F.IsTurn F U b) (hV : F.IsTurn F V c) (h : U * V = V * U)
    (hA : F.IsConnection A) : hU.carry (hV.carry A) = hV.carry (hU.carry A) := by
  obtain ⟨d, h1, h2⟩ := exists_isTurn_mul hU hV
  obtain ⟨d', h3, h4⟩ : ∃ (d' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (h' : F.IsTurn F (U * V) d'),
      ∀ A, h'.carry A = hU.carry (hV.carry A) := by
    rw [h]
    exact exists_isTurn_mul hV hU
  rw [← h2, ← h4, h3.carry_eq h1 hA]

omit [I.Boundaryless] [T2Space M] in
/-- Means of four connections. -/
private theorem carry_mean (h : F.IsTurn F U b) (A : Fin 4 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    h.carry ((4⁻¹ : ℝ) • ∑ i, A i) = (4⁻¹ : ℝ) • ∑ i, h.carry (A i) := funext fun x => by
  simp only [IsTurn.carry_apply, Pi.smul_apply, Finset.sum_apply, map_smul, map_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

variable (h : F.IsSplitting U V) (hU : F.IsTurn F U b) (hV : F.IsTurn F V c)
include h

omit [T2Space M] in
/-- No imaginary quaternion is kept by both automorphisms. -/
private theorem IsSplitting.eq_zero {x : M} {q : ℍ[ℝ]} (hq : q.re = 0) (hU : (U x).symm q = q)
    (hV : (V x).symm q = q) : q = 0 := by
  obtain ⟨b, hb⟩ := h.mem_left
  obtain ⟨c, hc⟩ := h.mem_right
  exact eq_zero_of_involutions (hb.map_mul x) (hc.map_mul x) (congrFun h.mul_self_left x)
    (congrFun h.mul_self_right x) (h.ne_left x) (h.ne_right x) (h.ne x) hq
    ((LinearIsometryEquiv.symm_apply_eq _).1 hU).symm
    ((LinearIsometryEquiv.symm_apply_eq _).1 hV).symm

/-- **A splitting keeps a connection.** -/
theorem IsSplitting.exists_carry_eq :
    ∃ A, F.IsConnection A ∧ hU.carry A = A ∧ hV.carry A = A := by
  have h0 : F.IsConnection 0 := isConnection_zero
  have hU0 := hU.isConnection_carry.2 h0
  have hV0 := hV.isConnection_carry.2 h0
  let A : Fin 4 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
    ![0, hU.carry 0, hV.carry 0, hV.carry (hU.carry 0)]
  refine ⟨(4⁻¹ : ℝ) • ∑ i, A i, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_four]
    exact (((h0.add hU0).add hV0).add (hV.isConnection_carry.2 hU0)).const_smul _
  · rw [carry_mean, Fin.sum_univ_four, Fin.sum_univ_four]
    show (4⁻¹ : ℝ) • (hU.carry 0 + hU.carry (hU.carry 0) + hU.carry (hV.carry 0) +
      hU.carry (hV.carry (hU.carry 0))) =
        (4⁻¹ : ℝ) • (0 + hU.carry 0 + hV.carry 0 + hV.carry (hU.carry 0))
    rw [carry_comm hU hV h.mul_comm h0, carry_comm hU hV h.mul_comm hU0,
      carry_carry hU h.mul_self_left h0]
    abel_nf
  · rw [carry_mean, Fin.sum_univ_four, Fin.sum_univ_four]
    show (4⁻¹ : ℝ) • (hV.carry 0 + hV.carry (hU.carry 0) + hV.carry (hV.carry 0) +
      hV.carry (hV.carry (hU.carry 0))) =
        (4⁻¹ : ℝ) • (0 + hU.carry 0 + hV.carry 0 + hV.carry (hU.carry 0))
    rw [carry_carry hV h.mul_self_right h0, carry_carry hV h.mul_self_right hU0]
    abel_nf

variable {hU : F.IsTurn F U b} {hV : F.IsTurn F V c}

omit [T2Space M] in
/-- **The connection is unique.** -/
theorem IsSplitting.eq_of_carry_eq (hA : F.IsConnection A) (hAU : hU.carry A = A)
    (hAV : hV.carry A = A) (hB : F.IsConnection B) (hBU : hU.carry B = B) (hBV : hV.carry B = B) :
    A = B := by
  have key {W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {d} {hW : F.IsTurn F W d} (hAW : hW.carry A = A)
      (hBW : hW.carry B = B) (x : M) (i : Fin n) :
      (W x).symm (A x i - B x i) = A x i - B x i := by
    have h1 := congrArg (· i) (congrArg₂ (· - ·) (congrFun hAW x) (congrFun hBW x))
    simp only [IsTurn.carry_apply, add_sub_add_right_eq_sub, PiLp.sub_apply,
      formMap_one_apply] at h1
    simpa using h1
  refine funext fun x => PiLp.ext fun i => sub_eq_zero.1
    (h.eq_zero ?_ (key hAU hBU x i) (key hAV hBV x i))
  rw [Quaternion.re_sub, hA.2, hB.2, sub_zero]

end Connections

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 3} {F : QuaternionBundle T} {U V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b c A : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {hU : F.IsTurn F U b} {hV : F.IsTurn F V c}

omit [T2Space M] in
/-- **The connection is critical** for all slice terms which the splitting keeps. -/
theorem IsSplitting.isCritical (h : F.IsSplitting U V) {S : SliceTerm F} (hSU : hU.Keeps S.toFun)
    (hSV : hV.Keeps S.toFun) (hA : F.IsConnection A) (hAU : hU.carry A = A) (hAV : hV.carry A = A) :
    S.IsCritical A := by
  have key {W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {d} (hW : F.IsTurn F W d) (hS : hW.Keeps S.toFun)
      (hAW : hW.carry A = A) (i : Fin 3) (x : M) :
      (W x).symm (F.curvature A (i + 1) (i + 2) x + S.toFun A x i) =
        F.curvature A (i + 1) (i + 2) x + S.toFun A x i := by
    have h1 := hW.curvature_carry (hA.1.isDiffAt x) (i + 1) (i + 2)
    have h2 := congrArg (· i) (hS A hA x)
    simp only [formMap_one_apply] at h2
    rw [hAW] at h1 h2
    rw [map_add, ← h1]
    exact congrArg _ h2.symm
  refine ⟨hA, fun i x => h.eq_zero (x := x) ?_ (key hU hSU hAU i x) (key hV hSV hAV i x)⟩
  rw [Quaternion.re_add, re_curvature hA.2 (hA.1.isDiffAt x), (S.isConnection hA).2, add_zero]

end FurtherProofs.Orbifold.QuaternionBundle
