/-
Frames of quaternion algebras near a fixed point of an involution.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FixedFibre

/-!
# Frames near a fixed point of an involution

A move which is an involution near a fixed point acts on a bundle of quaternion algebras.  Near the
point there is a frame of the bundle in which the action is constant: two automorphisms which are
near each other differ by the conjugation by a quaternion, and it has a square root.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_involutiveFrame`
-/

open scoped Manifold ContDiff Quaternion Topology

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Conjugation by a quaternion; the identity for zero. -/
private theorem exists_conjugation (s : ℍ[ℝ]) : ∃ C : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
    (∀ p q, C (p * q) = C p * C q) ∧ ∀ p, C p * s = s * p := by
  by_cases hs : s = 0
  · exact ⟨.refl ℝ _, fun _ _ => rfl, fun p => by simp [hs]⟩
  · refine ⟨⟨⟨⟨⟨fun p => s * p * s⁻¹, fun p q => by rw [mul_add, add_mul]⟩, fun c p => by simp⟩,
      fun p => s⁻¹ * p * s, fun p => ?_, fun p => ?_⟩, fun p => ?_⟩, fun p q => ?_, fun p => ?_⟩
    · simp [mul_assoc, hs]
    · simp [mul_assoc, hs]
    · change ‖s * p * s⁻¹‖ = ‖p‖
      rw [norm_mul, norm_mul, norm_inv, mul_comm ‖s‖, mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 hs), mul_one]
    · change s * (p * q) * s⁻¹ = s * p * s⁻¹ * (s * q * s⁻¹)
      simp [mul_assoc, hs]
    · change s * p * s⁻¹ * s = s * p
      simp [mul_assoc, hs]

/-- Two units and their product are a basis of the imaginary quaternions. -/
private theorem exists_units : ∃ i j : ℍ[ℝ], i * i = -1 ∧ j * j = -1 ∧ j * i = -(i * j) ∧
    ∀ p : ℍ[ℝ], ∃ a b c d : ℝ, p = a • 1 + b • i + c • j + d • (i * j) := by
  obtain ⟨i, i0, i1, i2, i3⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, j0, j1, j2, j3⟩ : ∃ j : ℍ[ℝ], j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨i, j, ?_, ?_, ?_, fun p => ⟨p.re, p.imI, p.imJ, p.imK, ?_⟩⟩ <;> ext <;>
    simp [i0, i1, i2, i3, j0, j1, j2, j3]

/-- A quaternion which intertwines the products by the images of `i` and `j` with those by `i` and
`j`. -/
private theorem mul_sub_eq {a b i j : ℍ[ℝ]} (ha : a * a = -1) (hb : b * b = -1)
    (hab : b * a = -(a * b)) (hi : i * i = -1) (hj : j * j = -1) (hij : j * i = -(i * j)) :
    a * (1 - a * i - b * j - a * b * (i * j)) = (1 - a * i - b * j - a * b * (i * j)) * i ∧
      b * (1 - a * i - b * j - a * b * (i * j)) = (1 - a * i - b * j - a * b * (i * j)) * j := by
  have h1 (p : ℍ[ℝ]) : a * (a * p) = -p := by rw [← mul_assoc, ha, neg_one_mul]
  have h2 (p : ℍ[ℝ]) : b * (b * p) = -p := by rw [← mul_assoc, hb, neg_one_mul]
  have h3 (p : ℍ[ℝ]) : b * (a * p) = -(a * (b * p)) := by rw [← mul_assoc, hab, neg_mul, mul_assoc]
  have h4 : i * (i * j) = -j := by rw [← mul_assoc, hi, neg_one_mul]
  constructor <;> simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, h1, h2, h3, h4, hi, hj,
    hij, mul_neg, neg_neg] <;> abel

/-- **Automorphisms near the identity** are conjugations by quaternions which depend smoothly on
them. -/
private theorem exists_intertwiner : ∃ N : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → ℍ[ℝ], ContDiff ℝ ∞ N ∧
    N (.id ℝ _) = (4 : ℝ) ∧ ∀ h : ℍ[ℝ] →L[ℝ] ℍ[ℝ], h 1 = 1 → (∀ p q, h (p * q) = h p * h q) →
      ∀ p, h p * N h = N h * p := by
  obtain ⟨i, j, hi, hj, hij, hp⟩ := exists_units
  refine ⟨fun h => 1 - h i * i - h j * j - h (i * j) * (i * j), ?_, ?_, fun h h1 hh p => ?_⟩
  · have h1 (p : ℍ[ℝ]) : ContDiff ℝ ∞ fun h : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => h p * p :=
      (contDiff_id.clm_apply contDiff_const).mul contDiff_const
    exact ((contDiff_const.sub (h1 i)).sub (h1 j)).sub (h1 (i * j))
  · have h1 : i * j * (i * j) = -1 := by
      rw [mul_assoc, ← mul_assoc j, hij, neg_mul, mul_assoc, hj, mul_neg_one, neg_neg, hi]
    simp only [ContinuousLinearMap.id_apply, hi, hj, h1]
    ext <;> simp
    norm_num
  · have hi' : h i * h i = -1 := by rw [← hh, hi, map_neg, h1]
    have hj' : h j * h j = -1 := by rw [← hh, hj, map_neg, h1]
    have hij' : h j * h i = -(h i * h j) := by rw [← hh, hij, map_neg, hh]
    obtain ⟨h2, h3⟩ := mul_sub_eq hi' hj' hij' hi hj hij
    obtain ⟨a, b, c, d, rfl⟩ := hp p
    simp only [map_add, map_smul, hh i j, h1]
    generalize 1 - h i * i - h j * j - h i * h j * (i * j) = N at h2 h3
    have h4 : h i * h j * N = N * (i * j) := by rw [mul_assoc, h3, ← mul_assoc, h2, mul_assoc]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h2, h3, h4]

/-- A multiplicative isometry keeps the real numbers. -/
private theorem map_coe {B : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hB : ∀ p q, B (p * q) = B p * B q) (r : ℝ) :
    B r = r := by
  have h1 : B 1 = 1 := (mul_eq_left₀ ((map_ne_zero_iff B B.injective).2 one_ne_zero)).1
    (by rw [← hB, one_mul])
  rw [← mul_one (r : ℍ[ℝ]), Quaternion.coe_mul_eq_smul, map_smul, h1]

/-- **Square roots.**  Let the automorphisms `B`, `b` and `b'` satisfy `B * B = 1` and `b' * b = 1`.
Then the square roots of the quaternions of `B * b` and `B * b'` carry `b` to `B`. -/
private theorem eq_of_intertwiner {B : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hB : ∀ q, B (B q) = q)
    (hBm : ∀ p q, B (p * q) = B p * B q) {b b' : ℍ[ℝ] → ℍ[ℝ]} (hbb : ∀ q, b' (b q) = q)
    {N N' : ℍ[ℝ]} (hN : ∀ p, B (b p) * N = N * p) (hN' : ∀ p, B (b' p) * N' = N' * p)
    (h0 : 0 < (B N' * N).re) (h1 : N + (‖N‖ : ℝ) ≠ 0) {w x x' : ℍ[ℝ]}
    (hx : x * (N + (‖N‖ : ℝ)) = (N + (‖N‖ : ℝ)) * w)
    (hx' : x' * (N' + (‖N'‖ : ℝ)) = (N' + (‖N'‖ : ℝ)) * b w) : x' = B x := by
  have h2 (p : ℍ[ℝ]) : p * (B N' * N) = B N' * N * p := by
    have h3 := congrArg B (hN' (b p))
    rw [hBm, hBm, hB, hbb] at h3
    rw [← mul_assoc, h3, mul_assoc, hN, mul_assoc]
  have h3 : B N' * N = ((‖N'‖ * ‖N‖ : ℝ) : ℍ[ℝ]) := by
    have h4 : B N' * N = (B N' * N).re := sub_eq_zero.1
      (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie (by simp) fun p => by
        rw [Ring.lie_def, sub_mul, mul_sub, h2, Quaternion.coe_commutes, sub_self])
    have h5 : ‖B N' * N‖ = (B N' * N).re := by
      rw [h4, Quaternion.norm_coe, Quaternion.re_coe, Real.norm_of_nonneg h0.le]
    rw [h4, ← h5, norm_mul, B.norm_map]
  have h4 : B (N' + (‖N'‖ : ℝ)) * N = (‖N'‖ : ℝ) * (N + (‖N‖ : ℝ)) := by
    rw [map_add, add_mul, h3, map_coe hBm, mul_add, add_comm, Quaternion.coe_mul]
  have h5 : (‖N'‖ : ℍ[ℝ]) ≠ 0 := by
    intro h
    rw [h3, Quaternion.coe_mul, h, zero_mul] at h0
    exact lt_irrefl _ h0
  have h6 : B x' * ((‖N'‖ : ℝ) * (N + (‖N‖ : ℝ))) = x * ((‖N'‖ : ℝ) * (N + (‖N‖ : ℝ))) := by
    rw [← h4, ← mul_assoc, ← hBm, hx', hBm, mul_assoc, hN, ← mul_assoc, h4, mul_assoc, ← hx,
      ← mul_assoc, Quaternion.coe_commutes, mul_assoc, ← h4]
  rw [← mul_right_cancel₀ (mul_ne_zero h5 h1) h6, hB]

/-- The conjugation by the square root depends smoothly on the quaternion. -/
private theorem contDiffAt_conjugate (p : ℍ[ℝ]) {N : ℍ[ℝ]} (h0 : N ≠ 0)
    (h1 : N + (‖N‖ : ℝ) ≠ 0) :
    ContDiffAt ℝ ∞ (fun N : ℍ[ℝ] => (N + (‖N‖ : ℝ))⁻¹ * p * (N + (‖N‖ : ℝ))) N := by
  have h2 : ContDiffAt ℝ ∞ (fun N : ℍ[ℝ] => N + (‖N‖ : ℝ)) N := by
    have h3 (r : ℝ) : (r : ℍ[ℝ]) = r • 1 := by
      rw [← Quaternion.coe_mul_eq_smul, mul_one]
    simp only [h3]
    exact contDiffAt_id.add ((contDiffAt_norm ℝ h0).smul contDiffAt_const)
  have h3 : ContDiffAt ℝ ∞ Inv.inv (N + (‖N‖ : ℝ)) := by
    simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 _ h1)
  exact ((h3.comp N h2).mul contDiffAt_const).mul h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

/-- **Frames of quaternion algebras near a fixed point** in which the action of an involution is
constant. -/
theorem QuaternionBundle.exists_involutiveFrame {n : ℕ} {T : MetricFrame I X n}
    (F : QuaternionBundle T) {m : Move I X} {y : Cover I X} (hm : y ∈ (move m).source)
    (hy : move m y = y) (hmm : ∀ᶠ u in 𝓝 y, move m (move m u) = u) :
    ∃ (R : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (B : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), (∀ q, B (B q) = q) ∧
      (∀ p q, B (p * q) = B p * B q) ∧ (∀ u p q, R u (p * q) = R u p * R u q) ∧
        (∀ᶠ u in 𝓝 y, ∀ q, F.cover.IsSmoothAt (fun z => (R z).symm q) u) ∧
          ∀ᶠ u in 𝓝 y, u ∈ regular → ∀ q, R (move m u) q = B (R u q) := by
  have hk := T.cover.mem_source_index y
  have hb := F.eventually_contMDiffAt_fibreMove hm hy
  have hbb := F.eventually_fibreMove_fibreMove hm hy hmm
  have hB := F.fibreMove_fibreMove hm hy hmm
  have hturn := F.eventually_turn_move hm
  set k := T.cover.index y
  have happly (u : Cover I X) : ∃ B : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ q, F.fibreMove m y u q = B q) ∧
      ∀ p q, B (p * q) = B p * B q := by
    refine ⟨(F.cover.turn (T.carry m k) (move m u)).symm.trans (F.cover.turn k (move m u)),
      fun q => F.cover.change_apply _ _ _ q, fun p q => ?_⟩
    obtain ⟨p, rfl⟩ := (F.cover.turn (T.carry m k) (move m u)).surjective p
    obtain ⟨q, rfl⟩ := (F.cover.turn (T.carry m k) (move m u)).surjective q
    simp [← F.turn_mul]
  generalize F.fibreMove m y = b at *
  obtain ⟨B, hBb, hBm⟩ := happly y
  simp only [hBb] at hB
  have hB1 : B 1 = 1 := by simpa using map_coe hBm 1
  -- the quaternions of the automorphisms
  obtain ⟨q, hq, hqy, hqh⟩ : ∃ q : Cover I X → ℍ[ℝ], (∀ᶠ u in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ q u) ∧
      q y = (4 : ℝ) ∧ ∀ u p, B (b u p) * q u = q u * p := by
    obtain ⟨N, hN, hN1, hNh⟩ := exists_intertwiner
    refine ⟨fun u => N ((B.toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L b u), ?_, ?_,
      fun u p => ?_⟩
    · have h1 : ContDiff ℝ ∞ fun A : ℍ[ℝ] →L[ℝ] ℍ[ℝ] =>
          N ((B.toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L A) := hN.comp (by fun_prop)
      exact hb.mono fun u hu => h1.contMDiff.contMDiffAt.comp u hu
    · refine (congrArg N (ContinuousLinearMap.ext fun v => ?_)).trans hN1
      show B (b y v) = v
      rw [hBb, hB]
    · obtain ⟨A, hA, hAm⟩ := happly u
      refine hNh ((B.toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L b u) ?_ (fun p r => ?_) p
      · show B (b u 1) = 1
        have hA1 : A 1 = 1 := by simpa using map_coe hAm 1
        rw [hA, hA1, hB1]
      · show B (b u (p * r)) = B (b u p) * B (b u r)
        rw [hA, hA, hA, hAm, hBm]
  choose C hCm hC using exists_conjugation
  have hqc := hq.self_of_nhds.continuousAt
  have hcoe {r : ℝ} (hr : r ≠ 0) : (r : ℍ[ℝ]) ≠ 0 := fun h => hr (congrArg QuaternionAlgebra.re h)
  have hq0 : ∀ᶠ u in 𝓝 y, q u ≠ 0 := hqc.eventually_ne (by rw [hqy]; exact hcoe four_ne_zero)
  have hs0 : ∀ᶠ u in 𝓝 y, q u + (‖q u‖ : ℝ) ≠ 0 := by
    refine (hqc.add (Quaternion.continuous_coe.continuousAt.comp hqc.norm)).eventually_ne ?_
    show q y + (‖q y‖ : ℝ) ≠ 0
    rw [hqy, Quaternion.norm_coe, ← Quaternion.coe_add]
    exact hcoe (by norm_num)
  have hre : ∀ᶠ u in 𝓝 y, 0 < (B (q (move m u)) * q u).re := by
    have h1 : ContinuousAt (fun u => (B (q (move m u)) * q u).re) y :=
      Quaternion.continuous_re.continuousAt.comp ((B.continuous.continuousAt.comp
        (ContinuousAt.comp (g := q) (by rwa [hy]) ((move m).continuousAt hm))).mul hqc)
    refine h1.eventually_const_lt ?_
    show 0 < (B (q (move m y)) * q y).re
    rw [hy, hqy, map_coe hBm, ← Quaternion.coe_mul, Quaternion.re_coe]
    norm_num
  refine ⟨fun u => (F.cover.turn k u).trans (C (q u + (‖q u‖ : ℝ))), B, hB, hBm, fun u p r => ?_,
    ?_, ?_⟩
  · show C _ (F.cover.turn k u (p * r)) = _
    rw [F.turn_mul, hCm]
    rfl
  · filter_upwards [hq, hq0, hs0.eventually_nhds, (T.cover.isOpen_source k).eventually_mem hk]
      with u h1 h2 h3 h4 p
    rw [InstantonKnot.MetricBundle.isSmoothAt_iff h4]
    refine ((contDiffAt_conjugate p h2 h3.self_of_nhds).comp_contMDiffAt
      h1).congr_of_eventuallyEq (h3.mono fun z hz => ?_)
    have h5 := hC (q z + (‖q z‖ : ℝ)) ((C (q z + (‖q z‖ : ℝ))).symm p)
    rw [LinearIsometryEquiv.apply_symm_apply] at h5
    show F.cover.turn k z ((F.cover.turn k z).symm ((C (q z + (‖q z‖ : ℝ))).symm p)) = _
    rw [LinearIsometryEquiv.apply_symm_apply, Function.comp_apply, mul_assoc, h5,
      inv_mul_cancel_left₀ hz]
  · filter_upwards [hturn, hbb, hs0, hre] with u h1 h2 h3 h4 hu v
    refine eq_of_intertwiner hB hBm (h2 hu) (hqh u) (hqh (move m u)) h4 h3 (hC _ _) ?_
    exact (hC _ _).trans (congrArg _ (h1 hu v))

end FurtherProofs.Orbifold
