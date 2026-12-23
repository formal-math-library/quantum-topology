/-
The frame over a unit vector that is nearest to a given frame.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Word

/-!
# Nearest frames

A unit quaternion `g` is a frame of `ℝ³` with the first vector `g i ḡ`.  Among the frames with
another first vector `P`, not opposite to this one, there is one that is nearest to `g`.  It depends
continuously on `P` and `g`.  The coordinates of a boundary point with a frame are those of the
nearest frame over its covector.

## Main definition

* `KnotContact.nearestFrame`: the nearest frame.

## Main results

* `KnotContact.eq_nearestFrame_iff`: its characterisation.
* `KnotContact.tendsto_nearestFrame`: it is continuous.
* `KnotContact.LinkCoordinates.hasCoordinates_iff`: coordinates of boundary points.
-/

open Set Filter Topology Metric Quaternion
open scoped Quaternion

noncomputable section

namespace KnotContact

/-- A unit quaternion times its conjugate is `1`. -/
private theorem mul_star_sphere (p : sphere (0 : ℍ[ℝ]) 1) :
    (p : ℍ[ℝ]) * star (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- The conjugate of a unit quaternion times the quaternion is `1`. -/
private theorem star_mul_sphere (p : sphere (0 : ℍ[ℝ]) 1) :
    star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- The quaternion `i` is a square root of `-1`. -/
private theorem imI_mul_imI : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ = -1 := by
  ext <;> simp

/-- The part of the frame `g` over the unit vector `P`, twice. -/
def framePart (P : ℍ[ℝ]) (g : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ] :=
  g - P * g * ⟨0, 1, 0, 0⟩

open Classical in
/-- The frame over the unit vector `P` that is nearest to the frame `g`. -/
def nearestFrame (P : ℍ[ℝ]) (g : sphere (0 : ℍ[ℝ]) 1) : sphere (0 : ℍ[ℝ]) 1 :=
  if h : framePart P g = 0 then 1 else ⟨‖framePart P g‖⁻¹ • framePart P g, by simp [norm_smul, h]⟩

variable {P : ℍ[ℝ]} {g T : sphere (0 : ℍ[ℝ]) 1}

/-- The part of `g` over the first vector of the frame `T`. -/
theorem framePart_adPair (g T : sphere (0 : ℍ[ℝ]) 1) : framePart (adPair T).1 g =
    T * ⟨2 * (star (T : ℍ[ℝ]) * g).re, 2 * (star (T : ℍ[ℝ]) * g).imI, 0, 0⟩ := by
  have key : ∀ i r : ℍ[ℝ], i.re = 0 → i.imI = 1 → i.imJ = 0 → i.imK = 0 →
      r.re = 2 * (star (T : ℍ[ℝ]) * g).re → r.imI = 2 * (star (T : ℍ[ℝ]) * g).imI → r.imJ = 0 →
      r.imK = 0 → (g : ℍ[ℝ]) - T * i * star (T : ℍ[ℝ]) * g * i = T * r := by
    intro i r i₀ i₁ i₂ i₃ h₀ h₁ h₂ h₃
    have h : star (T : ℍ[ℝ]) * g - i * (star (T : ℍ[ℝ]) * g) * i = r := by
      generalize star (T : ℍ[ℝ]) * g = q at h₀ h₁ ⊢
      ext <;> simp [i₀, i₁, i₂, i₃, h₀, h₁, h₂, h₃] <;> ring
    rw [← h, mul_sub, ← mul_assoc (T : ℍ[ℝ]), mul_star_sphere, one_mul]
    simp only [mul_assoc]
  exact key _ _ rfl rfl rfl rfl rfl rfl rfl rfl

/-- The part over a vector that is not opposite to the first vector of `g` is not zero. -/
theorem framePart_ne_zero (h : (adPair g).1 ≠ -P) : framePart P g ≠ 0 := by
  have key : ∀ i : ℍ[ℝ], i * i = -1 → (g : ℍ[ℝ]) - P * g * i = 0 →
      (g : ℍ[ℝ]) * i * star (g : ℍ[ℝ]) = -P := by
    intro i hi h0
    have h1 : (g : ℍ[ℝ]) * i = -(P * g) := by
      conv_lhs => rw [sub_eq_zero.1 h0]
      rw [mul_assoc, hi, mul_neg_one]
    rw [h1, neg_mul, mul_assoc, mul_star_sphere, mul_one]
  exact fun h0 => h (key _ imI_mul_imI h0)

/-- The nearest frame, multiplied by a length. -/
theorem norm_smul_nearestFrame (h : framePart P g ≠ 0) :
    ‖framePart P g‖ • (nearestFrame P g : ℍ[ℝ]) = framePart P g := by
  rw [nearestFrame, dif_neg h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

/-- The first vector of the nearest frame. -/
theorem adPair_nearestFrame (hP : P * P = -1) (h : (adPair g).1 ≠ -P) :
    (adPair (nearestFrame P g)).1 = P := by
  have h0 := framePart_ne_zero h
  have key : ∀ i : ℍ[ℝ], i * i = -1 → framePart P g = g - P * g * i →
      (nearestFrame P g : ℍ[ℝ]) * i * star (nearestFrame P g : ℍ[ℝ]) = P := by
    intro i hi hw
    have h1 : framePart P g * i = P * framePart P g := by
      rw [hw, sub_mul, mul_sub, mul_assoc _ i i, hi, mul_neg_one, mul_assoc P, ← mul_assoc P P, hP,
        neg_one_mul, sub_neg_eq_add, sub_neg_eq_add, add_comm]
    have h2 : (nearestFrame P g : ℍ[ℝ]) * i = P * nearestFrame P g := by
      rw [← norm_smul_nearestFrame h0, smul_mul_assoc, mul_smul_comm] at h1
      exact smul_right_injective _ (norm_ne_zero_iff.2 h0) h1
    rw [h2, mul_assoc, mul_star_sphere, mul_one]
  exact key _ imI_mul_imI rfl

/-- **The nearest frame.** -/
theorem eq_nearestFrame_iff (h : (adPair g).1 ≠ -(adPair T).1) : T = nearestFrame (adPair T).1 g ↔
    0 < (star (T : ℍ[ℝ]) * g).re ∧ (star (T : ℍ[ℝ]) * g).imI = 0 := by
  have h0 := framePart_ne_zero h
  have h1 := norm_smul_nearestFrame h0
  have h2 := framePart_adPair g T
  have h3 : 0 < ‖framePart (adPair T).1 g‖ := norm_pos_iff.2 h0
  generalize framePart (adPair T).1 g = w at *
  generalize nearestFrame (adPair T).1 g = N at *
  have key : ∀ q r : ℍ[ℝ], r.re = 2 * q.re → r.imI = 2 * q.imI → r.imJ = 0 → r.imK = 0 →
      w = T * r → (T = N ↔ 0 < q.re ∧ q.imI = 0) := by
    intro q r h₀ h₁ h₂ h₃ hw
    constructor
    · rintro rfl
      have h4 : r = ((‖w‖ : ℝ) : ℍ[ℝ]) := by
        have h5 : star (T : ℍ[ℝ]) * (‖w‖ • (T : ℍ[ℝ])) = star (T : ℍ[ℝ]) * (T * r) := by rw [h1, hw]
        rw [mul_smul_comm, star_mul_sphere, ← mul_assoc, star_mul_sphere, one_mul] at h5
        rw [← h5]
        ext <;> simp
      rw [h4] at h₀ h₁
      simp at h₀ h₁
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hq, hq'⟩
      have h4 : w = (2 * q.re) • (T : ℍ[ℝ]) := by
        have h5 : r = (2 * q.re) • (1 : ℍ[ℝ]) := by ext <;> simp [h₀, h₁, h₂, h₃, hq']
        rw [hw, h5, mul_smul_comm, mul_one]
      have h5 : ‖w‖ = 2 * q.re := by
        rw [h4, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by positivity)]
      rw [h5, h4] at h1
      exact Subtype.ext (smul_right_injective _ (by positivity : (2 * q.re) ≠ 0) h1.symm)
  exact key _ _ rfl rfl rfl rfl h2

/-- The nearest frame depends continuously on the vector and the frame. -/
theorem tendsto_nearestFrame {α : Type*} {F : Filter α} {f : α → ℍ[ℝ]}
    {k : α → sphere (0 : ℍ[ℝ]) 1} (hf : Tendsto f F (𝓝 P)) (hk : Tendsto k F (𝓝 g))
    (h : (adPair g).1 ≠ -P) :
    Tendsto (fun a => nearestFrame (f a) (k a)) F (𝓝 (nearestFrame P g)) := by
  have h0 := framePart_ne_zero h
  have hk' : Tendsto (fun a => (k a : ℍ[ℝ])) F (𝓝 g) := (continuous_subtype_val.tendsto g).comp hk
  have h1 : Tendsto (fun a => framePart (f a) (k a)) F (𝓝 (framePart P g)) :=
    hk'.sub ((hf.mul hk').mul_const _)
  refine tendsto_subtype_rng.2 ?_
  have h2 := (h1.norm.inv₀ (norm_ne_zero_iff.2 h0)).smul h1
  rw [nearestFrame, dif_neg h0]
  refine h2.congr' ?_
  filter_upwards [h1.eventually_ne h0] with a ha
  rw [nearestFrame, dif_neg ha]

namespace LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}

/-- The first vector of the frame with given coordinates. -/
theorem adPair_frameAt (v : Fin 3 → ℝ) :
    (adPair (S.frameAt v)).1 = imQuat (torusPoint K S.normal (v 0) (v 1)).2 := by
  rw [frameAt, adPair_mul_halfTurn, S.isTorusFrame.adPair_eq]

/-- **Coordinates of boundary points** off the fibre. -/
theorem hasCoordinates_iff {x : Phase} {v : Fin 3 → ℝ} (hx : x.1 ≠ p)
    (h : (adPair g).1 ≠ -imQuat (direction x)) : S.HasCoordinates x g v ↔
      torusPoint K S.normal (v 0) (v 1) = unitCovector x ∧
        S.frameAt v = nearestFrame (imQuat (direction x)) g := by
  rw [HasCoordinates, or_iff_right fun h => hx h.1]
  refine and_congr_right fun hv => ?_
  have hT : (adPair (S.frameAt v)).1 = imQuat (direction x) := by
    rw [adPair_frameAt, hv]
    rfl
  rw [← hT] at h ⊢
  exact (eq_nearestFrame_iff h).symm

end LinkCoordinates

end KnotContact
